"""Check conditional wall uniqueness and replay the supplied endpoint signs in Isabelle."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

from scripts.isabelle_replay import IsabelleSession, _point, _rat, replay_environment
from scripts.certify_wall_bracket import REFINED, certify_wall


THEORY = "Nonnearest_Wall_Replay"
MARKER = "SPONG_WALL_BRACKET_CHECKED"


def theory_text(certificate):
    l, r = certificate["original_bracket"]
    a, b = certificate["refined_bracket"]
    u0, s0 = certificate["crossings_at_lower"]
    u1, s1 = certificate["crossings_at_upper"]
    bounds = certificate["uniform_shot_bounds"]
    unstable, stable = bounds["unstable"], bounds["stable"]
    return rf'''theory {THEORY}
  imports Spong_Residual_Replay.Wall_Bracket
begin

definition wall_l :: real where "wall_l = {_rat(l)}"
definition wall_r :: real where "wall_r = {_rat(r)}"
definition wall_a :: real where "wall_a = {_rat(a)}"
definition wall_b :: real where "wall_b = {_rat(b)}"

definition wall_u0 :: "real \<times> real" where "wall_u0 = {_point(u0)}"
definition wall_s0 :: "real \<times> real" where "wall_s0 = {_point(s0)}"
definition wall_u1 :: "real \<times> real" where "wall_u1 = {_point(u1)}"
definition wall_s1 :: "real \<times> real" where "wall_s1 = {_point(s1)}"

lemma wall_range:
  "wall_l \<le> wall_a" "wall_a < wall_b" "wall_b \<le> wall_r" "0 < wall_l"
  by (simp_all add: wall_l_def wall_r_def wall_a_def wall_b_def frac_less_eq frac_le_eq)

lemma wall_signs: "wall_endpoint_signs wall_u0 wall_s0 wall_u1 wall_s1"
  by (simp add: wall_endpoint_signs_def wall_u0_def wall_s0_def wall_u1_def wall_s1_def frac_less_eq)

lemmas nonnearest_wall_unique_if_shooting_hypotheses =
  checked_wall_unique_from_shot_bounds[OF wall_range wall_signs,
    where Ku="{_rat(unstable["state_derivative_upper"])}"
      and Mu="{_rat(unstable["parameter_forcing_upper"])}"
      and Ks="{_rat(stable["state_derivative_upper"])}"
      and Ms="{_rat(stable["parameter_forcing_upper"])}"]

ML \<open>
  val checked = @{{thms wall_range wall_signs nonnearest_wall_unique_if_shooting_hypotheses}};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
          else error "Wall bracket replay has an oracle dependency";
  val _ = writeln "{MARKER}";
\<close>

end
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lower", default=REFINED[0], help="exact lower endpoint in Lambda")
    parser.add_argument("--upper", default=REFINED[1], help="exact upper endpoint in Lambda")
    args = parser.parse_args()

    try:
        executable, roots = replay_environment()
    except RuntimeError as error:
        parser.error(str(error))

    started = perf_counter()
    certificate = certify_wall((args.lower, args.upper))
    enclosed = perf_counter()
    session = IsabelleSession(executable, roots)
    try:
        ready = perf_counter()
        with TemporaryDirectory(prefix="spong-wall-") as directory:
            Path(directory, THEORY + ".thy").write_text(theory_text(certificate))
            session.check(directory, THEORY, MARKER)
        checked = perf_counter()
    finally:
        session.close()

    print(json.dumps({
        **certificate,
        "isabelle": "accepted",
        "wall_existence_and_uniqueness": "conditional on the shooting hypotheses",
        "scope": "comparison, continuity from supplied derivative bounds, and endpoint sign arithmetic",
        "enclosure_seconds": enclosed - started,
        "isabelle_session_seconds": ready - enclosed,
        "isabelle_replay_seconds": checked - ready,
    }, indent=2))


if __name__ == "__main__":
    main()
