"""Replay uniform saddle-to-section certificates for the nonnearest wall."""

import argparse
import json
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

from scripts.isabelle_replay import IsabelleSession, _point, _poly, _rat, replay_environment
from scripts.certify_wall_bracket import ORIGINAL, REFINED, UNIT, _wall_inputs
from scripts import replay_wall_shots as endpoints
from scripts.replay_wall_shots import _exact, _rung, _boolean

THEORY = "Nonnearest_Wall_Uniform"
MARKER = "SPONG_WALL_UNIFORM_CHECKED"


def propose():
    from spong import _native

    model, roots, refined = _wall_inputs(REFINED)
    packets = _native.wall_uniform_packets(model.alpha, model.beta, model.C,
                                           roots, ORIGINAL, refined)
    return model, packets


def theory_text(model, packets, *, comparison=False,
                import_theory="Spong_Residual_Replay.Wall_Uniform",
                theory=THEORY, original=ORIGINAL, state_bound=1024):
    if comparison:
        import_theory = "Spong_Residual_Replay.Wall_Parameter"
    left, right = original
    source = [
        f'theory {theory}',
        f'  imports {import_theory} "HOL-Library.Code_Target_Numeral"',
        'begin',
        f'definition L :: real where "L = {_rat(left)}"',
        f'definition R :: real where "R = {_rat(right)}"',
        f'definition mu0 :: real where "mu0 = {_rat(left**2)}"',
        f'definition mu1 :: real where "mu1 = {_rat(right**2)}"',
        f'definition A :: "real list" where "A = {_poly(model.alpha)}"',
        f'definition B :: "real list" where "B = {_poly(model.beta)}"',
        r'lemma p_range:',
        r'  assumes "p \<in> {L..R}"',
        r'  shows "0 < p" "mu0 \<le> p^2" "p^2 \<le> mu1"',
        'proof -',
        r'  have pos: "0 < L" and eq: "mu0 = L^2" "mu1 = R^2"',
        r'    by (simp_all add: L_def R_def mu0_def mu1_def frac_less_eq frac_le_eq power2_eq_square)',
        r'  from assms have order: "L \<le> p" "p \<le> R" by simp_all',
        r'  from pos order show "0 < p" by linarith',
        r'  show "mu0 \<le> p^2" unfolding eq by (rule power_mono[OF order(1) less_imp_le[OF pos]])',
        r'  show "p^2 \<le> mu1" unfolding eq by (rule power_mono[OF order(2) less_imp_le[OF \<open>0 < p\<close>]])',
        'qed',
    ]
    payload = {}
    for i, packet in enumerate(packets):
        d = packet["direction"]
        launch = (f'Wall_Launch {_boolean(d == 1)} {_boolean(packet["root_up"])} '
                  f'{_point(packet["saddle_a"])} {_point(packet["saddle_b"])} {_rat(packet["reach"])} '
                  f'{_point(packet["slopes"])} {_rung(packet["launch_b"], packet["launch_box"])}')
        source.extend([
            f'definition A{i} :: "real list" where "A{i} = smul {_rat(d)} (pcomp A [0,{d}])"',
            f'definition B{i} :: "real list" where "B{i} = smul {_rat(d)} (pcomp B [0,{d}])"',
            f'definition launch{i} :: wall_launch where "launch{i} = {launch}"',
            f'definition section{i} :: ascent_rung where "section{i} = {_rung(0, packet["section_box"])}"',
            f'lemma launch_ok{i}: "wall_uniform_launch_ok A{i} B{i} mu0 mu1 launch{i}" by eval',
        ])
        reach = None
        cell_names = []
        start = f"wl_rung launch{i}"
        cells = packet["cells"]
        for j, offset in enumerate(range(0, len(cells), 32)):
            chunk = cells[offset:offset + 32]
            name = f"cells_{i}_{j}"
            cell_names.append(name)
            filename = f"{name}.data"
            rows = [f"{UNIT} {UNIT} 1"]
            rows.extend(" ".join(map(str, cell)) for cell in chunk)
            payload[filename] = "\n".join(rows) + "\n"
            if offset + len(chunk) == len(cells):
                end = f"section{i}"
            else:
                b, h, radius, extra, _, _, *center = chunk[-1]
                mid = sum(center)
                radius += extra
                end = _rung(_exact(b + h), (_exact(mid - radius), _exact(mid + radius)))
            source.extend([
                f'external_file "{filename}"',
                rf'local_setup \<open>Wall_Cell_Data.load "{name}" "{filename}"\<close>',
                f'lemma checked_{name}: "wall_uniform_cells_ok A{i} B{i} mu0 mu1 ({start}) {name} ({end})" by eval',
            ])
            if comparison:
                source.append(f'lemma bounds_{name}: "list_all (wall_ratio_box_ok A{i} B{i} ({d}) {state_bound} 4) {name}" by eval')
                if reach is None:
                    reach = f"checked_{name}"
                else:
                    source.append(f"lemmas through_{name} = wall_uniform_cells_append[OF {reach} checked_{name}]")
                    reach = f"through_{name}"
            else:
                source.append(f'lemmas reaches_{name} = wall_uniform_chain_sound[OF p_range(1) p_range(2) p_range(3) checked_{name}]')
                if reach is None:
                    reach = f"reaches_{name}"
                else:
                    source.append(f"lemmas through_{name} = model.wall_reaches_trans[OF {reach} reaches_{name}]")
                    reach = f"through_{name}"
            start = end
        if comparison:
            source.extend(family_text(i, d, cell_names, reach, state_bound))
        else:
            source.append(f'lemmas uniform_shot{i} = wall_uniform_shot_sound[OF p_range(1) p_range(2) p_range(3) launch_ok{i} {reach}]')
    checked = "family0 family1" if comparison else "uniform_shot0 uniform_shot1"
    source.extend([
        r'ML \<open>',
        f'  val _ = Thm.consolidate @{{thms {checked}}};',
        f'  val _ = writeln "{MARKER}";',
        r'\<close>',
        'end',
    ])
    return "\n".join(source) + "\n", payload


def family_text(i, direction, names, cells_ok, state_bound):
    # Keep the append association used to assemble cells_ok.
    cells = names[0]
    for name in names[1:]:
        cells = f"({cells} @ {name})"
    bounds = " ".join(f"bounds_{name}" for name in names)
    return [
        f'lemma cone{i}: "wall_ratio_launch_ok A{i} B{i} ({direction}) 4 launch{i}"',
        rf'  "fst (wl_rung launch{i}) - fst (wl_y launch{i}) \<le> wl_reach launch{i}"',
        f'  "wall_unique_critical_ok A{i} B{i} (wl_y launch{i})" by eval+',
        rf'lemma order{i}: "sorted_wrt (\<lambda>V W. wc_start V + wc_step V \<le> wc_start W) {cells}" by eval',
        f'lemma bounds{i}: "list_all (wall_ratio_box_ok A{i} B{i} ({direction}) {state_bound} 4) {cells}"',
        f'  by (simp only: list_all_append {bounds} simp_thms)',
        f'lemma family{i}:',
        rf'  "\<exists>q. (\<forall>p\<in>{{L..R}}. model.wall_shot_at (smul p A{i}) B{i} (wall_physical_launch p launch{i})',
        rf'    (wall_physical_rung p section{i}) (q p)) \<and>',
        rf'    continuous_on {{L..R}} (\<lambda>p. p * fst (q p)) \<and>',
        rf'    strict_mono_on {{L..R}} (\<lambda>p. ({direction}) * (p * fst (q p))) \<and>',
        rf'    (\<forall>v\<in>{{L<..<R}}. \<exists>D>0. ((\<lambda>p. ({direction}) * (p * fst (q p))) has_real_derivative D) (at v))"',
        'proof -',
        r'  have lr: "L \<le> R" by (simp add: L_def R_def frac_le_eq)',
        rf'  have sign: "({direction}::real) = 1 \<or> ({direction}::real) = -1" by simp',
        rf'  have K: "(0::real) \<le> {state_bound}" and M: "(0::real) \<le> 4" by simp_all',
        f'  have reach: "model.wall_reaches_in (smul p A{i}) B{i}',
        rf'    (\<lambda>z. wall_boxes_at {cells} (p * fst z) (snd z))',
        f'    (wall_physical_rung p (wl_rung launch{i})) (wall_physical_rung p section{i})"',
        r'    if "p \<in> {L..R}" for p',
        f'    by (rule wall_uniform_boxes_sound[OF p_range(1)[OF that] p_range(2)[OF that] p_range(3)[OF that] {cells_ok}])',
        f'  show ?thesis by (rule wall_certified_family[OF lr p_range sign K M launch_ok{i} reach',
        f'    order{i} bounds{i} cone{i}])',
        'qed',
    ]


LINK_THEORY = "Nonnearest_Wall_Endpoint_Links"
LINK_MARKER = "SPONG_WALL_ENDPOINT_LINKS_CHECKED"


def endpoint_links_text(packets, *, uniform_theory=THEORY, endpoint_theory=endpoints.THEORY,
                        theory=LINK_THEORY, theorem_prefix="nonnearest_wall"):
    u, n = uniform_theory, endpoint_theory
    source = [
        f'theory {theory}',
        f'  imports "Spong_Residual_Replay.Wall_Connection" "{u}" "{n}"',
        'begin',
    ]
    wide_shots = []
    for i, packet in enumerate(packets):
        slot = i % 2
        p = _rat(packet["parameter"])
        A, B = f'(smul {p} {u}.A{slot})', f'{u}.B{slot}'
        W, V = f'(wall_physical_launch {p} {u}.launch{slot})', f'{n}.launch{i}'
        R, S = f'(wall_physical_rung {p} {u}.section{slot})', f'{n}.section{i}'
        wide = f'model.wall_shot_at {A} {B} {W} {R}'
        wide_shots.append(wide)
        source.extend([
            f'lemma endpoint_fields{i}: "{n}.A{i} = {A}" "{n}.B{i} = {B}"',
            f'  by (simp_all add: {n}.A{i}_def {n}.B{i}_def {u}.A{slot}_def {u}.B{slot}_def'
            f'    {n}.base_A_def {n}.base_B_def {u}.A_def {u}.B_def smul_smul_eq)',
            f'lemma endpoint_link_checks{i}:',
            f'  "wall_unique_critical_ok {A} {B} (wl_y {W})"',
            f'  "wl_y {W} = wl_y {V}"',
            rf'  "fst (wl_slopes {W}) \<le> fst (wl_slopes {V})"',
            rf'  "snd (wl_slopes {V}) \<le> snd (wl_slopes {W})"',
            rf'  "fst (wl_rung {W}) - fst (wl_y {W}) \<le> wl_reach {W}"',
            f'  "wall_contracting_launch_ok {A} {B} {W}"',
            f'  "fst {R} = fst {S}"',
            '  by eval+',
            f'lemma endpoint_identity{i}:',
            f'  assumes "{wide} x" "model.wall_shot_at {n}.A{i} {n}.B{i} {V} {S} y"',
            f'  shows "x = y"',
            f'  using assms(2)[unfolded endpoint_fields{i}]',
            f'  by (rule model.wall_shots_same_branch[OF assms(1) _ endpoint_link_checks{i}])',
        ])
    source.extend([
        'theorem uniform_endpoint_signs:',
        *[f'  {"assumes" if i == 0 else "  and"} "{wide} q{i}"' for i, wide in enumerate(wide_shots)],
        '  shows "fst q0 < fst q1" "fst q3 < fst q2"',
        'proof -',
        f'  from {n}.lower_shots_separated obtain s0 s1 where',
        f'    s: "model.wall_shot_at {n}.A0 {n}.B0 {n}.launch0 {n}.section0 s0"',
        f'       "model.wall_shot_at {n}.A1 {n}.B1 {n}.launch1 {n}.section1 s1" "fst s0 < fst s1" by blast',
        '  with endpoint_identity0[OF assms(1) s(1)] endpoint_identity1[OF assms(2) s(2)]',
        '  show "fst q0 < fst q1" by simp',
        f'  from {n}.upper_shots_separated obtain s3 s2 where',
        f'    s: "model.wall_shot_at {n}.A3 {n}.B3 {n}.launch3 {n}.section3 s3"',
        f'       "model.wall_shot_at {n}.A2 {n}.B2 {n}.launch2 {n}.section2 s2" "fst s3 < fst s2" by blast',
        '  with endpoint_identity3[OF assms(4) s(1)] endpoint_identity2[OF assms(3) s(2)]',
        '  show "fst q3 < fst q2" by simp',
        'qed',
    ])
    for slot in range(2):
        direction = (1, -1)[slot]
        interval = f"{{{u}.L..{u}.R}}"
        spec = [
            rf'(\<forall>p\<in>{interval}. model.wall_shot_at (smul p {u}.A{slot}) {u}.B{slot}',
            f'    (wall_physical_launch p {u}.launch{slot}) (wall_physical_rung p {u}.section{slot}) (q p))',
            rf'    \<and> continuous_on {interval} (\<lambda>p. p * fst (q p))',
            rf'    \<and> strict_mono_on {interval} (\<lambda>p. ({direction}) * (p * fst (q p)))',
            rf'    \<and> (\<forall>v\<in>{{{u}.L<..<{u}.R}}. \<exists>D>0. ((\<lambda>p. ({direction}) * (p * fst (q p)))',
            '      has_real_derivative D) (at v))',
        ]
        source.extend([
            rf'definition crossing{slot} :: "real \<Rightarrow> real \<times> real" where',
            f'  "crossing{slot} = (SOME q. {spec[0]}',
            *spec[1:-1],
            spec[-1] + ')"',
            f'lemma crossing_spec{slot}:',
            f'  "{spec[0]}',
            *[line.replace("(q p)", f"(crossing{slot} p)") for line in spec[1:-1]],
            spec[-1].replace("(q p)", f"(crossing{slot} p)") + '"',
            f'  unfolding crossing{slot}_def by (rule someI_ex[OF {u}.family{slot}])',
            f'lemma crossing_shot{slot}:',
            rf'  assumes "p \<in> {interval}"',
            f'  shows "model.wall_shot_at (smul p {u}.A{slot}) {u}.B{slot}',
            f'    (wall_physical_launch p {u}.launch{slot})'
            f' (wall_physical_rung p {u}.section{slot}) (crossing{slot} p)"',
            f'  using crossing_spec{slot} assms by blast',
        ])
    lower, upper = (_rat(packets[i]["parameter"]) for i in (0, 2))
    source.extend([
        f'definition lower :: real where "lower = {lower}"',
        f'definition upper :: real where "upper = {upper}"',
        'definition shooting_gap where',
        '  "shooting_gap p = p * fst (crossing0 p) - p * fst (crossing1 p)"',
        'lemma bracket_order:',
        rf'  "{u}.L \<le> lower" "lower < upper" "upper \<le> {u}.R"',
        f'  by (simp_all add: {u}.L_def {u}.R_def lower_def upper_def frac_less_eq frac_le_eq)',
        'theorem shooting_gap_signs:',
        '  "shooting_gap lower < 0" "0 < shooting_gap upper"',
        'proof -',
        rf'  have ends: "lower \<in> {{{u}.L..{u}.R}}" "upper \<in> {{{u}.L..{u}.R}}"',
        '    using bracket_order by auto',
        '  have order: "fst (crossing0 lower) < fst (crossing1 lower)"',
        '      "fst (crossing1 upper) < fst (crossing0 upper)"',
        '    using uniform_endpoint_signs crossing_shot0[OF ends(1)] crossing_shot1[OF ends(1)]',
        '      crossing_shot0[OF ends(2)] crossing_shot1[OF ends(2)]',
        '    unfolding lower_def upper_def by blast+',
        f'  from {u}.p_range(1)[OF ends(1)] {u}.p_range(1)[OF ends(2)] order',
        '  show "shooting_gap lower < 0" "0 < shooting_gap upper"',
        '    unfolding shooting_gap_def by (simp_all add: mult_strict_left_mono)',
        'qed',
        'lemma shooting_gap_continuous:',
        r'  "continuous_on {lower..upper} shooting_gap"',
        'proof -',
        rf'  have c0: "continuous_on {{{u}.L..{u}.R}} (\<lambda>p. p * fst (crossing0 p))"',
        '    using crossing_spec0 by blast',
        rf'  have c1: "continuous_on {{{u}.L..{u}.R}} (\<lambda>p. p * fst (crossing1 p))"',
        '    using crossing_spec1 by blast',
        rf'  have c: "continuous_on {{{u}.L..{u}.R}} shooting_gap" unfolding shooting_gap_def',
        '    by (rule continuous_on_diff[OF c0 c1])',
        rf'  have "{{lower..upper}} \<subseteq> {{{u}.L..{u}.R}}" using bracket_order by auto',
        '  from continuous_on_subset[OF c this] show ?thesis .',
        'qed',
        'lemma shooting_gap_increasing:',
        rf'  "strict_mono_on {{{u}.L..{u}.R}} shooting_gap"',
        'proof (rule strict_mono_onI)',
        '  fix p q',
        rf'  assume p: "p \<in> {{{u}.L..{u}.R}}" and q: "q \<in> {{{u}.L..{u}.R}}" and pq: "p < q"',
        rf'  have left: "strict_mono_on {{{u}.L..{u}.R}} (\<lambda>p. p * fst (crossing0 p))"',
        '    using crossing_spec0 by simp',
        rf'  have right: "strict_mono_on {{{u}.L..{u}.R}} (\<lambda>p. -(p * fst (crossing1 p)))"',
        '    using crossing_spec1 by simp',
        '  from strict_mono_onD[OF left p q pq] strict_mono_onD[OF right p q pq]',
        '  show "shooting_gap p < shooting_gap q" by (simp add: shooting_gap_def; linarith)',
        'qed',
        'theorem nonnearest_wall_unique_from_gap:',
        r'  "\<exists>p. lower < p \<and> p < upper \<and> shooting_gap p = 0 \<and>',
        rf'    (\<forall>q\<in>{{{u}.L..{u}.R}}. shooting_gap q = 0 \<longrightarrow> q = p)"',
        '  by (rule wall_unique_gap_from_signs[OF bracket_order shooting_gap_continuous',
        '    shooting_gap_increasing shooting_gap_signs])',
        'lemma wall_crossings_agree:',
        rf'  assumes p: "p \<in> {{{u}.L..{u}.R}}"',
        r'  shows "shooting_gap p = 0 \<longleftrightarrow> crossing0 p = crossing1 p"',
        'proof -',
        f'  have p0: "0 < p" by (rule {u}.p_range(1)[OF p])',
        '  have sect: "snd (crossing0 p) = 0" "snd (crossing1 p) = 0"',
        '    using crossing_shot0[OF p] crossing_shot1[OF p]',
        f'    unfolding model.wall_shot_at_def {u}.section0_def {u}.section1_def',
        '    by (auto simp: wall_rung_def rung_contains_def)',
        '  show ?thesis using p0 sect unfolding shooting_gap_def',
        '    by (auto simp: prod_eq_iff right_diff_distrib[symmetric])',
        'qed',
        'theorem nonnearest_wall_unique:',
        r'  "\<exists>p. lower < p \<and> p < upper \<and> crossing0 p = crossing1 p \<and>',
        rf'    (\<forall>q\<in>{{{u}.L..{u}.R}}. crossing0 q = crossing1 q \<longrightarrow> q = p)"',
        '  using nonnearest_wall_unique_from_gap bracket_order wall_crossings_agree by auto',
        'lemma wall_crossing_orbit:',
        rf'  assumes p: "p \<in> {{{u}.L..{u}.R}}" and match: "crossing0 p = crossing1 p"',
        f'  shows "model.wall_connecting_orbit (smul p {u}.A) {u}.B',
        f'    (wall_physical_launch p {u}.launch0) (wall_physical_launch p {u}.launch1) (crossing0 p)"',
        'proof -',
        f'  have U: "model.wall_shot_at (smul p {u}.A) {u}.B (wall_physical_launch p {u}.launch0)',
        f'    (wall_physical_rung p {u}.section0) (crossing0 p)"',
        f'    using crossing_shot0[OF p] by (simp add: {u}.A0_def {u}.B0_def smul_def)',
        f'  have S: "model.wall_shot_at (wall_reverse_poly (smul p {u}.A)) (wall_reverse_poly {u}.B)',
        f'    (wall_physical_launch p {u}.launch1) (wall_physical_rung p {u}.section1) (crossing0 p)"',
        f'    using crossing_shot1[OF p] match by (simp add: {u}.A1_def {u}.B1_def pcomp_smul smul_smul_eq)',
        f'  show ?thesis by (rule model.wall_join_shots[OF U S]) (simp add: {u}.section0_def)',
        'qed',
        'theorem nonnearest_wall_connection:',
        r'  "\<exists>p. lower < p \<and> p < upper \<and> crossing0 p = crossing1 p \<and>',
        rf'    model.wall_connecting_orbit (smul p {u}.A) {u}.B',
        rf'      (wall_physical_launch p {u}.launch0) (wall_physical_launch p {u}.launch1) (crossing0 p) \<and>',
        rf'    (\<forall>q\<in>{{{u}.L..{u}.R}}. crossing0 q = crossing1 q \<longrightarrow> q = p)"',
        'proof -',
        '  from nonnearest_wall_unique obtain p where',
        '    p: "lower < p" "p < upper" "crossing0 p = crossing1 p"',
        rf'      "\<forall>q\<in>{{{u}.L..{u}.R}}. crossing0 q = crossing1 q \<longrightarrow> q = p" by blast',
        rf'  have pin: "p \<in> {{{u}.L..{u}.R}}" using p bracket_order by auto',
        '  from p wall_crossing_orbit[OF pin p(3)] show ?thesis by blast',
        'qed',
        'lemma shooting_gap_positive_derivative:',
        rf'  assumes "p \<in> {{{u}.L<..<{u}.R}}"',
        r'  shows "\<exists>D>0. (shooting_gap has_real_derivative D) (at p)"',
        'proof -',
        r'  obtain d0 where d0: "0 < d0" "((\<lambda>q. q * fst (crossing0 q)) has_real_derivative d0) (at p)"',
        '    using crossing_spec0 assms by (simp; blast)',
        r'  obtain d1 where d1: "0 < d1" "((\<lambda>q. -(q * fst (crossing1 q))) has_real_derivative d1) (at p)"',
        '    using crossing_spec1 assms by (simp; blast)',
        r'  have gap: "shooting_gap = (\<lambda>q. q * fst (crossing0 q) - q * fst (crossing1 q))"',
        '    by (rule ext) (simp add: shooting_gap_def)',
        '  from DERIV_add[OF d0(2) d1(2)] have "(shooting_gap has_real_derivative d0+d1) (at p)"',
        '    by (simp add: gap)',
        '  with d0(1) d1(1) show ?thesis by (intro exI[of _ "d0+d1"]) simp',
        'qed',
        'theorem nonnearest_wall_transverse:',
        r'  "\<exists>p D. lower < p \<and> p < upper \<and> 0 < D \<and>',
        r'    (shooting_gap has_real_derivative D) (at p) \<and> shooting_gap p = 0 \<and>',
        rf'    model.wall_connecting_orbit (smul p {u}.A) {u}.B',
        rf'      (wall_physical_launch p {u}.launch0) (wall_physical_launch p {u}.launch1) (crossing0 p) \<and>',
        rf'    (\<forall>q\<in>{{{u}.L..{u}.R}}. shooting_gap q = 0 \<longrightarrow> q = p)"',
        'proof -',
        '  from nonnearest_wall_connection obtain p where',
        '    p: "lower < p" "p < upper" "crossing0 p = crossing1 p"',
        f'    and orbit: "model.wall_connecting_orbit (smul p {u}.A) {u}.B',
        f'      (wall_physical_launch p {u}.launch0) (wall_physical_launch p {u}.launch1) (crossing0 p)"',
        rf'    and unique: "\<forall>q\<in>{{{u}.L..{u}.R}}. crossing0 q = crossing1 q \<longrightarrow> q = p" by blast',
        rf'  have inside: "p \<in> {{{u}.L<..<{u}.R}}" using p bracket_order by auto',
        rf'  have pin: "p \<in> {{{u}.L..{u}.R}}" using inside by auto',
        '  with p unique wall_crossings_agree have zero: "shooting_gap p = 0"',
        rf'    "\<forall>q\<in>{{{u}.L..{u}.R}}. shooting_gap q = 0 \<longrightarrow> q = p" by blast+',
        '  from p orbit zero shooting_gap_positive_derivative[OF inside] show ?thesis by blast',
        'qed',
        r'ML \<open>',
        '  val _ = Thm.consolidate @{thms endpoint_identity0 endpoint_identity1',
        '    endpoint_identity2 endpoint_identity3 shooting_gap_signs nonnearest_wall_transverse};',
        '  val connection = @{thm nonnearest_wall_transverse};',
        '  val _ = if Thm.nprems_of connection = 0 andalso null (Thm.hyps_of connection) then ()',
        '    else error "Wall transversality has undischarged hypotheses";',
        f'  val _ = writeln "{LINK_MARKER}";',
        r'\<close>',
        'end',
    ])
    return "\n".join(source).replace("nonnearest_wall_", f"{theorem_prefix}_") + "\n"


def linked_theories(model, packets, narrow, *, original=ORIGINAL, theory=LINK_THEORY,
                    uniform_theory=THEORY, endpoint_theory=endpoints.THEORY,
                    theorem_prefix="nonnearest_wall", state_bound=1024):
    source, payload = theory_text(model, packets, comparison=True,
                                  theory=uniform_theory, original=original, state_bound=state_bound)
    shots_source, shots_data = endpoints.theory_text(model, narrow, theory=endpoint_theory)
    renamed = {}
    for name, data in payload.items():
        new_name = f"uniform_{name}"
        source = source.replace(f'"{name}"', f'"{new_name}"')
        renamed[new_name] = data
    return {**renamed, **shots_data, f"{uniform_theory}.thy": source,
            f"{endpoint_theory}.thy": shots_source,
            f"{theory}.thy": endpoint_links_text(narrow, uniform_theory=uniform_theory,
                                                 endpoint_theory=endpoint_theory,
                                                 theory=theory, theorem_prefix=theorem_prefix)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--link-endpoints", action="store_true",
                        help="also replay the four endpoint shots and prove the transverse wall connection")
    args = parser.parse_args()
    try:
        executable, roots = replay_environment()
    except RuntimeError as error:
        parser.error(str(error))
    start = perf_counter()
    model, packets = propose()
    theory, marker = THEORY, MARKER
    if args.link_endpoints:
        _, narrow = endpoints.propose(REFINED)
        payload = linked_theories(model, packets, narrow)
        theory, marker = LINK_THEORY, LINK_MARKER
    else:
        source, payload = theory_text(model, packets)
        payload[f"{theory}.thy"] = source
    proposed = perf_counter()
    session = IsabelleSession(executable, roots)
    try:
        ready = perf_counter()
        with TemporaryDirectory(prefix="spong-wall-uniform-") as directory:
            directory = Path(directory)
            for name, data in payload.items():
                path = directory / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(data)
            session.check(str(directory), theory, marker, timeout=900)
        checked = perf_counter()
    finally:
        session.close()
    print(json.dumps({
        "isabelle": "accepted",
        "scope": ("complete saddle-to-saddle orbit and strictly positive gap derivative at the unique wall parameter"
                  if args.link_endpoints else
                  "both saddle launches and continuation to b = 0 for every original bracket parameter"),
        "original_bracket": list(map(str, ORIGINAL)),
        "cells_per_shot": [len(p["cells"]) for p in packets],
        **({"refined_bracket": list(REFINED),
            "endpoint_cells_per_shot": [len(p["cells"]) for p in narrow]}
           if args.link_endpoints else {}),
        "proposal_seconds": proposed - start,
        "isabelle_session_seconds": ready - proposed,
        "isabelle_replay_seconds": checked - ready,
    }, indent=2))


if __name__ == "__main__":
    main()
