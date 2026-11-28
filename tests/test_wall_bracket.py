from fractions import Fraction

from scripts.certify_wall_bracket import REFINED, UNIT, certify_wall
from scripts.replay_wall_shots import propose


def test_native_wall_shot_packets_link_both_refined_endpoints():
    _, packets = propose(REFINED)
    assert [p["direction"] for p in packets] == [1, -1, 1, -1]
    assert [len(p["cells"]) for p in packets] == [436, 478, 436, 478]
    for packet in packets:
        cells = packet["cells"]
        assert cells[0][0] == packet["launch_b"] * UNIT
        assert all(len(cell) == 23 and cell[1] > 0 for cell in cells)
        assert all(left[0] + left[1] == right[0] for left, right in zip(cells, cells[1:]))
        assert cells[-1][0] + cells[-1][1] == 0
    unstable_lo, stable_lo, unstable_hi, stable_hi = (p["section_box"] for p in packets)
    assert unstable_lo[1] < stable_lo[0]
    assert stable_hi[1] < unstable_hi[0]


def test_wall_bracket_replays_past_binary64_resolution():
    certificate = certify_wall()
    lo, hi = map(Fraction, certificate["refined_bracket"])
    left, right = map(Fraction, certificate["original_bracket"])
    assert left < lo < hi < right
    assert hi - lo == Fraction("2e-23")
    assert float(lo) == float(hi)
    unstable, stable = (list(map(Fraction, box)) for box in certificate["crossings_at_lower"])
    assert unstable[1] < stable[0]
    unstable, stable = (list(map(Fraction, box)) for box in certificate["crossings_at_upper"])
    assert stable[1] < unstable[0]
    assert Fraction(certificate["gap_at_lower"][1]) < 0
    assert Fraction(certificate["gap_at_upper"][0]) > 0
    assert certificate["uniform_shot_bounds"] == {
        "unstable": {"state_derivative_upper": 0, "parameter_forcing_upper": 1},
        "stable": {"state_derivative_upper": 3, "parameter_forcing_upper": 1},
    }
