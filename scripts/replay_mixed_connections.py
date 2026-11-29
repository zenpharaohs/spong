"""Generate Isabelle replay theories for Spong's exact mixed-chart connections."""

from fractions import Fraction as Q
from math import inf
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[1]
if str(REPO) not in sys.path:
    sys.path[:0] = [str(REPO), str(REPO / "src")]

from demos.explorer import residual_verify as fmt
from spong import _poly as P, close_trace, merge_tree, mixed_trace, residual_trace as res, sturm

MARKER = "SPONG_MIXED_CONNECTION_CHECKED"
FENCES_PER_CHECK = 24
PACKED_FENCES_PER_CHECK = 6
PACKED_FENCES_FILE = "mixed_fences.data"


def travel_cover(model, fence):
    """Propose a split tree covering the closed strip in physical coordinates."""
    chart = fence.chart
    A, B = model.alpha, model.beta
    ax, bx = (chart.weight, chart.sign) if chart.weight else (
        (0, chart.sign) if chart.dim else (chart.sign, 0))
    dA, dB = P.deriv(A), P.deriv(B)

    def positive(a0, a1, b0, b1):
        a, b, da, db = (res.affine(p, b0, b1-b0) for p in (A, B, dA, dB))
        c0 = P.scale(b, 2*ax)
        c1 = P.sub(P.scale(db, 2*bx), P.scale(a, 2*ax))
        c2 = P.scale(da, -bx)
        return all(res._sign(P.add(c0, P.add(P.scale(c1, x), P.scale(c2, xx))), 8) == 1
                   for x, xx in ((a0,a0*a0), ((a0+a1)/2,a0*a1), (a1,a1*a1)))

    def cover(x, h, lo, hi, depth):
        arcs = [chart.arc((x,h), wall) for wall in (lo,hi)]
        a, b = [sum((mixed_trace._controls(arc[i]) for arc in arcs), ()) for i in (0,1)]
        if positive(min(a), max(a), min(b), max(b)):
            return None
        if depth == 18:
            raise ArithmeticError("unable to cover the checked travel strip")
        if depth % 3 != 2:
            half = Q(1,2)
            left, right = (
                cover(x+h*s, h/2, res.affine(lo,s,half), res.affine(hi,s,half), depth+1)
                for s in (Q(0), half)
            )
            return "X", left, right
        mid = P.scale(P.add(lo,hi), Q(1,2))
        left = cover(x,h,lo,mid,depth+1)
        right = cover(x,h,mid,hi,depth+1)
        return "Y", left, right

    return cover(fence.x, fence.h, fence.lo, fence.hi, 0)


def capture_box(model, connection, point, inventory, target):
    """Choose a sublevel and rectangle that separate the destination's root interval."""
    rung = connection.fences[-1].exit_rung() if connection.fences else connection.launch.rung
    if isinstance(connection, close_trace.PartitionedConnection):
        parts = close_trace.partition_rung(rung, connection.split_depth)
        rungs = [tail.fences[-1].exit_rung() if tail.fences else part
                 for part, tail in zip(parts, connection.tails, strict=True)]
    else:
        rungs = [rung]

    def loss(rung):
        (a0, b0), (a1, b1) = rung
        a, b = (a0, a1-a0), (b0, b1-b0)
        A, B = (res.affine(p, *b) for p in (model.alpha, model.beta))
        return P.add((model.C,), P.sub(P.mul(A, P.mul(a, a)), P.scale(P.mul(B, a), 2)))

    losses = [loss(rung) for rung in rungs]
    vertices = [point for rung in rungs for point in rung]
    low, high = Q(-1), connection.level
    lr, hr = min(p[1] for p in vertices), max(p[1] for p in vertices)
    for _ in range(48):
        level = Q(float((low+high)/2))
        if not low < level < high:
            break
        if any(res._sign(P.sub((level,), loss), 12) != 1 for loss in losses):
            low = level
            continue
        R = merge_tree.level_polynomial(model, level)
        roots = [sturm.refine(R, iv, Q(1, 2**36)) for iv in sturm.isolate_roots(R)]
        left = max((iv for iv in roots if iv.hi < lr), key=lambda iv: iv.hi, default=None)
        right = min((iv for iv in roots if hr < iv.lo), key=lambda iv: iv.lo, default=None)
        if left is not None and right is not None:
            bl = left.lo if not left.exact else left.lo - Q(1, 4096)
            bh = right.hi if not right.exact else right.hi + Q(1, 4096)
            if (P.eval_at(R, bl) > 0 and P.eval_at(R, bh) > 0
                    and all((l,h) == target or h <= bl or bh <= l for l,h,_ in inventory)):
                break
        high = level
    else:
        raise ArithmeticError("no capture level separated the critical intervals")
    if not low < level < high:
        raise ArithmeticError("no capture level separated the critical intervals")
    A, B = (res.affine(p, bl, bh-bl) for p in (model.alpha, model.beta))
    reach = max(abs(Q(point.a)), *(abs(p[0]) for p in vertices))
    width = Q(2)
    while width < 1 << 20:
        if width > reach and all(
            res._sign(P.add((model.C-level,), P.sub(P.scale(A, side**2), P.scale(B, 2*side))), 12) == 1
            for side in (-width, width)
        ):
            return (-width, width, bl, bh), level
        width *= 2
    raise ArithmeticError("no strict capture box")


def _cover_text(cover):
    if cover is None:
        return "MX_Box"
    tag, left, right = cover
    return f"(MX_{tag} {_cover_text(left)} {_cover_text(right)})"


def fence_text(model, fence):
    chart = fence.chart
    rat, point, poly = fmt._rat, fmt._point, fmt._poly
    kind = (f"MX_Oblique {rat(chart.weight)} {rat(chart.sign)} "
            + " ".join(map(rat, chart.origin))) if chart.weight else (
            f"MX_{'B' if chart.dim else 'A'} {rat(chart.sign)}")
    v, w = (chart.forward(*p)[1] for p in fence.exit_rung())
    return (f"MX_Fence ({kind}) {rat(fence.x)} {rat(fence.h)} "
            f"{poly(fence.lo)} {poly(fence.hi)} {_cover_text(travel_cover(model, fence))} {rat(v)} {rat(w)}")


def fence_chain_text(model, fences, *, packet_rows=None):
    """Render independent checks linked by exact exits proposed by Spong."""
    start = "(v0,v1)"
    start_defs = "v0_def v1_def"
    chain = f"mx_chain_out {start} fences"
    parts = []
    definitions = []
    checks = []
    packed = packet_rows is not None
    batch_size = PACKED_FENCES_PER_CHECK if packed else FENCES_PER_CHECK
    if packed:
        from scripts import pack_mixed_fences
    for offset in range(0, len(fences), batch_size):
        chunk = fences[offset:offset+batch_size]
        part = f"fence_part_{len(parts)}"
        exit_rung = f"{part}_exit"
        endpoints = ",".join(map(fmt._point, chunk[-1].exit_rung()))
        if packed:
            packet_rows.append(pack_mixed_fences.batch(
                len(parts), model, chunk, (travel_cover(model, f) for f in chunk)))
        else:
            data = ",\n    ".join(fence_text(model, fence) for fence in chunk)
            definitions.append(
                f'definition {part} :: "mx_fence list" where "{part} = [\n    {data}]"')
            checks.append(f'''lemma {part}_check: "mx_chain_batch_ok A B {start} {part} {exit_rung}"
  unfolding A_def B_def {start_defs} {part}_def {exit_rung}_def by mixed_eval
lemmas {part}_checked = {part}_check[unfolded mx_chain_batch_ok_def]''')
        definitions.append(
            f'definition {exit_rung} :: "point2 × point2" where "{exit_rung} = ({endpoints})"')
        parts.append(part)
        start = exit_rung
        start_defs = f"{exit_rung}_def"
    if packed:
        definitions.extend((
            f'external_file "{PACKED_FENCES_FILE}"',
            rf'local_setup \<open>Mixed_Packed_Data.load {len(parts)}\<close>',
        ))
    definitions.append(f'definition fences :: "mx_fence list" where "fences = {" @ ".join(parts)}"')
    links = " ".join(f"{part}_checked[THEN conjunct2]" for part in parts)
    local_checks = " ".join(f"{part}_checked[THEN conjunct1]" for part in parts)
    checks.extend((
        f'lemma chain_out: "{chain} = {start}"\n'
        f'  by (simp only: fences_def mx_chain_out_append {links})',
        'lemma chain_ok: "mx_chain_ok A B (v0,v1) fences"\n'
        f'  by (simp add: fences_def mx_chain_ok_append {local_checks} {links})',
    ))
    return "\n".join(definitions), "\n".join(checks), start_defs


def refine_capture_inventory(model, enumeration, saddle, bracket, inventory, *,
                             target, preserve_launch):
    """Tighten critical intervals beside the capture component."""
    points = sorted(enumeration.points, key=lambda point: point.interval.mid)
    scale = 1 << (36 if preserve_launch else 72)
    refined = []
    for point, (lo, hi, up) in zip(points, bracket, strict=True):
        # The saddle proof names the source interval, and the capture proof
        # names the target interval. Neither may change during refinement.
        if ((lo, hi) != target
                and (not preserve_launch or (point.kind == "saddle" and point is not saddle))):
            polynomial = {"N": model.N, "B": model.beta, "H": model.critical_reduced}[point.source]
            root = sturm.refine(polynomial, point.interval, Q(1, scale))
            lo = max(lo, Q((root.lo*scale).__floor__()-1, scale))
            hi = min(hi, Q((root.hi*scale).__ceil__()+1, scale))
        refined.append((lo, hi, up))
    cells = [cell for lo, hi, up in refined for cell in (("gap", lo), ("root", hi, up))]
    return refined, [*cells, inventory[-1]]


def packed_replay(model, enumeration, saddle, connection, name):
    """Return the original-rung theory and its separate packed fence data."""
    rows = [] if connection.fences else None
    source = theory_text(model, enumeration, saddle, connection, name, rung_only=True,
                         packet_rows=rows)
    return source, "\n".join(rows) + "\n" if rows is not None else None


def theory_text(model, enumeration, saddle, connection, name, *, rung_only=False,
                packet_rows=None):
    launch = connection.launch
    if not rung_only and (saddle.source != "B" or launch.direction != 1
                          or launch.rung != launch.corners[:2]):
        raise ValueError("this saddle replay expects the increasing-b first exit of a B saddle")
    point = enumeration.points[connection.minimum]
    inv_l, inventory, target, bracket = res._inventory(model, enumeration, point, inf)
    try:
        box, level = capture_box(model, connection, point, bracket, target)
    except ArithmeticError:
        bracket, inventory = refine_capture_inventory(
            model, enumeration, saddle, bracket, inventory,
            target=target, preserve_launch=not rung_only)
        box, level = capture_box(model, connection, point, bracket, target)
    rat, pt, poly = fmt._rat, fmt._point, fmt._poly
    cap = f"{rat(level)} ({','.join(map(rat, box))})"
    if packet_rows is not None or len(connection.fences) >= FENCES_PER_CHECK:
        fence_definitions, fence_checks, exit_def = fence_chain_text(
            model, connection.fences, packet_rows=packet_rows)
        capture_defs = f"chain_out {exit_def}"
    else:
        fdata = ",\n    ".join(fence_text(model, f) for f in connection.fences)
        fence_definitions = f'definition fences :: "mx_fence list" where "fences = [\n    {fdata}]"'
        fence_checks = '''lemma chain_ok: "mx_chain_ok A B (v0,v1) fences"
  unfolding A_def B_def v0_def v1_def fences_def by mixed_eval'''
        capture_defs = "v0_def v1_def fences_def"
    if isinstance(connection, close_trace.PartitionedConnection):
        tails = ",\n    ".join("[" + ",\n      ".join(
            fence_text(model, f) for f in tail.fences) + "]" for tail in connection.tails)
        tail_data = f'definition tails :: "mx_fence list list" where "tails = [\n    {tails}]"'
        capture_defs += " tails_def"
        depth = connection.split_depth
        entry = f"mx_split_ok A B C {cap} {depth} (mx_chain_out (v0,v1) fences) tails"
        reached = (rf"(\<exists>(R,Fs)\<in>set (zip (mx_partition {depth} (mx_chain_out (v0,v1) fences)) tails). "
                   "mx_on_rung (mx_chain_out R Fs) (flow.gradient.flow 0 p T))")
        connection_rule = "flow.mx_partition_connection"
    else:
        tail_data = ""
        entry = f"mx_capture_rung A B C {cap} (mx_chain_out (v0,v1) fences)"
        reached = "mx_on_rung (mx_chain_out (v0,v1) fences) (flow.gradient.flow 0 p T)"
        connection_rule = "flow.mx_capture_connection(3)"
    if rung_only:
        vs = "\n".join(f'definition v{i} :: point2 where "v{i} = {pt(point)}"'
                       for i, point in enumerate(launch.rung))
        source_lemmas = ""
        connection_rule = connection_rule.replace("_connection", "_connection_forward")
        conclusions = "rung_to_capture"
        capture_theorem = rf"""theorem rung_to_capture:
  assumes rung: "mx_on_rung (v0,v1) p"
  shows "{{0..}} \<subseteq> flow.gradient.existence_ivl 0 p"
    and "\<exists>T\<ge>0. {reached} \<and>
      (flow.gradient.flow 0 p \<longlongrightarrow> destination) at_top"
proof -
  show forward: "{{0..}} \<subseteq> flow.gradient.existence_ivl 0 p"
    by (rule flow.gradient_flow_forward_complete[OF floor])
  from {connection_rule}[OF inv cap_member cap_isolated cap_walls cap_entry chain_ok rung forward]
  show "\<exists>T\<ge>0. {reached} \<and> (flow.gradient.flow 0 p \<longlongrightarrow> destination) at_top"
    unfolding destination_def by blast
qed"""
    else:
        sl, sh = launch.saddle_interval
        source = next((l,h) for l,h,up in bracket if not up and l <= sl < sh <= h)
        corners = launch.corners
        grid = 1 << 16
        boundary = tuple(bound for coords in zip(*corners) for bound in (
            Q((min(coords)*grid).__floor__(), grid), Q((max(coords)*grid).__ceil__(), grid)))
        vs = "\n".join(f'definition v{i} :: point2 where "v{i} = {pt(corner)}"' for i,corner in enumerate(corners))
        root_up = str(P.eval_at(model.beta, sl) < P.eval_at(model.beta, sh))
        conclusions = "saddle_to_capture source_saddle"
        source_lemmas = rf"""definition source_b :: real where
  "source_b = (THE b. {rat(sl)} < b \<and> b < {rat(sh)} \<and> pev B b = 0)"
lemma source_root: "root_ok 8 B {rat(sl)} {rat(sh)} {root_up}" by eval
lemma source_enclosure: "{rat(sl)} < source_b" "source_b < {rat(sh)}" "pev B source_b = 0"
proof -
  have lt: "{rat(sl)} < ({rat(sh)}::real)" by eval
  have "\<exists>!b. {rat(sl)} < b \<and> b < {rat(sh)} \<and> pev B b = 0"
    using root_ok_sound[OF source_root lt] by blast
  from theI'[OF this] show "{rat(sl)} < source_b" "source_b < {rat(sh)}" "pev B source_b = 0"
    unfolding source_b_def by blast+
qed

lemma source_member:
  "({rat(source[0])},{rat(source[1])},False) \<in> set (root_intervals {rat(inv_l)} inventory)" by eval
lemma source_isolated:
  "mx_only_root (root_intervals {rat(inv_l)} inventory)
      ({rat(source[0])},{rat(source[1])},False) {rat(boundary[2])} {rat(boundary[3])}" by eval
lemma source_critical: "flow.mx_critical {rat(source[0])} {rat(source[1])} (0,source_b)"
  using source_enclosure by (simp add: flow.Fa_def flow.Fb_def; linarith)
lemmas source_unique = flow.inventory_unique_critical[OF inv source_member]
lemma source_saddle: "flow.hessian_det 0 source_b < 0"
  using flow.critical_inventory(4)[OF inv source_member, of source_b 0] source_critical by auto

lemma region_bounds:
  "mx_margin v0 v1 v2 v3 (x,y) \<le> 0 \<Longrightarrow>
    {rat(boundary[0])} \<le> x \<and> x \<le> {rat(boundary[1])} \<and>
    {rat(boundary[2])} \<le> y \<and> y \<le> {rat(boundary[3])}"
  by (simp add: mx_margin_nonpos line_side_def v0_def v1_def v2_def v3_def field_simps algebra_simps;
      intro conjI; linarith)
lemmas region = flow.mx_polygon_compact[OF region_bounds]
lemma region_unique:
  assumes "mx_margin v0 v1 v2 v3 (x,y) \<le> 0" "flow.Fa x y = 0" "flow.Fb x y = 0"
  shows "(x,y) = (0,source_b)"
  using flow.mx_capture_unique[OF inv source_isolated source_unique source_critical, of y x]
    region_bounds[OF assms(1)] assms(2,3) by blast

lemma source_inside_checks:
  "mx_source_in v0 v1 {rat(sl)} {rat(sh)}" "mx_source_in v1 v2 {rat(sl)} {rat(sh)}"
  "mx_source_in v2 v3 {rat(sl)} {rat(sh)}" "mx_source_in v3 v0 {rat(sl)} {rat(sh)}" by eval+
lemma source_inside: "mx_margin v0 v1 v2 v3 (0,source_b) < 0"
  using mx_source_in_sound[OF source_inside_checks(1)]
    mx_source_in_sound[OF source_inside_checks(2)] mx_source_in_sound[OF source_inside_checks(3)]
    mx_source_in_sound[OF source_inside_checks(4)] source_enclosure
  by (auto simp: mx_margin_def intro: less_imp_le)
lemma corner_checks: "mx_corner_ok v0 v1 v2 v3" "mx_corner_ok v1 v2 v3 v0"
  "mx_corner_ok v2 v3 v0 v1" "mx_corner_ok v3 v0 v1 v2" by eval+
lemma side_checks: "mx_edge_in A B v1 v2" "mx_edge_in A B v3 v0" by eval+
lemma direction_checks: "snd v2 < source_b" "snd v3 < source_b" "source_b < snd v0" "source_b < snd v1"
  using source_enclosure by (simp_all add: v0_def v1_def v2_def v3_def; linarith)+"""
        capture_theorem = rf"""theorem saddle_to_capture:
  "\<exists>p T. mx_on_rung (v0,v1) p \<and> flow.gradient.existence_ivl 0 p = UNIV \<and>
    (flow.gradient.flow 0 p \<longlongrightarrow> (0,source_b)) at_bot \<and>
    (\<forall>t\<le>0. source_b < snd (flow.gradient.flow 0 p t)) \<and>
    0 \<le> T \<and> {reached} \<and>
    (flow.gradient.flow 0 p \<longlongrightarrow> destination) at_top"
proof -
  from flow.mx_launch_orbit[OF inventory_positive floor source_root source_enclosure
    source_inside region region_unique corner_checks(1) side_checks(1)
    corner_checks(2) direction_checks(1,2) corner_checks(3) side_checks(2) corner_checks(4) direction_checks(3,4)]
  obtain p where p: "mx_on_rung (v0,v1) p" "flow.gradient.existence_ivl 0 p = UNIV"
    "(flow.gradient.flow 0 p \<longlongrightarrow> (0,source_b)) at_bot"
    "\<forall>t\<le>0. source_b < snd (flow.gradient.flow 0 p t)" by blast
  from {connection_rule}[OF inv cap_member cap_isolated cap_walls cap_entry chain_ok p(1,2)]
    p show ?thesis unfolding destination_def by blast
qed"""
    checker = "Mixed_Packed_Fences" if packet_rows is not None else "Mixed_Replay"
    return rf"""theory {name}
  imports Spong_Residual_Replay.{checker}
begin

definition A :: "real list" where "A = {poly(model.alpha)}"
definition B :: "real list" where "B = {poly(model.beta)}"
definition C :: real where "C = {rat(model.C)}"
{vs}
{fence_definitions}
{tail_data}
definition inventory :: "morse_cell list" where "inventory = {fmt._inventory(inventory)}"

interpretation flow: model A B C .

lemma inv: "inventory_ok 12 A B {rat(inv_l)} inventory" by eval
lemmas inventory_positive = flow.critical_inventory(1)[OF inv]
lemma floor_check: "mx_floor_ok A B C {rat(inv_l)} (inventory_end {rat(inv_l)} inventory)" by eval
lemmas floor = flow.mx_loss_floor[OF floor_check inventory_positive]

{source_lemmas}

{fence_checks}
lemma cap_member:
  "({rat(target[0])},{rat(target[1])},True) \<in> set (root_intervals {rat(inv_l)} inventory)" by eval
lemma cap_isolated:
  "mx_only_root (root_intervals {rat(inv_l)} inventory)
    ({rat(target[0])},{rat(target[1])},True) {rat(box[2])} {rat(box[3])}" by eval
lemma cap_walls: "mx_capture_walls A B C {rat(level)} ({','.join(map(rat,box))})" by eval
lemma cap_entry: "{entry}"
  unfolding A_def B_def C_def {capture_defs} by mixed_eval

definition destination :: point2 where
  "destination = (THE z. flow.mx_critical {rat(target[0])} {rat(target[1])} z)"

lemma destination_minimum:
  "flow.mx_critical {rat(target[0])} {rat(target[1])} destination"
  "v \<noteq> 0 \<or> w \<noteq> 0 \<Longrightarrow> 0 < flow.hessian_form (fst destination) (snd destination) v w"
proof -
  show crit: "flow.mx_critical {rat(target[0])} {rat(target[1])} destination"
    unfolding destination_def by (rule theI'[OF flow.inventory_unique_critical[OF inv cap_member]])
  show "v \<noteq> 0 \<or> w \<noteq> 0 \<Longrightarrow> 0 < flow.hessian_form (fst destination) (snd destination) v w"
    using crit flow.inventory_hessian_type[OF inv cap_member, of "snd destination" "fst destination"]
    by auto
qed

{capture_theorem}

ML \<open>
  val results = @{{thms {conclusions} destination_minimum}};
  val _ = Thm.consolidate results;
  val _ = writeln "{MARKER}";
\<close>

end
"""
