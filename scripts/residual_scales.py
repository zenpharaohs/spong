"""Compute common integer scales for an exact Spong b-chart residual packet.

Input is a JSON object with ascending power coefficients A, B and p, the
patch entry points in entrance, the other endpoint exit_b, and its frames.
Each frame has the RSlice field order from Residual_Check.thy. Encode exact
coefficients and coordinates as JSON integers or rational strings.
"""
from __future__ import annotations

from fractions import Fraction

from spong.residual_trace import patch_polynomials, patch_scales


def residual_scales(packet: dict) -> tuple[int, ...]:
    # Preserve list lengths for the primitive divisor scale.
    a, b, center = (tuple(map(Fraction, packet[key])) for key in ("A", "B", "p"))
    start = Fraction(packet["entrance"][0][1])
    width = Fraction(packet["exit_b"]) - start
    if width == 0:
        raise ValueError("the patch must have nonzero width")
    frames = [tuple(map(Fraction, row)) for row in packet["frames"]]
    if any(len(frame) != 11 for frame in frames):
        raise ValueError("each frame must contain the eleven RSlice fields")
    return patch_scales(a, b, center, frames, patch_polynomials(a, b, center, start, width))


def isabelle_int(value: int) -> str:
    factors = []
    for base in (2, 5):
        exponent = 0
        while value % base == 0:
            value //= base
            exponent += 1
        if exponent:
            factors.append(f"{base}^{exponent}")
    if value != 1 or not factors:
        factors.append(str(value))
    return "(" + " * ".join(factors) + ")"
