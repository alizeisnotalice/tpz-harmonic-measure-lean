"""Emit a Lean proof of a rational lower bound for the Appendix A polynomial."""

import importlib.util
from fractions import Fraction
from math import comb
from pathlib import Path
import sys

sys.dont_write_bytecode = True
source = Path(__file__).resolve().with_name("check_spectral_bellman_independent.py")
spec = importlib.util.spec_from_file_location("independent", source)
assert spec is not None and spec.loader is not None
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)

LOWER_BOUND = 8


def rational(value):
    value = Fraction(value)
    if value.denominator == 1:
        return str(value.numerator)
    return f"({value.numerator} / {value.denominator})"


def midpoint_children(cell, depth):
    a, b, c, d = cell
    if depth % 2 == 0:
        mid = (a + b) / 2
        return (a, mid, c, d), (mid, b, c, d), "x", mid
    mid = (c + d) / 2
    return (a, b, c, mid), (a, b, mid, d), "t", mid


def partitions(grid, cell, depth=0):
    if min(min(row) for row in grid) > 0:
        return (cell, grid)
    assert depth < 8
    lo, hi, axis, mid = midpoint_children(cell, depth)
    if axis == "t":
        left, right = replay.split_rows(grid)
    else:
        left, right = [list(zip(*part)) for part in replay.split_rows(list(zip(*grid)))]
    return axis, mid, partitions(left, lo, depth + 1), partitions(right, hi, depth + 1)


def emit_certificate(tree):
    leaves = []
    proof = []

    def emit_cells():
        for idx, ((a, b, c, d), grid) in enumerate(leaves, start=1):
            dx, dt = b - a, d - c
            print(f"private theorem appendixA_cell{idx} {{x t : ℝ}}")
            print(f"    (hx₀ : {rational(a)} ≤ x) (hx₁ : x ≤ {rational(b)})")
            print(f"    (ht₀ : {rational(c)} ≤ t) (ht₁ : t ≤ {rational(d)}) : {LOWER_BOUND} ≤ QR x t := by")
            for variable, left, right, axis in (("x", a, b, "x"), ("t", c, d, "t")):
                print(f"  have h{variable}L : 0 ≤ {variable} - {rational(left)} := sub_nonneg.mpr h{axis}₀")
                print(f"  have h{variable}R : 0 ≤ {rational(right)} - {variable} := sub_nonneg.mpr h{axis}₁")
            print(f"  have hpoly : QR x t - {LOWER_BOUND} =")
            den = dx**9 * dt**3
            for i in range(10):
                lead = "      " if i == 0 else "      + "
                print(f"{lead}(x - {rational(a)})^{i} * ({rational(b)} - x)^{9 - i} * (")
                for j in range(4):
                    coef = (32 * grid[i][j] - LOWER_BOUND) * comb(9, i) * comb(3, j) / den
                    assert coef > 0
                    prefix = "        " if j == 0 else "        + "
                    suffix = ")" if j == 3 else ""
                    print(f"{prefix}{rational(coef)} * (t - {rational(c)})^{j} "
                          f"* ({rational(d)} - t)^{3 - j}{suffix}")
            print("      := by")
            print("    unfold QR")
            print("    ring")
            print("  apply sub_nonneg.mp")
            print("  rw [hpoly]")
            print("  positivity")
            print()

    def write_cover(node, indent, bullet, depth):
        stem = indent + bullet
        if len(node) == 2:
            leaves.append(node)
            proof.append(f"{stem}exact appendixA_cell{len(leaves)} (by linarith) (by linarith) "
                         "(by linarith) (by linarith)")
            return
        axis, mid, left, right = node
        proof.append(f"{stem}by_cases h{depth} : {axis} ≤ {rational(mid)}")
        next_indent = indent + ("  " if bullet else "")
        write_cover(left, next_indent, "· ", depth + 1)
        write_cover(right, next_indent, "· ", depth + 1)

    write_cover(tree, "  ", "", 0)
    assert len(leaves) == 14
    print("""module

public import Codimension.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-! A Lean replay of Appendix A on its fourteen dyadic rectangles.
The generator reconstructs the rational Bernstein coefficients independently.
Each cell identity below is checked by the kernel using polynomial normalization.
Subtracting 8 from the integer polynomial leaves positive coefficients on every
cell, so the proof obtains a uniform positive lower bound. -/

namespace Codimension
""")
    emit_cells()
    print(f"theorem appendixA_QR_lower_bound {{x t : ℝ}} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)")
    print(f"    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : {LOWER_BOUND} ≤ QR x t := by")
    print("\n".join(proof))
    print("\nend Codimension")


if __name__ == "__main__":
    grid = replay.bernstein_grid(replay.interpolate())
    emit_certificate(partitions(grid, tuple(map(Fraction, (0, 1, 0, 1)))))
