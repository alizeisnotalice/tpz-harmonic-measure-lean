module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Abel

@[expose] public section

/-!
  Deterministic grid stopping identity used before applying a one-step Brownian
  conditional expectation.  The strict predicate `k < exitIndex` records that
  the increment over `[k h, (k+1) h]` is included precisely when the path has
  survived at time `k h`; an exit at exactly `k h` is killed.
-/

namespace Codimension

open Finset
open scoped ENNReal NNReal

theorem stopped_grid_telescoping
    {A : Type*} [AddCommGroup A] (value : ℕ → A) (exitIndex horizon : ℕ) :
    value (min exitIndex horizon) - value 0 =
      ∑ k ∈ range horizon,
        if k < exitIndex then value (k + 1) - value k else 0 := by
  induction horizon generalizing exitIndex with
  | zero => simp
  | succ horizon ih =>
      change value (min exitIndex horizon.succ) - value 0 =
        ∑ k ∈ range horizon.succ,
          if k < exitIndex then value (k + 1) - value k else 0
      rw [sum_range_succ]
      by_cases hsurvive : horizon < exitIndex
      · have hmin : min exitIndex horizon = horizon := Nat.min_eq_right hsurvive.le
        have hminSucc : min exitIndex horizon.succ = horizon.succ :=
          Nat.min_eq_right (Nat.succ_le_iff.mpr hsurvive)
        rw [← ih exitIndex, hmin, hminSucc, ite_eq_left hsurvive]
        abel
      · have hstopped : exitIndex ≤ horizon := Nat.le_of_not_gt hsurvive
        have hmin : min exitIndex horizon = exitIndex := Nat.min_eq_left hstopped
        have hminSucc : min exitIndex horizon.succ = exitIndex :=
          Nat.min_eq_left (hstopped.trans (Nat.le_succ horizon))
        rw [← ih exitIndex, hmin, hminSucc, ite_eq_right hsurvive]
        simp

/-- The form of `stopped_grid_telescoping` for a path sampled at mesh `h`.
`exitIndex` is the first grid index at or after the continuous exit, clipped at
the terminal index. -/
theorem stopped_grid_telescoping_path
    {A X : Type*} [AddCommGroup A] (f : X → A) (path : ℕ → X)
    (exitIndex horizon : ℕ) :
    f (path (min exitIndex horizon)) - f (path 0) =
      ∑ k ∈ range horizon,
        if k < exitIndex then f (path (k + 1)) - f (path k) else 0 :=
  stopped_grid_telescoping (fun k => f (path k)) exitIndex horizon

/-- The first grid index at or after a given exit clock, clipped to the
terminal index. -/
noncomputable def gridExitIndex (τ : ℝ≥0∞) (h : ℝ≥0) (horizon : ℕ) : ℕ :=
  if τ = ∞ then horizon else min ⌈τ.toReal / (h : ℝ)⌉₊ horizon

theorem lt_gridExitIndex_iff {τ : ℝ≥0∞} {h : ℝ≥0} (hh : 0 < h) {k horizon : ℕ}
    (hk : k < horizon) :
    k < gridExitIndex τ h horizon ↔ ((k : ℝ≥0) * h : ℝ≥0∞) < τ := by
  have hr : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
  by_cases hτ : τ = ∞
  · rw [gridExitIndex, ite_eq_left hτ, hτ, iff_true_left hk]
    exact ENNReal.coe_lt_top
  · rw [gridExitIndex, ite_eq_right hτ, lt_min_iff, and_iff_left hk, Nat.lt_ceil, lt_div_iff₀ hr]
    change ↑k * ↑h < τ.toReal ↔ (↑((k : ℝ≥0) * h) : ℝ≥0∞) < τ
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_iff_lt_toReal (NNReal.coe_nonneg _) hτ]
    norm_cast

theorem stopped_clock_grid_telescoping {A : Type*} [AddCommGroup A] (value : ℕ → A)
    (τ : ℝ≥0∞) {h : ℝ≥0} (hh : 0 < h) (horizon : ℕ) :
    value (gridExitIndex τ h horizon) - value 0 =
      ∑ k ∈ range horizon,
        if ((k : ℝ≥0) * h : ℝ≥0∞) < τ then value (k + 1) - value k else 0 := by
  have hindex : gridExitIndex τ h horizon ≤ horizon := by
    unfold gridExitIndex
    split
    · exact le_rfl
    · exact min_le_right _ _
  rw [← min_eq_left hindex, stopped_grid_telescoping]
  apply sum_congr rfl
  intro k hk
  simp only [lt_gridExitIndex_iff hh (mem_range.mp hk)]

end Codimension
