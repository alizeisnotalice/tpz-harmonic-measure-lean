module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Deterministic left-mesh integrals

This is the finite, deterministic part of the killed Riemann-sum argument.
Each left endpoint term is represented by a constant on its half-open mesh
cell.  The use of `Ioc` makes the cells disjoint without changing Lebesgue
integrals at their endpoints.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Harmonic

/-- The `k`-th half-open cell of a uniform mesh of width `h`. -/
def leftMeshCell (h : ℝ) (k : ℕ) : Set ℝ :=
  Ioc ((k : ℝ) * h) ((k + 1 : ℝ) * h)

/-- The left-endpoint step function on the first `m` cells. -/
noncomputable def leftMeshStep (h : ℝ) (m : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  ∑ k ∈ Finset.range m,
    (leftMeshCell h k).indicator (fun _ ↦ g ((k : ℝ) * h))

theorem integral_leftMeshStep (h : ℝ) (m : ℕ) (g : ℝ → ℝ) (hh : 0 ≤ h) :
    ∫ x, leftMeshStep h m g x = h * ∑ k ∈ Finset.range m, g ((k : ℝ) * h) := by
  have hcell (k : ℕ) : (k : ℝ) * h ≤ (k + 1 : ℝ) * h := by
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  rw [leftMeshStep]
  simp_rw [Finset.sum_apply]
  rw [integral_finsetSum]
  · calc
      ∑ k ∈ Finset.range m,
          ∫ x, (leftMeshCell h k).indicator (fun _ ↦ g ((k : ℝ) * h)) x =
          ∑ k ∈ Finset.range m, h * g ((k : ℝ) * h) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [leftMeshCell, integral_indicator_const (μ := volume) _ measurableSet_Ioc,
              Real.volume_real_Ioc_of_le (hcell k), smul_eq_mul]
            ring
      _ = h * ∑ k ∈ Finset.range m, g ((k : ℝ) * h) := by
        rw [Finset.mul_sum]
  · intro k hk
    apply IntegrableOn.integrable_indicator
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · exact measurableSet_Ioc

private theorem mem_leftMeshCell_unique {h t : ℝ} (hh : 0 ≤ h) {i j : ℕ}
    (hi : t ∈ leftMeshCell h i) (hj : t ∈ leftMeshCell h j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact (not_lt_of_ge (hi.2.trans (mul_le_mul_of_nonneg_right hcast hh))) hj.1
  · have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact (not_lt_of_ge (hj.2.trans (mul_le_mul_of_nonneg_right hcast hh))) hi.1

theorem leftMeshStep_eq_of_mem {h t : ℝ} (hh : 0 ≤ h) {m k : ℕ}
    (hk : k < m) (ht : t ∈ leftMeshCell h k) (g : ℝ → ℝ) :
    leftMeshStep h m g t = g ((k : ℝ) * h) := by
  unfold leftMeshStep
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro i _ hi
    exact indicator_of_notMem (fun h => hi (mem_leftMeshCell_unique hh h ht)) _
  · exact fun h => (h (Finset.mem_range.mpr hk)).elim

private theorem leftMeshStep_eq_zero_of_notMem {h t : ℝ} {m : ℕ} (g : ℝ → ℝ)
    (ht : ∀ k < m, t ∉ leftMeshCell h k) : leftMeshStep h m g t = 0 := by
  unfold leftMeshStep
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun k hk => indicator_of_notMem (ht k (Finset.mem_range.mp hk)) _

private theorem exists_leftMeshCell {T t : ℝ} (ht : t ∈ Ioc 0 T) (j : ℕ) :
    let h := T / ((j : ℝ) + 1)
    ∃ k ≤ j, t ∈ leftMeshCell h k := by
  let h := T / ((j : ℝ) + 1)
  have hT : 0 < T := ht.1.trans_le ht.2
  have hh : 0 < h := by dsimp [h]; positivity
  have hx : 0 < t / h := div_pos ht.1 hh
  have hne : ⌈t / h⌉₊ ≠ 0 := fun heq => hx.not_ge (Nat.ceil_eq_zero.mp heq)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hupper : t / h ≤ ((k : ℝ) + 1) := by
    have h' := Nat.le_ceil (t / h)
    rwa [hk, Nat.cast_succ] at h'
  have hlower : (k : ℝ) < t / h := by
    have h' := Nat.ceil_lt_add_one hx.le
    rw [hk, Nat.cast_succ] at h'
    exact lt_of_add_lt_add_right h'
  have hTh : T / h = ((j : ℝ) + 1) := by
    dsimp [h]
    field_simp
  have hk_le : k ≤ j := by
    have h' : (k : ℝ) < (j : ℝ) + 1 := hlower.trans_le
      ((div_le_div_of_nonneg_right ht.2 hh.le).trans_eq hTh)
    have h'' : k < j + 1 := by exact_mod_cast h'
    exact Nat.le_of_lt_succ h''
  exact ⟨k, hk_le, (lt_div_iff₀ hh).mp hlower, (div_le_iff₀ hh).mp hupper⟩

/-- Killed left-mesh quadrature converges for a bounded continuous test and a
finite real cutoff. -/
theorem tendsto_killed_leftMesh {T : ℝ} (hT : 0 < T) (τ : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun j : ℕ => let h := T / ((j : ℝ) + 1)
      h * ∑ k ∈ Finset.range (j + 1), if (k : ℝ) * h < τ then f ((k : ℝ) * h) else 0)
      atTop (𝓝 (∫ t in Ioc 0 T, if t < τ then f t else 0)) := by
  let h (j : ℕ) := T / ((j : ℝ) + 1)
  let g (t : ℝ) := if t < τ then f t else 0
  let F (j : ℕ) := leftMeshStep (h j) (j + 1) g
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hmesh : Tendsto h atTop (𝓝 0) := by
    simpa [h, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hTh (j : ℕ) : ((j : ℝ) + 1) * h j = T := by dsimp [h]; field_simp
  have hsupport (j : ℕ) (t : ℝ) (ht : t ∉ Ioc 0 T) : F j t = 0 := by
    apply leftMeshStep_eq_zero_of_notMem
    intro k hk htk
    apply ht
    have hk' : k ≤ j := Nat.le_of_lt_succ hk
    have hk'' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by gcongr
    exact ⟨(mul_nonneg (Nat.cast_nonneg k) (hh j).le).trans_lt htk.1,
      htk.2.trans ((mul_le_mul_of_nonneg_right hk'' (hh j).le).trans_eq (hTh j))⟩
  have hF (j : ℕ) : Measurable (F j) := by
    rw [show F j = fun t => ∑ k ∈ Finset.range (j + 1),
      (leftMeshCell (h j) k).indicator (fun _ : ℝ => g ((k : ℝ) * h j)) t by
        funext t
        simp only [F, leftMeshStep, Finset.sum_apply]]
    exact Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ioc
  have hFbound (j : ℕ) (t : ℝ) : ‖F j t‖ ≤ M := by
    by_cases ht : t ∈ Ioc 0 T
    · obtain ⟨k, hk, htk⟩ := exists_leftMeshCell ht j
      change ‖leftMeshStep (h j) (j + 1) g t‖ ≤ M
      rw [leftMeshStep_eq_of_mem (hh j).le (Nat.lt_succ_of_le hk) htk]
      dsimp only [g]
      split
      · exact hbound _
      · simpa using hM
    · rw [hsupport j t ht, norm_zero]
      exact hM
  have hFpoint (t : ℝ) (ht : t ∈ Ioc 0 T) (htτ : t ≠ τ) :
      Tendsto (fun j => F j t) atTop (𝓝 (g t)) := by
    choose k hk htk using fun j : ℕ => exists_leftMeshCell ht j
    let s (j : ℕ) := (k j : ℝ) * h j
    have hsl (j : ℕ) : s j ≤ t := (htk j).1.le
    have hsu (j : ℕ) : t ≤ s j + h j := by
      have h' := (htk j).2
      change t ≤ ((k j : ℝ) + 1) * h j at h'
      simpa [s, add_mul] using h'
    have hdelta : Tendsto (fun j => t - s j) atTop (𝓝 0) :=
      squeeze_zero (fun j => sub_nonneg.mpr (hsl j)) (fun j => by linarith [hsu j]) hmesh
    have hst : Tendsto s atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ))).sub hdelta
    have hEq (j : ℕ) : F j t = g (s j) :=
      leftMeshStep_eq_of_mem (hh j).le (Nat.lt_succ_of_le (hk j)) (htk j) g
    rcases lt_or_gt_of_ne htτ with hlt | hgt
    · simp only [g, ite_eq_left hlt]
      apply (hf.continuousAt.tendsto.comp hst).congr'
      filter_upwards with j
      rw [hEq]
      dsimp only [g, Function.comp_def]
      rw [ite_eq_left ((hsl j).trans_lt hlt)]
    · simp only [g, ite_eq_right hgt.not_gt]
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_order.1 hst).1 τ hgt] with j hj
      rw [hEq]
      dsimp only [g]
      rw [ite_eq_right hj.not_gt]
  have hlim : Tendsto (fun j => ∫ t in Ioc 0 T, F j t) atTop (𝓝 (∫ t in Ioc 0 T, g t)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · exact fun j => (hF j).aestronglyMeasurable
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · exact fun j => ae_of_all _ (hFbound j)
    · have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 T), t ≠ τ := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t ht hτ
      exact hFpoint t ht hτ
  have hint (j : ℕ) : (∫ t in Ioc 0 T, F j t) =
      h j * ∑ k ∈ Finset.range (j + 1), g ((k : ℝ) * h j) := by
    rw [← integral_indicator measurableSet_Ioc]
    have heq : (Ioc 0 T).indicator (F j) = F j := by
      funext t
      by_cases ht : t ∈ Ioc 0 T
      · exact indicator_of_mem ht _
      · rw [indicator_of_notMem ht, hsupport j t ht]
    rw [heq]
    exact integral_leftMeshStep (h j) (j + 1) g (hh j).le
  simpa only [hint, h, g] using hlim

end Harmonic
