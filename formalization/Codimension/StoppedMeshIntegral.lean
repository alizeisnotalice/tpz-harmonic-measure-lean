module

public import Codimension.GridExitLimit
public import Codimension.KilledOccupation
public import Codimension.LeftMeshQuadrature
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-! Integration of deterministic time meshes against the Wiener law. -/

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal

namespace Codimension

/-- The killed left-endpoint quadrature for a test along a path. -/
noncomputable def stoppedMeshSum {n : ℕ} (D : Set (Harmonic.Ambient n))
    (g : Harmonic.Ambient n → ℝ) (T : ℝ≥0) (j : ℕ)
    (path : Harmonic.Path (Harmonic.Ambient n)) : ℝ :=
  let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
  (h : ℝ) * ∑ k ∈ Finset.range (j + 1),
    if (↑((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then
      g (path ((k : ℝ≥0) * h)) else 0

theorem tendsto_integral_stoppedMeshSum_of_pointwise {n : ℕ}
    (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)} (hD : IsOpen D)
    (g : Harmonic.Ambient n → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖g x‖ ≤ M) (T : ℝ≥0)
    (u : Harmonic.Path (Harmonic.Ambient n) → ℝ)
    (hlim : ∀ᵐ path ∂Harmonic.euclideanWiener n pole,
      Tendsto (fun j => stoppedMeshSum D g T j path) atTop (𝓝 (u path))) :
    Tendsto (fun j => ∫ path, stoppedMeshSum D g T j path ∂Harmonic.euclideanWiener n pole)
      atTop (𝓝 (∫ path, u path ∂Harmonic.euclideanWiener n pole)) := by
  let μ := Harmonic.euclideanWiener n pole
  apply tendsto_integral_of_dominated_convergence (fun _ => (T : ℝ) * M)
  · intro j
    let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
    have hpart (k : ℕ) : Measurable (fun path : Harmonic.Path (Harmonic.Ambient n) =>
        if (↑((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then
          g (path ((k : ℝ≥0) * h)) else 0) :=
      Measurable.ite (measurableSet_Ioi.preimage (Harmonic.measurable_exitTime hD))
        (hg.comp (ContinuousMap.measurable_eval _)) measurable_const
    exact (measurable_const.mul (Finset.measurable_sum _ (fun k _ => hpart k))).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    refine ae_of_all μ fun path => ?_
    let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
    let a (k : ℕ) := if (↑((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then
      g (path ((k : ℝ≥0) * h)) else 0
    have hpoint (k : ℕ) : ‖a k‖ ≤ M := by
      dsimp only [a]
      split
      · exact hbound _
      · simpa using hM
    have hsum : ‖∑ k ∈ Finset.range (j + 1), a k‖ ≤ ((j : ℝ) + 1) * M := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ k ∈ Finset.range (j + 1), M := Finset.sum_le_sum (fun k _ => hpoint k)
        _ = _ := by simp [nsmul_eq_mul]
    change ‖(h : ℝ) * ∑ k ∈ Finset.range (j + 1), a k‖ ≤ (T : ℝ) * M
    rw [norm_mul, Real.norm_of_nonneg h.coe_nonneg]
    calc
      _ ≤ (h : ℝ) * (((j : ℝ) + 1) * M) := mul_le_mul_of_nonneg_left hsum h.coe_nonneg
      _ = _ := by dsimp [h]; push_cast; field_simp
  · exact hlim

/-- The killed time quadratures converge to the expected clipped occupation
integral. -/
theorem tendsto_integral_stoppedMeshSum {n : ℕ}
    (hn : 0 < n) (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (g : Harmonic.Ambient n → ℝ) (hg : Continuous g)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖g x‖ ≤ M) {T : ℝ≥0} (hT : 0 < T) :
    let μ := Harmonic.euclideanWiener n pole
    Tendsto (fun j => ∫ path, stoppedMeshSum D g T j path ∂μ)
      atTop (𝓝 (∫ path, (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < T},
        g (path t.toNNReal)) ∂μ)) := by
  apply tendsto_integral_stoppedMeshSum_of_pointwise pole hD g hg.measurable M hM hbound T
  filter_upwards [Harmonic.euclideanWiener_ae_finiteExit hn pole hb] with path hfin
  let τ := Harmonic.exitTime D path
  let w (t : ℝ) := g (path t.toNNReal)
  let S : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t < τ ∧ t < T}
  have hw : Continuous w := hg.comp (path.continuous.comp continuous_real_toNNReal)
  have hlim := Harmonic.tendsto_killed_leftMesh (NNReal.coe_pos.mpr hT) τ.toReal w hw M hM
    (fun t => hbound _)
  have hEq (j : ℕ) :
      (let h := (T : ℝ) / ((j : ℝ) + 1);
        h * ∑ k ∈ Finset.range (j + 1),
          if (k : ℝ) * h < τ.toReal then w ((k : ℝ) * h) else 0) =
      stoppedMeshSum D g T j path := by
    let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
    have hh : (h : ℝ) = (T : ℝ) / ((j : ℝ) + 1) := by dsimp [h]; push_cast; rfl
    dsimp only
    rw [← hh]
    change (h : ℝ) * _ = (h : ℝ) * _
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hval : ((k : ℝ) * (h : ℝ)).toNNReal = (k : ℝ≥0) * h := by
      rw [← NNReal.coe_natCast, ← NNReal.coe_mul, Real.toNNReal_coe]
    rw [show w ((k : ℝ) * (h : ℝ)) = g (path ((k : ℝ≥0) * h)) by dsimp [w]; rw [hval]]
    apply if_congr _ rfl rfl
    change (k : ℝ) * (h : ℝ) < τ.toReal ↔ (↑((k : ℝ≥0) * h) : ℝ≥0∞) < τ
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_iff_lt_toReal (NNReal.coe_nonneg _) hfin]
    norm_cast
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_lt measurable_id.ennreal_ofReal measurable_const).inter measurableSet_Iio)
  have hI :
      (∫ t in Ioc 0 (T : ℝ), if t < τ.toReal then w t else 0) = ∫ t in S, w t := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator hS]
    apply integral_congr_ae
    have hnot (x : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hnot 0, hnot T] with t ht₀ htT
    by_cases hpos : 0 ≤ t
    · have hpos' : 0 < t := lt_of_le_of_ne hpos ht₀.symm
      have hmem : t ∈ Ioc 0 (T : ℝ) ↔ t < T := by
        change (0 < t ∧ t ≤ T) ↔ t < T
        exact ⟨fun h => lt_of_le_of_ne h.2 htT, fun h => ⟨hpos', h.le⟩⟩
      have hmemS : t ∈ S ↔ t < τ.toReal ∧ t < T := by
        change (0 ≤ t ∧ ENNReal.ofReal t < τ ∧ t < T) ↔ _
        rw [ENNReal.ofReal_lt_iff_lt_toReal hpos hfin]
        exact and_iff_right hpos
      by_cases ht : t < T <;>
        by_cases hτ : t < τ.toReal <;> simp [hmem, hmemS, ht, hτ]
    · have hnI : t ∉ Ioc 0 (T : ℝ) := fun h => hpos h.1.le
      have hnS : t ∉ S := fun h => hpos h.1
      simp [indicator_of_notMem hnI, indicator_of_notMem hnS]
  rw [← hI]
  exact hlim.congr' (Eventually.of_forall hEq)

end Codimension
