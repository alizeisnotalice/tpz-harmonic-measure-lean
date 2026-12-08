module

public import Codimension.DiscreteDynkinEstimate
public import Codimension.StoppedMeshIntegral
import Mathlib.Tactic

public section

/-! The stopped Brownian generator identity from Gaussian time meshes. -/

open MeasureTheory Filter Set
open scoped Laplacian ENNReal NNReal Topology

namespace Codimension

private theorem stoppedMeshSum_generator_integrals {n : ℕ}
    (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D)
    (g : Ambient n → ℝ) (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x, ‖g x‖ ≤ M) (T : ℝ≥0) (j : ℕ) :
    let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
    let μ := Harmonic.euclideanWiener n pole
    (∑ k ∈ Finset.range (j + 1), ∫ path,
      if (↑((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then
        ((h : ℝ) / 2) * g (path ((k : ℝ≥0) * h)) else 0 ∂μ) =
      (1 / 2) * ∫ path, stoppedMeshSum D g T j path ∂μ := by
  let h : ℝ≥0 := T / (j + 1 : ℝ≥0)
  let μ := Harmonic.euclideanWiener n pole
  let F (k : ℕ) (path : Harmonic.Path (Ambient n)) :=
    if (↑((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then g (path ((k : ℝ≥0) * h)) else 0
  have hF (k : ℕ) : Integrable (F k) μ := by
    have hm : Measurable (F k) :=
      Measurable.ite (measurableSet_Ioi.preimage (Harmonic.measurable_exitTime hD))
        (hg.comp (ContinuousMap.measurable_eval _)) measurable_const
    refine (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ fun path => ?_)
    dsimp only [F]
    split
    · exact hbound _
    · simpa using hM
  have hEq (k : ℕ) (path : Harmonic.Path (Ambient n)) :
      (if (↑((k : ℝ≥0) * h) : ℝ≥0∞) < Harmonic.exitTime D path then
        ((h : ℝ) / 2) * g (path ((k : ℝ≥0) * h)) else 0) =
      ((h : ℝ) / 2) * F k path := by
    dsimp only [F]
    split <;> simp
  dsimp only
  calc
    _ = ∑ k ∈ Finset.range (j + 1), ∫ path, ((h : ℝ) / 2) * F k path ∂μ :=
      Finset.sum_congr rfl (fun k _ => integral_congr_ae (ae_of_all μ (hEq k)))
    _ = _ := by
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum]
      change ((h : ℝ) / 2) * _ =
        (1 / 2) * ∫ path, (h : ℝ) * ∑ k ∈ Finset.range (j + 1), F k path ∂μ
      rw [integral_const_mul, integral_finsetSum _ (fun k _ => hF k)]
      ring

private theorem terminalMesh_error_tendsto (T : ℝ≥0) (C : ℝ) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) *
      (C * (Real.sqrt ((T : ℝ) / ((j : ℝ) + 1))) ^ 3)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => Real.sqrt ((T : ℝ) / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (mesh_tendsto_zero (T := (T : ℝ))).sqrt
  have hc : Tendsto (fun _ : ℕ => (T : ℝ) * C) atTop (𝓝 ((T : ℝ) * C)) := tendsto_const_nhds
  have hv := hc.mul ht
  simp only [mul_zero] at hv
  refine hv.congr' (Eventually.of_forall fun j => ?_)
  have hnonneg : 0 ≤ (T : ℝ) / ((j : ℝ) + 1) := by positivity
  dsimp only
  rw [pow_succ, Real.sq_sqrt hnonneg]
  have hunit : ((j : ℝ) + 1) * ((T : ℝ) / ((j : ℝ) + 1)) = T := by field_simp
  calc
    _ = (((j : ℝ) + 1) * ((T : ℝ) / ((j : ℝ) + 1))) * C *
      Real.sqrt ((T : ℝ) / ((j : ℝ) + 1)) := by rw [hunit]
    _ = _ := by ring

/-- Dynkin's identity for the continuous Brownian exit stopped at time T. -/
theorem integral_clippedExit_sub_eq_generator {n : ℕ} (hn : 0 < n)
    (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {T : ℝ≥0} (hT : 0 < T) (f : Ambient n → ℝ) (hf : ContDiff ℝ 3 f)
    {M₀ M₂ M₃ : ℝ} (h₀ : 0 ≤ M₀) (h₂ : 0 ≤ M₂) (h₃ : 0 ≤ M₃)
    (hf₀ : ∀ x, ‖f x‖ ≤ M₀) (hLap : Continuous (Δ f)) (hf₂ : ∀ x, ‖(Δ f) x‖ ≤ M₂)
    (hf₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    let μ := Harmonic.euclideanWiener n pole
    (∫ path, f (path (min (Harmonic.exitTime D path).toNNReal T)) ∂μ) - f pole =
      (1 / 2) * ∫ path,
        (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < T},
          (Δ f) (path t.toNNReal)) ∂μ := by
  let μ := Harmonic.euclideanWiener n pole
  let h (j : ℕ) : ℝ≥0 := T / (j + 1 : ℝ≥0)
  let E (j : ℕ) (path : Harmonic.Path (Ambient n)) :=
    f (path ((gridExitIndex (Harmonic.exitTime D path) (h j) (j + 1) : ℝ≥0) * h j))
  let A (j : ℕ) := (∫ path, E j path ∂μ) - f pole
  let B (j : ℕ) := (1 / 2) * ∫ path, stoppedMeshSum D (Δ f) T j path ∂μ
  let α := (∫ path, f (path (min (Harmonic.exitTime D path).toNNReal T)) ∂μ) - f pole
  let β := (1 / 2) * ∫ path,
    (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < T},
      (Δ f) (path t.toNNReal)) ∂μ
  let C := (M₃ / 2) * ∫ z : Ambient n, ‖z‖ ^ 3 ∂ProbabilityTheory.stdGaussian (Ambient n)
  have hA : Tendsto A atTop (𝓝 α) :=
    (tendsto_integral_gridExitTime_mesh hn pole hD hb hT f hf.continuous M₀ hf₀).sub tendsto_const_nhds
  have hB : Tendsto B atTop (𝓝 β) :=
    (tendsto_integral_stoppedMeshSum hn pole hD hb (Δ f) hLap M₂ h₂ hf₂ hT).const_mul _
  have hstart : (∫ path : Harmonic.Path (Ambient n), f (path 0) ∂μ) = f pole := by
    calc
      _ = ∫ _ : Harmonic.Path (Ambient n), f pole ∂μ :=
        integral_congr_ae ((Harmonic.euclideanWiener_ae_start pole).mono fun path hp => congrArg f hp)
      _ = _ := by simp
  have hstartInt : Integrable (fun path : Harmonic.Path (Ambient n) => f (path 0)) μ :=
    (integrable_const M₀).mono'
      (hf.continuous.measurable.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
      (ae_of_all _ fun path => hf₀ _)
  have hEst (j : ℕ) : |A j - B j| ≤ ((j : ℝ) + 1) *
      (C * (Real.sqrt ((T : ℝ) / ((j : ℝ) + 1))) ^ 3) := by
    have hj : 0 < h j := by dsimp [h]; positivity
    have hEmeas : Measurable (E j) := by
      have ht : Measurable (fun path : Harmonic.Path (Ambient n) =>
          (gridExitIndex (Harmonic.exitTime D path) (h j) (j + 1) : ℝ≥0) * h j) :=
        (measurable_of_countable (fun k : ℕ => (k : ℝ≥0) * h j)).comp
          ((measurable_gridExitIndex (h j) (j + 1)).comp (Harmonic.measurable_exitTime hD))
      exact hf.continuous.measurable.comp
        (continuous_eval.measurable.comp (measurable_id.prodMk ht))
    have hEint : Integrable (E j) μ :=
      (integrable_const M₀).mono' hEmeas.aestronglyMeasurable (ae_of_all _ fun path => hf₀ _)
    have hgrid := abs_euclideanWiener_grid_sub_generator_le pole (j + 1) hj hD f hf
      h₀ h₂ h₃ hf₀ hLap.measurable hf₂ hf₃
    dsimp only at hgrid
    change |(∫ path, E j path - f (path 0) ∂μ) - _| ≤ _ at hgrid
    have hGen :
        (∑ k ∈ Finset.range (j + 1), ∫ path,
          if ((k : ℝ≥0) * h j : ℝ≥0∞) < Harmonic.exitTime D path then
            ((h j : ℝ) / 2) * (Δ f) (path ((k : ℝ≥0) * h j)) else 0 ∂μ) = B j := by
      refine Eq.trans ?_
        (stoppedMeshSum_generator_integrals pole hD (Δ f) hLap.measurable h₂ hf₂ T j)
      apply Finset.sum_congr rfl
      intro k _
      apply integral_congr_ae
      refine ae_of_all μ fun path => ?_
      dsimp only
      apply if_congr _ rfl rfl
      change ((k : ℝ≥0) * h j : ℝ≥0∞) < Harmonic.exitTime D path ↔
        (↑((k : ℝ≥0) * h j) : ℝ≥0∞) < Harmonic.exitTime D path
      rw [ENNReal.coe_mul]
    rw [integral_sub hEint hstartInt, hstart, hGen] at hgrid
    change |A j - B j| ≤ _ at hgrid
    refine hgrid.trans_eq ?_
    dsimp [h, C]
    push_cast
    ring
  have hZero : Tendsto (fun j => |A j - B j|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hEst (terminalMesh_error_tendsto T C)
  have hAB := (hA.sub hB).abs
  have hab := tendsto_nhds_unique hAB hZero
  exact sub_eq_zero.mp (abs_eq_zero.mp hab)

/-- Dynkin's identity for first exit from a bounded open set. -/
theorem harmonicMeasure_integral_sub_eq_killedGenerator {n : ℕ} (hn : 0 < n)
    (pole : Ambient n) {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Ambient n → ℝ) (hf : ContDiff ℝ 3 f)
    {M₀ M₂ M₃ : ℝ} (h₀ : 0 ≤ M₀) (h₂ : 0 ≤ M₂) (h₃ : 0 ≤ M₃)
    (hf₀ : ∀ x, ‖f x‖ ≤ M₀) (hLap : Continuous (Δ f)) (hf₂ : ∀ x, ‖(Δ f) x‖ ≤ M₂)
    (hf₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    (∫ x, f x ∂Harmonic.harmonicMeasure D pole) - f pole =
      (1 / 2) * ∫ x, (Δ f) x ∂killedOccupation D pole := by
  have hleft := (tendsto_integral_clippedExit hn pole hD hb f hf.continuous.measurable
    M₀ hf₀).sub (tendsto_const_nhds (x := f pole))
  have hright := (tendsto_integral_beforeExit_cutoff hn pole hD hb (Δ f) hLap.measurable
    M₂ h₂ hf₂).const_mul (1 / 2)
  apply tendsto_nhds_unique _ hright
  apply hleft.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjpos : (0 : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast (Nat.succ_le_iff.mp hj)
  exact integral_clippedExit_sub_eq_generator hn pole hD hb hjpos f hf
    h₀ h₂ h₃ hf₀ hLap hf₂ hf₃

/-- The distributional identity in (2.2), tested against compactly supported
smooth functions. The density is half the killed occupation density. -/
theorem occupationGreenDensity_distribution {n : ℕ} (hn : 0 < n) (pole : Ambient n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Ambient n → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) :
    (∫ x, occupationGreenDensity D pole x * (Δ f) x) =
      (∫ x, f x ∂Harmonic.harmonicMeasure D pole) - f pole := by
  obtain ⟨M, hM, hbounds⟩ := hc.exists_bound_iteratedFDeriv hf 3
  have h₀ (x : Ambient n) : ‖f x‖ ≤ M := by
    have heval : ‖f x‖ ≤ ‖iteratedFDeriv ℝ 0 f x‖ := by
      simp
    exact heval.trans (hbounds 0 (by decide) x)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hLap : Continuous (Δ f) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    apply continuous_finsetSum
    intro i _
    exact continuous_eval.comp
      ((hf.continuous_iteratedFDeriv (m := 2) (by simp)).prodMk continuous_const)
  have h₂ (x : Ambient n) : ‖(Δ f) x‖ ≤ (n : ℝ) * M := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    change ‖∑ i, iteratedFDeriv ℝ 2 f x ![b i, b i]‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, M := by
        apply Finset.sum_le_sum
        intro i _
        have hnorm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
        have heval : ‖iteratedFDeriv ℝ 2 f x ![b i, b i]‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
          simpa [Fin.prod_univ_two, hnorm] using (iteratedFDeriv ℝ 2 f x).le_opNorm ![b i, b i]
        exact heval.trans (hbounds 2 (by decide) x)
      _ = _ := by simp [nsmul_eq_mul]
  have hDynkin := harmonicMeasure_integral_sub_eq_killedGenerator hn pole hD hb f
    (hf.of_le (by simp)) hM (mul_nonneg (by positivity) hM) hM h₀ hLap h₂
    (hbounds 3 (by decide))
  rw [integral_killedOccupation_eq_twice_greenDensity hn pole hD hb] at hDynkin
  calc
    _ = (1 / 2) * (2 * ∫ x, occupationGreenDensity D pole x * (Δ f) x) := by ring
    _ = _ := hDynkin.symm

end Codimension
