module
public import Codimension.TorusEntropyEndpoint
public import Codimension.TorusEntropyRightLimit
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

noncomputable local instance torusEntropyDualityHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusEntropyDualityHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Unit-torus entropy duality with the exact finite contraction of Riesz multipliers. -/
theorem torus_entropy_duality_components
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) {lo hi : ℝ} (hlo : 0 < lo)
    (hfpos : ∀ x, lo ≤ f x ∧ f x ≤ hi) (hf1 : (∫ y, f y) = 1)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm)
    (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1)
    {ell : ℝ} (he : 0 ≤ ell) (he' : ell < 1) :
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let G₀ := fun i j => (memLp_bounded_real_to_complex _ (hm i j) Bm
      (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))
    let c := (1-ell)/3
    let δ := 3*c^2+c^3
    let C := (-gammaR * Real.log δ) - (-gammaR * Real.log 4)
    alphaR * ell * (∑ j, ∑ i,
      (∫ x, star (F₀ x) * (unitAddTorusFourierMultiplier (torusRieszSymbol i j)
        (norm_torusRieszSymbol_le_one i j) (G₀ i j)) x).re) ≤
      (∫ y, f y * Real.log (f y)) + C := by
  dsimp only
  let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let F (s : ℝ) := fun z => (unitTorusHeatLift s F₀ z).re
  let U := torusHeatFloorLift M hm Bm hb ell
  let ν := unitCubeMeasure (Fin 3)
  let z (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  let P (s : ℝ) := ∫ x, eulerianPairing
    (fun i => fderiv ℝ (U s) (z x) (EuclideanSpace.basisFun _ ℝ i))
    (fun j => cubeCoordDeriv (F s) j x) ∂ν
  let H (s : ℝ) := ∫ x, F s (z x) * Real.log (F s (z x)) ∂ν
  let E (s : ℝ) := ∫ x, F s (z x) * bellmanPotential gammaR (U s (z x)) ∂ν
  let c := (1-ell)/3
  let δ := 3*c^2+c^3
  let L := -gammaR * Real.log 4
  let R := -gammaR * Real.log δ
  have hpC : ContinuousOn P (Ioi 0) :=
    continuousOn_torus_actual_matrix_gradient_pair f hf Bf hBf M hm Bm hb ell
  have hpair := torus_actual_matrix_gradient_time_pair f hf Bf hBf M hm Bm hb ell
  have hpi : IntegrableOn P (Ioi 0) := hpair.1
  have hH (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ H s :=
    (torus_heat_deBruijn_actual (n := 2) hs f hf Bf hBf hlo hfpos).differentiableAt
  have hE (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ E s :=
    (torus_weighted_entropy_actual (n := 2) hs f hf Bf hBf M hm Bm hb hM he he' gammaR).differentiableAt
  have hFpos (s : ℝ) (hs : 0 < s) (x : Fin 3 → ℝ) : 0 < F s (z x) := by
    dsimp only [F,F₀]
    rw [unitTorusHeatLift_real_eq_repr hs.le f hf Bf hBf]
    exact hlo.trans_le (torusRealHeatRep_bounds (t := s.toNNReal)
      (by simpa [Real.coe_toNNReal _ hs.le] using hs) f hf Bf hBf hfpos _).1
  have hFC (s : ℝ) (hs : 0 < s) : Continuous (fun x => F s (z x)) :=
    (Complex.continuous_re.comp (contDiff_unitTorusHeatLift hs F₀).continuous).comp
      (PiLp.continuous_toLp 2 _)
  have hmass (s : ℝ) (hs : 0 < s) : (∫ x, F s (z x) ∂ν) = 1 :=
    (unitTorusHeatLift_real_mass hs f hf Bf hBf).trans hf1
  have hnonneg (s : ℝ) (hs : 0 < s) : 0 ≤ H s :=
    integral_entropy_nonneg_of_mass_one ν _ (hFpos s hs)
      (continuous_integrable_unitCube (hFC s hs))
      (continuous_integrable_unitCube ((hFC s hs).mul
        ((hFC s hs).log fun x => (hFpos s hs x).ne'))) (hmass s hs)
  have hbounded (s : ℝ) (hs : 0 < s) : E s ∈ Icc L R := by
    have hc : 0 < c := by dsimp [c]; linarith
    have hg : 0 ≤ gammaR := by norm_num [gammaR]
    have hpoint (x : Fin 3 → ℝ) : bellmanPotential gammaR (U s (z x)) ∈ Icc L R := by
      obtain ⟨hP,htr,hfloor⟩ := torusHeatFloorLift_valid M hm Bm hb he he' hs hM (z x)
      exact spectral_bellmanPotential_bounds_of_floor _ hP htr hc hg hfloor
    have ht (x : Fin 3 → ℝ) : 0 < tracePotential (U s (z x)) := by
      obtain ⟨hP,htr,hfloor⟩ := torusHeatFloorLift_valid M hm Bm hb he he' hs hM (z x)
      exact (show 0 < δ by dsimp [δ]; positivity).trans_le
        (spectral_tracePotential_bounds_of_floor _ hP htr hc hfloor).1
    have hU : Continuous (fun x => U s (z x)) :=
      (contDiff_torusHeatFloorLift M hm Bm hb ell hs).continuous.comp (PiLp.continuous_toLp 2 _)
    have hEC : Continuous (fun x => bellmanPotential gammaR (U s (z x))) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact (contDiffAt_bellmanPotential (ht x) gammaR).continuousAt.tendsto.comp
        (hU.continuousAt (x := x)).tendsto
    exact integral_weighted_bounds_of_mass_one ν _ _ (fun x => (hFpos s hs x).le) hpoint
      (continuous_integrable_unitCube (hFC s hs))
      (continuous_integrable_unitCube ((hFC s hs).mul hEC)) (hmass s hs)
  have hh := entropy_total_bound_from_right_limit P H E hpC hpi hH hE
    (fun s hs => torus_actual_entropy_deriv_inequality hs f hf Bf hBf hlo hfpos M hm Bm hb hM he he')
    hnonneg hbounded (tendsto_torus_heat_entropy_right_zero f hf Bf hBf hlo hfpos)
  have hr : (∫ t in Ioi 0, P t) = _ := hpair.2
  rw [hr] at hh
  simpa only [L,R,δ,c,mul_assoc] using hh

theorem pairing_unitTorusMatrixRiesz_sum {d : Type*} [Fintype d]
    (F : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (M : d → d → Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∫ x, star (F x) * (unitTorusMatrixRiesz M) x).re =
      ∑ j, ∑ i, (∫ x, star (F x) *
        (unitAddTorusFourierMultiplier (torusRieszSymbol i j) (norm_torusRieszSymbol_le_one i j)
          (M i j)) x).re := by
  have h (N : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      (∫ x, star (F x) * N x).re = (inner ℂ F N).re := by
    rw [MeasureTheory.L2.inner_def]
    simp only [RCLike.inner_apply']
    rfl
  simp only [h,unitTorusMatrixRiesz,inner_sum]
  have hd (N : d → ℂ) : (∑ i, N i).re = ∑ i, (N i).re :=
    map_sum Complex.reCLM N Finset.univ
  simp_rw [hd]
  exact Finset.sum_comm

/-- Lemma 4.3 on the unit torus, with an explicit constant depending only on
α. Bounded positive densities include all smooth positive densities on the
compact torus. The Riesz operator is the genuine Fourier L² operator. -/
theorem torus_entropy_duality_lemma43_unit
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) {lo hi : ℝ} (hlo : 0 < lo)
    (hfpos : ∀ x, lo ≤ f x ∧ f x ≤ hi) (hf1 : (∫ y, f y) = 1)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm)
    (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1)
    {α : ℝ} (hα : 0 < α) (hα' : α < alphaR) :
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let G₀ := fun i j => (memLp_bounded_real_to_complex _ (hm i j) Bm
      (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))
    let c := (1-α/alphaR)/3
    let C := (-gammaR * Real.log (3*c^2+c^3)) - (-gammaR * Real.log 4)
    α*(∫ x, star (F₀ x) * (unitTorusMatrixRiesz G₀) x).re ≤
      (∫ y, f y * Real.log (f y)) + C := by
  dsimp only
  have hp : 0 < alphaR := by norm_num [alphaR]
  have h := torus_entropy_duality_components f hf Bf hBf hlo hfpos hf1 M hm Bm hb hM
    (ell := α/alphaR) (div_nonneg hα.le hp.le) ((div_lt_one hp).mpr hα')
  rw [pairing_unitTorusMatrixRiesz_sum]
  have he : alphaR*(α/alphaR) = α := by field_simp
  simpa only [he] using h

end Codimension
