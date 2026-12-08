module
public import Codimension.TorusHeatTimeDerivative
public import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal Topology Laplacian

noncomputable local instance torusHeatSpatialHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusHeatSpatialHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem norm_multiPhaseCLM_sq_le {d : Type*} [Fintype d] (k : d → ℤ) :
    ‖multiPhaseCLM k‖^2 ≤ multiTorusFrequencySq k := by
  have hL : ‖multiPhaseCLM k‖ ≤ (2*Real.pi)*‖multiFrequencyVector k‖ := by
    unfold multiPhaseCLM
    rw [norm_smul, norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat]
    gcongr
    simpa only [Complex.ofRealCLM_norm,innerSL_apply_norm,one_mul] using
      Complex.ofRealCLM.opNorm_comp_le (innerSL ℝ (multiFrequencyVector k))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hL |>.trans_eq
  unfold multiTorusFrequencySq unitCircleFrequencySq
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multiFrequencyVector_apply,Real.norm_eq_abs,sq_abs,mul_pow]
  ring

theorem norm_multiTorusMode {d : Type*} [Fintype d] (k : d → ℤ)
    (x : EuclideanSpace ℝ d) : ‖multiTorusMode k x‖ = 1 := by
  unfold multiTorusMode
  rw [Complex.norm_exp]
  have hr : (multiPhaseCLM k x).re = 0 := by
    simp [multiPhaseCLM,Complex.mul_re]
  rw [hr,Real.exp_zero]

theorem norm_iteratedFDeriv_multiTorusMode_le {d : Type*} [Fintype d]
    (k : d → ℤ) (x : EuclideanSpace ℝ d) (m : ℕ) (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (multiTorusMode k) x‖ ≤ 1+multiTorusFrequencySq k := by
  have hq := multiTorusFrequencySq_nonneg k
  have hL := norm_multiPhaseCLM_sq_le k
  interval_cases m
  · rw [norm_iteratedFDeriv_zero,norm_multiTorusMode]; linarith
  · rw [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero]
    have hh : fderiv ℝ (multiTorusMode k) x =
        multiTorusMode k x • multiPhaseCLM k :=
      ((multiPhaseCLM k).hasFDerivAt.cexp (x := x)).fderiv
    rw [hh,norm_smul,norm_multiTorusMode,one_mul]
    nlinarith only [hL,sq_nonneg (‖multiPhaseCLM k‖-1)]
  · apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro w
    have heq : w = ![w 0,w 1] := by ext i; fin_cases i <;> rfl
    have htwo : iteratedFDeriv ℝ 2 (multiTorusMode k) x w =
        multiTorusMode k x * multiPhaseCLM k (w 0) * multiPhaseCLM k (w 1) := by
      conv_lhs => rw [heq]
      exact iteratedFDeriv_two_cexp_comp_clm (multiPhaseCLM k) x (w 0) (w 1)
    rw [htwo,norm_mul,norm_mul,norm_multiTorusMode,one_mul,Fin.prod_univ_two]
    calc
      _ ≤ (‖multiPhaseCLM k‖ * ‖w 0‖) * (‖multiPhaseCLM k‖ * ‖w 1‖) :=
        mul_le_mul (le_opNorm _ _) (le_opNorm _ _) (norm_nonneg _) (by positivity)
      _ = ‖multiPhaseCLM k‖^2 * (‖w 0‖*‖w 1‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

noncomputable def torusHeatLiftTerm {d : Type*} [Fintype d]
    (t : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    EuclideanSpace ℝ d → ℂ :=
  (torusHeatSymbol multiTorusFrequencySq (t/2) k * UnitAddTorus.mFourierBasis.repr f k) •
    multiTorusMode k

noncomputable def unitTorusHeatLift {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (x : EuclideanSpace ℝ d) : ℂ :=
  unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (t/2) f
    (fun i => (x i : AddCircle (1:ℝ)))

theorem unitTorusHeatLift_eq_tsum {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    unitTorusHeatLift t f = fun x => ∑' k, torusHeatLiftTerm t f k x := by
  funext x
  unfold unitTorusHeatLift
  have hh := hasSum_unitAddTorusBrownianHeat_geometric_apply t ht f
    (fun i => (x i : AddCircle (1:ℝ)))
  rw [← hh.tsum_eq]
  simp only [torusHeatLiftTerm,Pi.smul_apply,multiTorusMode_eq_mFourier]

noncomputable def torusHeatLiftMajorant {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) : ℝ :=
  ‖f‖ * (Real.exp (-(t/2)*multiTorusFrequencySq k) * (1+multiTorusFrequencySq k))

theorem summable_torusHeatLiftMajorant {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Summable (torusHeatLiftMajorant t f) := by
  have h₀ := summable_multiTorusGaussian (d := d) (t/2) (half_pos ht)
  have h₁ := summable_multiTorusGaussian_polynomial (d := d) (half_pos ht) 1
  have hh := (h₀.add h₁).mul_left ‖f‖
  convert hh using 1
  funext k
  unfold torusHeatLiftMajorant multiTorusFrequencySq
  ring

theorem contDiff_torusHeatLiftTerm {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    ContDiff ℝ 2 (torusHeatLiftTerm t f k) := by
  unfold torusHeatLiftTerm
  exact ContDiff.const_smul (R := ℂ) _ ((contDiff_multiTorusMode k).of_le le_top)

theorem norm_iteratedFDeriv_torusHeatLiftTerm_le {d : Type*} [Fintype d] (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ)
    (x : EuclideanSpace ℝ d) (m : ℕ) (hm : m ≤ 2) :
    ‖iteratedFDeriv ℝ m (torusHeatLiftTerm t f k) x‖ ≤ torusHeatLiftMajorant t f k := by
  have hc := (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (UnitAddTorus.mFourierBasis.repr f) k).trans_eq (UnitAddTorus.mFourierBasis.repr.norm_map f)
  have hmd : ContDiffAt ℝ m (multiTorusMode k) x :=
    ((contDiff_multiTorusMode k).of_le le_top).contDiffAt
  rw [torusHeatLiftTerm,iteratedFDeriv_const_smul_apply hmd,norm_smul,norm_mul]
  simp only [torusHeatSymbol,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ (Real.exp (-(t/2)*multiTorusFrequencySq k) * ‖f‖) * (1+multiTorusFrequencySq k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _))
        (norm_iteratedFDeriv_multiTorusMode_le k x m hm) (norm_nonneg _) (by positivity)
    _ = _ := by unfold torusHeatLiftMajorant; ring

theorem contDiff_unitTorusHeatLift {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ContDiff ℝ 2 (unitTorusHeatLift t f) := by
  rw [unitTorusHeatLift_eq_tsum ht]
  exact contDiff_tsum (fun k => contDiff_torusHeatLiftTerm t f k)
    (v := fun _ => torusHeatLiftMajorant t f) (fun _ _ => summable_torusHeatLiftMajorant ht f)
    (fun m k x hm => norm_iteratedFDeriv_torusHeatLiftTerm_le t f k x m (by exact_mod_cast hm))

theorem laplacian_unitTorusHeatLift {d : Type*} [Fintype d] {t : ℝ} (ht : 0 < t)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (x : EuclideanSpace ℝ d) :
    Δ (unitTorusHeatLift t f) x =
      ∑' k : d → ℤ, -(multiTorusFrequencySq k : ℂ) * torusHeatLiftTerm t f k x := by
  let b := EuclideanSpace.basisFun d ℝ
  let L := ∑ i : d, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ d) ℂ ![b i,b i]
  have hL (v : EuclideanSpace ℝ d → ℂ) : Δ v x = L (iteratedFDeriv ℝ 2 v x) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
    simp [L]
  have hSum : Summable (fun k => iteratedFDeriv ℝ 2 (torusHeatLiftTerm t f k) x) := by
    exact Summable.of_norm_bounded (summable_torusHeatLiftMajorant ht f)
      (fun k => norm_iteratedFDeriv_torusHeatLiftTerm_le t f k x 2 (le_refl _))
  rw [hL,unitTorusHeatLift_eq_tsum ht,
    iteratedFDeriv_tsum_apply (N := (2:ℕ∞)) (v := fun _ => torusHeatLiftMajorant t f)
      (fun k => contDiff_torusHeatLiftTerm t f k)
      (fun _ _ => summable_torusHeatLiftMajorant ht f)
      (fun m k y hm => norm_iteratedFDeriv_torusHeatLiftTerm_le t f k y m (by exact_mod_cast hm))
      (by norm_num) x, L.map_tsum hSum]
  apply tsum_congr
  intro k
  rw [← hL (torusHeatLiftTerm t f k)]
  unfold torusHeatLiftTerm
  rw [laplacian_smul _ ((contDiff_multiTorusMode k).of_le (by simp)).contDiffAt,laplacian_multiTorusMode]
  simp only [smul_eq_mul,Pi.smul_apply]
  ring

/-- The actual Fourier heat flow on the Euclidean cover solves the
Brownian heat equation for every positive time and every L² input. -/
theorem hasDerivAt_unitTorusHeatLift_eq_half_laplacian {d : Type*} [Fintype d]
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (x : EuclideanSpace ℝ d) :
    HasDerivAt (fun s => unitTorusHeatLift s f x)
      ((1/2 : ℂ) * Δ (unitTorusHeatLift t f) x) t := by
  let z : UnitAddTorus d := fun i => (x i : AddCircle (1:ℝ))
  let ev : C(UnitAddTorus d, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ z
  have h := ev.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_unitTorusBrownianHeat_geometric_rep t ht f)
  change HasDerivAt (fun s => unitTorusHeatLift s f x) _ t at h
  convert h using 1
  rw [laplacian_unitTorusHeatLift ht,← tsum_mul_left]
  rw [ev.map_tsum (hasSum_unitAddTorusBrownianHeat_geometric_formalTimeDerivativeSeries t ht f).summable]
  apply tsum_congr
  intro k
  simp only [ev,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul,
    torusHeatLiftTerm,Pi.smul_apply,multiTorusMode_eq_mFourier,z]
  ring

theorem hasDerivAt_unitTorusHeatLift_real_eq_half_laplacian {d : Type*} [Fintype d]
    {t : ℝ} (ht : 0 < t) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (x : EuclideanSpace ℝ d) :
    HasDerivAt (fun s => (unitTorusHeatLift s f x).re)
      ((Δ (fun y => (unitTorusHeatLift t f y).re) x) / 2) t := by
  let l : ℂ →L[ℝ] ℝ := Complex.reCLM
  have h := l.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_unitTorusHeatLift_eq_half_laplacian ht f x)
  change HasDerivAt (fun s => (unitTorusHeatLift s f x).re) _ t at h
  have hLap := (contDiff_unitTorusHeatLift ht f).contDiffAt (x := x) |>.laplacian_CLM_comp_left (l := l)
  change Δ (fun y => (unitTorusHeatLift t f y).re) x = (Δ (unitTorusHeatLift t f) x).re at hLap
  rw [hLap]
  convert h using 1
  simp [l,Complex.mul_re]
  ring

end Codimension
