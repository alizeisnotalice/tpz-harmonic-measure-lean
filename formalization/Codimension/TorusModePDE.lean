module

public import Codimension.TorusHeatSemigroup
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
import Mathlib.Tactic

@[expose] public section

/-! Exact one-dimensional spatial heat equation for the standard circle modes. -/

open scoped ENNReal Laplacian
open InnerProductSpace
open MeasureTheory

/- Match the normalized Haar measure used by the actual torus heat operator. -/
noncomputable local instance torusModeHaarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/- The product torus therefore carries its normalized Haar probability measure. -/
noncomputable local instance torusModeHaarProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- The Euclidean lift of the `n`-th character of the unit additive circle. -/
noncomputable def unitCircleMode (n : ℤ) (x : ℝ) : ℂ :=
  fourier n (x : AddCircle (1 : ℝ))

/-- The positive Laplace eigenvalue of the `n`-th unit-circle Fourier mode. -/
noncomputable def unitCircleFrequencySq (n : ℤ) : ℝ := (2 * Real.pi * n) ^ 2

/-- The one-dimensional geometric heat multiplier is summable at every positive time. -/
theorem summable_unitCircle_torusHeatSymbol (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * unitCircleFrequencySq n)) := by
  have h := HurwitzKernelBounds.summable_f_int 0 0 (t := 4 * Real.pi * t) (by positivity)
  convert h using 1
  ext n
  simp [HurwitzKernelBounds.f_int, unitCircleFrequencySq]
  ring

/-- The product of the one-dimensional Gaussian bounds is summable on every finite
integer lattice.  This is stated first for `Fin n`, before transport to an arbitrary
finite index type. -/
theorem summable_fin_multiTorusGaussian (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable (fun k : Fin n → ℤ =>
      Real.exp (-t * ∑ i, unitCircleFrequencySq (k i))) := by
  induction n with
  | zero =>
      refine summable_of_hasFiniteSupport ((Set.finite_singleton (Fin.elim0 : Fin 0 → ℤ)).subset ?_)
      intro k _
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
      apply e.summable_iff.mp
      have hprod := Summable.mul_of_nonneg (summable_unitCircle_torusHeatSymbol t ht) ih
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      refine hprod.congr (fun ab => ?_)
      change Real.exp (-t * unitCircleFrequencySq ab.1) *
          Real.exp (-t * ∑ i, unitCircleFrequencySq (ab.2 i)) =
        Real.exp (-t * ∑ i, unitCircleFrequencySq ((e ab) i))
      symm
      rw [show (e ab) = Fin.cons ab.1 ab.2 by rfl, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show -t * (unitCircleFrequencySq ab.1 +
          ∑ i, unitCircleFrequencySq (ab.2 i)) =
          -t * unitCircleFrequencySq ab.1 + -t * ∑ i, unitCircleFrequencySq (ab.2 i) by ring,
        Real.exp_add]

/-- The Gaussian multiplier for the geometric torus symbol is summable on every
finite-dimensional integer lattice. -/
theorem summable_multiTorusGaussian {d : Type*} [Fintype d] (t : ℝ) (ht : 0 < t) :
    Summable (fun k : d → ℤ =>
      Real.exp (-t * ∑ i, unitCircleFrequencySq (k i))) := by
  let e : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
  let E : (Fin (Fintype.card d) → ℤ) ≃ (d → ℤ) :=
    (Equiv.piCongrLeft (fun _ : Fin (Fintype.card d) => ℤ) e).symm
  apply E.summable_iff.mp
  have h := summable_fin_multiTorusGaussian (Fintype.card d) t ht
  refine h.congr (fun k => ?_)
  change Real.exp (-t * ∑ i, unitCircleFrequencySq (k i)) =
    Real.exp (-t * ∑ i, unitCircleFrequencySq ((E k) i))
  congr 2
  change (∑ i, unitCircleFrequencySq (k i)) =
    ∑ i, unitCircleFrequencySq (k (e i))
  exact (e.sum_comp fun i => unitCircleFrequencySq (k i)).symm

theorem unitCircleMode_eq_exp (n : ℤ) :
    unitCircleMode n = fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * n * x) := by
  funext x
  unfold unitCircleMode
  rw [fourier_coe_apply]
  norm_num

theorem hasDerivAt_unitCircleMode (n : ℤ) (x : ℝ) :
    HasDerivAt (unitCircleMode n)
      (2 * Real.pi * Complex.I * n * unitCircleMode n x) x := by
  rw [unitCircleMode_eq_exp]
  have h := hasDerivAt_fourier (1 : ℝ) n x
  norm_num at h
  exact h

theorem deriv_unitCircleMode (n : ℤ) :
    deriv (unitCircleMode n) = fun x => 2 * Real.pi * Complex.I * n * unitCircleMode n x := by
  funext x
  exact (hasDerivAt_unitCircleMode n x).deriv

theorem hasDerivAt_deriv_unitCircleMode (n : ℤ) (x : ℝ) :
    HasDerivAt (deriv (unitCircleMode n))
      (-(unitCircleFrequencySq n : ℂ) * unitCircleMode n x) x := by
  rw [deriv_unitCircleMode]
  have h := (hasDerivAt_unitCircleMode n x).const_mul (2 * Real.pi * Complex.I * n)
  convert h using 1
  · simp only [unitCircleFrequencySq, Complex.ofReal_pow]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

theorem laplacian_unitCircleMode (n : ℤ) (x : ℝ) :
    Δ (unitCircleMode n) x = -(unitCircleFrequencySq n : ℂ) * unitCircleMode n x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, show 2 = 1 + 1 by norm_num,
    iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_unitCircleMode n x).deriv

/-- The scalar semigroup multiplier for the Laplace operator on a lifted
unit-circle mode. -/
noncomputable def unitCircleHeatMode (t : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  (Real.exp (-t * unitCircleFrequencySq n) : ℂ) * unitCircleMode n x

/-- This is precisely the scalar multiplier used by `unitAddTorusHeat` on
the one-dimensional unit torus for the geometric symbol `(2πn)²`. -/
theorem unitCircleHeatMode_eq_torusHeatSymbol (t : ℝ) (n : ℤ) (x : ℝ) :
    unitCircleHeatMode t n x =
      torusHeatSymbol (fun k : Unit → ℤ => unitCircleFrequencySq (k ())) t
        (fun _ => n) * unitCircleMode n x := rfl

theorem hasDerivAt_unitCircleHeatMode_time (t : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => unitCircleHeatMode s n x)
      (-(unitCircleFrequencySq n : ℂ) * unitCircleHeatMode t n x) t := by
  unfold unitCircleHeatMode
  have hlin : HasDerivAt (fun s : ℝ => (-unitCircleFrequencySq n) * s)
      (-unitCircleFrequencySq n) t := hasDerivAt_const_mul (-unitCircleFrequencySq n)
  have h := hlin.exp.ofReal_comp
  convert (h.mul_const (unitCircleMode n x)) using 1
  · ext s
    rw [Complex.ofReal_exp]
    push_cast
    ring
  · rw [Complex.ofReal_mul]
    push_cast
    ring

theorem laplacian_unitCircleHeatMode (t : ℝ) (n : ℤ) (x : ℝ) :
    Δ (unitCircleHeatMode t n) x = -(unitCircleFrequencySq n : ℂ) * unitCircleHeatMode t n x := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, show 2 = 1 + 1 by norm_num,
    iteratedDeriv_succ, iteratedDeriv_one]
  unfold unitCircleHeatMode
  let c : ℂ := Real.exp (-t * unitCircleFrequencySq n)
  have hfirst : deriv (fun y : ℝ => c * unitCircleMode n y) =
      fun y => c * deriv (unitCircleMode n) y := by
    funext y
    exact deriv_const_mul c (hasDerivAt_unitCircleMode n y).differentiableAt
  have hsecond : deriv (deriv (unitCircleMode n)) x =
      -(unitCircleFrequencySq n : ℂ) * unitCircleMode n x :=
    (hasDerivAt_deriv_unitCircleMode n x).deriv
  rw [hfirst, deriv_const_mul c (hasDerivAt_deriv_unitCircleMode n x).differentiableAt, hsecond]
  dsimp only [c]
  rw [Complex.ofReal_exp]
  ring

/-- The lifted single Fourier mode satisfies the spatial heat equation. -/
theorem unitCircleHeatMode_heat_equation (t : ℝ) (n : ℤ) (x : ℝ) :
    deriv (fun s : ℝ => unitCircleHeatMode s n x) t =
      Δ (unitCircleHeatMode t n) x := by
  rw [(hasDerivAt_unitCircleHeatMode_time t n x).deriv, laplacian_unitCircleHeatMode]

/-- A finite Fourier polynomial evolved with the standard spectral heat
multiplier obeys the heat equation term by term. This is the finite-mode
spatial calculus interface before passing to an `L²` limit. -/
noncomputable def finiteUnitCircleHeatPolynomial (S : Finset ℤ) (a : ℤ → ℂ)
    (t x : ℝ) : ℂ :=
  ∑ n ∈ S, a n * unitCircleHeatMode t n x

theorem finiteUnitCircleHeatPolynomial_heat_equation
    (S : Finset ℤ) (a : ℤ → ℂ) (t x : ℝ) :
    deriv (fun s : ℝ => finiteUnitCircleHeatPolynomial S a s x) t =
      ∑ n ∈ S, a n * Δ (unitCircleHeatMode t n) x := by
  unfold finiteUnitCircleHeatPolynomial
  have h : HasDerivAt (fun s : ℝ => ∑ n ∈ S, a n * unitCircleHeatMode s n x)
      (∑ n ∈ S, a n * (-(unitCircleFrequencySq n : ℂ) * unitCircleHeatMode t n x)) t := by
    have hfun : (fun s : ℝ => ∑ n ∈ S, a n * unitCircleHeatMode s n x) =
        ∑ n ∈ S, fun s : ℝ => a n * unitCircleHeatMode s n x := by
      funext s
      simp
    rw [hfun]
    refine HasDerivAt.sum (u := S) (A := fun n s => a n * unitCircleHeatMode s n x)
      (A' := fun n => a n * (-(unitCircleFrequencySq n : ℂ) * unitCircleHeatMode t n x)) ?_
    intro n hn
    exact (hasDerivAt_unitCircleHeatMode_time t n x).const_mul (a n)
  rw [h.deriv]
  apply Finset.sum_congr rfl
  intro n hn
  rw [laplacian_unitCircleHeatMode]


/-- The frequency vector on the Euclidean lift of a finite-dimensional unit torus. -/
noncomputable def multiFrequencyVector {d : Type*} [Fintype d] (k : d → ℤ) :
    EuclideanSpace ℝ d :=
  WithLp.toLp 2 fun i => (k i : ℝ)

/-- The complex linear phase 2π i ⟨k,x⟩ on the Euclidean lift. -/
noncomputable def multiPhaseCLM {d : Type*} [Fintype d] (k : d → ℤ) :
    EuclideanSpace ℝ d →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I) •
    (Complex.ofRealCLM.comp (innerSL ℝ (multiFrequencyVector k)))

theorem multiFrequencyVector_apply {d : Type*} [Fintype d] (k : d → ℤ) (i : d) :
    multiFrequencyVector k i = (k i : ℝ) := rfl

theorem multiPhaseCLM_apply_basis {d : Type*} [Fintype d] (k : d → ℤ) (i : d) :
    multiPhaseCLM k (EuclideanSpace.basisFun d ℝ i) =
      2 * Real.pi * Complex.I * (k i : ℂ) := by
  simp [multiPhaseCLM, EuclideanSpace.inner_basisFun_real, multiFrequencyVector_apply]

/-- The Euclidean lift of the standard UnitAddTorus Fourier character. -/
noncomputable def multiTorusMode {d : Type*} [Fintype d] (k : d → ℤ)
    (x : EuclideanSpace ℝ d) : ℂ :=
  Complex.exp (multiPhaseCLM k x)

/-- The positive geometric Laplace eigenvalue of a finite-dimensional torus character. -/
noncomputable def multiTorusFrequencySq {d : Type*} [Fintype d] (k : d → ℤ) : ℝ :=
  ∑ i, unitCircleFrequencySq (k i)

theorem multiTorusFrequencySq_nonneg {d : Type*} [Fintype d] (k : d → ℤ) :
    0 ≤ multiTorusFrequencySq k := by
  unfold multiTorusFrequencySq unitCircleFrequencySq
  positivity

/-- A linear spectral weight is absorbed by losing half of the heat time. -/
theorem spectralWeight_mul_exp_neg_le (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) :
    x * Real.exp (-a * x) ≤ (2 / a) * Real.exp (-(a / 2) * x) := by
  let y : ℝ := a * x / 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hle : y ≤ Real.exp y :=
    (by linarith [Real.add_one_le_exp y] : y ≤ Real.exp y)
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-2 * y))
  have hdecay : y * Real.exp (-2 * y) ≤ Real.exp (-y) := by
    calc
      y * Real.exp (-2 * y) ≤ Real.exp y * Real.exp (-2 * y) := hmul
      _ = Real.exp (-y) := by
        rw [← Real.exp_add]
        congr 1
        ring
  calc
    x * Real.exp (-a * x) = (2 / a) * (y * Real.exp (-2 * y)) := by
      dsimp [y]
      rw [show -2 * (a * x / 2) = -a * x by ring]
      field_simp
    _ ≤ (2 / a) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (2 / a) * Real.exp (-(a / 2) * x) := by
      congr 2
      dsimp [y]
      ring

/-- At positive time, the standard geometric heat multiplier belongs to `ℓ²(ℤᵈ)`. -/
theorem multiTorus_torusHeatSymbol_memLp {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t) :
    (fun k => torusHeatSymbol multiTorusFrequencySq t k) ∈
      lp (fun _ : d → ℤ => ℂ) 2 := by
  apply memℓp_gen
  have h := summable_multiTorusGaussian (d := d) (2 * t) (by positivity)
  convert h using 1
  ext k
  simp only [torusHeatSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ENNReal.toReal_ofNat, Real.rpow_two]
  unfold multiTorusFrequencySq
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- One spectral weight preserves `ℓ²` summability of the positive-time geometric
heat multiplier. -/
theorem multiTorus_spectralWeight_torusHeatSymbol_memLp {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t) :
    (fun k => (multiTorusFrequencySq k : ℂ) *
      torusHeatSymbol multiTorusFrequencySq t k) ∈
      lp (fun _ : d → ℤ => ℂ) 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_multiTorusGaussian (d := d) t ht).mul_left ((2 / t) ^ 2))
  have hq := multiTorusFrequencySq_nonneg k
  have hlin := spectralWeight_mul_exp_neg_le t (multiTorusFrequencySq k) ht hq
  have hleft : 0 ≤ multiTorusFrequencySq k *
      Real.exp (-t * multiTorusFrequencySq k) := by positivity
  have hright : 0 ≤ (2 / t) *
      Real.exp (-(t / 2) * multiTorusFrequencySq k) := by positivity
  have hsquare := (sq_le_sq₀ hleft hright).mpr hlin
  simp only [torusHeatSymbol, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hq, abs_of_pos (Real.exp_pos _), ENNReal.toReal_ofNat, Real.rpow_two]
  change (multiTorusFrequencySq k * Real.exp (-t * multiTorusFrequencySq k)) ^ 2 ≤
    (2 / t) ^ 2 * Real.exp (-t * multiTorusFrequencySq k)
  calc
    _ ≤ (2 / t * Real.exp (-(t / 2) * multiTorusFrequencySq k)) ^ 2 := hsquare
    _ = (2 / t) ^ 2 * Real.exp (-t * multiTorusFrequencySq k) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring

theorem multiTorusFrequencySq_eq_standard {d : Type*} [Fintype d] (k : d → ℤ) :
    multiTorusFrequencySq k = 4 * Real.pi ^ 2 * ∑ i, (k i : ℝ) ^ 2 := by
  unfold multiTorusFrequencySq unitCircleFrequencySq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The Euclidean lift is exactly the Mathlib mFourier character. -/
theorem multiTorusMode_eq_mFourier {d : Type*} [Fintype d] (k : d → ℤ)
    (x : EuclideanSpace ℝ d) :
    multiTorusMode k x = UnitAddTorus.mFourier k (fun i => (x i : AddCircle (1 : ℝ))) := by
  unfold multiTorusMode multiPhaseCLM
  change Complex.exp ((2 * Real.pi * Complex.I) *
      ((innerSL ℝ (multiFrequencyVector k)) x : ℂ)) = _
  rw [innerSL_apply_apply]
  rw [show inner ℝ (multiFrequencyVector k) x = ∑ i, (k i : ℝ) * x i by
    simp only [multiFrequencyVector, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    simp
    ring]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [Complex.exp_sum]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simp_rw [fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  ring

theorem iteratedFDeriv_two_cexp_comp_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (x u v : E) :
    iteratedFDeriv ℝ 2 (fun y => Complex.exp (L y)) x ![u, v] =
      Complex.exp (L x) * L u * L v := by
  rw [iteratedFDeriv_two_apply]
  have hfirst : fderiv ℝ (fun y => Complex.exp (L y)) =
      fun y => Complex.exp (L y) • L := by
    funext y
    exact (L.hasFDerivAt.cexp).fderiv
  rw [hfirst]
  have hsecond : HasFDerivAt (fun y => Complex.exp (L y) • L)
      ((Complex.exp (L x) • L).smulRight L) x := by
    exact (L.hasFDerivAt.cexp).smul_const L
  rw [hsecond.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]

theorem laplacian_multiTorusMode {d : Type*} [Fintype d] (k : d → ℤ)
    (x : EuclideanSpace ℝ d) :
    Δ (multiTorusMode k) x = -(multiTorusFrequencySq k : ℂ) * multiTorusMode k x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (multiTorusMode k) (EuclideanSpace.basisFun d ℝ)]
  change (∑ i, iteratedFDeriv ℝ 2
      (fun y : EuclideanSpace ℝ d => Complex.exp (multiPhaseCLM k y)) x
      ![EuclideanSpace.basisFun d ℝ i, EuclideanSpace.basisFun d ℝ i]) =
      -(multiTorusFrequencySq k : ℂ) * Complex.exp (multiPhaseCLM k x)
  simp_rw [iteratedFDeriv_two_cexp_comp_clm (L := multiPhaseCLM k)]
  rw [show (∑ i, Complex.exp (multiPhaseCLM k x) *
      multiPhaseCLM k (EuclideanSpace.basisFun d ℝ i) *
      multiPhaseCLM k (EuclideanSpace.basisFun d ℝ i)) =
      Complex.exp (multiPhaseCLM k x) * ∑ i,
      multiPhaseCLM k (EuclideanSpace.basisFun d ℝ i) *
      multiPhaseCLM k (EuclideanSpace.basisFun d ℝ i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  simp_rw [multiPhaseCLM_apply_basis]
  rw [Finset.mul_sum]
  unfold multiTorusFrequencySq unitCircleFrequencySq
  rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem contDiff_multiTorusMode {d : Type*} [Fintype d] (k : d → ℤ) :
    ContDiff ℝ ⊤ (multiTorusMode k) := by
  unfold multiTorusMode
  exact Complex.contDiff_exp.comp (multiPhaseCLM k).contDiff

/-- The standard heat evolution exp (-t · 4π²|k|²) of a lifted torus mode. -/
noncomputable def multiTorusHeatMode {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) : ℂ :=
  (Real.exp (-t * multiTorusFrequencySq k) : ℂ) * multiTorusMode k x

theorem multiTorusHeatMode_eq_torusHeatSymbol {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    multiTorusHeatMode t k x =
      torusHeatSymbol multiTorusFrequencySq t k * multiTorusMode k x := rfl

theorem hasDerivAt_multiTorusHeatMode_time {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    HasDerivAt (fun s : ℝ => multiTorusHeatMode s k x)
      (-(multiTorusFrequencySq k : ℂ) * multiTorusHeatMode t k x) t := by
  unfold multiTorusHeatMode
  have hlin : HasDerivAt (fun s : ℝ => (-multiTorusFrequencySq k) * s)
      (-multiTorusFrequencySq k) t := hasDerivAt_const_mul (-multiTorusFrequencySq k)
  have h := hlin.exp.ofReal_comp
  convert (h.mul_const (multiTorusMode k x)) using 1
  · ext s
    rw [Complex.ofReal_exp]
    push_cast
    ring
  · rw [Complex.ofReal_mul]
    push_cast
    ring

theorem laplacian_multiTorusHeatMode {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    Δ (multiTorusHeatMode t k) x =
      -(multiTorusFrequencySq k : ℂ) * multiTorusHeatMode t k x := by
  unfold multiTorusHeatMode
  let c : ℂ := Real.exp (-t * multiTorusFrequencySq k)
  change Δ (fun y : EuclideanSpace ℝ d => c * multiTorusMode k y) x = _
  have hfun : (fun y : EuclideanSpace ℝ d => c * multiTorusMode k y) =
      c • multiTorusMode k := by
    funext y
    rfl
  rw [hfun, InnerProductSpace.laplacian_smul c
    ((contDiff_multiTorusMode k).of_le (by simp)).contDiffAt,
    laplacian_multiTorusMode]
  dsimp only [c]
  rw [Complex.ofReal_exp]
  ring

/-- A lifted standard Fourier mode solves ∂ₜu = Δu. -/
theorem multiTorusHeatMode_heat_equation {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    deriv (fun s : ℝ => multiTorusHeatMode s k x) t =
      Δ (multiTorusHeatMode t k) x := by
  rw [(hasDerivAt_multiTorusHeatMode_time t k x).deriv,
    laplacian_multiTorusHeatMode]

theorem contDiff_multiTorusHeatMode {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) :
    ContDiff ℝ ⊤ (multiTorusHeatMode t k) := by
  unfold multiTorusHeatMode
  let c : ℂ := Real.exp (-t * multiTorusFrequencySq k)
  change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ d => c * multiTorusMode k y)
  have hfun : (fun y : EuclideanSpace ℝ d => c * multiTorusMode k y) =
      c • multiTorusMode k := by
    funext y
    rfl
  rw [hfun]
  exact (contDiff_multiTorusMode k).const_smul c

/-- A finite Fourier polynomial on the Euclidean lift, evolved by the standard
spectral heat multiplier. -/
noncomputable def finiteMultiTorusHeatPolynomial {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ d) : ℂ :=
  ∑ k ∈ S, a k * multiTorusHeatMode t k x

theorem finiteMultiTorusHeatPolynomial_termwise_heat_equation {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ d) :
    deriv (fun s : ℝ => finiteMultiTorusHeatPolynomial S a s x) t =
      ∑ k ∈ S, a k * Δ (multiTorusHeatMode t k) x := by
  unfold finiteMultiTorusHeatPolynomial
  have h : HasDerivAt (fun s : ℝ => ∑ k ∈ S, a k * multiTorusHeatMode s k x)
      (∑ k ∈ S, a k * (-(multiTorusFrequencySq k : ℂ) * multiTorusHeatMode t k x)) t := by
    have hfun : (fun s : ℝ => ∑ k ∈ S, a k * multiTorusHeatMode s k x) =
        ∑ k ∈ S, fun s : ℝ => a k * multiTorusHeatMode s k x := by
      funext s
      simp
    rw [hfun]
    refine HasDerivAt.sum (u := S) (A := fun k s => a k * multiTorusHeatMode s k x)
      (A' := fun k => a k * (-(multiTorusFrequencySq k : ℂ) * multiTorusHeatMode t k x)) ?_
    intro k hk
    exact (hasDerivAt_multiTorusHeatMode_time t k x).const_mul (a k)
  rw [h.deriv]
  apply Finset.sum_congr rfl
  intro k hk
  rw [laplacian_multiTorusHeatMode]

theorem laplacian_finiteMultiTorusHeatPolynomial {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ d) :
    Δ (finiteMultiTorusHeatPolynomial S a t) x =
      ∑ k ∈ S, a k * Δ (multiTorusHeatMode t k) x := by
  have hpoly : ∀ R : Finset (d → ℤ),
      ContDiffAt ℝ 2 (finiteMultiTorusHeatPolynomial R a t) x := by
    intro R
    unfold finiteMultiTorusHeatPolynomial
    apply ContDiffAt.sum
    intro k hk
    simpa [smul_eq_mul] using
      ((contDiff_multiTorusHeatMode t k).of_le (by simp)).contDiffAt.const_smul (a k)
  induction S using Finset.induction_on with
  | empty =>
    change Δ (fun _ : EuclideanSpace ℝ d => (0 : ℂ)) x = 0
    simp
  | insert k S hk ih =>
    unfold finiteMultiTorusHeatPolynomial
    simp only [Finset.sum_insert hk]
    change Δ ((fun y : EuclideanSpace ℝ d => a k * multiTorusHeatMode t k y) +
      (fun y : EuclideanSpace ℝ d => ∑ k ∈ S, a k * multiTorusHeatMode t k y)) x =
      a k * Δ (multiTorusHeatMode t k) x + ∑ k ∈ S, a k * Δ (multiTorusHeatMode t k) x
    have hterm : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ d =>
        a k * multiTorusHeatMode t k y) x := by
      simpa [smul_eq_mul] using
        ((contDiff_multiTorusHeatMode t k).of_le (by simp)).contDiffAt.const_smul (a k)
    have hsum : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ d =>
        ∑ k ∈ S, a k * multiTorusHeatMode t k y) x := by
      have heq : (fun y : EuclideanSpace ℝ d =>
          ∑ k ∈ S, a k * multiTorusHeatMode t k y) =
          finiteMultiTorusHeatPolynomial S a t := by
        rfl
      rw [heq]
      exact hpoly S
    have hscalar : Δ (fun y : EuclideanSpace ℝ d =>
        a k * multiTorusHeatMode t k y) x = a k * Δ (multiTorusHeatMode t k) x := by
      rw [show (fun y : EuclideanSpace ℝ d => a k * multiTorusHeatMode t k y) =
          a k • multiTorusHeatMode t k by rfl,
        InnerProductSpace.laplacian_smul (a k)
          ((contDiff_multiTorusHeatMode t k).of_le (by simp)).contDiffAt]
      rfl
    rw [hterm.laplacian_add hsum]
    rw [hscalar]
    have hsumLap : Δ (fun y : EuclideanSpace ℝ d =>
        ∑ k ∈ S, a k * multiTorusHeatMode t k y) x =
        Δ (finiteMultiTorusHeatPolynomial S a t) x := by
      rfl
    rw [hsumLap]
    rw [ih]

theorem finiteMultiTorusHeatPolynomial_heat_equation {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ d) :
    deriv (fun s : ℝ => finiteMultiTorusHeatPolynomial S a s x) t =
      Δ (finiteMultiTorusHeatPolynomial S a t) x := by
  rw [finiteMultiTorusHeatPolynomial_termwise_heat_equation,
    laplacian_finiteMultiTorusHeatPolynomial]

/-- The manuscript's Brownian convention: `P_t = exp (t Δ / 2)`. -/
noncomputable def multiTorusBrownianHeatMode {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) : ℂ :=
  multiTorusHeatMode (t / 2) k x

theorem multiTorusBrownianHeatMode_eq_torusHeatSymbol {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    multiTorusBrownianHeatMode t k x =
      torusHeatSymbol multiTorusFrequencySq (t / 2) k * multiTorusMode k x := rfl

theorem multiTorusBrownianHeatMode_eq_exp_half_symbol {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    multiTorusBrownianHeatMode t k x =
      (Real.exp (-t * multiTorusFrequencySq k / 2) : ℂ) * multiTorusMode k x := by
  unfold multiTorusBrownianHeatMode multiTorusHeatMode
  congr 1
  congr 1
  ring

/-- Correctly rescaled mode equation for the manuscript convention
`P_t = exp (t Δ / 2)`. -/
theorem hasDerivAt_multiTorusBrownianHeatMode_time {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) (x : EuclideanSpace ℝ d) :
    HasDerivAt (fun s : ℝ => multiTorusBrownianHeatMode s k x)
      (Δ (multiTorusHeatMode (t / 2) k) x / 2) t := by
  unfold multiTorusBrownianHeatMode
  have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    simpa [id] using (hasDerivAt_id t).div_const 2
  have h := (hasDerivAt_multiTorusHeatMode_time (t / 2) k x).scomp t
    hhalf
  convert h using 1
  · funext s
    rfl
  · rw [laplacian_multiTorusHeatMode]
    rw [Complex.real_smul]
    norm_num
    ring

/-- Finite Fourier polynomial under the manuscript's Brownian heat convention. -/
noncomputable def finiteMultiTorusBrownianHeatPolynomial {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ d) : ℂ :=
  finiteMultiTorusHeatPolynomial S a (t / 2) x

theorem contDiff_multiTorusBrownianHeatMode {d : Type*} [Fintype d]
    (t : ℝ) (k : d → ℤ) :
    ContDiff ℝ ⊤ (multiTorusBrownianHeatMode t k) := by
  unfold multiTorusBrownianHeatMode
  exact contDiff_multiTorusHeatMode (t / 2) k

theorem contDiff_finiteMultiTorusBrownianHeatPolynomial {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) :
    ContDiff ℝ ⊤ (finiteMultiTorusBrownianHeatPolynomial S a t) := by
  unfold finiteMultiTorusBrownianHeatPolynomial finiteMultiTorusHeatPolynomial
  apply ContDiff.sum
  intro k hk
  simpa [multiTorusBrownianHeatMode, smul_eq_mul] using
    (contDiff_multiTorusBrownianHeatMode t k).const_smul (a k)

theorem hasDerivAt_finiteMultiTorusBrownianHeatPolynomial_time {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ d) :
    HasDerivAt (fun s : ℝ => finiteMultiTorusBrownianHeatPolynomial S a s x)
      (Δ (finiteMultiTorusHeatPolynomial S a (t / 2)) x / 2) t := by
  unfold finiteMultiTorusBrownianHeatPolynomial finiteMultiTorusHeatPolynomial
  have h : HasDerivAt (fun s : ℝ => ∑ k ∈ S,
      a k * multiTorusBrownianHeatMode s k x)
      (∑ k ∈ S, a k * (Δ (multiTorusHeatMode (t / 2) k) x / 2)) t := by
    have hfun : (fun s : ℝ => ∑ k ∈ S, a k * multiTorusBrownianHeatMode s k x) =
        ∑ k ∈ S, fun s : ℝ => a k * multiTorusBrownianHeatMode s k x := by
      funext s
      simp
    rw [hfun]
    refine HasDerivAt.sum (u := S)
      (A := fun k s => a k * multiTorusBrownianHeatMode s k x)
      (A' := fun k => a k * (Δ (multiTorusHeatMode (t / 2) k) x / 2)) ?_
    intro k hk
    exact (hasDerivAt_multiTorusBrownianHeatMode_time t k x).const_mul (a k)
  convert h using 1
  · funext s
    simp [multiTorusBrownianHeatMode]
  · change Δ (finiteMultiTorusHeatPolynomial S a (t / 2)) x / 2 = _
    rw [laplacian_finiteMultiTorusHeatPolynomial]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    ring

/-- A finite Fourier polynomial as an actual element of torus `L²`. -/
noncomputable def finiteMFourierLp {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) :
    MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)) :=
  ∑ k ∈ S, a k • UnitAddTorus.mFourierBasis k

theorem finiteMFourierLp_eq_mFourierLp_sum {d : Type*} [Fintype d]
    (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) :
    finiteMFourierLp S a = ∑ k ∈ S, a k • UnitAddTorus.mFourierLp 2 k := by
  unfold finiteMFourierLp
  rw [UnitAddTorus.coe_mFourierBasis]

theorem unitAddTorusHeat_finiteMFourierLp {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ) (ht : 0 ≤ t) (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) :
    unitAddTorusHeat q hq (t / 2) (by linarith) (finiteMFourierLp S a) =
      ∑ k ∈ S, (torusHeatSymbol q (t / 2) k * a k) • UnitAddTorus.mFourierBasis k := by
  classical
  apply UnitAddTorus.mFourierBasis.repr.injective
  change UnitAddTorus.mFourierBasis.repr
      (unitAddTorusFourierMultiplier (torusHeatSymbol q (t / 2))
        (norm_torusHeatSymbol_le_one q hq (by linarith)) (finiteMFourierLp S a)) =
      UnitAddTorus.mFourierBasis.repr
        (∑ k ∈ S, (torusHeatSymbol q (t / 2) k * a k) • UnitAddTorus.mFourierBasis k)
  unfold unitAddTorusFourierMultiplier
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext
  funext l
  unfold coefficientMultiplier
  have hleft : UnitAddTorus.mFourierBasis.repr (finiteMFourierLp S a) =
      ∑ k ∈ S, a k • UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierBasis k) := by
    unfold finiteMFourierLp
    simp only [map_sum, map_smul]
  have hright : UnitAddTorus.mFourierBasis.repr
      (∑ k ∈ S, (torusHeatSymbol q (t / 2) k * a k) • UnitAddTorus.mFourierBasis k) =
      ∑ k ∈ S, (torusHeatSymbol q (t / 2) k * a k) •
        UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierBasis k) := by
    simp only [map_sum, map_smul]
  rw [hleft, hright]
  simp_rw [HilbertBasis.repr_self]
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_single, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkl : k = l
  · subst k
    simp
  · simp [hkl]

theorem unitAddTorusHeat_finiteMFourierLp_exp_half_symbol {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ) (ht : 0 ≤ t) (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) :
    unitAddTorusHeat q hq (t / 2) (by linarith) (finiteMFourierLp S a) =
      ∑ k ∈ S, ((Real.exp (-t * q k / 2) : ℂ) * a k) • UnitAddTorus.mFourierBasis k := by
  rw [unitAddTorusHeat_finiteMFourierLp q hq t ht S a]
  apply Finset.sum_congr rfl
  intro k hk
  unfold torusHeatSymbol
  congr 2
  congr 1
  ring

theorem unitAddTorusHeat_mFourierLp_sum_exp_half_symbol {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ) (ht : 0 ≤ t) (S : Finset (d → ℤ)) (a : (d → ℤ) → ℂ) :
    unitAddTorusHeat q hq (t / 2) (by linarith)
      (∑ k ∈ S, a k • UnitAddTorus.mFourierLp 2 k) =
      ∑ k ∈ S, ((Real.exp (-t * q k / 2) : ℂ) * a k) • UnitAddTorus.mFourierLp 2 k := by
  rw [← finiteMFourierLp_eq_mFourierLp_sum]
  rw [unitAddTorusHeat_finiteMFourierLp_exp_half_symbol q hq t ht S a]
  rw [UnitAddTorus.coe_mFourierBasis]

/-- The actual Brownian heat operator has the Fourier series obtained by
coefficientwise multiplication with the half-time heat symbol. -/
theorem hasSum_unitAddTorusHeat_fourier_series {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ) (ht : 0 ≤ t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d))) :
    HasSum (fun k =>
      (torusHeatSymbol q (t / 2) k * UnitAddTorus.mFourierBasis.repr f k) •
        UnitAddTorus.mFourierBasis k)
      (unitAddTorusHeat q hq (t / 2) (by linarith) f) := by
  refine HasSum.congr_fun
    (UnitAddTorus.mFourierBasis.hasSum_repr
      (unitAddTorusHeat q hq (t / 2) (by linarith) f)) (fun k => ?_)
  congr 1
  change torusHeatSymbol q (t / 2) k * UnitAddTorus.mFourierBasis.repr f k =
    UnitAddTorus.mFourierBasis.repr
      (unitAddTorusFourierMultiplier (torusHeatSymbol q (t / 2))
        (norm_torusHeatSymbol_le_one q hq (by linarith)) f) k
  rw [mFourierBasis_repr_unitAddTorusFourierMultiplier]

/-- The continuous Fourier-series representative of a heat-evolved `L²` input.
Its identification with the `L²` heat operator requires absolute summability below. -/
noncomputable def unitAddTorusHeatFourierRepresentative {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d))) :
    C(UnitAddTorus d, ℂ) :=
  ∑' k, (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
    UnitAddTorus.mFourier k

theorem summable_unitAddTorusHeatFourierContinuousTerms {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (h : Summable (fun k => torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k)) :
    Summable (fun k =>
      (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
        UnitAddTorus.mFourier k) := by
  refine Summable.of_norm ?_
  simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using h.norm

/-- Cauchy--Schwarz turns square-summability of a Fourier multiplier into absolute
summability after multiplication by the Fourier coefficients of any `L²` input. -/
theorem summable_torusHeatSymbol_mul_mFourierCoeff_of_memLp {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (hw : (fun k => torusHeatSymbol q t k) ∈ lp (fun _ : d → ℤ => ℂ) 2) :
    Summable (fun k =>
      torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) := by
  let w : lp (fun _ : d → ℤ => ℂ) 2 := ⟨fun k => torusHeatSymbol q t k, hw⟩
  have htwo : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    norm_num
    exact Real.HolderConjugate.two_two
  have hcs := lp.summable_mul (p := 2) (q := 2) htwo w
    (UnitAddTorus.mFourierBasis.repr f)
  refine Summable.of_norm ?_
  simpa only [norm_mul] using hcs

/-- Cauchy--Schwarz for an arbitrary square-summable Fourier multiplier. -/
theorem summable_multiplier_mul_mFourierCoeff_of_memLp {d : Type*} [Fintype d]
    (w : (d → ℤ) → ℂ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (hw : w ∈ lp (fun _ : d → ℤ => ℂ) 2) :
    Summable (fun k => w k * UnitAddTorus.mFourierBasis.repr f k) := by
  let wlp : lp (fun _ : d → ℤ => ℂ) 2 := ⟨w, hw⟩
  have htwo : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    norm_num
    exact Real.HolderConjugate.two_two
  have hcs := lp.summable_mul (p := 2) (q := 2) htwo wlp
    (UnitAddTorus.mFourierBasis.repr f)
  refine Summable.of_norm ?_
  simpa only [norm_mul] using hcs

theorem unitAddTorusHeatFourierRepresentative_toLp {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ) (ht : 0 ≤ t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (h : Summable (fun k =>
      torusHeatSymbol q (t / 2) k * UnitAddTorus.mFourierBasis.repr f k)) :
    ContinuousMap.toLp 2 volume ℂ
      (unitAddTorusHeatFourierRepresentative q (t / 2) f) =
      unitAddTorusHeat q hq (t / 2) (by linarith) f := by
  let c : (d → ℤ) → ℂ := fun k =>
    torusHeatSymbol q (t / 2) k * UnitAddTorus.mFourierBasis.repr f k
  have hc : Summable (fun k => c k • UnitAddTorus.mFourier k) :=
    summable_unitAddTorusHeatFourierContinuousTerms q (t / 2) f h
  have hmap := (ContinuousMap.toLp 2 volume ℂ).hasSum hc.hasSum
  have hseries : HasSum (fun k => c k • UnitAddTorus.mFourierBasis k)
      (ContinuousMap.toLp 2 volume ℂ
        (unitAddTorusHeatFourierRepresentative q (t / 2) f)) := by
    change HasSum (fun k => c k • UnitAddTorus.mFourierBasis k)
      (ContinuousMap.toLp 2 volume ℂ (∑' k, c k • UnitAddTorus.mFourier k))
    refine HasSum.congr_fun hmap (fun k => ?_)
    change c k • UnitAddTorus.mFourierBasis k =
      ContinuousMap.toLp 2 volume ℂ (c k • UnitAddTorus.mFourier k)
    rw [map_smul]
    change c k • UnitAddTorus.mFourierBasis k = c k • UnitAddTorus.mFourierLp 2 k
    rw [UnitAddTorus.coe_mFourierBasis]
  exact hseries.unique (hasSum_unitAddTorusHeat_fourier_series q hq t ht f)

/-- An `ℓ²` heat multiplier gives the continuous Fourier representative of the actual
`L²` heat evolution, by Cauchy--Schwarz. -/
theorem unitAddTorusHeatFourierRepresentative_toLp_of_symbol_memLp
    {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ) (ht : 0 ≤ t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (hw : (fun k => torusHeatSymbol q (t / 2) k) ∈ lp (fun _ : d → ℤ => ℂ) 2) :
    ContinuousMap.toLp 2 volume ℂ
      (unitAddTorusHeatFourierRepresentative q (t / 2) f) =
      unitAddTorusHeat q hq (t / 2) (by linarith) f := by
  apply unitAddTorusHeatFourierRepresentative_toLp q hq t ht f
  exact summable_torusHeatSymbol_mul_mFourierCoeff_of_memLp q (t / 2) f hw

theorem hasSum_unitAddTorusHeatFourierRepresentative_apply {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (h : Summable (fun k => torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k))
    (x : UnitAddTorus d) :
    HasSum (fun k =>
      (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
        UnitAddTorus.mFourier k x)
      (unitAddTorusHeatFourierRepresentative q t f x) := by
  unfold unitAddTorusHeatFourierRepresentative
  change HasSum (fun k =>
      (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
        (ContinuousMap.evalCLM ℂ x) (UnitAddTorus.mFourier k))
      ((ContinuousMap.evalCLM ℂ x)
        (∑' k, (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
          UnitAddTorus.mFourier k))
  exact (ContinuousMap.evalCLM ℂ x).hasSum
    (summable_unitAddTorusHeatFourierContinuousTerms q t f h).hasSum

/-- Convergence of the heat Fourier series in the continuous-map norm (hence uniformly). -/
theorem hasSum_unitAddTorusHeatFourierContinuousSeries {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (h : Summable (fun k => torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k)) :
    HasSum (fun k =>
      (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
        UnitAddTorus.mFourier k)
      (unitAddTorusHeatFourierRepresentative q t f) := by
  unfold unitAddTorusHeatFourierRepresentative
  exact (summable_unitAddTorusHeatFourierContinuousTerms q t f h).hasSum

/-- The same `ℓ²` multiplier hypothesis yields pointwise (indeed absolutely and uniformly)
convergent Fourier series for the continuous representative. -/
theorem hasSum_unitAddTorusHeatFourierRepresentative_apply_of_symbol_memLp
    {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (hw : (fun k => torusHeatSymbol q t k) ∈ lp (fun _ : d → ℤ => ℂ) 2)
    (x : UnitAddTorus d) :
    HasSum (fun k =>
      (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
        UnitAddTorus.mFourier k x)
      (unitAddTorusHeatFourierRepresentative q t f x) := by
  apply hasSum_unitAddTorusHeatFourierRepresentative_apply q t f _ x
  exact summable_torusHeatSymbol_mul_mFourierCoeff_of_memLp q t f hw

/-- An `ℓ²` multiplier makes the heat Fourier series uniformly convergent. -/
theorem hasSum_unitAddTorusHeatFourierContinuousSeries_of_symbol_memLp
    {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (t : ℝ)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (hw : (fun k => torusHeatSymbol q t k) ∈ lp (fun _ : d → ℤ => ℂ) 2) :
    HasSum (fun k =>
      (torusHeatSymbol q t k * UnitAddTorus.mFourierBasis.repr f k) •
        UnitAddTorus.mFourier k)
      (unitAddTorusHeatFourierRepresentative q t f) := by
  apply hasSum_unitAddTorusHeatFourierContinuousSeries q t f
  exact summable_torusHeatSymbol_mul_mFourierCoeff_of_memLp q t f hw

/-- At every strictly positive Brownian time, the actual geometric torus heat evolution of
an arbitrary `L²` input has the indicated continuous Fourier representative. -/
theorem unitAddTorusBrownianHeat_geometric_toLp {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d))) :
    ContinuousMap.toLp 2 volume ℂ
      (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (t / 2) f) =
      unitAddTorusHeat multiTorusFrequencySq multiTorusFrequencySq_nonneg
        (t / 2) (by linarith) f := by
  apply unitAddTorusHeatFourierRepresentative_toLp_of_symbol_memLp
    multiTorusFrequencySq multiTorusFrequencySq_nonneg t ht.le f
  apply multiTorus_torusHeatSymbol_memLp
  linarith

/-- The positive-time geometric Brownian heat Fourier series converges in continuous-map
norm, hence uniformly, for every `L²` input. -/
theorem hasSum_unitAddTorusBrownianHeat_geometric_continuousSeries
    {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d))) :
    HasSum (fun k =>
      (torusHeatSymbol multiTorusFrequencySq (t / 2) k *
        UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k)
      (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (t / 2) f) := by
  apply hasSum_unitAddTorusHeatFourierContinuousSeries_of_symbol_memLp
    multiTorusFrequencySq (t / 2) f
  apply multiTorus_torusHeatSymbol_memLp
  linarith

/-- Pointwise form of the uniformly convergent positive-time geometric Brownian heat series. -/
theorem hasSum_unitAddTorusBrownianHeat_geometric_apply
    {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d)))
    (x : UnitAddTorus d) :
    HasSum (fun k =>
      (torusHeatSymbol multiTorusFrequencySq (t / 2) k *
        UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k x)
      (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (t / 2) f x) := by
  apply hasSum_unitAddTorusHeatFourierRepresentative_apply_of_symbol_memLp
    multiTorusFrequencySq (t / 2) f
  apply multiTorus_torusHeatSymbol_memLp
  linarith

/-- The coefficientwise time-derivative series for positive-time geometric Brownian heat
converges in the continuous-map norm.  This is the summability input for termwise time
differentiation. -/
theorem hasSum_unitAddTorusBrownianHeat_geometric_formalTimeDerivativeSeries
    {d : Type*} [Fintype d]
    (t : ℝ) (ht : 0 < t)
    (f : MeasureTheory.Lp ℂ 2 (volume : MeasureTheory.Measure (UnitAddTorus d))) :
    HasSum (fun k =>
      ((-(multiTorusFrequencySq k : ℂ) / 2) *
        torusHeatSymbol multiTorusFrequencySq (t / 2) k *
          UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k)
      (∑' k,
        ((-(multiTorusFrequencySq k : ℂ) / 2) *
          torusHeatSymbol multiTorusFrequencySq (t / 2) k *
            UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k) := by
  let w : (d → ℤ) → ℂ := fun k =>
    (-(multiTorusFrequencySq k : ℂ) / 2) *
      torusHeatSymbol multiTorusFrequencySq (t / 2) k
  have hw : w ∈ lp (fun _ : d → ℤ => ℂ) 2 := by
    change Memℓp w 2
    have hweight := (multiTorus_spectralWeight_torusHeatSymbol_memLp (d := d)
      (t / 2) (by linarith)).const_smul ((-1 : ℂ) / 2)
    convert hweight using 1
    ext k
    simp only [w, Pi.smul_apply, smul_eq_mul]
    ring
  have hcoeff : Summable (fun k => w k * UnitAddTorus.mFourierBasis.repr f k) :=
    summable_multiplier_mul_mFourierCoeff_of_memLp w f hw
  have hcont : Summable (fun k =>
      (w k * UnitAddTorus.mFourierBasis.repr f k) • UnitAddTorus.mFourier k) := by
    refine Summable.of_norm ?_
    simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using hcoeff.norm
  simpa [w] using hcont.hasSum

/-- Exact time derivative of one continuous Fourier term in the Brownian normalization. -/
theorem hasDerivAt_unitAddTorusBrownianHeatFourierTerm
    {d : Type*} [Fintype d]
    (q : (d → ℤ) → ℝ) (k : d → ℤ) (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      (torusHeatSymbol q (s / 2) k * a) • UnitAddTorus.mFourier k)
      (((-(q k : ℂ) / 2) * torusHeatSymbol q (t / 2) k * a) •
        UnitAddTorus.mFourier k) t := by
  have hlin : HasDerivAt (fun s : ℝ => -(s / 2) * q k) (-(q k) / 2) t := by
    convert hasDerivAt_const_mul (-(q k) / 2) using 1
    · funext s
      ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s / 2) * q k))
      (Real.exp (-(t / 2) * q k) * (-(q k) / 2)) t := by
    convert (Real.hasDerivAt_exp (-(t / 2) * q k)).comp t hlin using 1
    funext s
    rfl
  have hsmul := hexp.smul_const (a • UnitAddTorus.mFourier k)
  convert hsmul using 1
  · funext s
    simp only [torusHeatSymbol]
    ext x
    simp [smul_eq_mul, Complex.real_smul]
    ring
  · simp only [torusHeatSymbol]
    ext x
    simp [smul_eq_mul, Complex.real_smul]
    ring

end Codimension
