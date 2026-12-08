module
public import Codimension.TorusEntropyMass
public import Codimension.TorusEntropyODE
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ComplexConjugate

noncomputable local instance torusEntropyEndpointHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusEntropyEndpointHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Integrate the entropy differential inequality by comparing primitives.
This does not impose spurious continuity assumptions on the entropy derivatives. -/
theorem entropy_primitive_bound {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (P H E : ℝ → ℝ) (hP : ContinuousOn P (Ioi 0))
    (hPi : IntegrableOn P (Ioi 0))
    (hH : ∀ t > 0, DifferentiableAt ℝ H t)
    (hE : ∀ t > 0, DifferentiableAt ℝ E t)
    (hineq : ∀ t > 0, α*P t + deriv E t ≤ -deriv H t) :
    α*(∫ t in a..b, P t) ≤ H a-H b+(E a-E b) := by
  let K (t : ℝ) := α*(∫ s in a..t, P s)+H t+E t
  have hk (t : ℝ) (ht : 0 < t) :
      HasDerivAt K (α*P t+deriv H t+deriv E t) t := by
    have hPcont : ContinuousAt P t := (hP t ht).continuousAt (Ioi_mem_nhds ht)
    have hPint : IntervalIntegrable P volume a t := by
      rw [intervalIntegrable_iff]
      apply hPi.mono_set
      intro x hx
      exact (lt_min ha ht).trans_le hx.1.le
    exact (((intervalIntegral.integral_hasDerivAt_right hPint
      (hP.stronglyMeasurableAtFilter isOpen_Ioi t ht) hPcont).const_mul α).add (hH t ht).hasDerivAt).add
      (hE t ht).hasDerivAt
  have hm : AntitoneOn K (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun t ht => (hk t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hk t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : 0 < t := interior_subset ht
        rw [(hk t ht').deriv]
        linarith [hineq t ht'])
  have hh := hm ha (ha.trans_le hab) hab
  dsimp only [K] at hh
  simp only [intervalIntegral.integral_same,mul_zero,zero_add] at hh
  linarith

/-- The dyadic-style positive compact exhaustion also handles signed
integrable functions: no monotonicity of the integrand is needed. -/
theorem tendsto_positive_time_exhaustion (P : ℝ → ℝ) (hP : IntegrableOn P (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ t in (1/((n:ℝ)+1))..((n:ℝ)+1), P t)
      atTop (𝓝 (∫ t in Ioi 0, P t)) := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  let b (n : ℕ) := (n:ℝ)+1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hb (n : ℕ) : 1 ≤ b n := by dsimp [b]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hab (n : ℕ) : a n ≤ b n := by
    have hle : a n ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le (hb n))).mpr (by simpa [a,b] using hb n)
    exact hle.trans (hb n)
  let S (n : ℕ) := Ioc (a n) (b n)
  have hmon : Monotone S := by
    intro m n hmn x hx
    have hbm : b m ≤ b n := by dsimp [b]; exact add_le_add (Nat.cast_le.mpr hmn) le_rfl
    have ham : a n ≤ a m := one_div_le_one_div_of_le (zero_lt_one.trans_le (hb m)) hbm
    exact ⟨ham.trans_lt hx.1,hx.2.trans hbm⟩
  have hU : (⋃ n, S n) = Ioi 0 := by
    ext x
    simp only [mem_iUnion,mem_Ioi]
    constructor
    · rintro ⟨n,hn⟩
      exact (ha n).trans hn.1
    · intro hx
      have h₀ : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N,hN⟩ := exists_nat_ge x
      obtain ⟨n,hn₁,hn₂⟩ := ((h₀.eventually (Iio_mem_nhds hx)).and (eventually_ge_atTop N)).exists
      have hn₃ : (N : ℝ) ≤ n := Nat.cast_le.mpr hn₂
      exact ⟨n,hn₁,by dsimp [b]; linarith⟩
  have hP' : IntegrableOn P (⋃ n, S n) := by rwa [hU]
  have h := tendsto_setIntegral_of_monotone (s := S) (fun _ => measurableSet_Ioc) hmon hP'
  rw [hU] at h
  simpa only [intervalIntegral.integral_of_le (hab _),S,a,b] using h

/-- Uniform Gaussian cutoff on each positive-time neighborhood. -/
theorem continuousOn_spectral_time_pairing {ι : Type*} [Countable ι]
    (q : ι → ℝ) (a : ι → ℂ) (b : ι → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hb : ∀ k, 0 ≤ b k) (hbs : Summable b)
    (hab : ∀ k, ‖a k‖ ≤ q k * b k) :
    ContinuousOn (fun t : ℝ => ∑' k, (Real.exp (-t*q k):ℂ)*a k) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  let r := t/2
  have hr : 0 < r := half_pos ht'
  have hc : ContinuousOn (fun t : ℝ => ∑' k, (Real.exp (-t*q k):ℂ)*a k) (Ici r) := by
    apply continuousOn_tsum (u := fun k => (2/r)*b k)
    · intro k
      fun_prop
    · exact hbs.mul_left _
    · intro k s hs
      have hs' : r ≤ s := hs
      have h₁ : Real.exp (-s*q k) ≤ Real.exp (-r*q k) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (hq k)]
      have h₂ := spectralWeight_mul_exp_neg_le r (q k) hr (hq k)
      have h₃ : Real.exp (-(r/2)*q k) ≤ 1 := Real.exp_le_one_iff.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq k))
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ Real.exp (-r*q k) * (q k*b k) :=
          mul_le_mul h₁ (hab k) (norm_nonneg _) (Real.exp_nonneg _)
        _ = (q k*Real.exp (-r*q k))*b k := by ring
        _ ≤ (2/r)*b k := mul_le_mul_of_nonneg_right
          (h₂.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (mul_one _))) (hb k)
  have hrt : r < t := by dsimp [r]; linarith
  exact ((hc t hrt.le).continuousAt (mem_of_superset (Ioi_mem_nhds hrt)
    (fun _ h => le_of_lt h))).continuousWithinAt

/-- Nonnegativity of entropy and oscillation of the second potential
avoid any unneeded convergence assumptions at the infinite endpoint. -/
theorem entropy_total_bound_from_right_limit {α H₀ lo hi : ℝ}
    (P H E : ℝ → ℝ) (hP : ContinuousOn P (Ioi 0))
    (hPi : IntegrableOn P (Ioi 0))
    (hH : ∀ t > 0, DifferentiableAt ℝ H t) (hE : ∀ t > 0, DifferentiableAt ℝ E t)
    (hineq : ∀ t > 0, α*P t + deriv E t ≤ -deriv H t)
    (hnonneg : ∀ t > 0, 0 ≤ H t) (hbounded : ∀ t > 0, E t ∈ Icc lo hi)
    (hzero : Tendsto H (𝓝[>] 0) (𝓝 H₀)) :
    α*(∫ t in Ioi 0, P t) ≤ H₀+(hi-lo) := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  let b (n : ℕ) := (n:ℝ)+1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hb (n : ℕ) : 1 ≤ b n := by dsimp [b]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hab (n : ℕ) : a n ≤ b n := by
    have hle : a n ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le (hb n))).mpr (by simp [a,b])
    exact hle.trans (hb n)
  have h₀ : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall ha⟩
  have h₁ := (tendsto_positive_time_exhaustion P hPi).const_mul α
  have h₂ := (hzero.comp h₀).add_const (hi-lo)
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro n
  have hbd := entropy_primitive_bound (ha n) (hab n) P H E hP hPi hH hE hineq
  have hlower := (hbounded (b n) (zero_lt_one.trans_le (hb n))).1
  have hupper := (hbounded (a n) (ha n)).2
  have hpos := hnonneg (b n) (zero_lt_one.trans_le (hb n))
  change α*(∫ t in (a n)..(b n), P t) ≤ H (a n)+(hi-lo)
  linarith only [hbd,hlower,hupper,hpos]

theorem continuousOn_torusFourierPairingKernel {d : Type*} [Fintype d]
    (i j : d) (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    ContinuousOn (torusFourierPairingKernel i j f g) (Ioi 0) := by
  let a (k : d → ℤ) := ((torusRealFrequency k i * torusRealFrequency k j : ℝ):ℂ) *
    (conj (UnitAddTorus.mFourierCoeff f k)*UnitAddTorus.mFourierCoeff g k)
  let b (k : d → ℤ) := ‖UnitAddTorus.mFourierCoeff f k‖ * ‖UnitAddTorus.mFourierCoeff g k‖
  have hb (k : d → ℤ) : 0 ≤ b k := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbound (k : d → ℤ) : ‖a k‖ ≤ multiTorusFrequencySq k * b k := by
    simp only [a,b,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    gcongr
    simpa only [abs_mul] using abs_torusRealFrequency_mul_le k i j
  have he : torusFourierPairingKernel i j f g =
      fun t => ∑' k, (Real.exp (-t*multiTorusFrequencySq k):ℂ) * a k := by
    funext t
    unfold torusFourierPairingKernel
    simp only [a,mul_assoc]
  rw [he]
  exact continuousOn_spectral_time_pairing _ a b multiTorusFrequencySq_nonneg hb
    (summable_fourier_norm_mul f g) hbound

theorem continuousOn_torus_actual_matrix_gradient_pair
    (f : UnitAddTorus (Fin 3) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hBf : ∀ x, ‖f x‖ ≤ Bf)
    (M : UnitAddTorus (Fin 3) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm) (ell : ℝ) :
    let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
    let U := torusHeatFloorLift M hm Bm hb ell
    let P (t : ℝ) := ∫ x, eulerianPairing
      (fun i => fderiv ℝ (U t) (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i))
      (fun j => cubeCoordDeriv (fun z => (unitTorusHeatLift t F₀ z).re) j x)
        ∂unitCubeMeasure (Fin 3)
    ContinuousOn P (Ioi 0) := by
  dsimp only
  let F₀ := (memLp_bounded_real_to_complex f hf Bf hBf).toLp (fun y => (f y : ℂ))
  let G₀ := fun i j => (memLp_bounded_real_to_complex _ (hm i j) Bm
    (fun y => hb y i j)).toLp (fun y => (M y i j : ℂ))
  have hh : ContinuousOn (fun t => ell * ∑ j, ∑ i,
    (torusFourierPairingKernel i j F₀ (G₀ i j) t).re) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun i _ => Complex.continuous_re.comp_continuousOn
        (continuousOn_torusFourierPairingKernel i j F₀ (G₀ i j)))
  exact hh.congr fun t ht => torus_actual_matrix_gradient_pair_at_time ht f hf Bf hBf M hm Bm hb ell

end Codimension
