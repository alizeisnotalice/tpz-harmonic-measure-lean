module

public import Codimension.FisherDensityBounds
public import Codimension.PolynomialGaussianEnvelope
import Mathlib.Tactic

@[expose] public section

/-! Compact-source polynomial bounds for the Gaussian Fisher dissipation. -/

open MeasureTheory Filter Set
open scoped Laplacian Topology

namespace Codimension

set_option maxHeartbeats 750000 in
private theorem exists_gaussianFisher_relative_bounds {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > v/2, ∀ x : Ambient n,
      let ρ := gaussianConvolution μ t
      let A := C * (1 + ‖x‖^2)^6
      ‖fderiv ℝ ρ x‖ ≤ A * ρ x ∧
      ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ A * ρ x ∧
      ‖∫ y, gaussianHeatKernelSpatialTimeDeriv t x y ∂μ‖ ≤ A * ρ x := by
  let K := 1 + R + 2/v
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith only [hR, (by positivity : 0 ≤ 2/v)]
  let C := (2+(n : ℝ)) * K^6
  refine ⟨C, by dsimp [C]; positivity, fun t ht x => ?_⟩
  let d := ‖x‖ + R
  let Q := 1 + ‖x‖^2
  let P := K * Q
  have ht₀ : 0 < t := (half_pos hv).trans ht
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith only [sq_nonneg ‖x‖]
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hK hQ
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hd₀ : 0 ≤ d := add_nonneg (norm_nonneg _) hR
  have hd : d ≤ P := by
    have hx : ‖x‖ ≤ Q := by dsimp [Q]; nlinarith only [sq_nonneg (‖x‖ - 1/2)]
    have hrQ : R ≤ R * Q := le_mul_of_one_le_right hR hQ
    calc
      _ ≤ Q + R * Q := add_le_add hx hrQ
      _ = (1+R) * Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only
        [(by positivity : 0 ≤ 2/v)]) (zero_le_one.trans hQ)
  have hi : t⁻¹ ≤ P := by
    have h := one_div_le_one_div_of_le (half_pos hv) ht.le
    calc
      _ ≤ 2 / v := by rw [← one_div]; convert h using 1; ring
      _ ≤ K := by dsimp [K]; linarith only [hR]
      _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans hK) hQ
  have hi₀ : 0 ≤ t⁻¹ := inv_nonneg.mpr ht₀.le
  have hpw {m : ℕ} (hm : m ≤ 6) : P^m ≤ P^6 := pow_le_pow_right₀ hP hm
  have hscore : d/t ≤ P^2 := by
    rw [div_eq_mul_inv, pow_two]
    exact mul_le_mul hd hi hi₀ hP₀
  have hcoef : C * Q^6 = (2+(n : ℝ))*P^6 := by
    simp only [P, C, mul_pow, mul_assoc]
  have hscore₆ : d/t ≤ C * Q^6 := by
    rw [hcoef]
    exact (hscore.trans (hpw (by decide : 2 ≤ 6))).trans
      (le_mul_of_one_le_left (pow_nonneg hP₀ _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hHess : 1/t + d^2/t^2 ≤ C * Q^6 := by
    have hsq : d^2/t^2 ≤ P^4 := by
      rw [← div_pow, show P^4 = (P^2)^2 by ring]
      exact (sq_le_sq₀ (div_nonneg hd₀ ht₀.le) (sq_nonneg _)).mpr hscore
    have h₁ : 1/t ≤ P^6 := by
      rw [one_div]
      exact hi.trans (by simpa only [pow_one] using hpw (by decide : 1 ≤ 6))
    rw [hcoef]
    calc
      _ ≤ P^6 + P^6 := add_le_add h₁ (hsq.trans (hpw (by decide : 4 ≤ 6)))
      _ = 2*P^6 := (two_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg n)) (pow_nonneg hP₀ _)
  have hM : d/t^2 + (d^3/(2*t^3) + (n : ℝ)*d/(2*t^2)) ≤ C * Q^6 := by
    have h₂ : d/t^2 ≤ P^3 := by
      rw [div_eq_mul_inv, ← inv_pow, show P^3 = P * P^2 by ring]
      exact mul_le_mul hd (pow_le_pow_left₀ hi₀ hi 2) (sq_nonneg _) hP₀
    have h₃ : d^3/t^3 ≤ P^6 := by
      rw [← div_pow, show P^6 = (P^2)^3 by ring]
      exact pow_le_pow_left₀ (div_nonneg hd₀ ht₀.le) hscore 3
    have h₂' := h₂.trans (hpw (by decide : 3 ≤ 6))
    have h₂'' : (n : ℝ) * (d/t^2) ≤ n * P^6 :=
      mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg n)
    have h₄ : (n : ℝ)*d/(2*t^2) = (n : ℝ)*(d/t^2)/2 := by
      calc
        _ = (n : ℝ) * (d/(2*t^2)) := mul_div_assoc _ _ _
        _ = (n : ℝ) * (d/t^2/2) := by rw [div_div, mul_comm (t^2) 2]
        _ = _ := (mul_div_assoc _ _ _).symm
    have h₅ : d^3/(2*t^3) = (d^3/t^3)/2 := by rw [div_div, mul_comm (t^3) 2]
    rw [hcoef, h₄, h₅]
    have h₃' : d^3/t^3/2 ≤ P^6 :=
      (div_le_div_of_nonneg_right h₃ (by norm_num)).trans (div_le_self (pow_nonneg hP₀ _) (by norm_num))
    have h₂''' : (n : ℝ)*(d/t^2)/2 ≤ n * P^6 :=
      (div_le_div_of_nonneg_right h₂'' (by norm_num)).trans
        (div_le_self (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hP₀ _)) (by norm_num))
    calc
      _ ≤ P^6 + (P^6 + (n : ℝ)*P^6) := add_le_add h₂' (add_le_add h₃' h₂''')
      _ = _ := by rw [add_mul, two_mul, add_assoc]
  have hρ := (gaussianConvolution_pos μ hμ ht₀ x).le
  exact ⟨(norm_fderiv_gaussianConvolution_le_score_of_closedBall_compl_eq_zero μ ht₀ hsupp).trans
      (mul_le_mul_of_nonneg_right hscore₆ hρ),
    (norm_fderiv_fderiv_gaussianConvolution_le_hessian_of_closedBall_compl_eq_zero
      μ ht₀ hsupp).trans (mul_le_mul_of_nonneg_right hHess hρ),
    (norm_integral_gaussianHeatKernelSpatialTimeDeriv_le_relative μ ht₀ x hsupp).trans
      (mul_le_mul_of_nonneg_right hM hρ)⟩

set_option maxHeartbeats 750000 in
/-- Spatial integrability of the actual weighted log-Hessian energy. -/
theorem integrable_gaussian_logHessianEnergy_of_compactSource
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    Integrable (fun x => gaussianConvolution μ v x * logHessianEnergy (gaussianConvolution μ v) x) := by
  obtain ⟨C,hC,hrel⟩ := exists_gaussianFisher_relative_bounds μ hμ hv hR hsupp
  let ρ := gaussianConvolution μ v
  let Q (x : Ambient n) := 1 + ‖x‖^2
  let B := (Real.pi * v) ^ (-((n : ℝ)/2)) * Real.exp (R^2/(4*v)) * μ.real univ
  let b := 1 / (16*v)
  have hb : 0 < b := by dsimp [b]; positivity
  have hLc : Continuous (fun x => ρ x * logHessianEnergy ρ x) :=
    (contDiff_two_gaussianConvolution μ hv).continuous.mul
      (continuous_logHessianEnergy (contDiff_two_gaussianConvolution μ hv)
        (gaussianConvolution_pos μ hμ hv))
  refine ((integrable_one_add_sq_pow_mul_exp_neg (n := n) hb 24).const_mul
    (4*(n:ℝ)*(C+1)^4*B)).mono' hLc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hpx := (gaussianConvolution_pos μ hμ hv x).le
  have he : 0 ≤ logHessianEnergy ρ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpx he)]
  obtain ⟨hD,hH,_⟩ := hrel v (by linarith) x
  have hQ : 1 ≤ Q x := by dsimp [Q]; nlinarith only [sq_nonneg ‖x‖]
  let A := (C+1)*(Q x)^6
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hQ)
  have hac : C*(Q x)^6*ρ x ≤ A*ρ x := by
    apply mul_le_mul_of_nonneg_right _ hpx
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (zero_le_one.trans hQ) _)
  have hgauss : ρ x ≤ B * Real.exp (-(2*b) * ‖x‖^2) := by
    rw [show -(2*b) * ‖x‖^2 = -(‖x‖^2/(8*v)) by dsimp [b]; ring]
    exact gaussianConvolution_le_timeWindow_envelope μ hv (by linarith : v/2 ≤ v)
      (by linarith : v ≤ 2*v) hR hsupp
  calc
    _ ≤ (4*(n:ℝ)*A^4)*ρ x :=
      (gaussianFisher_spatial_bounds_of_relative_bounds μ hμ hv x hA
        (hD.trans hac) (hH.trans hac)).2
    _ ≤ (4*(n:ℝ)*A^4)*(B*Real.exp (-(2*b)*‖x‖^2)) := by
      exact mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = _ := by dsimp [A,Q]; ring

set_option maxHeartbeats 1000000 in
/-- For a nonzero finite Gaussian source carried by a closed ball,
the derivative of its Fisher information is minus the integrated
log-Hessian energy at every positive time. -/
theorem hasDerivAt_integratedGaussianFisher_eq_neg_hessianEnergy_of_compactSource
    {n : ℕ} (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    HasDerivAt (fun t => ∫ x : Ambient n, fisherDensity (gaussianConvolution μ t) x)
      (-(∫ x : Ambient n, gaussianConvolution μ v x *
        logHessianEnergy (gaussianConvolution μ v) x)) v := by
  obtain ⟨C, hC, hrel⟩ := exists_gaussianFisher_relative_bounds μ hμ hv hR hsupp
  let ρ := gaussianConvolution μ
  let Q (x : Ambient n) := 1 + ‖x‖^2
  let A (x : Ambient n) := (C+1) * (Q x)^6
  let B := (Real.pi * v) ^ (-((n : ℝ)/2)) * Real.exp (R^2/(4*v)) * μ.real univ
  let b := 1 / (16*v)
  have hQ (x : Ambient n) : 1 ≤ Q x := by dsimp [Q]; nlinarith only [sq_nonneg ‖x‖]
  have hA (x : Ambient n) : 1 ≤ A x :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (hQ x))
  have hb : 0 < b := by dsimp [b]; positivity
  have hB (t : ℝ) (ht : t ∈ Ioo (v/2) (2*v)) (x : Ambient n) :
      ρ t x ≤ B * Real.exp (-(2*b) * ‖x‖^2) := by
    rw [show -(2*b) * ‖x‖^2 = -(‖x‖^2/(8*v)) by dsimp [b]; ring]
    exact gaussianConvolution_le_timeWindow_envelope μ hv ht.1.le ht.2.le hR hsupp
  have hvI : v ∈ Ioo (v/2) (2*v) := ⟨by linarith, by linarith⟩
  have hAB (t : ℝ) (ht : t ∈ Ioo (v/2) (2*v)) (x : Ambient n) :
      ‖fderiv ℝ (ρ t) x‖ ≤ A x * ρ t x ∧
      ‖fderiv ℝ (fderiv ℝ (ρ t)) x‖ ≤ A x * ρ t x ∧
      ‖∫ y, gaussianHeatKernelSpatialTimeDeriv t x y ∂μ‖ ≤ A x * ρ t x := by
    have hp := (gaussianConvolution_pos μ hμ ((half_pos hv).trans ht.1) x).le
    have he : C * (Q x)^6 * ρ t x ≤ A x * ρ t x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (pow_nonneg (zero_le_one.trans (hQ x)) _)) hp
    obtain ⟨h₁, h₂, h₃⟩ := hrel t ht.1 x
    exact ⟨h₁.trans he, h₂.trans he, h₃.trans he⟩
  let E (m : ℕ) (L : ℝ) (x : Ambient n) :=
    (L * (C+1)^m * B) * ((Q x)^(6*m) * Real.exp (-(2*b) * ‖x‖^2))
  have hEi (m : ℕ) (L : ℝ) : Integrable (E m L) :=
    (integrable_one_add_sq_pow_mul_exp_neg (n := n) hb (6*m)).const_mul _
  have hdom (m : ℕ) (L : ℝ) (hL : 0 ≤ L)
      (t : ℝ) (ht : t ∈ Ioo (v/2) (2*v)) (x : Ambient n) :
      (L * (A x)^m) * ρ t x ≤ E m L x := by
    have hN : 0 ≤ L * (A x)^m := mul_nonneg hL (pow_nonneg (zero_le_one.trans (hA x)) _)
    refine (mul_le_mul_of_nonneg_left (hB t ht x) hN).trans_eq ?_
    dsimp only [A, E]
    rw [mul_pow, ← pow_mul]
    ac_rfl
  have hs (x : Ambient n) := by
    obtain ⟨hD, hH, _⟩ := hAB v hvI x
    exact gaussianFisher_spatial_bounds_of_relative_bounds μ hμ hv x (hA x) hD hH
  have hF := contDiff_two_gaussianFisherDensity μ hμ hv hsupp
  have hDc : Continuous (fderiv ℝ (fisherDensity (ρ v))) :=
    (contDiff_one_iff_fderiv.mp (hF.of_le (by norm_num))).2
  have hLc : Continuous (fun x => ρ v x * logHessianEnergy (ρ v) x) :=
    (contDiff_two_gaussianConvolution μ hv).continuous.mul
      (continuous_logHessianEnergy (contDiff_two_gaussianConvolution μ hv)
        (gaussianConvolution_pos μ hμ hv))
  have hGradient : Integrable (fun x => ‖fderiv ℝ (fisherDensity (ρ v)) x‖) := by
    refine (hEi 3 (3*(n : ℝ))).mono' hDc.norm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (hs x).1.trans (hdom 3 _ (by positivity) v hvI x)
  have hEnergy : Integrable (fun x => ρ v x * logHessianEnergy (ρ v) x) := by
    refine (hEi 4 (4*(n : ℝ))).mono' hLc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have he : 0 ≤ logHessianEnergy (ρ v) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianConvolution_pos μ hμ hv x).le he)]
    exact (hs x).2.trans (hdom 4 _ (by positivity) v hvI x)
  refine hasDerivAt_integratedGaussianFisher_eq_neg_hessianEnergy_of_dominated μ hμ hv hR hsupp
    hGradient hEnergy (hEi 3 ((n : ℝ)*(2 + (n : ℝ)))) ?_
  apply ae_of_all
  intro x t ht
  have ht₀ : 0 < t := (half_pos hv).trans ht.1
  obtain ⟨htD, htH, htM⟩ := hAB t ht x
  exact (abs_gaussianFisherDensity_time_rhs_le_of_relative_bounds μ hμ ht₀ x hsupp
    (hA x) htD htH htM).trans (hdom 3 _ (by positivity) t ht x)

end Codimension
