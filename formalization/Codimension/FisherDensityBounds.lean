module

public import Codimension.IntegratedFisher
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section

/-! Relative derivative bounds for quotient densities and their scores. -/

open scoped Laplacian

namespace Codimension

private theorem hasFDerivAt_div_real {n : ℕ} {u ρ : Ambient n → ℝ} {x : Ambient n}
    {Du Dρ : Ambient n →L[ℝ] ℝ} (hu : HasFDerivAt u Du x)
    (hρ : HasFDerivAt ρ Dρ x) (h : ρ x ≠ 0) :
    HasFDerivAt (fun z => u z / ρ z)
      ((ρ x)⁻¹ • Du - (u x / (ρ x)^2) • Dρ) x := by
  have hinv := (hasDerivAt_inv (x := ρ x) h).comp_hasFDerivAt x hρ
  have ht := hu.mul hinv
  change HasFDerivAt (fun z => u z * (ρ z)⁻¹)
    (u x • (-(ρ x ^ 2)⁻¹ • Dρ) + (ρ x)⁻¹ • Du) x at ht
  have hm : u x • (-(ρ x ^ 2)⁻¹ • Dρ) + (ρ x)⁻¹ • Du =
      (ρ x)⁻¹ • Du - (u x / (ρ x)^2) • Dρ := by
    ext y
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hm] at ht
  simpa only [div_eq_mul_inv] using ht

theorem norm_fderiv_div_le_of_relative_bounds {n : ℕ} {u ρ : Ambient n → ℝ}
    {x : Ambient n} {Du Dρ : Ambient n →L[ℝ] ℝ} {S H V : ℝ}
    (hu : HasFDerivAt u Du x) (hρ : HasFDerivAt ρ Dρ x) (hp : 0 < ρ x)
    (hu₀ : |u x| ≤ S * ρ x) (hu₁ : ‖Du‖ ≤ H * ρ x) (hρ₁ : ‖Dρ‖ ≤ V * ρ x) :
    ‖fderiv ℝ (fun z => u z / ρ z) x‖ ≤ H + S * V := by
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu₀) hp
  have hV : 0 ≤ V := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hρ₁) hp
  rw [(hasFDerivAt_div_real hu hρ hp.ne').fderiv]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs ((ρ x)⁻¹), abs_inv, abs_of_pos hp, Real.norm_eq_abs
    (u x / (ρ x)^2), abs_div, abs_pow]
  calc
    _ ≤ (ρ x)⁻¹ * (H * ρ x) + ((S * ρ x) / (ρ x)^2) * (V * ρ x) :=
      add_le_add (mul_le_mul_of_nonneg_left hu₁ (inv_nonneg.mpr hp.le))
        (mul_le_mul (div_le_div_of_nonneg_right hu₀ (sq_nonneg _)) hρ₁
          (norm_nonneg _) (by positivity))
    _ = _ := by field_simp [hp.ne']

theorem norm_fderiv_sq_div_le_of_relative_bounds {n : ℕ} {u ρ : Ambient n → ℝ}
    {x : Ambient n} {Du Dρ : Ambient n →L[ℝ] ℝ} {S H V : ℝ}
    (hu : HasFDerivAt u Du x) (hρ : HasFDerivAt ρ Dρ x) (hp : 0 < ρ x)
    (hu₀ : |u x| ≤ S * ρ x) (hu₁ : ‖Du‖ ≤ H * ρ x) (hρ₁ : ‖Dρ‖ ≤ V * ρ x) :
    ‖fderiv ℝ (fun z => (u z)^2 / ρ z) x‖ ≤ (2 * S * H + S^2 * V) * ρ x := by
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu₀) hp
  have h := hasFDerivAt_div_real (hu.pow 2) hρ hp.ne'
  rw [h.fderiv]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs ((ρ x)⁻¹), abs_inv, abs_of_pos hp,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, nsmul_eq_mul, Real.norm_eq_abs (2 * u x),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs ((u x)^2 / (ρ x)^2),
    abs_div, abs_pow]
  calc
    _ ≤ (ρ x)⁻¹ * ((2 * (S * ρ x)) * (H * ρ x)) +
        ((S * ρ x)^2 / (ρ x)^2) * (V * ρ x) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu₀ (by norm_num)) hu₁
          (norm_nonneg _) (by positivity)
      · exact mul_le_mul
          (div_le_div_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hu₀)
            (sq_nonneg _)) hρ₁ (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hp.ne']

theorem abs_time_deriv_sq_div_le_of_relative_bounds {u ρ : ℝ → ℝ} {v u' ρ' S H V : ℝ}
    (hu : HasDerivAt u u' v) (hρ : HasDerivAt ρ ρ' v) (hp : 0 < ρ v)
    (hu₀ : |u v| ≤ S * ρ v) (hu₁ : |u'| ≤ H * ρ v) (hρ₁ : |ρ'| ≤ V * ρ v) :
    |deriv (fun t => (u t)^2 / ρ t) v| ≤ (2 * S * H + S^2 * V) * ρ v := by
  have hS : 0 ≤ S := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu₀) hp
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu₁) hp
  change |deriv (fun t => (u ^ 2) t / ρ t) v| ≤ _
  rw [((hu.pow 2).fun_div hρ hp.ne').deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, abs_div,
    abs_of_nonneg (sq_nonneg (ρ v))]
  calc
    _ ≤ (|2 * u v * u' * ρ v| + |(u v)^2 * ρ'|) / (ρ v)^2 :=
      div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)
    _ ≤ (2 * (S * ρ v) * (H * ρ v) * ρ v + (S * ρ v)^2 * (V * ρ v)) /
        (ρ v)^2 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hu₀ (by norm_num)) hu₁
          (abs_nonneg _) (by positivity)) hp.le)
        (mul_le_mul ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hu₀) hρ₁
          (abs_nonneg _) (sq_nonneg _))
    _ = _ := by field_simp [hp.ne']

/-- Pointwise relative bounds for Gaussian Fisher gradients and the
log-Hessian energy. The common bound controls the first and second
spatial derivatives divided by the density. -/
theorem gaussianFisher_spatial_bounds_of_relative_bounds {n : ℕ}
    (μ : MeasureTheory.Measure (Ambient n)) [MeasureTheory.IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v : ℝ} (hv : 0 < v) (x : Ambient n) {A : ℝ} (hA : 1 ≤ A)
    (hD : ‖fderiv ℝ (gaussianConvolution μ v) x‖ ≤ A * gaussianConvolution μ v x)
    (hH : ‖fderiv ℝ (fderiv ℝ (gaussianConvolution μ v)) x‖ ≤ A * gaussianConvolution μ v x) :
    ‖fderiv ℝ (fisherDensity (gaussianConvolution μ v)) x‖ ≤
      (3 * (n : ℝ) * A^3) * gaussianConvolution μ v x ∧
    gaussianConvolution μ v x * logHessianEnergy (gaussianConvolution μ v) x ≤
      (4 * (n : ℝ) * A^4) * gaussianConvolution μ v x := by
  let ρ := gaussianConvolution μ v
  let H := fderiv ℝ (fderiv ℝ ρ) x
  let D := fderiv ℝ ρ x
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u (i : Fin n) (z : Ambient n) := fderiv ℝ ρ z (b i)
  let W (i : Fin n) (z : Ambient n) := u i z / ρ z
  let Q (i : Fin n) (z : Ambient n) := (u i z)^2 / ρ z
  have hpos := gaussianConvolution_pos μ hμ hv
  have hp : 0 < ρ x := hpos x
  have hA₀ := zero_le_one.trans hA
  have hρ : HasFDerivAt ρ D x :=
    (hasFDerivAt_gaussianConvolution_of_finite μ hv x).differentiableAt.hasFDerivAt
  have hρ₂ : HasFDerivAt (fderiv ℝ ρ) H x :=
    (hasFDerivAt_fderiv_gaussianConvolution μ hv x).differentiableAt.hasFDerivAt
  let L (i : Fin n) := (ContinuousLinearMap.apply ℝ ℝ (b i)).comp H
  have hU (i : Fin n) : HasFDerivAt (u i) (L i) x :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hρ₂
  have hU₀ (i : Fin n) : |u i x| ≤ A * ρ x := by
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm (b i)).trans (by rw [b.orthonormal.norm_eq_one i, mul_one]; exact hD)
  have hU₁ (i : Fin n) : ‖L i‖ ≤ A * ρ x := by
    apply (ContinuousLinearMap.opNorm_le_bound (L i) (norm_nonneg H) fun z => ?_).trans hH
    change ‖H z (b i)‖ ≤ ‖H‖ * ‖z‖
    exact ((H z).le_opNorm (b i)).trans (by rw [b.orthonormal.norm_eq_one i, mul_one]; exact H.le_opNorm z)
  have hW (i : Fin n) : W i = fun z => fderiv ℝ (fun w => Real.log (ρ w)) z (b i) := by
    funext z
    have hd : HasFDerivAt ρ (fderiv ℝ ρ z) z :=
      (hasFDerivAt_gaussianConvolution_of_finite μ hv z).differentiableAt.hasFDerivAt
    rw [(hd.log (hpos z).ne').fderiv]
    simp only [W, u, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hWb (i : Fin n) : ‖fderiv ℝ (W i) x‖ ≤ 2 * A^2 := by
    have h := norm_fderiv_div_le_of_relative_bounds (hU i) hρ hp (hU₀ i) (hU₁ i) hD
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hA hA₀])
  have hQb (i : Fin n) : ‖fderiv ℝ (Q i) x‖ ≤ (3 * A^3) * ρ x := by
    have h := norm_fderiv_sq_div_le_of_relative_bounds (hU i) hρ hp (hU₀ i) (hU₁ i) hD
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg A)]
  have hQd (i : Fin n) : DifferentiableAt ℝ (Q i) x :=
    (hasFDerivAt_div_real ((hU i).pow 2) hρ hp.ne').differentiableAt
  have hqEq : fisherDensity ρ = fun z => ∑ i, Q i z :=
    funext (fisherDensity_eq_sum ρ)
  constructor
  · rw [hqEq, fderiv_fun_sum fun i _ => hQd i]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, (3 * A^3) * ρ x := Finset.sum_le_sum fun i _ => hQb i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · change ρ x * (∑ i, ‖fderiv ℝ (fun z =>
      fderiv ℝ (fun w => Real.log (ρ w)) z (b i)) x‖^2) ≤ _
    simp_rw [← hW]
    have hq₂ (i : Fin n) : ‖fderiv ℝ (W i) x‖^2 ≤ 4 * A^4 := by
      calc
        _ ≤ (2 * A^2)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hWb i)
        _ = _ := by ring
    calc
      _ ≤ ρ x * ∑ _i : Fin n, 4 * A^4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hq₂ i) hp.le
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Control the time derivative from the first spatial derivative, second
spatial derivative, and mixed time-spatial derivative of the density. -/
theorem abs_gaussianFisherDensity_time_rhs_le_of_relative_bounds {n : ℕ}
    (μ : MeasureTheory.Measure (Ambient n)) [MeasureTheory.IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (x : Ambient n)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0)
    {A : ℝ} (hA : 1 ≤ A)
    (hD : ‖fderiv ℝ (gaussianConvolution μ v) x‖ ≤ A * gaussianConvolution μ v x)
    (hH : ‖fderiv ℝ (fderiv ℝ (gaussianConvolution μ v)) x‖ ≤ A * gaussianConvolution μ v x)
    (hM : ‖∫ y, gaussianHeatKernelSpatialTimeDeriv v x y ∂μ‖ ≤ A * gaussianConvolution μ v x) :
    |Δ (fisherDensity (gaussianConvolution μ v)) x / 2 -
       gaussianConvolution μ v x * logHessianEnergy (gaussianConvolution μ v) x| ≤
        ((n : ℝ) * (2 + (n : ℝ)) * A^3) * gaussianConvolution μ v x := by
  let ρ := gaussianConvolution μ
  let D := fderiv ℝ (ρ v) x
  let M := ∫ y, gaussianHeatKernelSpatialTimeDeriv v x y ∂μ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u (i : Fin n) (t : ℝ) := fderiv ℝ (ρ t) x (b i)
  let Q (i : Fin n) (t : ℝ) := (u i t)^2 / ρ t x
  have hp : 0 < ρ v x := gaussianConvolution_pos μ hμ hv x
  have hA₀ := zero_le_one.trans hA
  have htρ := gaussianConvolution_heat_equation μ hv x
  have htAll := hasDerivAt_fderiv_gaussianConvolution_time_of_closedBall_compl_eq_zero μ hv x hsupp
  have hU (i : Fin n) : HasDerivAt (u i) (M (b i)) v := by
    simpa only [u, ρ, M, ContinuousLinearMap.map_zero, add_zero] using
      htAll.2.clm_apply (hasDerivAt_const (x := v) (c := b i))
  have hU₀ (i : Fin n) : |u i v| ≤ A * ρ v x := by
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm (b i)).trans (by rw [b.orthonormal.norm_eq_one i, mul_one]; exact hD)
  have hU₁ (i : Fin n) : |M (b i)| ≤ A * ρ v x := by
    rw [← Real.norm_eq_abs]
    exact (M.le_opNorm (b i)).trans (by rw [b.orthonormal.norm_eq_one i, mul_one]; exact hM)
  have hρ₁ : |Δ (ρ v) x / 2| ≤ ((n : ℝ) * A) * ρ v x := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ |Δ (ρ v) x| := div_le_self (abs_nonneg _) (by norm_num)
      _ ≤ (n : ℝ) * ‖fderiv ℝ (fderiv ℝ (ρ v)) x‖ :=
        abs_laplacian_le_dim_mul_norm_fderiv_fderiv (ρ v) x
      _ ≤ _ := (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg n)).trans_eq (by ring)
  have hqd (i : Fin n) : DifferentiableAt ℝ (Q i) v :=
    (((hU i).pow 2).fun_div htρ hp.ne').differentiableAt
  have hqb (i : Fin n) : |deriv (Q i) v| ≤ ((2 + (n : ℝ)) * A^3) * ρ v x := by
    have h := abs_time_deriv_sq_div_le_of_relative_bounds
      (hU i) htρ hp (hU₀ i) (hU₁ i) hρ₁
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    nlinarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg A)]
  have hs : (fun t => fisherDensity (ρ t) x) = fun t => ∑ i, Q i t :=
    funext fun t => fisherDensity_eq_sum (ρ t) x
  have ht := gaussianFisherDensity_heat_identity μ hμ hv x hsupp
  have ht' : HasDerivAt (fun t => fisherDensity (ρ t) x)
      (Δ (fisherDensity (ρ v)) x / 2 - ρ v x * logHessianEnergy (ρ v) x) v := ht
  rw [hs] at ht'
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hqd i).hasDerivAt
  rw [ht'.unique he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, ‖deriv (Q i) v‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ((2 + (n : ℝ)) * A^3) * ρ v x :=
      Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact hqb i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Codimension
