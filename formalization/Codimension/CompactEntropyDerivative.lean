module

public import Codimension.EntropyDominatedDerivative
public import Codimension.FisherDissipationPointwise
public import Codimension.CompactGaussianScore
public import Codimension.TimeWindowEnvelope
public import Codimension.GaussianPolynomialAbsorption
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

@[expose] public section

/-! Differentiating the integrated entropy of a compact Gaussian source. -/

open MeasureTheory Set Filter
open scoped ENNReal Laplacian Topology

namespace Codimension

private theorem laplacian_eq_trace_fderiv {n : ℕ} (f : Ambient n → ℝ) (x : Ambient n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  change Δ f x = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rfl

theorem abs_laplacian_le_dim_mul_norm_fderiv_fderiv {n : ℕ}
    (f : Ambient n → ℝ) (x : Ambient n) :
    |Δ f x| ≤ (n : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let H := fderiv ℝ (fderiv ℝ f) x
  rw [laplacian_eq_trace_fderiv]
  change |∑ i : Fin n, H (b i) (b i)| ≤ (n : ℝ) * ‖H‖
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin n) : ‖H (b i) (b i)‖ ≤ ‖H‖ := by
    have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    exact ((H (b i)).le_opNorm _).trans <| by
      rw [hb, mul_one]
      simpa only [hb, mul_one] using H.le_opNorm (b i)
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [nsmul_eq_mul])

set_option synthInstance.maxHeartbeats 100000 in
private theorem continuous_fderiv_fderiv_gaussianConvolution {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) :
    Continuous (fderiv ℝ (fderiv ℝ (gaussianConvolution μ v))) := by
  have heq : fderiv ℝ (fderiv ℝ (gaussianConvolution μ v)) =
      fun x => ∫ y, gaussianHeatKernelHessian v (x - y) ∂μ :=
    funext fun x => (hasFDerivAt_fderiv_gaussianConvolution μ hv x).fderiv
  rw [heq, continuous_iff_continuousAt]
  intro x
  let C := (2 * Real.pi * v) ^ (-((n : ℝ) / 2)) * (3 / v)
  refine continuousAt_of_dominated (bound := fun _ => C)
    (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    (integrable_const C) (ae_of_all _ fun y => ?_)
  · exact ((continuous_gaussianHeatKernelHessian v).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun y => norm_gaussianHeatKernelHessian_le hv (z - y))
  · exact ((continuous_gaussianHeatKernelHessian v).comp
      (continuous_id.sub continuous_const)).continuousAt

theorem contDiff_two_gaussianConvolution {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) :
    ContDiff ℝ 2 (gaussianConvolution μ v) := by
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨fun x => (hasFDerivAt_gaussianConvolution_of_finite μ hv x).differentiableAt,
    (by simp), contDiff_one_iff_fderiv.mpr ⟨?_, continuous_fderiv_fderiv_gaussianConvolution μ hv⟩⟩
  exact fun x => (hasFDerivAt_fderiv_gaussianConvolution μ hv x).differentiableAt

private theorem continuous_laplacian_gaussianConvolution {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) :
    Continuous (Δ (gaussianConvolution μ v)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hH := continuous_fderiv_fderiv_gaussianConvolution μ hv
  have heq : (Δ (gaussianConvolution μ v)) =
      fun x => ∑ i : Fin n, fderiv ℝ (fderiv ℝ (gaussianConvolution μ v)) x (b i) (b i) :=
    funext (laplacian_eq_trace_fderiv (gaussianConvolution μ v))
  rw [heq]
  exact continuous_finsetSum _ fun i _ => (hH.clm_apply continuous_const).clm_apply continuous_const

set_option maxHeartbeats 900000 in
/-- Integrability of the entropy density, its gradient, and the Fisher
density, together with dominated differentiation of the entropy integral. -/
theorem gaussianEntropy_integrability_and_derivative_of_compactSource {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    (Integrable (gaussianConvolution μ v) ∧
      Integrable (fun x => ‖fderiv ℝ (gaussianConvolution μ v) x‖) ∧
      Integrable (Δ (gaussianConvolution μ v))) ∧
    Integrable (fun x : Ambient n =>
      gaussianConvolution μ v x * Real.log (gaussianConvolution μ v x)) ∧
    Integrable (fun x : Ambient n => ‖fderiv ℝ (fun z =>
      gaussianConvolution μ v z * Real.log (gaussianConvolution μ v z)) x‖) ∧
    Integrable (fun x : Ambient n =>
      ‖gradient (gaussianConvolution μ v) x‖ ^ 2 / gaussianConvolution μ v x) ∧
    (Integrable (fun x : Ambient n =>
      ((Δ (gaussianConvolution μ v)) x / 2) * (Real.log (gaussianConvolution μ v x) + 1)) ∧
      HasDerivAt (fun t => ∫ x : Ambient n, gaussianConvolution μ t x *
        Real.log (gaussianConvolution μ t x))
      (∫ x : Ambient n, ((Δ (gaussianConvolution μ v)) x / 2) *
        (Real.log (gaussianConvolution μ v x) + 1)) v) := by
  let ρ := gaussianConvolution μ
  let W := Icc (v / 2) (2 * v)
  let c (t : ℝ) := (2 * Real.pi * t) ^ (-((n : ℝ) / 2)) * μ.real univ
  have hvW : v ∈ W := ⟨by linarith, by linarith⟩
  have hmass : 0 < μ.real univ := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (fun h => hμ (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top μ _)
  have hcpos (t : ℝ) (ht : t ∈ W) : 0 < c t := by
    have ht' : 0 < t := (half_pos hv).trans_le ht.1
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hmass
  have hc : ContinuousOn c W := by
    have hbase : Continuous (fun t : ℝ => 2 * Real.pi * t) := by fun_prop
    exact ((hbase.continuousOn : ContinuousOn _ W).rpow_const (fun t ht => Or.inl
      (ne_of_gt (mul_pos (by positivity) ((half_pos hv).trans_le ht.1))))).mul continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.log (fun t ht => (hcpos t ht).ne'))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM v hvW)
  let A : ℝ := 2 * (1 + R ^ 2)
  let L : ℝ := M + 1 + A / v
  let H : ℝ := 2 / v + 4 * A / v ^ 2
  let B : ℝ := (Real.pi * v) ^ (-((n : ℝ) / 2)) * Real.exp (R ^ 2 / (4 * v)) * μ.real univ
  let b : ℝ := 1 / (16 * v)
  have hb : 0 < b := by dsimp [b]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsquare (x : Ambient n) : (‖x‖ + R) ^ 2 ≤ A * (1 + ‖x‖ ^ 2) := by
    dsimp [A]
    nlinarith [sq_nonneg (‖x‖ - R), mul_nonneg (sq_nonneg R) (sq_nonneg ‖x‖)]
  have hlog (t : ℝ) (ht : t ∈ W) (x : Ambient n) :
      |Real.log (ρ t x)| + 1 ≤ L * (1 + ‖x‖ ^ 2) := by
    have ht₀ : 0 < t := (half_pos hv).trans_le ht.1
    have hlog := gaussianConvolution_abs_log_le_of_closedBall_compl_eq_zero μ hμ ht₀
      (x := x) hsupp
    have h1 : |Real.log (c t)| ≤ M := by simpa only [Real.norm_eq_abs] using hM t ht
    have h2 : (‖x‖ + R) ^ 2 / 2 / t ≤ A * (1 + ‖x‖ ^ 2) / v := by
      rw [div_div]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < v)
        (by linarith [ht.1])).trans (div_le_div_of_nonneg_right (hsquare x) hv.le)
    change |Real.log (ρ t x)| ≤ |Real.log (c t)| + (‖x‖ + R) ^ 2 / 2 / t at hlog
    calc
      _ ≤ M + A * (1 + ‖x‖ ^ 2) / v + 1 := by linarith
      _ ≤ _ := by
        dsimp [L]
        calc
          _ ≤ (M + 1) * (1 + ‖x‖ ^ 2) + A * (1 + ‖x‖ ^ 2) / v := by
            linarith only [mul_nonneg (add_nonneg hM₀ zero_le_one) (sq_nonneg ‖x‖)]
          _ = _ := by ring
  have hessian (t : ℝ) (ht : t ∈ W) (x : Ambient n) :
      ‖fderiv ℝ (fderiv ℝ (ρ t)) x‖ ≤ H * (1 + ‖x‖ ^ 2) * ρ t x := by
    have ht₀ : 0 < t := (half_pos hv).trans_le ht.1
    have h1 : 1 / t ≤ 2 / v := by
      have h := one_div_le_one_div_of_le (half_pos hv) ht.1
      convert h using 1
      ring
    have h2 : (‖x‖ + R) ^ 2 / t ^ 2 ≤ 4 * (A * (1 + ‖x‖ ^ 2)) / v ^ 2 := by
      have hh : (v / 2) ^ 2 ≤ t ^ 2 := (sq_le_sq₀ (half_pos hv).le ht₀.le).mpr ht.1
      calc
        _ ≤ (‖x‖ + R) ^ 2 / (v / 2) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hh
        _ ≤ (A * (1 + ‖x‖ ^ 2)) / (v / 2) ^ 2 :=
          div_le_div_of_nonneg_right (hsquare x) (sq_nonneg _)
        _ = _ := by ring
    apply (norm_fderiv_fderiv_gaussianConvolution_le_hessian_of_closedBall_compl_eq_zero
      μ ht₀ hsupp).trans
    apply mul_le_mul_of_nonneg_right _ (gaussianConvolution_pos μ hμ ht₀ x).le
    calc
      _ ≤ 2 / v + 4 * (A * (1 + ‖x‖ ^ 2)) / v ^ 2 := add_le_add h1 h2
      _ ≤ _ := by
        dsimp [H]
        have hsmall : (2 : ℝ) / v ≤ (2 / v) * (1 + ‖x‖ ^ 2) :=
          le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖x‖])
        calc
          _ ≤ (2 / v) * (1 + ‖x‖ ^ 2) + 4 * (A * (1 + ‖x‖ ^ 2)) / v ^ 2 :=
            add_le_add hsmall le_rfl
          _ = _ := by ring
  have hgauss (t : ℝ) (ht : t ∈ W) (x : Ambient n) :
      ρ t x ≤ B * Real.exp (-(2 * b) * ‖x‖ ^ 2) := by
    have he : -(2 * b) * ‖x‖ ^ 2 = -(‖x‖ ^ 2 / (8 * v)) := by dsimp [b]; ring
    rw [he]
    exact gaussianConvolution_le_timeWindow_envelope μ hv ht.1 ht.2 hR hsupp
  have hρpos (t : ℝ) (ht : t ∈ W) (x : Ambient n) : 0 ≤ ρ t x :=
    (gaussianConvolution_pos μ hμ ((half_pos hv).trans_le ht.1) x).le
  have hpol (t : ℝ) (ht : t ∈ W) (x : Ambient n) :
      (1 + ‖x‖ ^ 2) ^ 2 * ρ t x ≤
        (2 * B * (1 + 4 / b ^ 2)) * Real.exp (-b * ‖x‖ ^ 2) := by
    have hpoly : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
      nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
    calc
      _ ≤ (2 * (1 + ‖x‖ ^ 4)) * (B * Real.exp (-(2 * b) * ‖x‖ ^ 2)) :=
        mul_le_mul hpoly (hgauss t ht x) (hρpos t ht x) (by positivity)
      _ = (2 * B) * ((1 + ‖x‖ ^ 4) * Real.exp (-(2 * b) * ‖x‖ ^ 2)) := by ring
      _ ≤ (2 * B) * ((1 + 4 / b ^ 2) * Real.exp (-b * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [neg_mul] using
            (one_add_rpow_four_mul_exp_neg_two_mul_sq_le (r := ‖x‖) hb)) (by positivity)
      _ = _ := by ring
  have hmeas (t : ℝ) (ht : 0 < t) :
      AEStronglyMeasurable (fun x : Ambient n => ρ t x * Real.log (ρ t x)) := by
    have hcont : Continuous (ρ t) := continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_gaussianConvolution_of_finite μ ht x).continuousAt
    exact (hcont.measurable.mul (Real.measurable_log.comp hcont.measurable)).aestronglyMeasurable
  have hhint : Integrable (fun x : Ambient n => ρ v x * Real.log (ρ v x)) := by
    refine ((integrable_exp_neg_mul_norm_sq (n := n) hb).const_mul
      (L * (2 * B * (1 + 4 / b ^ 2)))).mono' (hmeas v hv) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρpos v hvW x)]
    calc
      _ ≤ ρ v x * (L * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (hlog v hvW x))
          (hρpos v hvW x)
      _ ≤ ρ v x * (L * (1 + ‖x‖ ^ 2) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]) hL) (hρpos v hvW x)
      _ = L * ((1 + ‖x‖ ^ 2) ^ 2 * ρ v x) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpol v hvW x) hL
  have hcont : Continuous (ρ v) := continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_gaussianConvolution_of_finite μ hv x).continuousAt
  have hDρ : Continuous (fderiv ℝ (ρ v)) := continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_fderiv_gaussianConvolution μ hv x).continuousAt
  let S := (1 + R) / v
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hscore (x : Ambient n) :
      ‖fderiv ℝ (ρ v) x‖ ≤ S * (1 + ‖x‖ ^ 2) * ρ v x := by
    have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1/2)]
    have hr : ‖x‖ + R ≤ (1 + R) * (1 + ‖x‖ ^ 2) := by
      nlinarith only [hx, mul_nonneg hR (sq_nonneg ‖x‖)]
    apply (norm_fderiv_gaussianConvolution_le_score_of_closedBall_compl_eq_zero μ hv hsupp).trans
    apply mul_le_mul_of_nonneg_right _ (hρpos v hvW x)
    exact (div_le_div_of_nonneg_right hr hv.le).trans_eq (by dsimp [S]; ring)
  let E (x : Ambient n) := (2 * B * (1 + 4 / b ^ 2)) * Real.exp (-b * ‖x‖ ^ 2)
  have hE : Integrable E :=
    (integrable_exp_neg_mul_norm_sq (n := n) hb).const_mul _
  have hpol₁ (x : Ambient n) : (1 + ‖x‖ ^ 2) * ρ v x ≤ E x :=
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)])
      (hρpos v hvW x)).trans (hpol v hvW x)
  have hρint : Integrable (ρ v) := by
    refine hE.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hρpos v hvW x)]
    exact (le_mul_of_one_le_left (hρpos v hvW x) (by nlinarith [sq_nonneg ‖x‖])).trans
      (hpol₁ x)
  have hDint : Integrable (fun x => ‖fderiv ℝ (ρ v) x‖) := by
    refine (hE.const_mul S).mono' hDρ.norm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (hscore x).trans ((mul_assoc _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (hpol₁ x) hS))
  have hLapint : Integrable (Δ (ρ v)) := by
    refine (hE.const_mul ((n : ℝ) * H)).mono'
      (continuous_laplacian_gaussianConvolution μ hv).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (n : ℝ) * ‖fderiv ℝ (fderiv ℝ (ρ v)) x‖ :=
        abs_laplacian_le_dim_mul_norm_fderiv_fderiv (ρ v) x
      _ ≤ (n : ℝ) * (H * (1 + ‖x‖ ^ 2) * ρ v x) :=
        mul_le_mul_of_nonneg_left (hessian v hvW x) (Nat.cast_nonneg _)
      _ = ((n : ℝ) * H) * ((1 + ‖x‖ ^ 2) * ρ v x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpol₁ x) (by positivity)
  have hnormG (x : Ambient n) : ‖gradient (ρ v) x‖ = ‖fderiv ℝ (ρ v) x‖ := by
    rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Ambient n)).norm_map]
  have hFisher : Integrable (fun x => ‖gradient (ρ v) x‖ ^ 2 / ρ v x) := by
    simp_rw [hnormG]
    refine ((integrable_exp_neg_mul_norm_sq (n := n) hb).const_mul
      (S ^ 2 * (2 * B * (1 + 4 / b ^ 2)))).mono'
      ((hDρ.norm.measurable.pow_const _).div hcont.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hpos := gaussianConvolution_pos μ hμ hv x
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
    calc
      _ ≤ (S * (1 + ‖x‖ ^ 2) * ρ v x)^2 / ρ v x :=
        div_le_div_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hscore x)) hpos.le
      _ = S ^ 2 * ((1 + ‖x‖ ^ 2) ^ 2 * ρ v x) := by field_simp [hpos.ne']
      _ ≤ S ^ 2 * ((2 * B * (1 + 4 / b ^ 2)) * Real.exp (-b * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hpol v hvW x) (sq_nonneg _)
      _ = _ := by ring
  have hgradFormula (x : Ambient n) :
      fderiv ℝ (fun z => ρ v z * Real.log (ρ v z)) x =
        (Real.log (ρ v x) + 1) • fderiv ℝ (ρ v) x := by
    have hd := (hasFDerivAt_gaussianConvolution_of_finite μ hv x).differentiableAt.hasFDerivAt
    have hp := (gaussianConvolution_pos μ hμ hv x).ne'
    have he := (hd.mul (hd.log hp)).fderiv
    change fderiv ℝ (gaussianConvolution μ v * fun z => Real.log (gaussianConvolution μ v z)) x =
      (Real.log (ρ v x) + 1) • fderiv ℝ (ρ v) x
    rw [he]
    ext y
    simp only [add_apply, smul_apply, smul_eq_mul]
    field_simp [hp]
    ring
  have hgradEntropy :
      Integrable (fun x => ‖fderiv ℝ (fun z => ρ v z * Real.log (ρ v z)) x‖) := by
    simp_rw [hgradFormula]
    have hmeas' : AEStronglyMeasurable (fun x : Ambient n =>
        ‖(Real.log (ρ v x) + 1) • fderiv ℝ (ρ v) x‖) volume :=
      (((Real.measurable_log.comp hcont.measurable).add
        (measurable_const (a := (1 : ℝ)))).smul hDρ.measurable).norm.aestronglyMeasurable
    refine ((integrable_exp_neg_mul_norm_sq (n := n) hb).const_mul
      ((L * S) * (2 * B * (1 + 4 / b ^ 2)))).mono' hmeas' (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (L * (1 + ‖x‖ ^ 2)) * (S * (1 + ‖x‖ ^ 2) * ρ v x) :=
        mul_le_mul ((abs_add_le _ _).trans (by simpa using hlog v hvW x))
          (hscore x) (norm_nonneg _) (by positivity)
      _ = (L * S) * ((1 + ‖x‖ ^ 2) ^ 2 * ρ v x) := by ring
      _ ≤ (L * S) * ((2 * B * (1 + 4 / b ^ 2)) * Real.exp (-b * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hpol v hvW x) (mul_nonneg hL hS)
      _ = _ := by ring
  have hderiv : AEStronglyMeasurable (fun x : Ambient n =>
      ((Δ (ρ v)) x / 2) * (Real.log (ρ v x) + 1)) :=
    (((continuous_laplacian_gaussianConvolution μ hv).measurable.div_const 2).mul
      ((Real.measurable_log.comp hcont.measurable).add measurable_const)).aestronglyMeasurable
  refine ⟨⟨hρint, hDint, hLapint⟩, hhint, hgradEntropy, hFisher,
    hasDerivAt_gaussianEntropyIntegral_of_dominated μ hμ hv
    ((show ∀ᶠ t in 𝓝 v, t ∈ Ioi 0 from Ioi_mem_nhds hv).mono fun t ht => hmeas t ht)
    hhint hderiv
    ((integrable_exp_neg_mul_norm_sq (n := n) hb).const_mul
      (((n : ℝ) / 2 * H * L) * (2 * B * (1 + 4 / b ^ 2)))) ?_⟩
  apply ae_of_all
  intro x t ht
  have htW : t ∈ W := ⟨ht.1.le, ht.2.le⟩
  rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hlog' : |Real.log (ρ t x) + 1| ≤ L * (1 + ‖x‖ ^ 2) :=
    (abs_add_le _ _).trans (by simpa using hlog t htW x)
  have hLap := (abs_laplacian_le_dim_mul_norm_fderiv_fderiv (ρ t) x).trans
    (mul_le_mul_of_nonneg_left (hessian t htW x) (Nat.cast_nonneg n))
  change |Δ (ρ t) x| / 2 * |Real.log (ρ t x) + 1| ≤ _
  calc
    _ ≤ ((n : ℝ) * (H * (1 + ‖x‖ ^ 2) * ρ t x)) / 2 * (L * (1 + ‖x‖ ^ 2)) :=
      mul_le_mul (div_le_div_of_nonneg_right hLap (by norm_num)) hlog'
        (abs_nonneg _) (div_nonneg
          (mul_nonneg (Nat.cast_nonneg n)
            (mul_nonneg (mul_nonneg hH (by positivity)) (hρpos t htW x))) (by norm_num))
    _ = ((n : ℝ) / 2 * H * L) * ((1 + ‖x‖ ^ 2) ^ 2 * ρ t x) := by ring
    _ ≤ _ := by
      calc
        _ ≤ ((n : ℝ) / 2 * H * L) *
            ((2 * B * (1 + 4 / b ^ 2)) * Real.exp (-b * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpol t htW x) (by positivity)
        _ = _ := by ring

/-- For compact finite nonzero sources, the entropy integral differentiates
under the integral sign at each positive heat time. -/
theorem hasDerivAt_gaussianEntropyIntegral_of_compactSource {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {v R : ℝ} (hv : 0 < v) (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : Ambient n) R)ᶜ = 0) :
    Integrable (fun x : Ambient n =>
      ((Δ (gaussianConvolution μ v)) x / 2) * (Real.log (gaussianConvolution μ v x) + 1)) ∧
      HasDerivAt (fun t => ∫ x : Ambient n, gaussianConvolution μ t x *
        Real.log (gaussianConvolution μ t x))
      (∫ x : Ambient n, ((Δ (gaussianConvolution μ v)) x / 2) *
        (Real.log (gaussianConvolution μ v x) + 1)) v :=
  (gaussianEntropy_integrability_and_derivative_of_compactSource μ hμ hv hR hsupp).2.2.2.2

end Codimension
