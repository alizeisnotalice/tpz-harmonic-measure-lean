module
public import Codimension.TorusGreenLocalComparison
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

namespace Codimension

local notation "HessianOp" n => (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
noncomputable local instance torusGreenCorrectionNormedGroup {n : ℕ} : NormedAddCommGroup (HessianOp n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance torusGreenCorrectionNormedSpace {n : ℕ} : NormedSpace ℝ (HessianOp n) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def torusGreenLocalCorrection (x : Ambient 3) : ℝ :=
  (1/2:ℝ) * torusShortImageCorrection x - 1/2 + (torusLateGreenLift x).re -
    (1/2:ℝ)*(∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t x)

theorem torusGreenDensity_real_eq_newton_add_correction (x : Ambient 3)
    (hx : x ∈ Metric.ball 0 (1/2:ℝ)) (h₀ : x ≠ 0) :
    (torusGreenDensityOnCube (WithLp.ofLp x)).re =
      newtonKernel 3 x + torusGreenLocalCorrection x := by
  have h := congrArg Complex.re (torusGreenDensityOnCube_sub_newton_local x hx h₀)
  push_cast at h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.div_re,
    Complex.one_re,Complex.one_im,Complex.ofReal_im,
    Complex.normSq_ofNat,zero_mul,mul_zero,sub_zero,add_zero] at h
  unfold torusGreenLocalCorrection
  norm_num at h
  rw [integral_complex_ofReal,Complex.ofReal_re] at h
  linarith

/-- An explicit local twice differentiable continuation of the difference
between the periodic and Newton Green kernels, including at the pole. -/
theorem torusGreenLocalCorrection_twice (x : Ambient 3) (hx : x ∈ Metric.ball 0 (1/2:ℝ)) :
    DifferentiableAt ℝ torusGreenLocalCorrection x ∧
      DifferentiableAt ℝ (fderiv ℝ torusGreenLocalCorrection) x := by
  let S := Metric.ball (0 : Ambient 3) (1/2:ℝ)
  let A := torusShortImageCorrection
  let L (x : Ambient 3) := (torusLateGreenLift x).re
  let J (x : Ambient 3) := ∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t x
  have hL : ContDiff ℝ 2 L := Complex.reCLM.contDiff.comp contDiff_torusLateGreenLift
  have hdL : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hdDL : Differentiable ℝ (fderiv ℝ L) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hL).2.2.differentiable (by norm_num)
  let D (z : Ambient 3) := (1/2:ℝ) • fderiv ℝ A z + fderiv ℝ L z -
    (1/2:ℝ) • fderiv ℝ J z
  have hA (y : Ambient 3) (hy : y ∈ S) : DifferentiableAt ℝ A y ∧
      DifferentiableAt ℝ (fderiv ℝ A) y :=
    let h := torusShortImageCorrection_hasFDerivAt_twice y hy
    ⟨h.1.differentiableAt,h.2.differentiableAt⟩
  have hJ (y : Ambient 3) (hy : y ∈ S) : DifferentiableAt ℝ J y ∧
      DifferentiableAt ℝ (fderiv ℝ J) y :=
    let h := euclidean_late_heat_hasFDerivAt_twice y hy
    ⟨h.1.differentiableAt,h.2.differentiableAt⟩
  have hD (y : Ambient 3) (hy : y ∈ S) :
      HasFDerivAt torusGreenLocalCorrection (D y) y := by
    have h := ((((hA y hy).1.hasFDerivAt.const_smul (1/2:ℝ)).sub_const (1/2:ℝ)).add
      (hdL y).hasFDerivAt).sub ((hJ y hy).1.hasFDerivAt.const_smul (1/2:ℝ))
    exact h
  have hDD : DifferentiableAt ℝ D x :=
    ((((hA x hx).2.const_smul (1/2:ℝ)).add (hdDL x)).sub
      ((hJ x hx).2.const_smul (1/2:ℝ)))
  have he : D =ᶠ[𝓝 x] fderiv ℝ torusGreenLocalCorrection :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from Metric.isOpen_ball.mem_nhds hx).mono fun y hy =>
      (hD y hy).fderiv.symm
  exact ⟨(hD x hx).differentiableAt,hDD.congr_of_eventuallyEq he.symm⟩

theorem torusLateGreenLift_real_hessian_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Ambient 3,
      ‖fderiv ℝ (fderiv ℝ (fun z => (torusLateGreenLift z).re)) x‖ ≤ C := by
  let f : Ambient 3 → ℂ := torusLateGreenLift
  let L := Complex.reCLM
  let B := torusLateGreenMajorant (d := Fin 3)
  have hB : Summable B := summable_torusLateGreenMajorant
  have hn (k : Fin 3 → ℤ) : 0 ≤ B k := by dsimp [B,torusLateGreenMajorant]; exact mul_nonneg (Real.exp_nonneg _) (add_nonneg zero_le_one (multiTorusFrequencySq_nonneg k))
  refine ⟨‖L‖*(∑' k, B k),mul_nonneg (norm_nonneg _) (tsum_nonneg hn),?_⟩
  intro x
  change ‖fderiv ℝ (fderiv ℝ (L ∘ f)) x‖ ≤ _
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hF : ContDiffAt ℝ 2 f x := contDiff_torusLateGreenLift.contDiffAt
  refine (L.norm_iteratedFDeriv_comp_left hF (le_refl _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖iteratedFDeriv ℝ 2 (fun y => ∑' k : Fin 3 → ℤ, torusLateGreenTerm k y) x‖ ≤ _
  rw [iteratedFDeriv_tsum_apply (N := (2:ℕ∞)) (v := fun _ => B)
    (fun k => contDiff_torusLateGreenTerm k) (fun _ _ => hB)
    (fun m k y hm => norm_iteratedFDeriv_torusLateGreenTerm_le k y m (by exact_mod_cast hm))
    (by norm_num) x]
  have h (k : Fin 3 → ℤ) : ‖iteratedFDeriv ℝ 2 (torusLateGreenTerm k) x‖ ≤ B k :=
    norm_iteratedFDeriv_torusLateGreenTerm_le k x 2 (le_refl _)
  have hs : Summable (fun k => ‖iteratedFDeriv ℝ 2 (torusLateGreenTerm k) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hB
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hB)

theorem torusGreenLocalCorrection_hessian_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ),
      ‖fderiv ℝ (fderiv ℝ torusGreenLocalCorrection) x‖ ≤ C := by
  obtain ⟨Ca,hCa,hAb⟩ := torusShortImageCorrection_hessian_bounded
  obtain ⟨Cl,hCl,hLb⟩ := torusLateGreenLift_real_hessian_bounded
  obtain ⟨Cj,hCj,hJb⟩ := euclidean_late_heat_hessian_bounded
  refine ⟨(1/2)*Ca+Cl+(1/2)*Cj,by positivity,?_⟩
  intro x hx
  let S := Metric.ball (0 : Ambient 3) (1/2:ℝ)
  let A := torusShortImageCorrection
  let L (x : Ambient 3) := (torusLateGreenLift x).re
  let J (x : Ambient 3) := ∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t x
  have hL : ContDiff ℝ 2 L := Complex.reCLM.contDiff.comp contDiff_torusLateGreenLift
  have hdL : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hdDL : Differentiable ℝ (fderiv ℝ L) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hL).2.2.differentiable (by norm_num)
  let D (z : Ambient 3) := (1/2:ℝ) • fderiv ℝ A z + fderiv ℝ L z -
    (1/2:ℝ) • fderiv ℝ J z
  have hA (y : Ambient 3) (hy : y ∈ S) : DifferentiableAt ℝ A y ∧
      DifferentiableAt ℝ (fderiv ℝ A) y :=
    let h := torusShortImageCorrection_hasFDerivAt_twice y hy
    ⟨h.1.differentiableAt,h.2.differentiableAt⟩
  have hJ (y : Ambient 3) (hy : y ∈ S) : DifferentiableAt ℝ J y ∧
      DifferentiableAt ℝ (fderiv ℝ J) y :=
    let h := euclidean_late_heat_hasFDerivAt_twice y hy
    ⟨h.1.differentiableAt,h.2.differentiableAt⟩
  have hD (y : Ambient 3) (hy : y ∈ S) :
      HasFDerivAt torusGreenLocalCorrection (D y) y :=
    ((((hA y hy).1.hasFDerivAt.const_smul (1/2:ℝ)).sub_const (1/2:ℝ)).add
      (hdL y).hasFDerivAt).sub ((hJ y hy).1.hasFDerivAt.const_smul (1/2:ℝ))
  have he : D =ᶠ[𝓝 x] fderiv ℝ torusGreenLocalCorrection :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from Metric.isOpen_ball.mem_nhds hx).mono fun y hy =>
      (hD y hy).fderiv.symm
  have hDD : HasFDerivAt D
      ((1/2:ℝ) • fderiv ℝ (fderiv ℝ A) x + fderiv ℝ (fderiv ℝ L) x -
        (1/2:ℝ) • fderiv ℝ (fderiv ℝ J) x) x :=
    ((((hA x hx).2.hasFDerivAt.const_smul (1/2:ℝ)).add (hdDL x).hasFDerivAt).sub
      ((hJ x hx).2.hasFDerivAt.const_smul (1/2:ℝ)))
  rw [(hDD.congr_of_eventuallyEq he.symm).fderiv]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hAb x hx) (by norm_num)) (hLb x))
    (mul_le_mul_of_nonneg_left (hJb x hx) (by norm_num))

end Codimension
