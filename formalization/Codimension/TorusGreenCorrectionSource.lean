module
public import Codimension.TorusGreenLocalHessian
public import Codimension.TorusGreenImageDifferential
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology

namespace Codimension

local notation "SourceHessian" => (Ambient 3 →L[ℝ] Ambient 3 →L[ℝ] ℝ)
noncomputable local instance correctionSourceHessGroup : NormedAddCommGroup SourceHessian :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Globally measurable extension used only inside the comparison
ball. The value on its boundary is immaterial. -/
noncomputable def torusGreenMeasurableCorrection : Ambient 3 → ℝ :=
  (Metric.ball 0 (1/2:ℝ)).indicator torusGreenLocalCorrection

theorem measurable_torusGreenMeasurableCorrection :
    Measurable torusGreenMeasurableCorrection := by
  classical
  have h : ContinuousOn torusGreenLocalCorrection (Metric.ball 0 (1/2:ℝ)) := by
    intro z hz
    exact ((torusGreenLocalCorrection_twice z hz).1.continuousAt).continuousWithinAt
  unfold torusGreenMeasurableCorrection
  exact h.measurable_piecewise continuous_const.continuousOn measurableSet_ball

theorem torusGreenMeasurableCorrection_locally (z : Ambient 3)
    (hz : z ∈ Metric.ball 0 (1/2:ℝ)) :
    torusGreenMeasurableCorrection =ᶠ[𝓝 z] torusGreenLocalCorrection :=
  (show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ)
    from Metric.isOpen_ball.mem_nhds hz).mono fun _ hw => indicator_of_mem hw _

theorem torusGreenMeasurableCorrection_twice (z : Ambient 3)
    (hz : z ∈ Metric.ball 0 (1/2:ℝ)) :
    DifferentiableAt ℝ torusGreenMeasurableCorrection z ∧
      DifferentiableAt ℝ (fderiv ℝ torusGreenMeasurableCorrection) z := by
  have h := torusGreenMeasurableCorrection_locally z hz
  exact ⟨(torusGreenLocalCorrection_twice z hz).1.congr_of_eventuallyEq h,
    (torusGreenLocalCorrection_twice z hz).2.congr_of_eventuallyEq h.fderiv⟩

set_option backward.isDefEq.respectTransparency false in
/-- Convolving the periodic-vs-Euclidean smooth discrepancy with a
probability source adds a uniformly bounded true Hessian. -/
theorem torusGreenMeasurableCorrection_source_Hessian_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
      (A R : ℝ), A+R < 1/2 → (∀ᵐ y ∂ν, ‖y‖ ≤ R) →
      ∀ x ∈ Metric.ball (0 : Ambient 3) A,
        let P := fun x => ∫ y, torusGreenMeasurableCorrection (x-y) ∂ν
        DifferentiableAt ℝ P x ∧ DifferentiableAt ℝ (fderiv ℝ P) x ∧
          ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ C := by
  obtain ⟨C,hC,hHC⟩ := torusGreenLocalCorrection_hessian_bounded
  refine ⟨C,hC,?_⟩
  intro ν _ A R hAR hν x hx
  let F := torusGreenMeasurableCorrection
  let S := Metric.ball (0 : Ambient 3) A
  let K := Metric.closedBall (0 : Ambient 3) (A+R)
  have hK (z : Ambient 3) (hz : z ∈ K) : z ∈ Metric.ball (0 : Ambient 3) (1/2:ℝ) :=
    lt_of_le_of_lt hz hAR
  have hC₀ : ContinuousOn F K := fun z hz =>
    (torusGreenMeasurableCorrection_twice z (hK z hz)).1.continuousAt.continuousWithinAt
  have hC₁ : ContinuousOn (fderiv ℝ F) K := fun z hz =>
    (torusGreenMeasurableCorrection_twice z (hK z hz)).2.continuousAt.continuousWithinAt
  obtain ⟨M₀,hM₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hC₀
  obtain ⟨M₁,hM₁⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hC₁
  have hCb (z : Ambient 3) (hz : z ∈ K) : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C := by
    have h : fderiv ℝ (fderiv ℝ torusGreenMeasurableCorrection) z =
        fderiv ℝ (fderiv ℝ torusGreenLocalCorrection) z :=
      ((torusGreenMeasurableCorrection_locally z (hK z hz)).fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    change ‖fderiv ℝ (fderiv ℝ torusGreenMeasurableCorrection) z‖ ≤ C
    rw [h]
    exact hHC z (hK z hz)
  have hsub (y z : Ambient 3) (hy : ‖y‖ ≤ R) (hz : z ∈ S) : z-y ∈ K := by
    change dist (z-y) 0 ≤ A+R
    rw [dist_zero_right]
    have hz' : ‖z‖ < A := by simpa [S,Metric.mem_ball,dist_zero_right] using hz
    exact (norm_sub_le _ _).trans (add_le_add hz'.le hy)
  have hmeas (z : Ambient 3) : Measurable (fun y : Ambient 3 => z-y) :=
    (continuous_const.sub continuous_id).measurable
  let D := fderiv ℝ F
  let H := fderiv ℝ D
  have hFm : Measurable F := measurable_torusGreenMeasurableCorrection
  have hDm : Measurable D := measurable_fderiv ℝ F
  have hHm : Measurable H := measurable_fderiv ℝ D
  let M := max M₀ (max M₁ C)
  have hh := hasFDerivAt_integral_and_fderiv_of_local_bounds (ν:=ν)
    (S:=S) Metric.isOpen_ball (fun z y => F (z-y)) (fun z y => D (z-y))
    (fun z y => H (z-y)) (fun _ => M) (integrable_const M)
    (fun z _ => (hFm.comp (hmeas z)).aestronglyMeasurable)
    (fun z _ => (hDm.comp (hmeas z)).aestronglyMeasurable)
    (fun z _ => (hHm.comp (hmeas z)).aestronglyMeasurable) ?_ ?_ ?_ hx
  · dsimp only
    refine ⟨hh.1.differentiableAt,hh.2.differentiableAt,?_⟩
    rw [hh.2.fderiv]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hB : ∀ᵐ y ∂ν, ‖H (x-y)‖ ≤ C := hν.mono fun y hy => hCb _ (hsub y x hy hx)
    have hI := (integrable_const C).mono' ((hHm.comp (hmeas x)).aestronglyMeasurable) hB
    exact (integral_mono_ae hI.norm (integrable_const C) hB).trans_eq (by simp [Measure.real])
  · filter_upwards [hν] with y hy z hz
    have hd : DifferentiableAt ℝ (fun w : Ambient 3 => F (w-y)) z :=
      (torusGreenMeasurableCorrection_twice _ (hK _ (hsub y z hy hz))).1.comp z
        ((differentiableAt_id (𝕜:=ℝ)).sub_const y)
    have h := hd.hasFDerivAt
    rw [fderiv_comp_sub] at h
    exact h
  · filter_upwards [hν] with y hy z hz
    have hd : DifferentiableAt ℝ (fun w : Ambient 3 => D (w-y)) z :=
      (torusGreenMeasurableCorrection_twice _ (hK _ (hsub y z hy hz))).2.comp z
        ((differentiableAt_id (𝕜:=ℝ)).sub_const y)
    have h := hd.hasFDerivAt
    rw [fderiv_comp_sub] at h
    exact h
  · filter_upwards [hν] with y hy z hz
    have hk := hsub y z hy hz
    exact ⟨(hM₀ _ hk).trans (le_max_left ..),
      (hM₁ _ hk).trans ((le_max_left ..).trans (le_max_right ..)),
      (hCb _ hk).trans ((le_max_right ..).trans (le_max_right ..))⟩
  
end Codimension
