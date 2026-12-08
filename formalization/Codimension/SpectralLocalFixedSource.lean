module
public import Codimension.SpectralTraceFreeMask
public import Codimension.SpectralDensityBound
public import Codimension.TorusFrostmanComparison
public import Codimension.FisherPositiveObserver
public import Codimension.SpectralLimitTransfer
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology

noncomputable local instance spectralLocalFixedSourceHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace Codimension

local notation "LocalHessian" => (Ambient 3 →L[ℝ] Ambient 3 →L[ℝ] ℝ)
noncomputable local instance spectralLocalHessianGroup : NormedAddCommGroup LocalHessian :=
  ContinuousLinearMap.toNormedAddCommGroup

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The main radius-wise argument in the normalized unit-torus chart.
Both the curvature and the Euclidean volume on the left are the original
ones; periodicity is used only to control the analytic pairing. -/
theorem spectralLocalFixedSource_radiuswise
    (μ : Measure (Ambient 3)) [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) (hS : ∀ᵐ y ∂μ, ‖y‖ ≤ 1/8)
    {δ α : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) (hμ : IsFrostman (3-δ) μ)
    (hα : 0 < α) (hαR : α < alphaR) :
    ∃ C : ℝ, ∀ r ∈ Ioo (0:ℝ) (1/4), ∀ E : Set (Ambient 3), MeasurableSet E →
      E ⊆ Metric.ball 0 (1/8:ℝ) → ∀ e : Ambient 3 → Ambient 3,
      Measurable (fun z : E => e z) → (∀ z ∈ E, ‖e z‖ = 1) →
      (∀ z ∈ E, ∀ y ∈ μ.support, r ≤ dist z y) →
      (∫⁻ z in E, positiveDirectionalCurvature μ z (e z)) ≤
        ENNReal.ofReal ((δ/α)*Real.log (1/r)+C) := by
  obtain ⟨C₀,hC₀,hComp⟩ := torusFrostmanComparison_Hessian
  obtain ⟨B,hB,hSource⟩ := torusFrostmanSource_probability hμ hS
  let D := max 1 (B*2^δ)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨J,hJ⟩ := spectralDensityBound hD hδ.1.le hα hαR
  refine ⟨J/α+2*C₀,?_⟩
  intro r hr E hE hEW e he hUnit hSep
  obtain ⟨u,hu,huEq⟩ := (MeasurableEmbedding.subtype_coe hE).exists_measurable_extend he
    (fun _ => ⟨0⟩)
  have hue (z : Ambient 3) (hz : z ∈ E) : u z = e z :=
    congrFun huEq (⟨z,hz⟩ : E)
  let N (z : Ambient 3) := -fderiv ℝ (fderiv ℝ (newtonPotential μ)) z
  let P := E ∩ {z : Ambient 3 | 0 < N z (u z) (u z)}
  have hMeas : Measurable (fun z => N z (u z) (u z)) :=
    measurable_negative_newton_direction μ hu
  have hP : MeasurableSet P := hE.inter (hMeas measurableSet_Ioi)
  have hPu (z : Ambient 3) (hz : z ∈ P) : ‖u z‖ = 1 := by rw [hue z hz.1]; exact hUnit z hz.1
  let Q := unitTorusCentralSection 3 ⁻¹' P
  let v (w : Q) := u (unitTorusCentralSection 3 w)
  let M := spectralObservationMask Q v
  have hQ : MeasurableSet Q := hP.preimage (measurable_unitTorusCentralSection 3)
  have hv : Measurable v := hu.comp ((measurable_unitTorusCentralSection 3).comp measurable_subtype_coe)
  have hvU (w : Q) : ‖v w‖ = 1 := hPu _ w.property
  have hPM (z : Ambient 3) (hz : z ∈ P) : z ∈ unitTorusCentralCube 3 :=
    mem_unitTorusCentralCube_of_norm_lt (by
      have h := hEW hz.1
      rw [Metric.mem_ball,dist_zero_right] at h
      linarith)
  have hr₁ : r < 1 := hr.2.trans (by norm_num)
  have hr₂ : r/2 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  let ρ := torusPeriodizedSource (frostmanRadialDensity μ (r/2))
  let F (z : Ambient 3) := (unitPeriodize (frostmanRadialDensity μ (r/2)) z : ℂ)
  obtain ⟨hρ,_,hMass,hρB,hRealF⟩ := hSource (r/2) hr₂ (by linarith [hr.2])
  have hCoeff : (r/2)^((3-δ)-(↑(3:ℕ):ℝ)) = r^(-δ)*2^δ := by
    norm_num only [Nat.cast_ofNat]
    rw [show 3-δ-3 = -δ by ring,Real.div_rpow hr.1.le (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  have hρb (w : UnitAddTorus (Fin 3)) : ρ w ∈ Icc 0 (D*r^(-δ)) := by
    have h := hρB w
    change ρ w ∈ Icc 0 (B*(r/2)^((3-δ)-(↑(3:ℕ):ℝ))) at h
    refine ⟨h.1,h.2.trans ?_⟩
    rw [hCoeff]
    calc
      B * (r^(-δ)*2^δ) = (B*2^δ)*r^(-δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr.1.le _)
  have hρN (w : UnitAddTorus (Fin 3)) : ‖ρ w‖ ≤ D*r^(-δ) := by
    rw [Real.norm_of_nonneg (hρb w).1]
    exact (hρb w).2
  have hF : ContDiff ℝ 2 F :=
    Complex.ofRealCLM.contDiff.comp (hRealF.of_le (by simp))
  have hLift (x : Fin 3 → ℝ) : (ρ (unitTorusQuotient _ x):ℂ) = F (WithLp.toLp 2 x) :=
    congrArg Complex.ofReal (torusPeriodizedSource_lift (frostmanRadialDensity μ (r/2)) (WithLp.toLp 2 x))
  have hp (x : Ambient 3) (m : Fin 3 → ℤ) : F (x+torusLatticeVec m) = F x :=
    congrArg Complex.ofReal (unitPeriodize_periodic (frostmanRadialDensity μ (r/2)) x m)
  obtain ⟨L,hL⟩ := exists_global_C2_bounds_of_periodic F hF hp
  obtain ⟨hA,hT,hT₀,hBound⟩ := hJ r ⟨hr.1,hr₁⟩ ρ hρ hρb hMass F hLift hF L hL M
    (fun i j => spectralObservationMask_measurable_entries hQ v hv i j)
    (fun w i j => spectralObservationMask_abs_le_one Q v hvU w i j)
    (fun w => spectralObservationMask_valid Q v hvU w)
  let g (x : Ambient 3) := (torusGreenLiftConvolution F x).re
  let G (x : Ambient 3) := -fderiv ℝ (fderiv ℝ g) x
  have hG : g = fun x : Ambient 3 => (torusGreenConvolution (fun w => (ρ w:ℂ))
      (unitTorusQuotient _ (WithLp.ofLp x))).re := by
    funext x
    exact congrArg Complex.re (torusGreenLiftConvolution_eq_torus_of_lift _ F hLift x)
  have hDiff (z : Ambient 3) (hz : z ∈ P) : ‖G z - N z‖ ≤ C₀ := by
    have h := hComp μ (1/8) (1/8) (r/2) hr₂.1 (by linarith [hr.2]) hS
      (D*r^(-δ)) hρN z (hEW hz.1)
    have hRad := clockMollifiedNewtonSource_half_radius_Hessian μ hK hr.1 z (hSep z hz.1)
    dsimp only at h
    rw [hRad,← hG] at h
    change ‖-fderiv ℝ (fderiv ℝ g) z- -fderiv ℝ (fderiv ℝ (newtonPotential μ)) z‖ ≤ C₀
    have he : -fderiv ℝ (fderiv ℝ g) z - -fderiv ℝ (fderiv ℝ (newtonPotential μ)) z =
        -(fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ (newtonPotential μ)) z) := by abel
    rw [he]
    exact (norm_neg _).trans_le h
  have hTr (z : Ambient 3) (hz : z ∈ P) :
      ∑ i : Fin 3, N z (EuclideanSpace.basisFun _ ℝ i) (EuclideanSpace.basisFun _ ℝ i) = 0 := by
    have hz' : z ∉ μ.support := by
      intro hs
      have h := hSep z hz.1 z hs
      rw [dist_self] at h
      linarith [hr.1]
    have h := sum_diagonal_newtonPotential_eq_zero_three μ hK z hz'
    simp only [N,ContinuousLinearMap.neg_apply,Finset.sum_neg_distrib,h,neg_zero]
  have hi := spectralTraceFreeMask_integrated P hP hPM u hPu N G hMeas
    (fun z hz => hz.2.le) hTr hC₀ hDiff hA hT hT₀
  have hPosLin : (∫⁻ x in E, positiveDirectionalCurvature μ x (e x)) =
      ∫⁻ x in P, ENNReal.ofReal (N x (u x) (u x)) := by
    let U := {x : Ambient 3 | 0 < N x (u x) (u x)}
    have hU : MeasurableSet U := hMeas measurableSet_Ioi
    rw [← show (volume.restrict E).restrict U = volume.restrict P by
      rw [Measure.restrict_restrict hU]; congr 1; exact inter_comm _ _]
    rw [← lintegral_indicator hU]
    apply setLIntegral_congr_fun hE
    intro x hx
    change positiveDirectionalCurvature μ x (e x) = _
    rw [← hue x hx]
    change ENNReal.ofReal (N x (u x) (u x)) = U.indicator (fun y => ENNReal.ofReal (N y (u y) (u y))) x
    by_cases hp : x ∈ U
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)]
  rw [hPosLin]
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  let A (w : UnitAddTorus (Fin 3)) := ∑ i : Fin 3, ∑ j : Fin 3, M w i j *
    G (unitTorusCentralSection 3 w) (EuclideanSpace.basisFun _ ℝ i) (EuclideanSpace.basisFun _ ℝ j)
  change α*(∫ w, A w) ≤ δ*Real.log (1/r)+J at hBound
  change (∫ w, A w) + 2*C₀ ≤ (δ/α)*Real.log (1/r)+(J/α+2*C₀)
  have hDiv : (∫ w, A w) ≤ (δ*Real.log (1/r)+J)/α :=
    (le_div_iff₀ hα).2 (by simpa only [mul_comm α] using hBound)
  rw [add_div] at hDiv
  have hRe : δ*Real.log (1/r)/α = (δ/α)*Real.log (1/r) := by ring
  rw [hRe] at hDiv
  linarith only [hDiv]

end Codimension
