module
public import Codimension.TorusGreenEuclideanTail
public import Codimension.NewtonIntegrability
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal

namespace Codimension

theorem unitEuclideanShortHeatDensity_eq_gaussian (x : Ambient 3) :
    unitEuclideanShortHeatDensity (Fin 3) (WithLp.ofLp x) =
      ∫ t, gaussianHeatKernel 3 t x ∂unitShortTimeLaw := by
  unfold unitEuclideanShortHeatDensity
  apply integral_congr_ae
  have ha : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
  filter_upwards [ha] with t ht
  rw [productGaussianDensity_eq_gaussianHeatKernel
    (by simpa [Real.coe_toNNReal t ht.1.le] using ht.1)]
  rw [Real.coe_toNNReal t ht.1.le,WithLp.toLp_ofLp]

theorem euclidean_newton_short_late {x : Ambient 3} (hx : x ≠ 0) :
    (1/2:ℝ)*unitEuclideanShortHeatDensity (Fin 3) (WithLp.ofLp x) =
      newtonKernel 3 x - (1/2:ℝ)*(∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t x) := by
  have hI := integrableOn_gaussianHeatKernel_time (by norm_num : 3 ≤ 3) hx
  rw [unitEuclideanShortHeatDensity_eq_gaussian,newtonKernel_eq_half_integral_heat (by norm_num) hx]
  have hs : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  have ht : Ioi (1:ℝ) ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t; simp only [mem_union,mem_Ioc,mem_Ioi]; constructor
    · rintro (⟨h,_⟩|h) <;> linarith
    · intro h
      by_cases ht : t ≤ 1
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂)
  rw [← hu,Measure.restrict_union hd measurableSet_Ioi,
    integral_add_measure (hI.mono_set hs) (hI.mono_set ht)]
  unfold unitShortTimeLaw
  ring

theorem torus_green_short_nonzero_images_split (x : Ambient 3)
    (hx : x ∈ Metric.ball 0 (1/2:ℝ)) :
    (∑' m : Fin 3 → ℤ, (unitEuclideanShortHeatDensity (Fin 3)
      (WithLp.ofLp x + fun i => (m i : ℝ)) : ℂ)) =
      ((unitEuclideanShortHeatDensity (Fin 3) (WithLp.ofLp x) +
        torusShortImageCorrection x : ℝ):ℂ) := by
  classical
  obtain ⟨B,hB,hB₀,hBb⟩ := exists_torusGreen_image_majorant
  have ha : ∀ᵐ t ∂unitShortTimeLaw, t ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc
  have hbound (m : Fin 3 → ℤ) :
      ∀ᵐ t ∂unitShortTimeLaw, ‖torusShortImageKernel m t x‖ ≤ B m := by
    filter_upwards [ha] with t ht
    by_cases hm : m = 0
    · simpa only [torusShortImageKernel,if_pos hm,norm_zero] using hB₀ m
    · simpa only [torusShortImageKernel,if_neg hm] using
        (hBb m hm x (central_ball_coord_le x hx) t ht.1 ht.2).1
  have hI (m : Fin 3 → ℤ) : Integrable (fun t => torusShortImageKernel m t x) unitShortTimeLaw :=
    (integrable_const (B m)).mono'
      (aestronglyMeasurable_torusShortImage_fields m x).1 (hbound m)
  have hL (m : Fin 3 → ℤ) :
      (∫ t, ‖torusShortImageKernel m t x‖ ∂unitShortTimeLaw) ≤ B m := by
    have hh := integral_mono_ae (hI m).norm (integrable_const (B m)) (hbound m)
    simpa [integral_const,Measure.real] using hh
  have hBs : Summable (fun m : Fin 3 → ℤ => ∫ t, ‖torusShortImageKernel m t x‖ ∂unitShortTimeLaw) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hL hB
  have hs : torusShortImageCorrection x =
      ∑' m : Fin 3 → ℤ, ∫ t, torusShortImageKernel m t x ∂unitShortTimeLaw :=
    (integral_tsum_of_summable_integral_norm hI hBs).symm
  let a := unitEuclideanShortHeatDensity (Fin 3) (WithLp.ofLp x)
  let L (m : Fin 3 → ℤ) := ∫ t, torusShortImageKernel m t x ∂unitShortTimeLaw
  have hLs : Summable L :=
    hBs.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  have hsum : Summable (fun m : Fin 3 → ℤ => if m = 0 then a else (0:ℝ)) :=
    summable_of_hasFiniteSupport ((Set.finite_singleton (0 : Fin 3 → ℤ)).subset (by simp))
  have he (m : Fin 3 → ℤ) :
      unitEuclideanShortHeatDensity (Fin 3) (WithLp.ofLp x + fun i => (m i : ℝ)) =
        (if m = 0 then a else 0) + L m := by
    by_cases hm : m = 0
    · subst m
      simp [L,torusShortImageKernel,a,show (fun _ : Fin 3 => (0:ℝ)) = 0 from rfl]
    · simp only [if_neg hm,zero_add,L,torusShortImageKernel]
      have ht : (WithLp.ofLp x + fun i => (m i : ℝ)) =
          WithLp.ofLp (torusLatticeVec m+x) := by
        ext i
        change x i + (m i : ℝ) = (m i : ℝ) + x i
        ring
      rw [ht,unitEuclideanShortHeatDensity_eq_gaussian]
  have hcast := Complex.ofRealCLM.map_tsum (hsum.add hLs)
  change (↑(∑' m : Fin 3 → ℤ, ((if m = 0 then a else 0) + L m)) : ℂ) =
    (∑' m : Fin 3 → ℤ, (↑((if m = 0 then a else 0) + L m) : ℂ)) at hcast
  simp_rw [he]
  rw [← hcast,hsum.tsum_add hLs,tsum_ite_eq,hs]

/-- Pointwise local normal form. No singular derivative of the periodized
short density is taken at the pole: the right side is a regular correction. -/
theorem torusGreenDensityOnCube_sub_newton_local
    (x : Ambient 3) (hx : x ∈ Metric.ball 0 (1/2:ℝ)) (h₀ : x ≠ 0) :
    torusGreenDensityOnCube (WithLp.ofLp x) - (newtonKernel 3 x : ℂ) =
      (1/2:ℂ)*(torusShortImageCorrection x : ℂ) - (1/2:ℂ) + torusLateGreenLift x -
        (1/2:ℂ)*((∫ t in Ioi (1:ℝ), gaussianHeatKernel 3 t x) : ℂ) := by
  unfold torusGreenDensityOnCube
  rw [torus_green_short_nonzero_images_split x hx]
  have hR : torusLateGreenRep (unitTorusQuotient (Fin 3) (WithLp.ofLp x)) = torusLateGreenLift x :=
    torusLateGreenRep_eq_lift x
  rw [hR,Complex.ofReal_add,mul_add]
  have h := congrArg (fun y : ℝ => (y : ℂ)) (euclidean_newton_short_late h₀)
  push_cast at h
  rw [h,integral_complex_ofReal]
  ring

end Codimension
