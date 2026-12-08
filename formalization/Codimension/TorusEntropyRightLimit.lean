module
public import Codimension.TorusEntropyMass
public import Codimension.TorusHeatContinuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable local instance torusEntropyRightLimitHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusEntropyRightLimitHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem entropyPointwise_lipschitzOn_Icc {lo hi : ℝ} (hlo : 0 < lo) :
    let C := ‖Real.log lo + 1‖ + ‖Real.log hi + 1‖
    ∀ x y, x ∈ Icc lo hi → y ∈ Icc lo hi →
      ‖y*Real.log y - x*Real.log x‖ ≤ C*‖y-x‖ := by
  dsimp only
  intro x y hx hy
  let φ (t : ℝ) := t*Real.log t
  have hd (t : ℝ) (ht : t ∈ Icc lo hi) : HasDerivWithinAt φ (Real.log t+1) (Icc lo hi) t := by
    have hp : 0 < t := hlo.trans_le ht.1
    have hh := (hasDerivAt_id t).mul (Real.hasDerivAt_log hp.ne')
    have he : (1:ℝ)*Real.log t + id t * t⁻¹ = Real.log t + 1 := by
      rw [one_mul,id,mul_inv_cancel₀ hp.ne']
    rw [← he]
    exact hh.hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Icc lo hi) :
      ‖Real.log t+1‖ ≤ ‖Real.log lo+1‖ + ‖Real.log hi+1‖ := by
    have hp : 0 < t := hlo.trans_le ht.1
    have h₁ := Real.log_le_log hlo ht.1
    have h₂ := Real.log_le_log hp ht.2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log lo+1),abs_nonneg (Real.log hi+1)],
      by linarith [le_abs_self (Real.log hi+1),abs_nonneg (Real.log lo+1)]⟩
  exact (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx hy

theorem integral_norm_le_L2_norm {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (g : Lp ℂ 2 ν) :
    (∫ x, ‖g x‖ ∂ν) ≤ ‖g‖ := by
  have hg := Lp.memLp g
  have h := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (μ := ν) (f := (g : X → ℂ))
    (by norm_num)
  have ht := ENNReal.toReal_mono (ne_of_lt hg.eLpNorm_lt_top) h
  rw [← lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
  simpa only [lpNorm,Lp.norm_def] using ht

/-- The actual scalar heat entropy tends to the initial entropy at time zero. -/
theorem tendsto_torus_heat_entropy_right_zero {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℝ) (hf : Measurable f) (B : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ B) {lo hi : ℝ} (hlo : 0 < lo)
    (hfpos : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    let g := (memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))
    let F (s : ℝ) (x : d → ℝ) := (unitTorusHeatLift s g (WithLp.toLp 2 x)).re
    Tendsto (fun s => ∫ x, F s x * Real.log (F s x) ∂unitCubeMeasure d)
      (𝓝[>] 0) (𝓝 (∫ y, f y * Real.log (f y))) := by
  dsimp only
  let g := (memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))
  let F (s : ℝ) := torusRealHeatRep s.toNNReal f hf B hb
  let K (s : ℝ) := ∫ x, F s x * Real.log (F s x)
  let K₀ := ∫ x, f x * Real.log (f x)
  let C := ‖Real.log lo+1‖+‖Real.log hi+1‖
  let G (s : ℝ) := unitAddTorusHeat multiTorusFrequencySq multiTorusFrequencySq_nonneg
    (max (s/2) 0) (le_max_right _ _) g
  have hG : Tendsto G (𝓝[>] 0) (𝓝 g) := by
    have ht : Tendsto (fun s : ℝ => s/2) (𝓝[>] 0) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using ((continuous_id.div_const (2:ℝ)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      · exact Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0) fun _ h => (half_pos (show 0 < _ from h)).le
    exact (tendsto_unitAddTorusHeat_nhdsWithin_zero _ multiTorusFrequencySq_nonneg g).comp ht
  have hexpr (s : ℝ) (hs : 0 < s) :
      (∫ x, (unitTorusHeatLift s g (WithLp.toLp 2 x)).re *
        Real.log ((unitTorusHeatLift s g (WithLp.toLp 2 x)).re) ∂unitCubeMeasure d) = K s := by
    let φ : UnitAddTorus d → ℝ := fun y => F s y * Real.log (F s y)
    have hF := continuous_torusRealHeatRep s.toNNReal f hf B hb
    have hpos (y : UnitAddTorus d) := hlo.trans_le (torusRealHeatRep_bounds (t := s.toNNReal)
      (by simpa [Real.coe_toNNReal _ hs.le] using hs) f hf B hb hfpos y).1
    have hφ : Continuous φ := hF.mul (hF.log fun y => (hpos y).ne')
    let p := unitTorusQuotient d
    have hp := measurePreserving_unitTorusQuotient d
    simp_rw [show ∀ x : d → ℝ, (unitTorusHeatLift s g (WithLp.toLp 2 x)).re = F s (p x) from
      fun x => unitTorusHeatLift_real_eq_repr hs.le f hf B hb _]
    change (∫ x, φ (p x) ∂unitCubeMeasure d) = ∫ x, φ x
    calc
      _ = ∫ x, φ x ∂Measure.map p (unitCubeMeasure d) :=
        (integral_map_of_stronglyMeasurable hp.measurable hφ.stronglyMeasurable).symm
      _ = _ := congrArg (fun μ => ∫ x, φ x ∂μ) hp.map_eq
  have hbound (s : ℝ) (hs : 0 < s) : ‖K s-K₀‖ ≤ C*‖G s-g‖ := by
    let R := unitAddTorusHeatFourierRepresentative multiTorusFrequencySq (s/2) g
    have heq : ContinuousMap.toLp 2 volume ℂ R = G s := by
      have hh := unitAddTorusBrownianHeat_geometric_toLp s hs g
      simpa only [G,max_eq_left (half_pos hs).le] using hh
    have hGae : (G s : UnitAddTorus d → ℂ) =ᵐ[volume] R := by
      rw [← heq]
      exact ContinuousMap.coeFn_toLp volume R
    have hgae : (g : UnitAddTorus d → ℂ) =ᵐ[volume] fun x => (f x : ℂ) :=
      (memLp_bounded_real_to_complex f hf B hb).coeFn_toLp
    have hdiff : ((G s-g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) : UnitAddTorus d → ℂ)
        =ᵐ[volume] fun x => R x - (f x : ℂ) := (Lp.coeFn_sub _ _).trans (hGae.sub hgae)
    have hw : ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)),
        ‖F s x*Real.log (F s x) - f x*Real.log (f x)‖ ≤
          C*‖(G s-g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) x‖ := by
      filter_upwards [hdiff] with x hx
      rw [hx]
      have hFx := torusRealHeatRep_bounds (t := s.toNNReal)
        (by simpa [Real.coe_toNNReal _ hs.le] using hs) f hf B hb hfpos x
      have hdiff : ‖F s x-f x‖ ≤ ‖R x-(f x : ℂ)‖ := by
        rw [Real.norm_eq_abs]
        have h : F s x = (R x).re := by
          unfold F torusRealHeatRep R
          rw [Real.coe_toNNReal s hs.le]
        rw [h]
        simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (R x-(f x:ℂ))
      exact (entropyPointwise_lipschitzOn_Icc hlo (f x) (F s x) (hfpos x) hFx).trans
        (mul_le_mul_of_nonneg_left hdiff (by dsimp [C]; positivity))
    have hL1 := ((Lp.memLp (G s-g)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
    have hFs : Integrable (fun x => F s x * Real.log (F s x)) := by
      have hF := continuous_torusRealHeatRep s.toNNReal f hf B hb
      have hp (x : UnitAddTorus d) := hlo.trans_le (torusRealHeatRep_bounds (t := s.toNNReal)
        (by simpa [Real.coe_toNNReal _ hs.le] using hs) f hf B hb hfpos x).1
      exact (hF.mul (hF.log fun x => (hp x).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfI : Integrable (fun x => f x * Real.log (f x)) :=
      (integrable_const (B*(‖Real.log lo‖+‖Real.log hi‖))).mono' (hf.mul (Real.measurable_log.comp hf)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [norm_mul]
          apply mul_le_mul (hb x) _ (norm_nonneg _) ((norm_nonneg _).trans (hb x))
          rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
          have h₁ := Real.log_le_log hlo (hfpos x).1
          have h₂ := Real.log_le_log (hlo.trans_le (hfpos x).1) (hfpos x).2
          exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log lo),abs_nonneg (Real.log hi)],
            by linarith [le_abs_self (Real.log hi),abs_nonneg (Real.log lo)]⟩)
    change ‖(∫ x, F s x * Real.log (F s x)) - (∫ x, f x * Real.log (f x))‖ ≤ _
    rw [← integral_sub hFs hfI]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hFs.sub hfI).norm (hL1.const_mul C) hw).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_le_L2_norm volume (G s-g)) (by dsimp [C]; positivity)
  have hK : Tendsto K (𝓝[>] 0) (𝓝 K₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hL := (tendsto_iff_norm_sub_tendsto_zero.mp hG).const_mul C
    simp only [mul_zero] at hL
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0) fun s hs => hbound s hs) hL
  exact hK.congr' (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0) fun s hs => (hexpr s hs).symm)

end Codimension
