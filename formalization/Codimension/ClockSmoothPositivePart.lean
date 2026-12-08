module

public import Codimension.ClockCurvatureChain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Codimension

noncomputable def clockSmoothPos (ε s : ℝ) : ℝ :=
  ∫ u in 0..s, Real.smoothTransition (u/ε)

theorem hasDerivAt_clockSmoothPos (ε s : ℝ) :
    HasDerivAt (clockSmoothPos ε) (Real.smoothTransition (s/ε)) s :=
  ((Real.smoothTransition.continuous.comp
    (continuous_id.div_const ε)).integral_hasStrictDerivAt 0 s).hasDerivAt

theorem contDiff_clockSmoothPos (ε : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clockSmoothPos ε) := by
  have hd : deriv (clockSmoothPos ε) = fun s => Real.smoothTransition (s/ε) :=
    funext fun s => (hasDerivAt_clockSmoothPos ε s).deriv
  apply contDiff_infty.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_clockSmoothPos ε s).continuousAt)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    apply (contDiff_succ_iff_deriv (n := (j : ℕ∞))).mpr
    refine ⟨fun s => (hasDerivAt_clockSmoothPos ε s).differentiableAt,by simp,?_⟩
    rw [hd]
    exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem clockSmoothPos_eq_zero_of_nonpos {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ 0) :
    clockSmoothPos ε s = 0 := by
  rw [clockSmoothPos,intervalIntegral.integral_of_ge hs]
  have hz : (∫ u in Ioc s 0, Real.smoothTransition (u/ε)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu.2 hε.le)
  rw [hz,neg_zero]

theorem clockSmoothPos_bounds {ε s : ℝ} (hε : 0 < ε) :
    clockSmoothPos ε s ∈ Icc 0 (max 0 s) := by
  by_cases hs : s ≤ 0
  · rw [clockSmoothPos_eq_zero_of_nonpos hε hs]
    exact ⟨le_rfl,le_max_left _ _⟩
  · have hs₀ : 0 ≤ s := le_of_lt (lt_of_not_ge hs)
    refine ⟨intervalIntegral.integral_nonneg hs₀ fun _ _ => Real.smoothTransition.nonneg _,?_⟩
    rw [max_eq_right hs₀,clockSmoothPos,intervalIntegral.integral_of_le hs₀]
    calc
      _ ≤ ∫ _ in Ioc (0:ℝ) s, (1:ℝ) := by
        apply integral_mono
        · exact ((Real.smoothTransition.continuous.comp
            (continuous_id.div_const ε)).intervalIntegrable 0 s).1
        · exact (continuous_const.intervalIntegrable 0 s).1
        · exact fun _ => Real.smoothTransition.le_one _
      _ = s := by simp [setIntegral_const,measureReal_def,Real.volume_Ioc,hs₀]

theorem eventually_deriv_clockSmoothPos_eq_indicator (s : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      deriv (clockSmoothPos ε) s = if 0 < s then 1 else 0 := by
  by_cases hs : 0 < s
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with ε hε hεs
    have hε₀ : 0 < ε := hε
    rw [(hasDerivAt_clockSmoothPos ε s).deriv,if_pos hs,
      Real.smoothTransition.one_of_one_le ((one_le_div hε₀).mpr hεs.le)]
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    have hε₀ : 0 < ε := hε
    rw [(hasDerivAt_clockSmoothPos ε s).deriv,if_neg hs,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) hε₀.le)]

end Codimension
