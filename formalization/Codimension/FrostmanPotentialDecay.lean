module

public import Codimension.FrostmanNewtonTaylor
public import Codimension.BoundaryUpperTaylor
public import Codimension.NewtonLocalIntegral
public import Codimension.GreenPointwise
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

/-! Local one-sided potential decay at a Frostman center. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Codimension

theorem integrable_centered_radial_power_of_frostman {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    {s α K r₀ : ℝ} (hα : 0 < α) (hs : α < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) :
    Integrable (fun y => ‖y-z‖^(-α)) μ := by
  let f (y : Ambient n) := ‖y-z‖^(-α)
  let B := Metric.ball z r₀
  have hf : Measurable f := by dsimp [f]; fun_prop
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  change ∫⁻ y, ‖f y‖ₑ ∂μ < ⊤
  have he (y : Ambient n) : ‖f y‖ₑ = ENNReal.ofReal (f y) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  simp_rw [he]
  have hnear := centered_lintegral_ball_rpow_lt_top μ z hr₀ hK hcenter hα hs
  have hfar :=
    (lintegral_globalOuterRegion_rpow_le μ z hr₀ hα.le).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))
  have hb := lintegral_union_le (μ := μ) (fun y => ENNReal.ofReal (f y)) B Bᶜ
  rw [union_compl_self, Measure.restrict_univ] at hb
  exact hb.trans_lt (ENNReal.add_lt_top.mpr ⟨hnear, hfar⟩)

private theorem centered_newtonKernel_integrable {n : ℕ}
    (hn : 3 ≤ n) (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    {s K r₀ : ℝ} (hs : (n : ℝ)-1 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) :
    Integrable (fun y => newtonKernel n (z-y)) μ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := integrable_centered_radial_power_of_frostman μ z
    (by linarith : 0 < (n : ℝ)-2) (by linarith : (n : ℝ)-2 < s) hK hr₀ hcenter
  simpa only [newtonKernel, norm_sub_rev z _, neg_sub] using
    h.div_const (((n : ℝ)-2)*unitSphereArea n)

private theorem centered_newtonKernel_fderiv_integrable {n : ℕ}
    (hn : 3 ≤ n) (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    {s K r₀ : ℝ} (hs : (n : ℝ)-1 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) :
    Integrable (fun y => fderiv ℝ (newtonKernel n) (z-y)) μ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h := integrable_centered_radial_power_of_frostman μ z
    (by linarith : 0 < (n : ℝ)-1) hs hK hr₀ hcenter
  let A := ‖(((n : ℝ)-2)*unitSphereArea n)⁻¹‖ * |2-(n : ℝ)|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hz : ∀ᵐ y ∂μ, z ≠ y := by
    rw [ae_iff]
    have he : {y : Ambient n | ¬ z ≠ y} = {z} := by ext y; simp [eq_comm]
    rw [he]
    exact measure_singleton_eq_zero_of_centered_frostman μ z (by linarith) hr₀ hcenter
  have hdmeas : Measurable (fderiv ℝ (newtonKernel n)) := measurable_fderiv ℝ (newtonKernel n)
  refine (h.const_mul A).mono'
    (hdmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  filter_upwards [hz] with y hy
  simpa only [A, norm_sub_rev z y, neg_sub] using
    norm_fderiv_newtonKernel_le (z-y) (sub_ne_zero.mpr hy)

private theorem integral_le_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ)
    {C : ℝ} (hC : 0 ≤ C) (h : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal C) :
    (∫ y, f y ∂μ) ≤ C := by
  let g (y : α) := max (f y) 0
  have hg : Integrable g μ := hf.sup (integrable_zero α ℝ μ)
  have hfg : (∫ y, f y ∂μ) ≤ ∫ y, g y ∂μ :=
    integral_mono_ae hf hg (ae_of_all _ fun y => le_max_left _ _)
  refine hfg.trans ((ENNReal.ofReal_le_ofReal_iff hC).mp ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun y => le_max_right _ _)]
  simpa [g] using h

set_option maxHeartbeats 700000 in
/-- The Newtonian difference has power decay near a centered Frostman
point where its value vanishes, provided it is nonnegative almost everywhere. -/
theorem exists_uniform_newtonDifference_power_decay_ae_of_center_zero {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (p : Ambient n)
    {s K r₀ r : ℝ} (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n)
    (hK : 0 ≤ K) (hr₀ : 0 < r₀) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hrF : r ≤ r₀/4)
    (hnonneg : ∀ᵐ x : Ambient n ∂volume, 0 ≤ newtonKernel n (x-p) - newtonPotential μ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Ambient n, 2*r ≤ ‖z-p‖ →
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) →
      newtonKernel n (z-p) - newtonPotential μ z = 0 → ∀ᵐ x ∂volume.restrict (Metric.ball z r),
      newtonKernel n (x-p) - newtonPotential μ x ≤ C * ‖x-z‖^(s+2-(n : ℝ)) := by
  let G (x : Ambient n) := newtonKernel n (x-p) - newtonPotential μ x
  let β : ℝ := s+2-(n : ℝ)
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβ₂ : β < 2 := by dsimp [β]; linarith
  let D := ‖(((n : ℝ)-2)*unitSphereArea n)⁻¹‖ *
    (|2-(n : ℝ)| + |(2-(n : ℝ)) * (-(n : ℝ))|) * (2 : ℝ)^(n : ℝ)
  let T := D * (2*r)^(-(n : ℝ))
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨C, hC, hrem⟩ := exists_uniform_lintegral_negNewtonTaylorRemainder_le_frostman
    hn μ hs₀ hs₁ hr₀ hK
  refine ⟨T + C.toReal, add_nonneg hT ENNReal.toReal_nonneg, ?_⟩
  intro z hrp hcenter hz
  have hzp : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < 2*r).trans_le hrp))
  let B := Metric.ball z r
  let dμ (y : Ambient n) := fderiv ℝ (newtonKernel n) (z-y)
  let ℓ := fderiv ℝ (newtonKernel n) (z-p) - ∫ y, dμ y ∂μ
  have hZ := centered_newtonKernel_integrable hn μ z hs₀ hK hr₀ hcenter
  have hL : Integrable dμ μ := centered_newtonKernel_fderiv_integrable hn μ z hs₀ hK hr₀ hcenter
  have hUp : ∀ᵐ x ∂volume.restrict B, G x ≤ ℓ (x-z) + (T+C.toReal)*‖x-z‖^β := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_integrable_newtonKernel_translate_of_isBounded hn μ (Metric.isBounded_ball (x := z) (r := r))]
        with x hx hxμ
    by_cases hxz : x = z
    · subst x
      change G z ≤ _
      simp [G, hz, Real.zero_rpow (by linarith : β ≠ 0)]
    have hxpos : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    have hxsmall : ‖x-z‖ ≤ r := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx).le
    have hx₁ : ‖x-z‖ ≤ 1 := hxsmall.trans hr₁
    have hsep : 2 * ‖x-z‖ ≤ ‖z-p‖ := (mul_le_mul_of_nonneg_left hxsmall (by norm_num)).trans hrp
    have hPole :
        newtonKernel n (x-p) - newtonKernel n (z-p) -
          fderiv ℝ (newtonKernel n) (z-p) (x-z) ≤ T * ‖x-z‖^β := by
      have ht := abs_newtonKernel_taylor_remainder_le x z p hzp hsep
      have hbase : ‖z-p‖^(-(n : ℝ)) ≤ (2*r)^(-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hrp (neg_nonpos.mpr (Nat.cast_nonneg n))
      have hpw : ‖x-z‖^2 ≤ ‖x-z‖^β := by
        rw [← Real.rpow_natCast ‖x-z‖ 2]
        exact Real.rpow_le_rpow_of_exponent_ge hxpos hx₁ (by exact_mod_cast hβ₂.le)
      exact (le_abs_self _).trans (ht.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hbase hD₀) hpw (sq_nonneg _) hT))
    have hEval : Integrable (fun y => dμ y (x-z)) μ :=
      (ContinuousLinearMap.apply ℝ ℝ (x-z)).integrable_comp hL
    have hIntegrable : Integrable (negNewtonTaylorRemainder x z) μ :=
      ((hxμ.sub hZ).sub hEval).neg
    have hRem : (∫ y, negNewtonTaylorRemainder x z y ∂μ) ≤ C.toReal * ‖x-z‖^β := by
      apply integral_le_of_lintegral_ofReal_le hIntegrable (by positivity)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
      exact hrem z hcenter x hxpos (hxsmall.trans hrF)
    have hInt : (∫ y, negNewtonTaylorRemainder x z y ∂μ) =
        -(newtonPotential μ x - newtonPotential μ z - (∫ y, dμ y ∂μ) (x-z)) := by
      change (∫ y, -(((fun y => newtonKernel n (x-y)) - (fun y => newtonKernel n (z-y))) y -
        dμ y (x-z)) ∂μ) = _
      rw [integral_neg, integral_sub (hxμ.sub hZ) hEval]
      simp only [Pi.sub_apply]
      rw [integral_sub hxμ hZ, ← ContinuousLinearMap.integral_apply hL]
      rfl
    rw [hInt] at hRem
    change G x ≤ ℓ (x-z) + _
    simp only [G, ℓ, sub_apply]
    linarith only [hPole, hRem, hz]
  have hlin := linear_eq_zero_of_ae_nonneg_upper_taylor hr hβ ℓ G
    ((ae_restrict_of_ae hnonneg).and hUp)
  simpa only [G, hlin, zero_apply, zero_add, β, B] using hUp

theorem exists_newtonDifference_power_decay_ae_of_center_zero {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (p z : Ambient n)
    {s K r₀ r : ℝ} (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n)
    (hK : 0 ≤ K) (hr₀ : 0 < r₀) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hrF : r ≤ r₀/4) (hrp : 2*r ≤ ‖z-p‖)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s))
    (hz : newtonKernel n (z-p) - newtonPotential μ z = 0)
    (hnonneg : ∀ᵐ x : Ambient n ∂volume, 0 ≤ newtonKernel n (x-p) - newtonPotential μ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict (Metric.ball z r),
      newtonKernel n (x-p) - newtonPotential μ x ≤ C * ‖x-z‖^(s+2-(n : ℝ)) := by
  obtain ⟨C, hC, hf⟩ := exists_uniform_newtonDifference_power_decay_ae_of_center_zero
    hn μ p hs₀ hs₁ hK hr₀ hr hr₁ hrF hnonneg
  exact ⟨C, hC, hf z hrp hcenter hz⟩

/-- The Green decay estimate holds at interior observers as well as almost
everywhere when the Newtonian representative vanishes at the center. -/
theorem exists_uniform_greenNewton_power_decay_of_center_zero {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D) {s K r₀ r : ℝ}
    (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrF : r ≤ r₀/4)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Ambient n, 2*r ≤ ‖z-p‖ →
      (∀ t : ℝ, 0 < t → t ≤ r₀ →
        harmonicMeasure D p (Metric.ball z t) ≤ ENNReal.ofReal (K * t ^ s)) →
      greenNewton D p z = 0 →
      (∀ᵐ x ∂volume.restrict (Metric.ball z r), greenNewton D p x ≤ C * ‖x-z‖^(s+2-(n : ℝ))) ∧
      ∀ x ∈ D ∩ Metric.ball z r, greenNewton D p x ≤ C * ‖x-z‖^(s+2-(n : ℝ)) := by
  letI := Harmonic.harmonicMeasure_isProbabilityMeasure (show 0 < n by omega) p hD hDb
  obtain ⟨C, hC, hb⟩ := exists_uniform_newtonDifference_power_decay_ae_of_center_zero hn
    (harmonicMeasure D p) p hs₀ hs₁ hK hr₀ hr hr₁ hrF
    (greenNewton_nonneg_ae hn p hD hDb)
  refine ⟨C, hC, ?_⟩
  intro z hrp hcenter hz
  have hae := hb z hrp hcenter hz
  let B := Metric.ball z r
  let U := D ∩ B
  let F (x : Ambient n) := C * ‖x-z‖^(s+2-(n : ℝ))
  have hU : IsOpen U := hD.inter Metric.isOpen_ball
  have hSub : U ⊆ (frontier D ∪ {p})ᶜ := by
    rintro x ⟨hx, hxB⟩ (hfront | hpol)
    · exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hfront hx
    · have he : x = p := hpol
      subst x
      have hlt : ‖z-p‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hxB
      linarith
  have hG : ContinuousOn (greenNewton D p) U :=
    (continuousOn_greenNewton_off_frontier hn p hD hDb hp).mono hSub
  have hF : Continuous F :=
    continuous_const.mul
      ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr (by linarith))
  have hmax : (fun x => max (greenNewton D p x) (F x)) =ᵐ[volume.restrict U] F := by
    exact (ae_restrict_of_ae_restrict_of_subset (show U ⊆ B from inter_subset_right) hae).mono
      fun _ hx => max_eq_right hx
  have hEq := Measure.eqOn_open_of_ae_eq hmax hU
    (hG.sup hF.continuousOn) hF.continuousOn
  exact ⟨hae, fun x hx => (le_max_left _ _).trans_eq (hEq hx)⟩

theorem exists_greenNewton_power_decay_of_center_zero {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p z : Ambient n} (hp : p ∈ D) {s K r₀ r : ℝ}
    (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrF : r ≤ r₀/4) (hrp : 2*r ≤ ‖z-p‖)
    (hcenter : ∀ t : ℝ, 0 < t → t ≤ r₀ →
      harmonicMeasure D p (Metric.ball z t) ≤ ENNReal.ofReal (K * t ^ s))
    (hz : greenNewton D p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball z r), greenNewton D p x ≤ C * ‖x-z‖^(s+2-(n : ℝ))) ∧
      ∀ x ∈ D ∩ Metric.ball z r, greenNewton D p x ≤ C * ‖x-z‖^(s+2-(n : ℝ)) := by
  obtain ⟨C, hC, hf⟩ := exists_uniform_greenNewton_power_decay_of_center_zero
    hn hD hDb hp hs₀ hs₁ hK hr₀ hr hr₁ hrF
  exact ⟨C, hC, hf z hrp hcenter hz⟩


end Codimension
