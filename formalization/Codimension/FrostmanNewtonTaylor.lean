module

public import Codimension.FrostmanShell
public import Codimension.NewtonTaylorBounds
import Codimension.GreenRepresentation
import Mathlib.Tactic

@[expose] public section

/-! Integrating Newtonian Taylor remainders against centered Frostman bounds. -/

open MeasureTheory Set
open scoped ENNReal

namespace Codimension

noncomputable def negNewtonTaylorRemainder {n : ℕ} (x z y : Ambient n) : ℝ :=
  -(newtonKernel n (x-y) - newtonKernel n (z-y) -
    fderiv ℝ (newtonKernel n) (z-y) (x-z))

private theorem lintegral_negNewtonTaylorRemainder_le {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) (A : Set (Ambient n)) (x z : Ambient n)
    (hz : ∀ᵐ y ∂μ, z ≠ y) :
    ∫⁻ y in A, ENNReal.ofReal (negNewtonTaylorRemainder x z y) ∂μ ≤
      (∫⁻ y in A, ENNReal.ofReal (newtonKernel n (z-y)) ∂μ) +
        ∫⁻ y in A, ENNReal.ofReal
          ((‖(((n : ℝ)-2) * unitSphereArea n)⁻¹‖ * |2-(n : ℝ)| *
            ‖z-y‖ ^ (1-(n : ℝ))) * ‖x-z‖) ∂μ := by
  calc
    _ ≤ ∫⁻ y in A, ENNReal.ofReal (newtonKernel n (z-y)) +
        ENNReal.ofReal
          ((‖(((n : ℝ)-2) * unitSphereArea n)⁻¹‖ * |2-(n : ℝ)| *
            ‖z-y‖ ^ (1-(n : ℝ))) * ‖x-z‖) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hz] with y hy
      exact (ENNReal.ofReal_le_ofReal (neg_newtonKernel_taylor_remainder_le hn x z y hy)).trans
        ENNReal.ofReal_add_le
    _ = _ := by
      rw [lintegral_add_left]
      exact (measurable_newtonKernel n).ennreal_ofReal.comp (measurable_const.sub measurable_id)

private theorem exists_uniform_lintegral_ball_twice_rpow_le_power {n : ℕ} {s α K r₀ : ℝ}
    (μ : Measure (Ambient n)) (hK : 0 ≤ K)

    (hα : 0 < α) (hs : α < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : Ambient n,
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) →
      ∀ r : ℝ, 0 < r → 2*r ≤ r₀ →
      (∫⁻ y in Metric.ball z (2*r), ENNReal.ofReal (‖y-z‖ ^ (-α)) ∂μ) ≤
        C * ENNReal.ofReal (r^(s-α)) := by
  let G := (1 - ENNReal.ofReal ((2 : ℝ) ^ (α-s)))⁻¹
  have hG : G ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ne_of_gt (tsub_pos_iff_lt.mpr (ennreal_two_rpow_sub_lt_one hs)))
  refine ⟨ENNReal.ofReal (K * (2 : ℝ)^s) * G, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG,
    fun z hcenter r hr hrs => ?_⟩
  have h := centered_lintegral_ball_rpow_le μ z (show 0 < 2*r by positivity) hK
    (fun t ht ht' => hcenter t ht (ht'.trans hrs)) hα
  refine h.trans_eq ?_
  have he : K * (2*r)^(s-α) * (2 : ℝ)^α = (K * (2 : ℝ)^s) * r^(s-α) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    calc
      _ = K * ((2 : ℝ)^(s-α) * (2 : ℝ)^α) * r^(s-α) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
  rw [he, ENNReal.ofReal_mul (by positivity)]
  change _ * _ * G = _
  ac_rfl

theorem exists_uniform_lintegral_near_negNewtonTaylorRemainder_le {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) {s K r₀ : ℝ}
    (hs : (n : ℝ)-1 < s) (hK : 0 ≤ K) (hr₀ : 0 < r₀)
 :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : Ambient n,
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) →
      ∀ x : Ambient n, 0 < ‖x-z‖ → 2*‖x-z‖ ≤ r₀ →
      (∫⁻ y in Metric.ball z (2*‖x-z‖), ENNReal.ofReal (negNewtonTaylorRemainder x z y) ∂μ)
        ≤ C * ENNReal.ofReal (‖x-z‖^(s+2-(n : ℝ))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let α₀ := (n : ℝ)-2
  let α₁ := (n : ℝ)-1
  let c₀ := (((n : ℝ)-2) * unitSphereArea n)⁻¹
  let c₁ := ‖c₀‖ * |2-(n : ℝ)|
  have hGamma := Real.Gamma_pos_of_pos (show 0 < (n : ℝ)/2 by linarith)
  have hc₀ : 0 ≤ c₀ := by
    apply inv_nonneg.mpr (mul_nonneg (by linarith) _)
    unfold unitSphereArea
    positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  obtain ⟨C₀, hC₀, hf₀⟩ := exists_uniform_lintegral_ball_twice_rpow_le_power μ hK
    (show 0 < α₀ by dsimp [α₀]; linarith) (show α₀ < s by dsimp [α₀]; linarith)
  obtain ⟨C₁, hC₁, hf₁⟩ := exists_uniform_lintegral_ball_twice_rpow_le_power μ hK
    (show 0 < α₁ by dsimp [α₁]; linarith) hs
  refine ⟨ENNReal.ofReal c₀ * C₀ + ENNReal.ofReal c₁ * C₁, ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₁⟩,
    fun z hcenter x hx hx₀ => ?_⟩
  have hz : ∀ᵐ y ∂μ, z ≠ y := by
    rw [ae_iff]
    have he : {y : Ambient n | ¬ z ≠ y} = {z} := by
      ext y
      simp [eq_comm]
    rw [he]
    exact measure_singleton_eq_zero_of_centered_frostman μ z (by linarith) hr₀ hcenter
  let r := ‖x-z‖
  let B := Metric.ball z (2*r)
  have h₀ (y : Ambient n) : newtonKernel n (z-y) = c₀ * ‖y-z‖^(-α₀) := by
    rw [newtonKernel, norm_sub_rev z y, div_eq_mul_inv, mul_comm]
    congr 2
    dsimp [α₀]
    ring
  have h₁ (y : Ambient n) :
      (c₁ * ‖z-y‖^(1-(n : ℝ))) * r = (c₁*r) * ‖y-z‖^(-α₁) := by
    rw [norm_sub_rev z y, show 1-(n : ℝ) = -α₁ by dsimp [α₁]; ring]
    ring
  have hpow : (s-α₀) = s+2-(n : ℝ) := by dsimp [α₀]; ring
  have hp : ENNReal.ofReal r * ENNReal.ofReal (r^(s-α₁)) = ENNReal.ofReal (r^(s-α₀)) := by
    rw [← ENNReal.ofReal_mul hx.le]
    congr 1
    calc
      _ = r^(1 : ℝ) * r^(s-α₁) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hx]
        congr 1
        dsimp [α₀, α₁]
        ring
  have hi := lintegral_negNewtonTaylorRemainder_le hn μ B x z hz
  change _ ≤ (∫⁻ y in B, ENNReal.ofReal (newtonKernel n (z-y)) ∂μ) +
    (∫⁻ y in B, ENNReal.ofReal ((c₁ * ‖z-y‖^(1-(n : ℝ))) * r) ∂μ) at hi
  simp only [h₀, h₁, ENNReal.ofReal_mul hc₀, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hi
  have hc₁r : 0 ≤ c₁*r := mul_nonneg hc₁ hx.le
  have hi₁ : (∫⁻ y in B, ENNReal.ofReal ((c₁*r)*‖y-z‖^(-α₁)) ∂μ) =
      ENNReal.ofReal (c₁*r) * ∫⁻ y in B, ENNReal.ofReal (‖y-z‖^(-α₁)) ∂μ := by
    simp_rw [ENNReal.ofReal_mul hc₁r]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hi₁] at hi
  calc
    _ ≤ ENNReal.ofReal c₀ * (∫⁻ y in B, ENNReal.ofReal (‖y-z‖^(-α₀)) ∂μ) +
        ENNReal.ofReal (c₁*r) * (∫⁻ y in B, ENNReal.ofReal (‖y-z‖^(-α₁)) ∂μ) := hi
    _ ≤ ENNReal.ofReal c₀ * (C₀ * ENNReal.ofReal (r^(s-α₀))) +
        ENNReal.ofReal (c₁*r) * (C₁ * ENNReal.ofReal (r^(s-α₁))) := by
      gcongr
      · exact hf₀ z hcenter r hx hx₀
      · exact hf₁ z hcenter r hx hx₀
    _ = _ := by
      rw [ENNReal.ofReal_mul hc₁, ← hpow]
      have hfac :
          (ENNReal.ofReal c₁ * ENNReal.ofReal r) * (C₁ * ENNReal.ofReal (r^(s-α₁))) =
            (ENNReal.ofReal c₁ * C₁) * (ENNReal.ofReal r * ENNReal.ofReal (r^(s-α₁))) := by ac_rfl
      rw [hfac, hp, ← mul_assoc, ← add_mul]

theorem exists_uniform_lintegral_far_negNewtonTaylorRemainder_le {n : ℕ}
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {s K r₀ : ℝ} (hs : s < (n : ℝ)) (hr₀ : 0 < r₀) (hK : 0 ≤ K)
 :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : Ambient n,
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) →
      ∀ x : Ambient n,
      0 < ‖x-z‖ → ‖x-z‖ ≤ r₀/4 →
      (∫⁻ y in (Metric.ball z (2 * ‖x-z‖))ᶜ, ENNReal.ofReal (negNewtonTaylorRemainder x z y) ∂μ)
        ≤ C * ENNReal.ofReal (‖x-z‖ ^ (s+2-(n : ℝ))) := by
  obtain ⟨C, hC, hfar⟩ := exists_uniform_lintegral_globalFar_rpow_le_power μ hr₀ hK
    (Nat.cast_nonneg n) hs
  let D := ‖(((n : ℝ)-2) * unitSphereArea n)⁻¹‖ *
    (|2-(n : ℝ)| + |(2-(n : ℝ)) * (-(n : ℝ))|) * (2 : ℝ)^(n : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨ENNReal.ofReal D * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun z hcenter x hx hx₀ => ?_⟩
  let r := ‖x-z‖
  let F := (Metric.ball z (2*r))ᶜ
  let w (y : Ambient n) := ENNReal.ofReal (‖y-z‖ ^ (-(n : ℝ)))
  have hnneg (y : Ambient n) (hy : y ∈ F) :
      ENNReal.ofReal (negNewtonTaylorRemainder x z y) ≤ ENNReal.ofReal (D * r^2) * w y := by
    have hsep : 2 * r ≤ ‖y-z‖ := by
      simpa only [F, mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] using hy
    have hsep' : 2 * r ≤ ‖z-y‖ := by simpa only [norm_sub_rev] using hsep
    have hzy : z ≠ y := sub_ne_zero.mp (norm_pos_iff.mp ((by positivity : 0 < 2*r).trans_le hsep'))
    have ht := abs_newtonKernel_taylor_remainder_le x z y hzy hsep'
    have ht' : negNewtonTaylorRemainder x z y ≤ D * ‖y-z‖ ^ (-(n : ℝ)) * r^2 := by
      calc
        _ ≤ |negNewtonTaylorRemainder x z y| := le_abs_self _
        _ ≤ _ := by simpa only [negNewtonTaylorRemainder, abs_neg, norm_sub_rev, D, r] using ht
    exact (ENNReal.ofReal_le_ofReal ht').trans_eq (by
      rw [show D * ‖y-z‖ ^ (-(n : ℝ)) * r^2 = (D*r^2) * ‖y-z‖ ^ (-(n : ℝ)) by ring,
        ENNReal.ofReal_mul (by positivity)])
  have hrad : ENNReal.ofReal (r^2) * ENNReal.ofReal (r^(s-(n : ℝ))) =
      ENNReal.ofReal (r^(s+2-(n : ℝ))) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r), ← Real.rpow_natCast r 2, ← Real.rpow_add hx]
    congr 2
    push_cast
    ring
  calc
    _ ≤ ∫⁻ y in F, ENNReal.ofReal (D * r^2) * w y ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet.compl).mono hnneg)
    _ = ENNReal.ofReal (D * r^2) * ∫⁻ y in F, w y ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D * r^2) * (C * ENNReal.ofReal (r^(s-(n : ℝ)))) := by
      gcongr
      exact hfar z hcenter r hx hx₀
    _ = _ := by
      rw [ENNReal.ofReal_mul hD, ← hrad]
      ac_rfl

/-- The integrated upper Newton remainder at a centered Frostman point.
The coefficient is uniform over all sufficiently small observer distances. -/
theorem exists_uniform_lintegral_negNewtonTaylorRemainder_le_frostman {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ]
    {s K r₀ : ℝ} (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n)
    (hr₀ : 0 < r₀) (hK : 0 ≤ K)
 :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z : Ambient n,
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) →
      ∀ x : Ambient n, 0 < ‖x-z‖ → ‖x-z‖ ≤ r₀/4 →
      (∫⁻ y, ENNReal.ofReal (negNewtonTaylorRemainder x z y) ∂μ) ≤
        C * ENNReal.ofReal (‖x-z‖^(s+2-(n : ℝ))) := by
  obtain ⟨C₀, hC₀, hnear⟩ :=
    exists_uniform_lintegral_near_negNewtonTaylorRemainder_le hn μ hs₀ hK hr₀
  obtain ⟨C₁, hC₁, hfar⟩ :=
    exists_uniform_lintegral_far_negNewtonTaylorRemainder_le μ hs₁ hr₀ hK
  refine ⟨C₀+C₁, ENNReal.add_ne_top.mpr ⟨hC₀, hC₁⟩, fun z hcenter x hx hsmall => ?_⟩
  let B := Metric.ball z (2*‖x-z‖)
  let f (y : Ambient n) := ENNReal.ofReal (negNewtonTaylorRemainder x z y)
  have h := lintegral_union_le (μ := μ) f B Bᶜ
  rw [union_compl_self, Measure.restrict_univ] at h
  exact h.trans ((add_le_add (hnear z hcenter x hx (by linarith)) (hfar z hcenter x hx hsmall)).trans_eq
    (add_mul _ _ _).symm)

theorem exists_lintegral_negNewtonTaylorRemainder_le_frostman {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (Ambient n)) [IsFiniteMeasure μ] (z : Ambient n)
    {s K r₀ : ℝ} (hs₀ : (n : ℝ)-1 < s) (hs₁ : s < n)
    (hr₀ : 0 < r₀) (hK : 0 ≤ K)
    (hcenter : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      μ (Metric.ball z ρ) ≤ ENNReal.ofReal (K * ρ ^ s)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : Ambient n, 0 < ‖x-z‖ → ‖x-z‖ ≤ r₀/4 →
      (∫⁻ y, ENNReal.ofReal (negNewtonTaylorRemainder x z y) ∂μ) ≤
        C * ENNReal.ofReal (‖x-z‖^(s+2-(n : ℝ))) := by
  obtain ⟨C, hC, hB⟩ := exists_uniform_lintegral_negNewtonTaylorRemainder_le_frostman
    hn μ hs₀ hs₁ hr₀ hK
  exact ⟨C, hC, hB z hcenter⟩


end Codimension
