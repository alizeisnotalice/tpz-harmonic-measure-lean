module
public import Codimension.ClockCurvatureFinite
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology Laplacian Gradient

namespace Codimension

set_option maxHeartbeats 1200000 in
/-- Proposition 2.4, formula (2.8), on the actual repaired Green pair. -/
theorem exists_clock_directional_curvature_lower {n : ℕ} (hn : 3 ≤ n)
    {D B K F : Set (Ambient n)} {p : Ambient n}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hp : p ∈ D) (hDc : Dᶜ.Nonempty)
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hK : IsCompact K)
    (hDU : D ⊆ connectedComponentIn (B \ K) p)
    (hF : IsCompact F) (hFn : F.Nonempty)
    {h β β' C C' ρ ρ' b T : ℝ}
    (hh : 0 < h) (hhp : 2*h < Metric.infDist p F)
    (hhB : ∀ z ∈ F, Metric.closedBall z (2*h) ⊆ B)
    (hβ : 1 < β) (hβ' : β < β') (hβ₂ : β < 2)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : 0 < ρ') (hb : 0 < b) (hT : 0 < T)
    (hdec : ∀ x ∈ D, Metric.infDist x K < ρ →
      greenNewton D p x ≤ C*(Metric.infDist x K)^β')
    (hbig : ∀ x ∈ connectedComponentIn (B \ K) p, Metric.infDist x F < ρ' →
      greenNewton (connectedComponentIn (B \ K) p) p x ≤ C'*(Metric.infDist x F)^β') :
    ∃ ψ : Ambient n → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧ EqOn ψ (fun _ => 1) (Metric.cthickening (h/2) F) ∧
      Function.support ψ = Metric.thickening h F ∧
      let U := connectedComponentIn (B \ K) p
      let a := 1-1/β
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
        let V := clockMollifiedGreen U p (t^2)
        let g := gradient V
        let H := fderiv ℝ (fderiv ℝ V)
        let e := fun x => if g x = 0 then EuclideanSpace.basisFun (Fin n) ℝ ⟨0,by omega⟩
          else ‖g x‖⁻¹ • g x
        a*(harmonicMeasure D p F).toReal - ε ≤
          (∫ x in {x | t < V x ∧ V x < 2*T} ∩ Function.support ψ, max 0 (H x (e x) (e x))) /
            Real.log (1/t) := by
  let U := connectedComponentIn (B \ K) p
  let a := (1:ℝ)-1/β
  have ha : 0 < a := by dsimp [a]; apply sub_pos.mpr; rwa [div_lt_one (by linarith)]
  have hU : IsOpen U := (hB.sdiff hK.isClosed).connectedComponentIn
  have hUb : Bornology.IsBounded U :=
    hBb.subset ((connectedComponentIn_subset (B \ K) p).trans sdiff_subset)
  obtain ⟨ψ,hψ,hψ01,hplateau,hsupp,hslope⟩ :=
    exists_clock_slope_sublevel_lower hn hD hDb hp hDc hB hBb hK hDU hF hFn
      hh hhp hhB hβ hβ' hβ₂ hC hρ hρ' hb hT hdec hbig
  have hψc : HasCompactSupport ψ := by
    rw [HasCompactSupport,tsupport,hsupp]
    exact hF.isBounded.thickening.isCompact_closure
  have hsep (x : Ambient n) (hx : x ∈ tsupport ψ) : h ≤ ‖x-p‖ := by
    have hxc : x ∈ Metric.cthickening h F := by
      rw [tsupport,hsupp] at hx
      exact Metric.closure_thickening_subset_cthickening h F hx
    rw [hF.cthickening_eq_biUnion_closedBall hh.le] at hxc
    obtain ⟨z,hzF,hxz⟩ := mem_iUnion₂.mp hxc
    have hxz' : dist x z ≤ h := Metric.mem_closedBall.mp hxz
    have hpz : Metric.infDist p F ≤ dist p z := Metric.infDist_le_dist_of_mem hzF
    have hdist := dist_triangle p x z
    rw [dist_comm p x,show dist x p = ‖x-p‖ from dist_eq_norm x p] at hdist
    linarith
  obtain ⟨C₀,hC₀,hC'⟩ := exists_clockTransition_deriv_bound
  let E := b*(2*T)^a * (∫ x, ‖fderiv ℝ ψ x‖) +
      ((1/2:ℝ)+(C₀/(3*T/4))*(b^2*(2*T)^(2*a)/2))*volume.real (tsupport ψ)
  have hl : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hdt : Tendsto (fun t : ℝ => E / Real.log (1/t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := E)).mul (tendsto_inv_atTop_zero.comp hl)
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t^2 < h ∧ 2*t<T := by
    have hc : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
    have hd : Continuous (fun t : ℝ => 2*t) := continuous_const.mul continuous_id
    have he1 := hc.continuousAt (x := (0:ℝ))
    have he2 := hd.continuousAt (x := (0:ℝ))
    apply mem_nhdsWithin_of_mem_nhds
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, t^2 < h :=
      he1.preimage_mem_nhds (Iio_mem_nhds (by simpa using hh))
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, 2*t<T :=
      he2.preimage_mem_nhds (Iio_mem_nhds (by simpa using hT))
    exact h1.and h2
  refine ⟨ψ,hψ,hψ01,hplateau,hsupp,?_⟩
  dsimp only
  intro ε hε
  have hsl := hslope (ε/(2*a)) (by positivity)
  filter_upwards [hsl,hnear,self_mem_nhdsWithin (s := Ioi (0:ℝ)),
    tendsto_atTop.mp hl 1,hdt.eventually (Iio_mem_nhds (by positivity : 0 < ε/2))]
    with t hs ht htp hlog herr
  have ht₀ : 0 < t := htp
  let V := clockMollifiedGreen U p (t^2)
  let e₀ : Ambient n := EuclideanSpace.basisFun (Fin n) ℝ ⟨0,by omega⟩
  have he₀ : ‖e₀‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one _).le
  have hV := contDiff_clockMollifiedGreen (by omega : 0 < n) hU hUb p (t^2)
  have hVc := hasCompactSupport_clockMollifiedGreen (by omega : 0 < n) hU hUb p (by positivity : 0 < t^2)
  have hΔ : ∀ x ∈ tsupport ψ, 0 ≤ Δ V x := fun x hx =>
    clockMollifiedGreen_laplacian_nonneg_away_pole (by omega) hU hUb
      (by positivity) (ht.1.le.trans (hsep x hx))
  have hfin := integral_clock_curvature_finite ha.le hb ht₀ ht.2 hC₀ hC' (hV.of_le (by simp))
    hVc (hψ.of_le (by simp)) hψc hψ01 hΔ e₀ he₀
  have hp' : 0 < Real.log (1/t) := zero_lt_one.trans_le hlog
  have he' : E / Real.log (1/t) < ε/2 := herr
  let E₁ := ∫ x in {x | V x ∈ Ioo (2*t) T ∧ ‖fderiv ℝ V x‖^2+V x < b^2*(V x)^(2*a)},
    ψ x*‖fderiv ℝ V x‖^2/V x
  let R := ∫ x in {x | t < V x ∧ V x < 2*T} ∩ Function.support ψ,
    max 0 (fderiv ℝ (fderiv ℝ V) x
      (if gradient V x = 0 then e₀ else ‖gradient V x‖⁻¹ • gradient V x)
      (if gradient V x = 0 then e₀ else ‖gradient V x‖⁻¹ • gradient V x))
  change a*E₁ ≤ R + _ + _ at hfin
  have hf : a*E₁ ≤ R+E := by dsimp only [E]; linarith
  have hf' := div_le_div_of_nonneg_right hf hp'.le
  rw [add_div, mul_div_assoc] at hf'
  change (harmonicMeasure D p F).toReal - ε/(2*a) ≤ E₁/Real.log (1/t) at hs
  have heq : a*(ε/(2*a)) = ε/2 := by field_simp
  have hm := mul_le_mul_of_nonneg_left hs ha.le
  rw [mul_sub,heq] at hm
  change a*(harmonicMeasure D p F).toReal - ε ≤ R/Real.log (1/t)
  linarith

end Codimension
