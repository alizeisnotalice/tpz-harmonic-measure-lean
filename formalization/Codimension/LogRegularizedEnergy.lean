module

public import Codimension.LogGeneratorIntegrable
public import Codimension.IntegrableLaplacian
import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Filter Harmonic Function
open scoped ENNReal Topology Laplacian

namespace Codimension

/-- Integrating the actual regularized log yields a lower bound for its
interior energy up to a shift-independent error. The constant is explicit
only for audit convenience; it disappears upon logarithmic normalization. -/
theorem green_regularized_energy_lower {n : ℕ} (hn : 3 ≤ n)
    {D U F : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDc : Dᶜ.Nonempty) (hF : MeasurableSet F) {p : Ambient n} (hp : p ∈ D)
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc 0 1) (hψp : ψ =ᶠ[𝓝 p] fun _ => 0)
    (hψF : EqOn ψ (fun _ => 1) F)
    {A β C r P Q t : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hr : 0 < r)
    (ht : 0 < t) (ht₁ : t ≤ 1)
    (hheight : ∀ x ∈ (D \ {p}) ∩ tsupport ψ, greenNewton U p x ∈ Icc 0 A)
    (hP : ∀ x, ‖fderiv ℝ ψ x‖ ≤ P) (hQ : ∀ x, |Δ ψ x| ≤ Q)
    (hdec : ∀ x ∈ U, Metric.infDist x F < r →
      greenNewton U p x ≤ C * (Metric.infDist x F)^β) :
    let E := (D \ {p}) ∩ tsupport ψ
    let u := greenNewton U p
    let m := (volume E).toReal
    let err := max 0 (Real.log (A+1)) + (2*n*P)*(m + A) +
      Q*max 1 (A*Real.log (A+1))*m
    (harmonicMeasure D p F).toReal * Real.log (1/t) - err ≤
      ∫ x in E, greenNewton D p x * ψ x * ‖fderiv ℝ u x‖^2 / (u x+t)^2 := by
  let E := (D \ {p}) ∩ tsupport ψ
  let V := D \ {p}
  let u := greenNewton U p
  let G := greenNewton D p
  let g := greenLogGenerator D U p ψ t
  let v := fun x => ‖fderiv ℝ u x‖^2
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let q := fun x => 2 * ∑ i, (fderiv ℝ ψ x) (b i) * (fderiv ℝ u x) (b i)
  let e := fun x => G x * ψ x * v x/(u x+t)^2
  let c := fun x => G x * (q x/(u x+t))
  let l := fun x => G x * (Real.log (u x+t)*Δ ψ x)
  let k := 2*(n:ℝ)*P
  let L := Q*max 1 (A*Real.log (A+1))
  let M := max 0 (Real.log (A+1))
  let m := (volume E).toReal
  have hV : IsOpen V := hD.sdiff isClosed_singleton
  have hE : MeasurableSet E := hV.measurableSet.inter (isClosed_tsupport ψ).measurableSet
  have hEV : E ⊆ V := inter_subset_left
  have hEU : E ⊆ U \ {p} := fun _ hx => ⟨hDU hx.1.1,hx.1.2⟩
  have hEb : Bornology.IsBounded E := hDb.subset fun _ hx => hx.1.1
  letI : IsFiniteMeasure ((volume : Measure (Ambient n)).restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  have hSub {S : Set (Ambient n)} (hS : IsOpen S) (hDS : D ⊆ S) :
      V ⊆ (frontier S ∪ {p})ᶜ := by
    rintro x ⟨hx,hpx⟩ (hf | he)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hS) hf) (hDS hx)
    · exact hpx he
  have hpos (x : Ambient n) (hx : x ∈ V) : 0 < u x+t :=
    add_pos_of_nonneg_of_pos (greenNewton_nonneg_off_frontier hn p hU hUb (hDU hp)
      x (hSub hU hDU hx)) ht
  have hG₀ (x : Ambient n) (hx : x ∈ V) : 0 ≤ G x :=
    greenNewton_nonneg_off_frontier hn p hD hDb hp x (hSub hD Subset.rfl hx)
  have hGu (x : Ambient n) (hx : x ∈ V) : G x ≤ u x :=
    greenNewton_le_of_domain_subset hn hD hU hDb hUb hDU hp x hx
  have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u V :=
    (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb (hDU hp)).mono
      (hSub hU hDU)
  have hG : ContinuousOn G V :=
    (continuousOn_greenNewton_off_frontier hn p hD hDb hp).mono (hSub hD Subset.rfl)
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hDψ : Continuous (fderiv ℝ ψ) := hψ₁.continuous_fderiv (by norm_num)
  have hdu := ((contDiffOn_infty_iff_fderiv_of_isOpen hV).mp hu).2.continuousOn
  have hvc : ContinuousOn v V := hdu.norm.pow 2
  have hq : ContinuousOn q V := by
    apply continuousOn_const.mul
    apply continuousOn_finsetSum
    intro i _
    exact ((hDψ.continuousOn).clm_apply continuousOn_const).mul
      (hdu.clm_apply continuousOn_const)
  have hshift : ContinuousOn (fun x => u x+t) V := hu.continuousOn.add continuousOn_const
  have hec : ContinuousOn e V := ((hG.mul hψ.continuous.continuousOn).mul hvc).div
    (hshift.pow 2) (fun x hx => (sq_pos_of_pos (hpos x hx)).ne')
  have hcc : ContinuousOn c V := hG.mul (hq.div hshift (fun x hx => (hpos x hx).ne'))
  have hlc : ContinuousOn l V := hG.mul ((hshift.log (fun x hx => (hpos x hx).ne')).mul
    (continuous_laplacian_of_contDiff_two (hψ.of_le (by simp))).continuousOn)
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans (hP p)
  have hQ₀ : 0 ≤ Q := (abs_nonneg _).trans (hQ p)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hL : 0 ≤ L := mul_nonneg hQ₀ ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _))
  have hqbound (x : Ambient n) : |q x| ≤ k * ‖fderiv ℝ u x‖ := by
    have hh := abs_sum_basis_mul_le (fderiv ℝ ψ x) (fderiv ℝ u x)
    dsimp only at hh
    rw [show q x = 2 * (∑ i, (fderiv ℝ ψ x) (b i) * (fderiv ℝ u x) (b i)) from rfl,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h' := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP x) (by positivity))
        (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)
    convert h' using 1 <;> (dsimp [k]; ring)
  have hvi : IntegrableOn v E :=
    integrableOn_greenGradient_sq_of_heightBand hn hU hUb (hDU hp) hE hEU hheight
  have hviA : (∫ x in E, v x) ≤ A := by
    have hh := greenGradient_lintegral_le_of_heightBand hn hU hUb (hDU hp) hE hEU le_rfl hheight
    rw [← ofReal_integral_eq_lintegral_ofReal hvi (ae_of_all _ fun x => sq_nonneg _)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp (by simpa only [sub_zero] using hh)
  have hEne (x : Ambient n) (hx : x ∈ E) : 0 ≤ e x :=
    div_nonneg (mul_nonneg (mul_nonneg (hG₀ x hx.1) (hψ01 x).1) (sq_nonneg _)) (sq_nonneg _)
  have hei : IntegrableOn e E := by
    apply (hvi.const_mul (1/t)).mono' ((hec.mono hEV).aestronglyMeasurable hE)
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hEne x hx)]
    exact weighted_log_energy_le (hG₀ x hx.1) (hGu x hx.1) (hψ01 x) ht
  have hciBound (x : Ambient n) (hx : x ∈ E) : |c x| ≤ k*(1+v x) :=
    weighted_log_cross_abs_le (hG₀ x hx.1) (hGu x hx.1) (norm_nonneg _) hk ht (hqbound x)
  have hciDom : IntegrableOn (fun x => k*(1+v x)) E :=
    ((integrable_const 1).add hvi).const_mul k
  have hci : IntegrableOn c E := by
    apply hciDom.mono' ((hcc.mono hEV).aestronglyMeasurable hE)
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [Real.norm_eq_abs] using hciBound x hx
  have hliBound (x : Ambient n) (hx : x ∈ E) : |l x| ≤ L :=
    weighted_log_laplacianCutoff_abs_le (hG₀ x hx.1) (hGu x hx.1)
      (hheight x hx).2 hQ₀ ht ht₁ (hQ x)
  have hli : IntegrableOn l E := by
    apply (integrable_const L).mono' ((hlc.mono hEV).aestronglyMeasurable hE)
    filter_upwards [ae_restrict_mem hE] with x hx
    simpa only [Real.norm_eq_abs] using hliBound x hx
  have hclo : -(k*(m+A)) ≤ ∫ x in E, c x := by
    have hh : (∫ x in E, -(k*(1+v x))) ≤ ∫ x in E, c x := by
      apply integral_mono_ae hciDom.neg hci
      filter_upwards [ae_restrict_mem hE] with x hx
      exact neg_le_of_abs_le (hciBound x hx)
    simp only [integral_neg, integral_const_mul] at hh
    rw [integral_add (integrable_const _) hvi, setIntegral_const, measureReal_def, smul_eq_mul,
      mul_one] at hh
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add_right hviA m) hk)).trans hh
  have hllo : -(L*m) ≤ ∫ x in E, l x := by
    have hh : (∫ _ in E, -L) ≤ ∫ x in E, l x := by
      apply integral_mono_ae (integrable_const _) hli
      filter_upwards [ae_restrict_mem hE] with x hx
      exact neg_le_of_abs_le (hliBound x hx)
    rw [setIntegral_const, measureReal_def, smul_eq_mul] at hh
    linarith
  have gint := greenLogGenerator_integrable hn hD hU hDb hUb hDU hp hψ hψ01 hψp
    ht ht₁ hheight hP hQ
  have hupper := greenLogGenerator_integral_upper hn hD hU hDU hDb hUb hDc hF hp
    hψ (fun x => (hψ01 x).1) (fun x => (hψ01 x).2) hψp hψF hA hβ hr ht ht₁
    (fun x hx hne => hheight x ⟨⟨hx,fun he => hne
      ((mem_singleton_iff.mp he).symm ▸ hψp.eq_of_nhds)⟩,
        subset_closure (mem_support.mpr hne)⟩) hdec gint
  have hsplit : (∫ x, G x * g x) = -(∫ x in E, e x) + (∫ x in E, c x) +
      (∫ x in E, l x) := by
    calc
      _ = ∫ x, E.indicator (fun y => - e y + c y + l y) x := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]
          change G x * g x = -e x + c x + l x
          rw [show g x = D.indicator (Δ (greenLogTest D U p ψ t)) x from rfl,
            indicator_of_mem hx.1.1,
            laplacian_greenLogTest_of_interior hn hD hU hDb hUb hDU hp hx.1 hψ ht]
          dsimp only [e,c,l,q,v,u,G,b]
          ring
        · rw [indicator_of_notMem hx]
          change G x * g x = 0
          rw [show g x = 0 from greenLogGenerator_eq_zero_off hp hψp t hx,mul_zero]
      _ = _ := by
        rw [integral_indicator hE]
        have h1 := integral_add (hei.neg.add hci) hli
        have h2 := integral_add hei.neg hci
        simp only [Pi.add_apply,Pi.neg_apply] at h1 h2
        rw [h1,h2,integral_neg]
  change (∫ x, G x * g x) ≤ _ at hupper
  rw [hsplit] at hupper
  change (harmonicMeasure D p F).toReal * Real.log (1/t) -
    (M + k*(m+A) + L*m) ≤ ∫ x in E, e x
  rw [one_div,Real.log_inv]
  linarith

end Codimension
