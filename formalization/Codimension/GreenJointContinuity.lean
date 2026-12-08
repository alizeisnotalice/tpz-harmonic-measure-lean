module

public import Codimension.HarmonicExitContinuity
public import Codimension.OccupationSymmetry
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Filter Harmonic
open scoped ENNReal Topology

namespace Codimension

theorem continuousWithinAt_joint_newtonExitPotential {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p y : Ambient n} (hp : p ∈ D) (hy : y ∈ D) :
    ContinuousWithinAt (fun q : Ambient n × Ambient n =>
      newtonPotential (harmonicMeasure D q.1) q.2) (D ×ˢ D) (p,y) := by
  have hn0 : 0 < n := by omega
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD y hy
  let r := R/2
  have hr : 0 < r := half_pos hR
  let den := ((n : ℝ)-2) * unitSphereArea n
  have hden : 0 ≤ den := by
    unfold den unitSphereArea
    have hΓ := Real.Gamma_pos_of_pos (show 0 < (n : ℝ)/2 by linarith)
    exact mul_nonneg (by linarith) (by positivity)
  let K := fun q : Ambient n × Ambient n =>
    (max r ‖q.1-q.2‖)^(2-(n : ℝ)) / den
  have hK : Continuous K := by
    have hc : Continuous (fun q : Ambient n × Ambient n => max r ‖q.1-q.2‖) :=
      continuous_const.sup ((continuous_fst.sub continuous_snd).norm)
    exact (hc.rpow_const (fun _ => Or.inl (hr.trans_le (le_max_left _ _)).ne')).div_const _
  let B := r^(2-(n : ℝ)) / den
  have hB : 0 ≤ B := by dsimp [B]; exact div_nonneg (Real.rpow_nonneg hr.le _) hden
  have hKb (q : Ambient n × Ambient n) : ‖K q‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (Real.rpow_nonneg (hr.le.trans (le_max_left _ _)) _) hden)]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (by linarith)) hden
  let S := Metric.closedBall y r ×ˢ frontier D
  have hFc : IsCompact (frontier D) :=
    hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hSc : IsCompact S := (isCompact_closedBall y r).prod hFc
  have hUn := Metric.uniformContinuousOn_iff.mp (hSc.uniformContinuousOn_of_continuous hK.continuousOn)
  have hclip (x z : Ambient n) (hx : x ∈ Metric.closedBall y r) (hz : z ∈ frontier D) :
      K (x,z) = newtonKernel n (x-z) := by
    have hyz : R ≤ dist y z := by
      by_contra! hh
      exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hz)
        (hball (Metric.mem_ball.mpr (by rwa [dist_comm])))
    have ht := dist_triangle y x z
    have hyx : dist y x ≤ r := by rw [dist_comm]; exact hx
    have hsep : r ≤ ‖x-z‖ := by
      rw [← dist_eq_norm]
      dsimp [r] at *
      linarith
    unfold K newtonKernel den
    rw [max_eq_right hsep]
  have hrepr (x w : Ambient n) (hx : x ∈ D) (hw : w ∈ Metric.closedBall y r) :
      newtonPotential (harmonicMeasure D x) w =
        ∫ z, K (w,z) ∂harmonicMeasure D x := by
    unfold newtonPotential
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hx)] with z hz
    exact (hclip w z hw hz).symm
  have hfixed : ContinuousWithinAt (fun x => ∫ z, K (y,z) ∂harmonicMeasure D x) D p :=
    continuousOn_integral_harmonicMeasure_bounded hn0 hD hDb
      (hK.comp (continuous_const.prodMk continuous_id)).measurable B hB
      (fun z => hKb (y,z)) p hp
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hdelta⟩ := hUn (ε/3) (by positivity)
  obtain ⟨η, hη, heta⟩ := Metric.continuousWithinAt_iff.mp hfixed (ε/3) (by positivity)
  refine ⟨min r (min δ η), lt_min hr (lt_min hδ hη), ?_⟩
  rintro ⟨q,w⟩ hqw hdist
  have hdq : dist q p < η :=
    ((le_max_left _ _).trans_lt (show max (dist q p) (dist w y) < _ from hdist)).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hdw : dist w y < min r δ :=
    lt_min (((le_max_right _ _).trans_lt (show max (dist q p) (dist w y) < _ from hdist)).trans_le
      (min_le_left _ _))
      (((le_max_right _ _).trans_lt (show max (dist q p) (dist w y) < _ from hdist)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))
  have hw : w ∈ Metric.closedBall y r := (lt_min_iff.mp hdw).1.le
  have hyy : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hr.le
  let μ := harmonicMeasure D q
  letI : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure hn0 q hD hDb
  have hb (a : Ambient n) : Integrable (fun z => K (a,z)) μ :=
    (integrable_const B).mono' (hK.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => hKb (a,z))
  have hd : dist (∫ z, K (w,z) ∂μ) (∫ z, K (y,z) ∂μ) ≤ ε/3 := by
    rw [dist_eq_norm, ← integral_sub (hb w) (hb y)]
    have hbnd : ∀ᵐ z ∂μ, ‖K (w,z)-K (y,z)‖ ≤ ε/3 := by
      filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hqw.1)] with z hz
      rw [← dist_eq_norm]
      exact (hdelta (w,z) (show (w,z) ∈ S from ⟨hw,hz⟩) (y,z) (show (y,z) ∈ S from ⟨hyy,hz⟩)
        (by simpa [Prod.dist_eq] using (lt_min_iff.mp hdw).2)).le
    simpa using norm_integral_le_of_norm_le_const (μ := μ) hbnd
  change dist (newtonPotential μ w) (newtonPotential (harmonicMeasure D p) y) < ε
  rw [hrepr q w hqw.1 hw, hrepr p y hp hyy]
  exact (dist_triangle _ (∫ z, K (y,z) ∂μ) _).trans_lt (by
    have hh := heta hqw.1 hdq
    change dist (∫ z, K (y,z) ∂μ) (∫ z, K (y,z) ∂harmonicMeasure D p) < ε/3 at hh
    linarith)

theorem continuousWithinAt_greenNewton_joint {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {p y : Ambient n} (hp : p ∈ D) (hy : y ∈ D) (hpy : p ≠ y) :
    ContinuousWithinAt (fun q : Ambient n × Ambient n => greenNewton D q.1 q.2)
      (D ×ˢ D) (p,y) := by
  have hnw := (contDiffAt_newtonKernel (k := 0) (sub_ne_zero.mpr hpy.symm)).continuousAt
  have hcont : ContinuousAt (fun q : Ambient n × Ambient n => newtonKernel n (q.2-q.1)) (p,y) :=
    ContinuousAt.comp' (f := fun q : Ambient n × Ambient n => q.2-q.1) (x := (p,y)) hnw (show ContinuousAt (fun q : Ambient n × Ambient n => q.2-q.1) (p,y) from
      (continuous_snd.sub continuous_fst).continuousAt)
  exact hcont.continuousWithinAt.sub (continuousWithinAt_joint_newtonExitPotential hn hD hDb hp hy)

end Codimension
