module

public import Codimension.GreenPointwise
import Mathlib.Tactic

@[expose] public section

/-! Boundary attainment of the Green representative at an exit-regular point. -/

open MeasureTheory Set Filter Harmonic
open scoped Topology

namespace Codimension

/-- Boundary regularity expressed by convergence of the first-exit law
against continuous boundary data lifted to the ambient space. -/
def RegularExitAt {n : ℕ} (D : Set (Ambient n)) (z : Ambient n) : Prop :=
  ∀ f : Ambient n → ℝ, Continuous f →
    Tendsto (fun x => ∫ y, f y ∂harmonicMeasure D x) (𝓝[D] z) (𝓝 (f z))

/-- At a regular boundary point, the Green function tends to zero from
the domain if its two interior arguments can be exchanged. This uses a
bounded continuous representative of the kernel on the exit frontier. -/
theorem tendsto_greenNewton_boundary_of_regular_of_symm {n : ℕ}
    {D : Set (Ambient n)} (hD : IsOpen D) {p z : Ambient n} (hp : p ∈ D)
    (hz : z ∈ frontier D) (hreg : RegularExitAt D z)
    (hsymm : ∀ x ∈ D, x ≠ p → greenNewton D p x = greenNewton D x p) :
    Tendsto (greenNewton D p) (𝓝[D] z) (𝓝 0) := by
  obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.mp hD p hp
  have hsep (y : Ambient n) (hy : y ∈ frontier D) : R ≤ ‖p - y‖ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    by_contra! hlt
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hy)
      (hRD (Metric.mem_ball.mpr hlt))
  have hzp : z ≠ p := by
    intro h
    subst z
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hz) hp
  let f (y : Ambient n) := (max R ‖p - y‖) ^ (2 - (n : ℝ)) /
    (((n : ℝ) - 2) * unitSphereArea n)
  have hfc : Continuous f := by
    have hbase : Continuous (fun y : Ambient n => max R ‖p - y‖) :=
      continuous_const.sup (by fun_prop)
    exact (hbase.rpow_const (fun _ => Or.inl
      (ne_of_gt (hR.trans_le (le_max_left _ _))))).div_const _
  have hf (y : Ambient n) (hy : y ∈ frontier D) : f y = newtonKernel n (p - y) := by
    change (max R ‖p - y‖) ^ _ / _ = _
    rw [max_eq_right (hsep y hy), newtonKernel]
  have hHeq (x : Ambient n) (hx : x ∈ D) :
      newtonPotential (harmonicMeasure D x) p = ∫ y, f y ∂harmonicMeasure D x := by
    rw [newtonPotential]
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hx)] with y hy
    exact (hf y hy).symm
  have hH : Tendsto (fun x => newtonPotential (harmonicMeasure D x) p) (𝓝[D] z) (𝓝 (f z)) :=
    (hreg f hfc).congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hHeq x hx).symm)
  have hK : ContinuousAt (fun x => newtonKernel n (p - x)) z := by
    have hinner : ContinuousAt (fun x => p - x) z := by fun_prop
    exact ContinuousAt.comp' (f := fun x => p - x) (x := z)
      (contDiffAt_newtonKernel (k := 0) (sub_ne_zero.mpr hzp.symm)).continuousAt hinner
  have hlim := (hK.tendsto.mono_left nhdsWithin_le_nhds).sub hH
  rw [hf z hz, sub_self] at hlim
  refine hlim.congr' ?_
  have hno : ∀ᶠ x in 𝓝[D] z, x ∈ ({p} : Set (Ambient n))ᶜ :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_compl_singleton.mem_nhds hzp)
  filter_upwards [self_mem_nhdsWithin, hno] with x hx hne
  exact (hsymm x hx hne).symm

end Codimension
