module
public import Codimension.TorusDerivativeDescent
public import Codimension.TorusLatticeSeparation
import Mathlib.Tactic

@[expose] public section
open Set Filter
open scoped Topology

namespace Codimension

theorem finite_torusLatticeVec_norm_le (n : ℕ) (R : ℝ) :
    {m : Fin n → ℤ | ‖torusLatticeVec m‖ ≤ R}.Finite := by
  let N := ⌈R⌉
  refine (Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-N) N)).subset ?_
  intro m hm i
  have hm' : ‖torusLatticeVec m‖ ≤ R := hm
  have hX : (m i : ℝ)^2 ≤ ‖torusLatticeVec m‖^2 := by
    unfold torusLatticeVec
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)
  have hX' : |(m i : ℝ)| ≤ ‖torusLatticeVec m‖ := by
    nlinarith only [hX,sq_abs (m i : ℝ),abs_nonneg (m i : ℝ),norm_nonneg (torusLatticeVec m)]
  have h : |(m i : ℝ)| ≤ (N : ℝ) := hX'.trans (hm'.trans (Int.le_ceil R))
  have hi : |m i| ≤ N := by exact_mod_cast h
  exact abs_le.mp hi

noncomputable def unitPeriodize {n : ℕ} (F : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  ∑' m : Fin n → ℤ, F (x+torusLatticeVec m)

theorem torusLatticeVec_add {n : ℕ} (p m : Fin n → ℤ) :
    torusLatticeVec (p+m) = torusLatticeVec p + torusLatticeVec m := by
  ext i
  exact Int.cast_add _ _

theorem unitPeriodize_periodic {n : ℕ} (F : Ambient n → ℝ) (x : Ambient n) (p : Fin n → ℤ) :
    unitPeriodize F (x+torusLatticeVec p) = unitPeriodize F x := by
  unfold unitPeriodize
  let e := Equiv.addLeft p
  have h := e.tsum_eq (fun m : Fin n → ℤ => F (x+torusLatticeVec m))
  change (∑' m : Fin n → ℤ, F (x+torusLatticeVec (p+m))) = _ at h
  simpa only [torusLatticeVec_add,add_assoc] using h

theorem locally_unitPeriodize_eq_finite_sum {n : ℕ} (F : Ambient n → ℝ)
    (R : ℝ) (hR : ∀ x, R < ‖x‖ → F x = 0) (x : Ambient n) :
    ∃ S : Finset (Fin n → ℤ), unitPeriodize F =ᶠ[𝓝 x] fun y => ∑ m ∈ S, F (y+torusLatticeVec m) := by
  classical
  let A := R+‖x‖+1
  let T : Set (Fin n → ℤ) := {m | ‖torusLatticeVec m‖ ≤ A}
  have hT : T.Finite := finite_torusLatticeVec_norm_le n A
  refine ⟨hT.toFinset,?_⟩
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 1 by norm_num)] with y hy
  unfold unitPeriodize
  refine tsum_eq_sum (s := hT.toFinset) fun m hm => ?_
  have hA : A < ‖torusLatticeVec m‖ := lt_of_not_ge fun h => hm (hT.mem_toFinset.mpr h)
  have hyx : ‖y-x‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
  have hy' : ‖y‖ < ‖x‖+1 := by
    calc
      ‖y‖ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
      _ < _ := by linarith
  apply hR
  have h := norm_sub_le (y+torusLatticeVec m) y
  rw [add_sub_cancel_left] at h
  dsimp [A] at hA
  linarith

theorem contDiff_unitPeriodize {n : ℕ} {k : WithTop ℕ∞} (F : Ambient n → ℝ)
    (hF : ContDiff ℝ k F) (R : ℝ) (hR : ∀ x, R < ‖x‖ → F x = 0) :
    ContDiff ℝ k (unitPeriodize F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S,hS⟩ := locally_unitPeriodize_eq_finite_sum F R hR x
  have hg : ContDiff ℝ k (fun y => ∑ m ∈ S, F (y+torusLatticeVec m)) :=
    ContDiff.sum fun m _ => hF.comp (contDiff_id.add contDiff_const)
  exact hg.contDiffAt.congr_of_eventuallyEq hS

theorem exists_global_bound_of_periodic_continuous {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] (F : Ambient n → Y) (hF : Continuous F)
    (hp : ∀ x (m : Fin n → ℤ), F (x+torusLatticeVec m) = F x) :
    ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := by
  let K : Set (Fin n → ℝ) := univ.pi fun _ => Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (hF.comp (PiLp.continuous_toLp 2 _)).continuousOn
  refine ⟨C,?_⟩
  intro x
  let y := unitTorusSection (Fin n) (unitTorusQuotient _ (WithLp.ofLp x))
  have hy : y ∈ K := by
    intro i _
    have h : y i ∈ Ioc (0:ℝ) 1 :=
      by simpa only [zero_add,y,unitTorusSection] using (AddCircle.measurableEquivIoc (1:ℝ) 0 (unitTorusQuotient _ (WithLp.ofLp x) i)).property
    exact ⟨h.1.le,h.2⟩
  obtain ⟨m,hm⟩ := unitTorusQuotient_eq_implies_lattice (WithLp.ofLp x) y
    (unitTorusQuotient_unitTorusSection _ _).symm
  have hx : x = WithLp.toLp 2 y + torusLatticeVec m := by
    ext i
    exact congrFun hm i
  calc
    ‖F x‖ = ‖F (WithLp.toLp 2 y)‖ := congrArg (fun z => ‖z‖) ((congrArg F hx).trans (hp _ _))
    _ ≤ C := hC _ hy

theorem exists_global_C2_bounds_of_periodic {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Ambient n → Y) (hF : ContDiff ℝ 2 F)
    (hp : ∀ x (m : Fin n → ℤ), F (x+torusLatticeVec m) = F x) :
    ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C ∧ ‖fderiv ℝ F x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := ((contDiff_succ_iff_fderiv (n := 1)).mp hF).2.2
  have hpD (x : Ambient n) (m : Fin n → ℤ) :
      fderiv ℝ F (x+torusLatticeVec m) = fderiv ℝ F x :=
    fderiv_preserves_translation_period F (hF.differentiable (by norm_num)) _ (fun z => hp z m) x
  have hpH (x : Ambient n) (m : Fin n → ℤ) :
      fderiv ℝ (fderiv ℝ F) (x+torusLatticeVec m) = fderiv ℝ (fderiv ℝ F) x :=
    fderiv_preserves_translation_period _ (hD.differentiable (by norm_num)) _ (fun z => hpD z m) x
  obtain ⟨A,hA⟩ := exists_global_bound_of_periodic_continuous F hF.continuous hp
  obtain ⟨B,hB⟩ := exists_global_bound_of_periodic_continuous _ hD.continuous hpD
  obtain ⟨D,hD'⟩ := exists_global_bound_of_periodic_continuous _
    (hD.continuous_fderiv (by norm_num)) hpH
  exact ⟨max A (max B D),fun x => ⟨(hA x).trans (le_max_left ..),
    (hB x).trans ((le_max_left ..).trans (le_max_right ..)),
    (hD' x).trans ((le_max_right ..).trans (le_max_right ..))⟩⟩

end Codimension
