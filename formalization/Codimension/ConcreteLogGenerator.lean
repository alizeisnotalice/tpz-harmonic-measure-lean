module

public import Codimension.ConcreteLogExitTest
public import Codimension.LaplacianProduct
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter InnerProductSpace
open scoped ENNReal Topology Laplacian RealInnerProductSpace

namespace Codimension

/-- A local form of the Laplacian product rule with one globally smooth
factor, obtained by extending the second factor on a closed neighborhood. -/
theorem laplacian_mul_of_local_smooth {n : ℕ} {V : Set (Ambient n)}
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVc : Vᶜ.Nonempty)
    {f g : Ambient n → ℝ} {x : Ambient n} (hx : x ∈ V)
    (hf : ContDiff ℝ 2 f) (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g V) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    Δ (fun z => f z * g z) x = f x * Δ g x + g x * Δ f x +
      2 * ∑ i, (fderiv ℝ f x) (b i) * (fderiv ℝ g x) (b i) := by
  obtain ⟨r,hr,hrr⟩ := Metric.isOpen_iff.mp hV x hx
  have hhalf : 0 < r/2 := by positivity
  have hC : Metric.closedBall x (r/2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrr
  obtain ⟨q,hqs,_,hEq⟩ := exists_smooth_compact_eqOn_of_isCompact
    (isCompact_closedBall x (r/2)) hV hVb hVc hC hg
  have heq : q =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.ball_mem_nhds x hhalf] with y hy
    exact hEq (Metric.ball_subset_closedBall hy)
  have heqProd : (fun z => f z*q z) =ᶠ[𝓝 x] fun z => f z*g z := by
    filter_upwards [heq] with y hy
    rw [hy]
  have h := laplacian_mul_l2 f q (x := x) hf (hqs.of_le (by simp))
  dsimp only at h ⊢
  rw [(laplacian_congr_nhds heqProd).eq_of_nhds, (laplacian_congr_nhds heq).eq_of_nhds,
    heq.eq_of_nhds, heq.fderiv_eq (𝕜 := ℝ)] at h
  exact h

/-- Laplacian of the concrete log test on the punctured smaller domain.
The derivative is represented in the Euclidean basis to match the existing
flux formulation in terms of the Fréchet derivative norm. -/
theorem laplacian_greenLogTest_of_interior {n : ℕ} (hn : 3 ≤ n)
    {D U : Set (Ambient n)} (hD : IsOpen D) (hU : IsOpen U)
    (hDb : Bornology.IsBounded D) (hUb : Bornology.IsBounded U)
    (hDU : D ⊆ U) {p x : Ambient n} (hp : p ∈ D) (hx : x ∈ D \ {p})
    {ψ : Ambient n → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    {t : ℝ} (ht : 0 < t) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let u := greenNewton U p
    Δ (greenLogTest D U p ψ t) x =
      - (ψ x * ‖fderiv ℝ u x‖^2 / (u x+t)^2) +
      (2 * ∑ i, (fderiv ℝ ψ x) (b i) * (fderiv ℝ u x) (b i)) / (u x+t) +
      Real.log (u x+t) * Δ ψ x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u := greenNewton U p
  let V := D \ {p}
  let g := fun y => Real.log (u y+t)
  have hV : IsOpen V := hD.sdiff isClosed_singleton
  have hVc : Vᶜ.Nonempty := ⟨p,fun h => h.2 (mem_singleton p)⟩
  have hsub : V ⊆ (frontier U ∪ {p})ᶜ := by
    rintro y ⟨hy,hyp⟩ (hF | hP)
    · exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hF) (hDU hy)
    · exact hyp hP
  have hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u V :=
    (contDiffOn_infty_greenNewton_off_frontier (by omega : 0 < n) hU hUb (hDU hp)).mono hsub
  have hu₀ (y : Ambient n) (hy : y ∈ V) : 0 ≤ u y :=
    greenNewton_nonneg_off_frontier hn p hU hUb (hDU hp) y (hsub hy)
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g V := by
    intro y hy
    exact (((hu y hy).add contDiffWithinAt_const).contDiffAt
      (hV.mem_nhds hy)).log (add_pos_of_nonneg_of_pos (hu₀ y hy) ht).ne' |>.contDiffWithinAt
  have hL : Δ u x = 0 :=
    ((harmonicOnNhd_greenNewton_interior (by omega : 0 < n) hU hUb (hDU hp))
      x ⟨hDU hx.1,hx.2⟩).2.eq_of_nhds
  have hlog : Δ g x = - ‖fderiv ℝ u x‖^2 / (u x+t)^2 :=
    laplacian_log_shift_harmonic_height hV hu hx (hu₀ x hx) hL ht
  have hdx : HasFDerivAt u (fderiv ℝ u x) x :=
    (((hu x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdg : fderiv ℝ g x = (u x+t)⁻¹ • fderiv ℝ u x :=
    ((hdx.add_const t).log (add_pos_of_nonneg_of_pos (hu₀ x hx) ht).ne').fderiv
  have hEq : greenLogTest D U p ψ t =ᶠ[𝓝 x] fun y => ψ y * g y := by
    filter_upwards [hD.mem_nhds hx.1] with y hy
    exact indicator_of_mem hy _
  have hprod := laplacian_mul_of_local_smooth hV (hDb.subset sdiff_subset)
    hVc hx (hψ.of_le (by simp)) hg
  dsimp only at hprod ⊢
  rw [(laplacian_congr_nhds hEq).eq_of_nhds, hprod,hlog,hdg]
  have hsum :
      (∑ i, (fderiv ℝ ψ x) (b i) * (((u x+t)⁻¹ • fderiv ℝ u x) (b i))) =
        (∑ i, (fderiv ℝ ψ x) (b i) * (fderiv ℝ u x) (b i)) * (u x+t)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hsum]
  dsimp only [g]
  ring

/-- The product test has no generator at the pole or anywhere off the
topological support of the cutoff. -/
theorem laplacian_greenLogTest_eq_zero_of_eventually_zero {n : ℕ}
    {D U : Set (Ambient n)} (p x : Ambient n) {ψ : Ambient n → ℝ}
    (hψ : ψ =ᶠ[𝓝 x] fun _ => 0) (t : ℝ) :
    Δ (greenLogTest D U p ψ t) x = 0 := by
  have heq : greenLogTest D U p ψ t =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hψ] with y hy
    by_cases hyD : y ∈ D
    · rw [greenLogTest,indicator_of_mem hyD,hy,zero_mul]
    · exact indicator_of_notMem hyD _
  simpa using (laplacian_congr_nhds heq).eq_of_nhds

end Codimension
