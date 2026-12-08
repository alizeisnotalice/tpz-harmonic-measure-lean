module

public import Codimension.BoundedToGeneral
public import Codimension.PathStabilization


@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Codimension

noncomputable def poleComponentBall {n : ℕ} (domain : Set (Harmonic.Ambient n))
    (p : Harmonic.Ambient n) (j : ℕ) : Set (Harmonic.Ambient n) :=
  connectedComponentIn (domain ∩ ball p ((j : ℝ) + 1)) p

theorem isOpen_poleComponentBall {n : ℕ} {domain : Set (Harmonic.Ambient n)}
    {p : Harmonic.Ambient n} (hdomain : IsOpen domain) (j : ℕ) :
    IsOpen (poleComponentBall domain p j) := by
  unfold poleComponentBall
  apply (hdomain.inter isOpen_ball).connectedComponentIn

theorem isBounded_poleComponentBall {n : ℕ} (domain : Set (Harmonic.Ambient n))
    (p : Harmonic.Ambient n) (j : ℕ) :
    Bornology.IsBounded (poleComponentBall domain p j) := by
  unfold poleComponentBall
  exact Metric.isBounded_ball.subset
    ((connectedComponentIn_subset _ _).trans inter_subset_right)

theorem isConnected_poleComponentBall {n : ℕ} {domain : Set (Harmonic.Ambient n)}
    {p : Harmonic.Ambient n} (hp : p ∈ domain) (j : ℕ) :
    IsConnected (poleComponentBall domain p j) := by
  unfold poleComponentBall
  apply isConnected_connectedComponentIn_iff.mpr
  exact ⟨hp, mem_ball_self (by positivity)⟩

/-- Every finite-exit path which starts at the pole stabilizes in one of the
connected pole components of the radius-`j+1` truncations. -/
theorem exists_poleComponentBall_exitPoint_eq
    {n : ℕ} (domain : Set (Harmonic.Ambient n)) (p : Harmonic.Ambient n)
    (hdomain : IsOpen domain) (path : Harmonic.Path (Harmonic.Ambient n))
    (hstart : path 0 = p)
    (hfinite : Harmonic.exitTime domain path ≠ ⊤) :
    ∃ j, Harmonic.exitPoint (poleComponentBall domain p j) path =
      Harmonic.exitPoint domain path := by
  let t : Harmonic.Time := (Harmonic.exitTime domain path).toNNReal
  obtain ⟨R, hR⟩ := (path_trace_isBounded path t).subset_closedBall p
  obtain ⟨j, hj⟩ := exists_nat_gt R
  have htrace : path '' Icc 0 t ⊆ closedBall p (j : ℝ) :=
    hR.trans (closedBall_subset_closedBall hj.le)
  have hbefore : ∀ s : Harmonic.Time, s < t → path s ∈ poleComponentBall domain p j := by
    intro s hs
    exact path_before_exit_mem_poleComponent_ball domain p j path hdomain hstart hfinite htrace hs
  have hsub : poleComponentBall domain p j ⊆ domain := by
    unfold poleComponentBall
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclock : Harmonic.exitTime (poleComponentBall domain p j) path =
      Harmonic.exitTime domain path :=
    exitTime_eq_of_mem_before_exit
      (isOpen_poleComponentBall hdomain j)
      hsub path hfinite (by simpa [t] using hbefore)
  exact ⟨j, by simp only [Harmonic.exitPoint, hclock]⟩

/-- The bounded connected pole-component estimates at radii `j+1` imply the
same upper Hausdorff-dimension estimate for the original open domain. -/
theorem upperHausdorffDimension_harmonicMeasure_le_of_poleComponentBalls
    {n : ℕ} (hn : 0 < n) (p : Harmonic.Ambient n)
    (domain : Set (Harmonic.Ambient n)) (q : ℝ≥0∞)
    (hdomain : IsOpen domain) (hp : p ∈ domain)
    (hbound : ∀ U : Set (Harmonic.Ambient n), IsOpen U → Bornology.IsBounded U →
      IsConnected U → p ∈ U →
        Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure U p) ≤ q) :
    Harmonic.upperHausdorffDimension (Harmonic.harmonicMeasure domain p) ≤ q := by
  let stages : ℕ → Set (Harmonic.Ambient n) := poleComponentBall domain p
  let A : ℕ → Set (Harmonic.Path (Harmonic.Ambient n)) :=
    fun j ↦ {path | Harmonic.exitPoint domain path = Harmonic.exitPoint (stages j) path}
  apply upperHausdorffDimension_harmonicMeasure_le_of_stabilizing hn p domain stages A q hdomain
  · intro j
    exact isOpen_poleComponentBall hdomain j
  · intro j
    exact isBounded_poleComponentBall domain p j
  · have hAE : ∀ᵐ path ∂(Harmonic.euclideanWiener n p).restrict
        {path | Harmonic.exitTime domain path ≠ ⊤}, path ∈ ⋃ j, A j := by
      filter_upwards [ae_restrict_mem (Harmonic.measurableSet_finiteExit hdomain),
        ae_restrict_of_ae (Harmonic.euclideanWiener_ae_start p)] with path hfinite hstart
      obtain ⟨j, hj⟩ := exists_poleComponentBall_exitPoint_eq domain p hdomain path hstart hfinite
      exact Set.mem_iUnion.mpr ⟨j, hj.symm⟩
    change ((Harmonic.euclideanWiener n p).restrict
      {path | Harmonic.exitTime domain path ≠ ⊤})
      {path | path ∉ ⋃ j, A j} = 0
    exact ae_iff.mp hAE
  · intro j path hA
    exact hA
  · intro j
    exact hbound (poleComponentBall domain p j) (isOpen_poleComponentBall hdomain j)
      (isBounded_poleComponentBall domain p j) (isConnected_poleComponentBall hp j)
      (mem_connectedComponentIn ⟨hp, mem_ball_self (by positivity)⟩)

end Codimension
