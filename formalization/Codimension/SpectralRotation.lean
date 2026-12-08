module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite tensor contractions used in the orthogonal reduction of Lemma 4.2. -/

open scoped BigOperators

namespace Codimension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with orthonormal columns, in coordinates. -/
def HasOrthonormalColumns (U : ι → ι → ℝ) : Prop :=
  ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0

/-- Simultaneous rotation of the derivative index and the two matrix indices. -/
noncomputable def rotateTensor (U : ι → ι → ℝ)
    (G : ι → ι → ι → ℝ) (i a b : ι) : ℝ :=
  ∑ j, ∑ k, (U i j * U a k) * (∑ l, U b l * G j k l)

theorem orthonormal_contraction {U : ι → ι → ℝ} (hU : HasOrthonormalColumns U)
    (B : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, (U i j * U i k) * B j k) = ∑ j, B j j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  calc
    (∑ k, ∑ i, (U i j * U i k) * B j k) =
        ∑ k, (if j = k then 1 else 0) * B j k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, hU j k]
    _ = B j j := by simp

theorem rotateTensor_divergence {U : ι → ι → ℝ}
    (hU : HasOrthonormalColumns U) (G : ι → ι → ι → ℝ) (b : ι) :
    (∑ i, rotateTensor U G i i b) = ∑ l, U b l * (∑ j, G j j l) := by
  unfold rotateTensor
  rw [orthonormal_contraction hU]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The Euclidean square sum of a vector is invariant under the same rotation. -/
theorem rotateVector_sq_sum {U : ι → ι → ℝ} (hU : HasOrthonormalColumns U)
    (v : ι → ℝ) :
    (∑ i, (∑ j, U i j * v j) ^ 2) = ∑ j, v j ^ 2 := by
  calc
    (∑ i, (∑ j, U i j * v j) ^ 2) =
        ∑ i, ∑ j, ∑ k, (U i j * U i k) * (v j * v k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simpa only [pow_two] using orthonormal_contraction hU (fun j k => v j * v k)

/-- The Bellman square sum is invariant once the differential covector
is transported in the derivative index. -/
theorem rotateBellmanLeft {U : ι → ι → ℝ} (hU : HasOrthonormalColumns U)
    (G : ι → ι → ι → ℝ) (a : ℝ) (v : ι → ℝ) :
    (∑ i, (a * (∑ j, rotateTensor U G j j i) - ∑ j, U i j * v j) ^ 2) =
      ∑ i, (a * (∑ j, G j j i) - v i) ^ 2 := by
  calc
    _ = ∑ i, (∑ k, U i k * (a * (∑ j, G j j k) - v k)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rotateTensor_divergence hU]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := rotateVector_sq_sum hU _

end Codimension
