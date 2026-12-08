module

public import Codimension.NewtonKernelRegularity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

@[expose] public section

/-! The Laplacian commutes with reflecting and translating the argument. -/

open scoped Laplacian

namespace Codimension

theorem laplacian_const_sub {n : ℕ} (f : Ambient n → ℝ)
    (hf : ContDiff ℝ 2 f) (a x : Ambient n) :
    Δ (fun z : Ambient n => f (a - z)) x = Δ f (a - x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Ambient n →L[ℝ] Ambient n := -ContinuousLinearMap.id ℝ _
  let F (z : Ambient n) := f (a + z)
  have hF : ContDiff ℝ 2 F := hf.comp (by fun_prop)
  have he : (fun z : Ambient n => f (a - z)) = F ∘ M := by
    ext z
    simp [F, M, sub_eq_add_neg]
  rw [he, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.iteratedFDeriv_comp_right hF x (by norm_num : (2 : ℕ) ≤ (2 : WithTop ℕ∞))]
  change (iteratedFDeriv ℝ 2 F (M x)) (fun j => M (![b i, b i] j)) = _
  rw [show M x = -x by simp [M]]
  change iteratedFDeriv ℝ 2 (fun z => f (a + z)) (-x)
    (fun j => M (![b i, b i] j)) = _
  rw [iteratedFDeriv_comp_add_left, ← sub_eq_add_neg]
  have heval : (fun j => M (![b i, b i] j)) =
      fun j => (-1 : ℝ) • (![b i, b i] j) := by
    funext j
    simp [M]
  rw [heval, ContinuousMultilinearMap.map_smul_univ]
  norm_num

theorem laplacian_sub_const {n : ℕ} (f : Ambient n → ℝ) (a x : Ambient n) :
    Δ (fun z : Ambient n => f (z - a)) x = Δ f (x - a) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [iteratedFDeriv_comp_sub]

end Codimension
