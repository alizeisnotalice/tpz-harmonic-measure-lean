module
public import Codimension.TorusHeatSpatialDerivative
public import Codimension.TorusEntropySpatial
import Mathlib.Tactic

@[expose] public section
open Set Function MeasureTheory Filter InnerProductSpace ContinuousLinearMap
open scoped Laplacian

namespace Codimension

noncomputable def cubeCoordDeriv {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : ℝ :=
  fderiv ℝ F (WithLp.toLp 2 x) (EuclideanSpace.basisFun _ ℝ i)

noncomputable def cubeCoordDerivTwo {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
  fderiv ℝ (fderiv ℝ F) (WithLp.toLp 2 x) e e

theorem hasDerivAt_toLp_insertNth {n : ℕ} (i : Fin (n+1))
    (y : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (WithLp.toLp 2 (i.insertNth u y) : EuclideanSpace ℝ (Fin (n+1))))
      (EuclideanSpace.basisFun _ ℝ i) s := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
  have h (u : ℝ) : (WithLp.toLp 2 (i.insertNth u y) : EuclideanSpace ℝ (Fin (n+1))) =
      WithLp.toLp 2 (i.insertNth 0 y) + u • b := by
    ext1 j
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,b,
      EuclideanSpace.basisFun_apply,PiLp.single_apply]
    by_cases hj : j = i
    · subst j
      simp only [Fin.insertNth_apply_same,ite_true,mul_one,zero_add]
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Fin.insertNth_apply_succAbove,Fin.succAbove_ne,ite_false,mul_zero,add_zero]
  rw [funext h]
  simpa only [id,one_smul,b] using ((hasDerivAt_id s).smul_const b).const_add
    (WithLp.toLp 2 (i.insertNth 0 y))

theorem hasDerivAt_cubeCoordDeriv {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hF : Differentiable ℝ F) (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun u => F (WithLp.toLp 2 (i.insertNth u y)))
      (cubeCoordDeriv F i (i.insertNth s y)) s :=
  (hF _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_toLp_insertNth i y s)

theorem hasDerivAt_cubeCoordDerivTwo {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hF : ContDiff ℝ 2 F) (i : Fin (n+1)) (y : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun u => cubeCoordDeriv F i (i.insertNth u y))
      (cubeCoordDerivTwo F i (i.insertNth s y)) s := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
  let ev := ContinuousLinearMap.apply ℝ ℝ b
  have h1 : Differentiable ℝ (fderiv ℝ F) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hF).2.2.differentiable (by norm_num)
  have h := ev.hasFDerivAt.comp _ ((h1 (WithLp.toLp 2 (i.insertNth s y))).hasFDerivAt)
  exact h.comp_hasDerivAt s (hasDerivAt_toLp_insertNth i y s)

theorem laplacian_eq_sum_cubeCoordDerivTwo {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (x : Fin (n+1) → ℝ) :
    Δ F (WithLp.toLp 2 x) = ∑ i, cubeCoordDerivTwo F i x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun _ ℝ)]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rfl

theorem continuous_cubeCoordDeriv {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hF : ContDiff ℝ 2 F) (i : Fin (n+1)) : Continuous (cubeCoordDeriv F i) := by
  exact (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
    (PiLp.continuous_toLp 2 _))

theorem continuous_cubeCoordDerivTwo {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hF : ContDiff ℝ 2 F) (i : Fin (n+1)) : Continuous (cubeCoordDerivTwo F i) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := ((contDiff_succ_iff_fderiv (n := 1)).mp hF).2.2
  exact ((((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
    continuous_const).comp (PiLp.continuous_toLp 2 _))

theorem cubeCoordDeriv_periodic_endpoints {n : ℕ} (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ)
    (hF : Differentiable ℝ F)
    (hp : ∀ i (y : Fin n → ℝ) (u : ℝ),
      F (WithLp.toLp 2 (Fin.insertNth i (u+1) y)) = F (WithLp.toLp 2 (Fin.insertNth i u y)))
    (i : Fin (n+1)) (y : Fin n → ℝ) :
    cubeCoordDeriv F i (i.insertNth 1 y) = cubeCoordDeriv F i (i.insertNth 0 y) := by
  have h₁ := hasDerivAt_cubeCoordDeriv F hF i y 1
  have h₀ := hasDerivAt_cubeCoordDeriv F hF i y 0
  have hshift : HasDerivAt (fun s : ℝ => s+1) 1 0 := (hasDerivAt_id 0).add_const 1
  have h₁' : HasDerivAt (fun u => F (WithLp.toLp 2 (i.insertNth u y)))
      (cubeCoordDeriv F i (i.insertNth 1 y)) ((0:ℝ)+1) := by simpa using h₁
  have h := h₁'.comp (0:ℝ) hshift
  have heq : (fun s => F (WithLp.toLp 2 (i.insertNth (s+1) y))) =
      fun s => F (WithLp.toLp 2 (i.insertNth s y)) := funext (hp i y)
  have h' : HasDerivAt (fun s => F (WithLp.toLp 2 (i.insertNth (s+1) y)))
      (cubeCoordDeriv F i (i.insertNth 1 y)) 0 := by simpa only [Function.comp_def,mul_one] using h
  rw [heq] at h'
  exact h'.unique h₀

end Codimension
