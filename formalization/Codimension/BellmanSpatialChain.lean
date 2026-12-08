module
public import Codimension.BellmanCompositeChain
public import Codimension.TorusLiftCoordinates
public import Codimension.TorusSmoothEntropy
import Mathlib.Tactic

@[expose] public section
open InnerProductSpace ContinuousLinearMap MeasureTheory
open scoped Laplacian

namespace Codimension

/-- An affine line recovers the diagonal Hessian contraction of a C² map. -/
theorem second_deriv_affine_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x e : E)
    (hg : ContDiff ℝ 2 g) :
    deriv (deriv (fun s : ℝ => g (x+s•e))) 0 = fderiv ℝ (fderiv ℝ g) x e e := by
  have hline (s : ℝ) : HasDerivAt (fun v : ℝ => x+v•e) e s := by
    simpa only [id,one_smul] using ((hasDerivAt_id s).smul_const e).const_add x
  have hfirst : deriv (fun s : ℝ => g (x+s•e)) = fun s => fderiv ℝ g (x+s•e) e := by
    funext s
    exact (((hg.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt s (hline s)).deriv
  have hg' := ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable (by norm_num)
  have hh := ((apply ℝ F e).hasFDerivAt.comp _ ((hg' (x+(0:ℝ)•e)).hasFDerivAt)).comp_hasDerivAt
    0 (hline 0)
  rw [hfirst]
  simpa only [zero_smul,add_zero,Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] using hh.deriv

theorem laplacian_comp_bellmanPotential {n : ℕ} (U : EuclideanSpace ℝ (Fin (n+1)) → Mat3)
    (hU : ContDiff ℝ 2 U) (hpos : ∀ x, 0 < tracePotential (U x)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin (n+1))) :
    let ψ := bellmanPotential γ
    Δ (fun z => ψ (U z)) x =
      (∑ i, let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
            let V := fderiv ℝ U x e
            fderiv ℝ (fderiv ℝ ψ) (U x) V V) +
      fderiv ℝ ψ (U x) (Δ U x) := by
  dsimp only
  let ψ := bellmanPotential γ
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hP : ContDiff ℝ 2 (fun z => ψ (U z)) := contDiff_iff_contDiffAt.mpr fun z =>
    (contDiffAt_bellmanPotential (hpos z) γ).comp z hU.contDiffAt
  have hcoord (i : Fin (n+1)) :
      fderiv ℝ (fderiv ℝ (fun z => ψ (U z))) x (b i) (b i) =
        fderiv ℝ (fderiv ℝ ψ) (U x) (fderiv ℝ U x (b i)) (fderiv ℝ U x (b i)) +
        fderiv ℝ ψ (U x) (fderiv ℝ (fderiv ℝ U) x (b i) (b i)) := by
    let e := b i
    let u := fun s : ℝ => U (x+s•e)
    have hl : ContDiff ℝ 2 (fun s : ℝ => x+s•e) := by fun_prop
    have hu : ContDiff ℝ 2 u := hU.comp hl
    have hp : ContDiffAt ℝ 2 ψ (u 0) := contDiffAt_bellmanPotential (hpos _) γ
    have hd : deriv u 0 = fderiv ℝ U x e := by
      have ha : HasDerivAt (fun s : ℝ => x+s•e) e 0 := by
        simpa only [id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
      simpa only [u,zero_smul,add_zero,Function.comp_def] using
        (((hU.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt 0 ha).deriv
    have hh := deriv_deriv_composite_eq ψ u hp hu.contDiffAt
    rw [second_deriv_affine_line _ _ _ hP,hd,show u 0 = U x by simp [u],
      second_deriv_affine_line _ _ _ hU] at hh
    exact hh
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  change (∑ i, fderiv ℝ (fderiv ℝ (fun z => ψ (U z))) x (b i) (b i)) = _
  simp_rw [hcoord, Finset.sum_add_distrib, map_sum]
  rfl

/-- Periodic integration by parts for two actual smooth lifts. -/
theorem torus_weighted_potential_smooth {n : ℕ}
    (F P : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (hF : ContDiff ℝ 2 F)
    (hP : ContDiff ℝ 2 P)
    (hFp : ∀ i (y : Fin n → ℝ) (u : ℝ),
      F (WithLp.toLp 2 (Fin.insertNth i (u+1) y)) = F (WithLp.toLp 2 (Fin.insertNth i u y)))
    (hPp : ∀ i (y : Fin n → ℝ) (u : ℝ),
      P (WithLp.toLp 2 (Fin.insertNth i (u+1) y)) = P (WithLp.toLp 2 (Fin.insertNth i u y))) :
    let ν := unitCubeMeasure (Fin (n+1))
    (∫ x, P (WithLp.toLp 2 x) * Δ F (WithLp.toLp 2 x) +
      F (WithLp.toLp 2 x) * Δ P (WithLp.toLp 2 x) ∂ν) =
      -2*(∫ x, ∑ i, cubeCoordDeriv F i x * cubeCoordDeriv P i x ∂ν) := by
  dsimp only
  simp_rw [laplacian_eq_sum_cubeCoordDerivTwo]
  exact torus_weighted_potential_spatial
    (fun x => F (WithLp.toLp 2 x)) (fun x => P (WithLp.toLp 2 x))
    (cubeCoordDeriv F) (cubeCoordDeriv P) (cubeCoordDerivTwo F) (cubeCoordDerivTwo P)
    (hF.continuous.comp (PiLp.continuous_toLp 2 _)) (hP.continuous.comp (PiLp.continuous_toLp 2 _))
    (continuous_cubeCoordDeriv F hF) (continuous_cubeCoordDeriv P hP)
    (continuous_cubeCoordDerivTwo F hF) (continuous_cubeCoordDerivTwo P hP)
    (fun i y s _ => hasDerivAt_cubeCoordDeriv F (hF.differentiable (by norm_num)) i y s)
    (fun i y s _ => hasDerivAt_cubeCoordDeriv P (hP.differentiable (by norm_num)) i y s)
    (fun i y s _ => hasDerivAt_cubeCoordDerivTwo F hF i y s)
    (fun i y s _ => hasDerivAt_cubeCoordDerivTwo P hP i y s)
    (fun i y => by simpa using hFp i y 0)
    (fun i y => by simpa using hPp i y 0)
    (cubeCoordDeriv_periodic_endpoints F (hF.differentiable (by norm_num)) hFp)
    (cubeCoordDeriv_periodic_endpoints P (hP.differentiable (by norm_num)) hPp)

end Codimension
