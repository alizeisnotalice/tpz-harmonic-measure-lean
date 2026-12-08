module
public import Codimension.TorusBellmanMatrix
public import Codimension.BellmanSpatialChain
import Mathlib.Tactic

@[expose] public section
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped NNReal ENNReal Laplacian

noncomputable local instance torusBellmanPotentialPDEHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusBellmanPotentialPDEHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem hasDerivAt_torusHeatFloorLift_half_laplacian {n : ℕ}
    (M : UnitAddTorus (Fin (n+1)) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) (ell : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin (n+1))) :
    HasDerivAt (fun s => torusHeatFloorLift M hm B hb ell s x)
      ((1/2:ℝ) • Δ (torusHeatFloorLift M hm B hb ell t) x) t := by
  convert hasDerivAt_torusHeatFloorLift M hm B hb ell ht x using 1
  let U := torusHeatFloorLift M hm B hb ell t
  have hU := contDiff_torusHeatFloorLift M hm B hb ell ht
  ext i j
  let e : Mat3 →L[ℝ] ℝ := (proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i)
  have ha := (hU.contDiffAt (x := x)).laplacian_CLM_comp_left (l := e)
  change Δ (fun z => U z i j) x = (Δ U x) i j at ha
  change (1/2:ℝ) * (Δ U x) i j = Δ (fun z => U z i j) x / 2
  rw [ha]
  ring

/-- Actual evolution law for the nonlinear potential of the floored heat mask. -/
theorem hasDerivAt_torusBellmanPotential_eq_half_corrected_laplacian {n : ℕ}
    (M : UnitAddTorus (Fin (n+1)) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (B : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ B) {ell t : ℝ} (hell : 0 ≤ ell) (hell₁ : ell < 1)
    (ht : 0 < t) (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin (n+1))) :
    let U := torusHeatFloorLift M hm B hb ell
    let ψ := bellmanPotential γ
    let Q := ∑ i, let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
                 let V := fderiv ℝ (U t) x e
                 fderiv ℝ (fderiv ℝ ψ) (U t x) V V
    HasDerivAt (fun s => ψ (U s x)) ((Δ (fun z => ψ (U t z)) x - Q) / 2) t := by
  dsimp only
  let U := torusHeatFloorLift M hm B hb ell
  let ψ := bellmanPotential γ
  have hU := contDiff_torusHeatFloorLift M hm B hb ell ht
  have hpos (z : EuclideanSpace ℝ (Fin (n+1))) : 0 < tracePotential (U t z) := by
    obtain ⟨hD,htr,hF⟩ := torusHeatFloorLift_valid M hm B hb hell hell₁ ht hM z
    have hc : 0 < (1-ell)/3 := by linarith
    exact (show 0 < 3*((1-ell)/3)^2+((1-ell)/3)^3 by positivity).trans_le
      (spectral_tracePotential_bounds_of_floor _ hD htr hc hF).1
  have hψ := contDiffAt_bellmanPotential (hpos x) γ
  have hh := (hψ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_torusHeatFloorLift_half_laplacian M hm B hb ell ht x)
  have ha := laplacian_comp_bellmanPotential (U t) hU hpos γ x
  change HasDerivAt (fun s => ψ (U s x))
    ((Δ (fun z => ψ (U t z)) x -
      ∑ i, let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
           let V := fderiv ℝ (U t) x e
           fderiv ℝ (fderiv ℝ ψ) (U t x) V V) / 2) t
  rw [ha,add_sub_cancel_left]
  simpa only [Function.comp_def,map_smul,smul_eq_mul,div_eq_mul_inv,one_mul,mul_comm] using hh

end Codimension
