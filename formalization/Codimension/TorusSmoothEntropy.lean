module
public import Codimension.TorusLiftCoordinates
public import Codimension.TorusHeatRealBounds
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory
open scoped NNReal ENNReal Laplacian

noncomputable local instance torusSmoothEntropyHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusSmoothEntropyHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- The spatial de Bruijn identity with actual coordinate derivatives of a
positive C² periodic lift. -/
theorem torus_entropy_spatial_of_smooth_periodic {n : ℕ}
    (F : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (hF : ContDiff ℝ 2 F)
    (hpos : ∀ x, 0 < F x)
    (hp : ∀ i (y : Fin n → ℝ) (u : ℝ),
      F (WithLp.toLp 2 (Fin.insertNth i (u+1) y)) = F (WithLp.toLp 2 (Fin.insertNth i u y))) :
    let ν := unitCubeMeasure (Fin (n+1))
    (∫ x, (Real.log (F (WithLp.toLp 2 x))+1) * Δ F (WithLp.toLp 2 x) ∂ν) =
      -(∫ x, ∑ i, (cubeCoordDeriv F i x)^2 / F (WithLp.toLp 2 x) ∂ν) := by
  dsimp only
  let G := fun x : Fin (n+1) → ℝ => F (WithLp.toLp 2 x)
  have hDif := hF.differentiable (by norm_num)
  simp_rw [laplacian_eq_sum_cubeCoordDerivTwo]
  exact torus_entropy_diffusion_spatial G (cubeCoordDeriv F) (cubeCoordDerivTwo F)
    (hF.continuous.comp (PiLp.continuous_toLp 2 _))
    (continuous_cubeCoordDeriv F hF) (continuous_cubeCoordDerivTwo F hF)
    (fun x => hpos _)
    (fun i y s _ => hasDerivAt_cubeCoordDeriv F hDif i y s)
    (fun i y s _ => hasDerivAt_cubeCoordDerivTwo F hF i y s)
    (fun i y => by simpa [G] using hp i y 0)
    (cubeCoordDeriv_periodic_endpoints F hDif hp)

theorem unitTorusQuotient_insertNth_periodic {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) (u : ℝ) :
    unitTorusQuotient (Fin (n+1)) (i.insertNth (u+1) y) =
      unitTorusQuotient (Fin (n+1)) (i.insertNth u y) := by
  funext j
  refine (Fin.forall_iff_succAbove (P := fun j => unitTorusQuotient (Fin (n+1)) (i.insertNth (u+1) y) j =
    unitTorusQuotient (Fin (n+1)) (i.insertNth u y) j) i).mpr ⟨?_,?_⟩ j
  · simpa only [unitTorusQuotient,Fin.insertNth_apply_same] using
      (AddCircle.coe_add_period (p := (1:ℝ)) u)
  · intro k
    simp only [unitTorusQuotient,Fin.insertNth_apply_succAbove]

/-- The actual real heat lift of a bounded positive scalar profile is
strictly positive everywhere on the Euclidean cover and has the correct
spatial entropy/Fisher identity for every positive time. -/
theorem torus_entropy_spatial_actual_heat {n : ℕ} {t : ℝ≥0} (ht : 0 < (t:ℝ))
    (f : UnitAddTorus (Fin (n+1)) → ℝ) (hf : Measurable f) (B : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ B) {lo hi : ℝ} (hlo : 0 < lo)
    (hfpos : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    let F := fun z => (unitTorusHeatLift (t:ℝ)
      ((memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))) z).re
    let ν := unitCubeMeasure (Fin (n+1))
    (∫ x, (Real.log (F (WithLp.toLp 2 x))+1) * Δ F (WithLp.toLp 2 x) ∂ν) =
      -(∫ x, ∑ i, (cubeCoordDeriv F i x)^2 / F (WithLp.toLp 2 x) ∂ν) := by
  dsimp only
  let g := (memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))
  let F := fun z => (unitTorusHeatLift (t:ℝ) g z).re
  change (∫ x, (Real.log (F (WithLp.toLp 2 x))+1) * Δ F (WithLp.toLp 2 x)
    ∂unitCubeMeasure (Fin (n+1))) = _
  have hFc : ContDiff ℝ 2 F := Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift ht g)
  apply torus_entropy_spatial_of_smooth_periodic F hFc
  · intro z
    exact hlo.trans_le (torusRealHeatRep_bounds ht f hf B hb hfpos (fun i => (z i : UnitAddCircle))).1
  · intro i y u
    have hh := unitTorusQuotient_insertNth_periodic i y u
    exact congrArg (fun z => (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq
      ((t:ℝ)/2) g z).re) hh

end Codimension
