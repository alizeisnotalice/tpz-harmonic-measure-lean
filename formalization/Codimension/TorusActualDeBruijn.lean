module
public import Codimension.TorusSmoothEntropy
public import Codimension.TorusEntropyTimeDifferentiation
public import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology Laplacian

noncomputable local instance torusActualDeBruijnHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusActualDeBruijnHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

theorem unitTorusHeatLift_real_eq_repr {d : Type*} [Fintype d]
    {s : ℝ} (hs : 0 ≤ s) (f : UnitAddTorus d → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) (x : EuclideanSpace ℝ d) :
    (unitTorusHeatLift s ((memLp_bounded_real_to_complex f hf B hb).toLp
      (fun y => (f y : ℂ))) x).re =
      torusRealHeatRep s.toNNReal f hf B hb (fun i => (x i : UnitAddCircle)) := by
  unfold unitTorusHeatLift torusRealHeatRep
  rw [Real.coe_toNNReal s hs]

/-- Full time derivative of the actual scalar heat entropy at positive time.
The integral on the right is its spatial Fisher information on the normalized
fundamental cube. -/
theorem torus_heat_deBruijn_actual {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus (Fin (n+1)) → ℝ) (hf : Measurable f) (B : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ B) {lo hi : ℝ} (hlo : 0 < lo)
    (hfpos : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    let g := (memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))
    let F (s : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) := (unitTorusHeatLift s g z).re
    let ν := unitCubeMeasure (Fin (n+1))
    HasDerivAt (fun s => ∫ x, F s (WithLp.toLp 2 x) * Real.log (F s (WithLp.toLp 2 x)) ∂ν)
      (-(1/2) * (∫ x, ∑ i, (cubeCoordDeriv (F t) i x)^2 / F t (WithLp.toLp 2 x) ∂ν)) t := by
  dsimp only
  let g := (memLp_bounded_real_to_complex f hf B hb).toLp (fun y => (f y : ℂ))
  let F (s : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) := (unitTorusHeatLift s g z).re
  let ν := unitCubeMeasure (Fin (n+1))
  let P (s : ℝ) (x : Fin (n+1) → ℝ) := F s (WithLp.toLp 2 x)
  let D (s : ℝ) (x : Fin (n+1) → ℝ) :=
    (torusBrownianTimeDerivative s g (unitTorusQuotient _ x)).re
  have hD (s : ℝ) (hs : 0 < s) (x : Fin (n+1) → ℝ) :
      HasDerivAt (fun u => P u x) (D s x) s := by
    let L : C(UnitAddTorus (Fin (n+1)),ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp (ContinuousMap.evalCLM ℝ (unitTorusQuotient _ x))
    exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unitTorusBrownianHeat_geometric_rep s hs g)
  have hDΔ (s : ℝ) (hs : 0 < s) (x : Fin (n+1) → ℝ) :
      D s x = Δ (F s) (WithLp.toLp 2 x) / 2 :=
    (hD s hs x).unique (hasDerivAt_unitTorusHeatLift_real_eq_half_laplacian hs g _)
  have hcont (s : ℝ) (hs : 0 < s) : Continuous (P s) :=
    (Complex.reCLM.continuous.comp (contDiff_unitTorusHeatLift hs g).continuous).comp
      (PiLp.continuous_toLp 2 _)
  have hlohi := (hfpos 0).1.trans (hfpos 0).2
  obtain ⟨C,hC,hCb⟩ := torusBrownianTimeDerivative_uniform_bound (half_pos ht) g
  let S := Ioi (t/2)
  have hS : S ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hs₀ (s : ℝ) (hs : s ∈ S) : 0 < s := (half_pos ht).trans hs
  have hbnd (s : ℝ) (hs : s ∈ S) (x : Fin (n+1) → ℝ) : P s x ∈ Icc lo hi ∧ ‖D s x‖ ≤ C := by
    refine ⟨?_,?_⟩
    · change F s (WithLp.toLp 2 x) ∈ _
      dsimp only [F]
      rw [unitTorusHeatLift_real_eq_repr (hs₀ s hs).le f hf B hb]
      exact torusRealHeatRep_bounds (t := s.toNNReal) (by simpa [Real.coe_toNNReal _ (hs₀ s hs).le] using hs₀ s hs)
        f hf B hb hfpos _
    · have hre : ‖D s x‖ ≤ ‖torusBrownianTimeDerivative s g (unitTorusQuotient _ x)‖ := by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      exact hre.trans (((torusBrownianTimeDerivative s g).norm_coe_le_norm _).trans (hCb s hs.le))
  have hDmeas : Measurable (D t) :=
    Complex.continuous_re.measurable.comp ((torusBrownianTimeDerivative t g).continuous.measurable.comp
      (measurable_unitTorusQuotient _))
  have hEnt := entropy_integral_hasDerivAt_of_positive_bounds ν P D hlo hlohi hS
    (fun s hs => (hcont s (hs₀ s hs)).measurable) hDmeas hbnd (fun s hs => hD s (hs₀ s hs))
  change HasDerivAt (fun s => ∫ x, P s x * Real.log (P s x) ∂ν) _ t
  convert hEnt using 1
  have hI := torus_entropy_spatial_actual_heat (t := t.toNNReal)
    (by simpa [Real.coe_toNNReal t ht.le] using ht) f hf B hb hlo hfpos
  simp only [Real.coe_toNNReal t ht.le] at hI
  change (∫ x, (Real.log (P t x)+1) * Δ (F t) (WithLp.toLp 2 x) ∂ν) =
    -(∫ x, ∑ i, (cubeCoordDeriv (F t) i x)^2 / P t x ∂ν) at hI
  rw [show (fun x => D t x * (Real.log (P t x)+1)) =
      (fun x => (1/2:ℝ) * ((Real.log (P t x)+1) * Δ (F t) (WithLp.toLp 2 x))) by
        funext x; rw [hDΔ t ht]; ring,
    integral_const_mul,hI]
  ring

end Codimension
