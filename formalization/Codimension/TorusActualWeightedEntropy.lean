module
public import Codimension.TorusBellmanDomination
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped NNReal ENNReal Laplacian Topology

noncomputable local instance torusActualWeightedEntropyHaarSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable local instance torusActualWeightedEntropyHaarProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- Second entropy differentiation identity in Lemma 4.3, for the actual heat profiles. -/
theorem torus_weighted_entropy_actual {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : UnitAddTorus (Fin (n+1)) → ℝ) (hf : Measurable f) (Bf : ℝ)
    (hfB : ∀ x, ‖f x‖ ≤ Bf)
    (M : UnitAddTorus (Fin (n+1)) → Mat3)
    (hm : ∀ i j, Measurable (fun y => M y i j)) (Bm : ℝ)
    (hb : ∀ y i j, ‖M y i j‖ ≤ Bm)
    (hM : ∀ y, Matrix.PosSemidef (M y) ∧ Matrix.trace (M y) = 1)
    {ell : ℝ} (he : 0 ≤ ell) (he' : ell < 1) (γ : ℝ) :
    let g := (memLp_bounded_real_to_complex f hf Bf hfB).toLp (fun y => (f y : ℂ))
    let F (s : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) := (unitTorusHeatLift s g z).re
    let U := torusHeatFloorLift M hm Bm hb ell
    let ψ := bellmanPotential γ
    let P (s : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) := ψ (U s z)
    let Q (z : EuclideanSpace ℝ (Fin (n+1))) :=
      ∑ i, let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
           let V := fderiv ℝ (U t) z e
           fderiv ℝ (fderiv ℝ ψ) (U t z) V V
    let ν := unitCubeMeasure (Fin (n+1))
    HasDerivAt (fun s => ∫ x, F s (WithLp.toLp 2 x) * P s (WithLp.toLp 2 x) ∂ν)
      (-(1/2) * (∫ x, F t (WithLp.toLp 2 x) * Q (WithLp.toLp 2 x) +
        2 * (∑ i, cubeCoordDeriv (F t) i x * cubeCoordDeriv (P t) i x) ∂ν)) t := by
  dsimp only
  let g := (memLp_bounded_real_to_complex f hf Bf hfB).toLp (fun y => (f y : ℂ))
  let F (s : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) := (unitTorusHeatLift s g z).re
  let U := torusHeatFloorLift M hm Bm hb ell
  let ψ := bellmanPotential γ
  let P (s : ℝ) (z : EuclideanSpace ℝ (Fin (n+1))) := ψ (U s z)
  let z (x : Fin (n+1) → ℝ) : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 x
  let DF (s : ℝ) (x : Fin (n+1) → ℝ) := Δ (F s) (z x) / 2
  let DP (s : ℝ) (x : Fin (n+1) → ℝ) :=
    fderiv ℝ ψ (U s (z x)) ((1/2:ℝ) • Δ (U s) (z x))
  let c := (1-ell)/3
  let δ := 3*c^2+c^3
  have hc : 0 < c := by dsimp [c]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfC (s : ℝ) (hs : 0 < s) : ContDiff ℝ 2 (F s) :=
    Complex.reCLM.contDiff.comp (contDiff_unitTorusHeatLift hs g)
  have huC (s : ℝ) (hs : 0 < s) : ContDiff ℝ 2 (U s) :=
    contDiff_torusHeatFloorLift M hm Bm hb ell hs
  have hlo (s : ℝ) (hs : 0 < s) (x : EuclideanSpace ℝ (Fin (n+1))) : δ ≤ tracePotential (U s x) := by
    obtain ⟨hp,htr,hfloor⟩ := torusHeatFloorLift_valid M hm Bm hb he he' hs hM x
    exact (spectral_tracePotential_bounds_of_floor _ hp htr hc hfloor).1
  have hpC (s : ℝ) (hs : 0 < s) : ContDiff ℝ 2 (P s) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (contDiffAt_bellmanPotential (hδ.trans_le (hlo s hs x)) γ).comp x (huC s hs).contDiffAt
  have hDF (s : ℝ) (hs : 0 < s) (x : Fin (n+1) → ℝ) :
      HasDerivAt (fun v => F v (z x)) (DF s x) s :=
    hasDerivAt_unitTorusHeatLift_real_eq_half_laplacian hs g (z x)
  have hDP (s : ℝ) (hs : 0 < s) (x : Fin (n+1) → ℝ) :
      HasDerivAt (fun v => P v (z x)) (DP s x) s := by
    have hp : DifferentiableAt ℝ ψ (U s (z x)) :=
      (contDiffAt_bellmanPotential (hδ.trans_le (hlo s hs (z x))) γ).differentiableAt (by norm_num)
    exact hp.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_torusHeatFloorLift_half_laplacian M hm Bm hb ell hs (z x))
  let S := Ioi (t/2)
  have hS : S ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hs₀ (s : ℝ) (hs : s ∈ S) : 0 < s := (half_pos ht).trans hs
  let R := ‖ell‖*Bm+‖(show Mat3 from c • (1 : Matrix (Fin 3) (Fin 3) ℝ))‖
  obtain ⟨C,hC,hψB⟩ := bellmanPotential_compact_bounds γ R δ hδ
  obtain ⟨D,hD,hDt⟩ := torusHeatFloorLift_uniform_time_bound M hm Bm hb ell (half_pos ht)
  obtain ⟨A,hA,hAt⟩ := torusBrownianTimeDerivative_uniform_bound (half_pos ht) g
  have hBf := (norm_nonneg _).trans (hfB 0)
  let K := Bf + C + A + C*D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbnd (s : ℝ) (hs : s ∈ S) (x : Fin (n+1) → ℝ) :
      ‖F s (z x)‖ ≤ K ∧ ‖P s (z x)‖ ≤ K ∧ ‖DF s x‖ ≤ K ∧ ‖DP s x‖ ≤ K := by
    have hr := hψB (U s (z x)) (norm_torusHeatFloorLift_le M hm Bm hb ell (hs₀ s hs) _)
      (hlo s (hs₀ s hs) _)
    have hφ : ‖F s (z x)‖ ≤ Bf := by
      change ‖(unitTorusHeatLift s g (z x)).re‖ ≤ Bf
      rw [unitTorusHeatLift_real_eq_repr (hs₀ s hs).le f hf Bf hfB]
      exact abs_le.mpr (torusRealHeatRep_bounds (t := s.toNNReal)
        (by simpa [Real.coe_toNNReal _ (hs₀ s hs).le] using hs₀ s hs) f hf Bf hfB
        (fun y => abs_le.mp (hfB y)) _)
    let L : C(UnitAddTorus (Fin (n+1)),ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp (ContinuousMap.evalCLM ℝ (unitTorusQuotient _ x))
    have hdt : HasDerivAt (fun v => F v (z x))
        (torusBrownianTimeDerivative s g (unitTorusQuotient _ x)).re s :=
      L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unitTorusBrownianHeat_geometric_rep s (hs₀ s hs) g)
    have hDb : ‖DF s x‖ ≤ A := by
      rw [(hDF s (hs₀ s hs) x).unique hdt]
      exact (Complex.abs_re_le_norm _).trans (((torusBrownianTimeDerivative s g).norm_coe_le_norm
        _).trans (hAt s hs.le))
    have hPb : ‖DP s x‖ ≤ C*D :=
      (le_opNorm _ _).trans (mul_le_mul hr.2 (hDt s hs.le _) (norm_nonneg _) hC)
    have hcd : 0 ≤ C*D := mul_nonneg hC hD
    exact ⟨hφ.trans (by dsimp [K]; linarith),hr.1.trans (by dsimp [K]; linarith),
      hDb.trans (by dsimp [K]; linarith),hPb.trans (by dsimp [K]; linarith)⟩
  have hz : Continuous z := PiLp.continuous_toLp 2 _
  have hLF (s : ℝ) (hs : 0 < s) : Continuous (fun x => Δ (F s) (z x)) := by
    simp_rw [z,laplacian_eq_sum_cubeCoordDerivTwo]
    exact continuous_finsetSum _ fun i _ => continuous_cubeCoordDerivTwo _ (hfC s hs) i
  have hLP (s : ℝ) (hs : 0 < s) : Continuous (fun x => Δ (P s) (z x)) := by
    simp_rw [z,laplacian_eq_sum_cubeCoordDerivTwo]
    exact continuous_finsetSum _ fun i _ => continuous_cubeCoordDerivTwo _ (hpC s hs) i
  let Q (x : Fin (n+1) → ℝ) :=
    ∑ i, let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
         let V := fderiv ℝ (U t) (z x) e
         fderiv ℝ (fderiv ℝ ψ) (U t (z x)) V V
  let G (x : Fin (n+1) → ℝ) := ∑ i, cubeCoordDeriv (F t) i x * cubeCoordDeriv (P t) i x
  have hQe (x : Fin (n+1) → ℝ) : Q x = Δ (P t) (z x) - 2*DP t x := by
    have hEq := (hDP t ht x).unique
      (hasDerivAt_torusBellmanPotential_eq_half_corrected_laplacian M hm Bm hb he he' ht hM γ (z x))
    change DP t x = (Δ (P t) (z x) - Q x) / 2 at hEq
    linarith
  have hQc : Continuous Q := by
    apply continuous_finsetSum
    intro i _
    let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ i
    have hV : Continuous (fun x => fderiv ℝ (U t) (z x) e) :=
      (((huC t ht).continuous_fderiv (by norm_num)).comp hz).clm_apply continuous_const
    have hΨ₂ : Continuous (fun x => fderiv ℝ (fderiv ℝ ψ) (U t (z x))) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have h := (contDiffAt_bellmanPotential (hδ.trans_le (hlo t ht (z x))) γ)
      have h₁ : ContDiffAt ℝ 1 (fderiv ℝ ψ) (U t (z x)) := h.fderiv_right (by norm_num)
      have h₂ : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ ψ)) (U t (z x)) := h₁.fderiv_right (by norm_num)
      have hcomp : ContinuousAt (fun y => U t (z y)) x := ((huC t ht).continuous.comp hz).continuousAt
      exact h₂.continuousAt.tendsto.comp hcomp.tendsto
    exact (hΨ₂.clm_apply hV).clm_apply hV
  have hDPc : Continuous (DP t) := by
    have hrewrite : DP t = fun x => (Δ (P t) (z x) - Q x) / 2 := by
      funext x
      linarith [hQe x]
    rw [hrewrite]
    exact ((hLP t ht).sub hQc).div_const _
  let ν := unitCubeMeasure (Fin (n+1))
  have hI := weighted_entropy_integral_hasDerivAt ν (fun s x => F s (z x))
    (fun s x => P s (z x)) DF DP hK hS
    (fun s hs => ((hfC s (hs₀ s hs)).continuous.comp hz).measurable)
    (fun s hs => ((hpC s (hs₀ s hs)).continuous.comp hz).measurable)
    (((hLF t ht).div_const _).measurable) hDPc.measurable hbnd
    (fun s hs => hDF s (hs₀ s hs)) (fun s hs => hDP s (hs₀ s hs))
  have hfp (i : Fin (n+1)) (y : Fin n → ℝ) (u : ℝ) :
      F t (z (i.insertNth (u+1) y)) = F t (z (i.insertNth u y)) :=
    congrArg (fun w => (unitAddTorusHeatFourierRepresentative multiTorusFrequencySq
      (t/2) g w).re) (unitTorusQuotient_insertNth_periodic i y u)
  have hpp (i : Fin (n+1)) (y : Fin n → ℝ) (u : ℝ) :
      P t (z (i.insertNth (u+1) y)) = P t (z (i.insertNth u y)) :=
    congrArg ψ (torusHeatFloorLift_insertNth_periodic M hm Bm hb ell t i y u)
  have hIBP := torus_weighted_potential_smooth (F t) (P t) (hfC t ht) (hpC t ht) hfp hpp
  have hFc := (hfC t ht).continuous.comp hz
  have hPc := (hpC t ht).continuous.comp hz
  have hGc : Continuous G := continuous_finsetSum _ fun i _ =>
    (continuous_cubeCoordDeriv _ (hfC t ht) i).mul (continuous_cubeCoordDeriv _ (hpC t ht) i)
  have hresult := weighted_entropy_derivative_eq_spatial_energy ν (fun x => F t (z x))
    (fun x => P t (z x)) (DF t) (DP t) (fun x => Δ (F t) (z x)) (fun x => Δ (P t) (z x)) Q G
    (fun x => rfl) (fun x => by linarith [hQe x])
    (continuous_integrable_unitCube ((hPc.mul (hLF t ht)).add (hFc.mul (hLP t ht))))
    (continuous_integrable_unitCube (hFc.mul hQc)) (continuous_integrable_unitCube hGc) hIBP
  convert hI using 1
  change -(1/2) * (∫ x, F t (z x) * Q x + 2 * G x ∂ν) =
    ∫ x, DF t x * P t (z x) + F t (z x) * DP t x ∂ν
  rw [← hresult]
  ring

end Codimension
