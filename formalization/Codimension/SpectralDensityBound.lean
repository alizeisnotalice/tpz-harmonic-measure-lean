module
public import Codimension.TorusGreenPairingReal
public import Codimension.TorusGreenAffine
public import Codimension.FrostmanEntropyTransfer
public import Codimension.TorusCompactPeriodization
import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace

noncomputable local instance spectralDensityBoundHaar : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
noncomputable local instance spectralDensityBoundProb : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Codimension

/-- For any desired exponent below 41/40 one may regularize with a fixed
constant floor while proving Lemma 4.3 at a slightly larger exponent.
The affine Hessian identity cancels the floor exactly and avoids an
extra limit in the density. -/
theorem spectralDensityBound {D δ α : ℝ} (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hα : 0 < α) (hαR : α < alphaR) :
    ∃ C : ℝ, ∀ r ∈ Ioo (0:ℝ) 1,
      ∀ (ρ : UnitAddTorus (Fin 3) → ℝ) (hρ : Measurable ρ)
      (hρb : ∀ u, ρ u ∈ Icc 0 (D*r^(-δ))) (hMass : (∫ u, ρ u) = 1)
      (F : Ambient 3 → ℂ)
      (hLift : ∀ x : Fin 3 → ℝ, (ρ (unitTorusQuotient _ x) : ℂ) = F (WithLp.toLp 2 x))
      (hF : ContDiff ℝ 2 F) (L : ℝ)
      (hL : ∀ z, ‖F z‖ ≤ L ∧ ‖fderiv ℝ F z‖ ≤ L ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ L)
      (M : UnitAddTorus (Fin 3) → Mat3) (hM : ∀ i j, Measurable (fun u => M u i j))
      (hm : ∀ u i j, ‖M u i j‖ ≤ 1)
      (hM' : ∀ u, Matrix.PosSemidef (M u) ∧ Matrix.trace (M u) = 1),
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      let G := fun z => (torusGreenLiftConvolution F z).re
      let H := fun u i j => -fderiv ℝ (fderiv ℝ G) (unitTorusCentralSection 3 u) (e i) (e j)
      let A := fun u => ∑ i, ∑ j, M u i j*H u i j
      let T := fun u => ∑ i, H u i i
      Integrable A ∧ Integrable T ∧ (∫ u, T u) = 0 ∧
        α*(∫ u, A u) ≤ δ*Real.log (1/r)+C := by
  let α' := (α+alphaR)/2
  have hα' : 0 < α' := by dsimp [α']; linarith
  have hαa : α < α' := by dsimp [α']; linarith
  have hαR' : α' < alphaR := by dsimp [α']; linarith
  let ε := 1-α/α'
  let s := 1-ε
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hα').mpr hαa)
  have hε1 : ε < 1 := by dsimp [ε]; linarith [div_pos hα hα']
  have hs : 0 < s := sub_pos.mpr hε1
  have hse : α'*s = α := by dsimp [s,ε]; field_simp; ring
  let c := (1-α'/alphaR)/3
  let C := (-gammaR * Real.log (3*c^2+c^3)) - (-gammaR * Real.log 4)
  refine ⟨Real.log D+C,?_⟩
  intro r hr ρ hρ hρb hMass F hLift hF L hL M hM hm hM'
  dsimp only
  let B := D*r^(-δ)
  have hB : 1 ≤ B := by
    have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (neg_nonpos.mpr hδ)
    calc
      1 ≤ D := hD
      _ = D*1 := (mul_one D).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (zero_le_one.trans hD)
  have hρN (u : UnitAddTorus (Fin 3)) : ‖ρ u‖ ≤ B := by
    rw [Real.norm_of_nonneg (hρb u).1]
    exact (hρb u).2
  have hρI : Integrable ρ := (integrable_const B).mono' hρ.aestronglyMeasurable (ae_of_all _ hρN)
  let f (u : UnitAddTorus (Fin 3)) := s*ρ u+ε
  have hfm : Measurable f := (measurable_const.mul hρ).add_const ε
  obtain ⟨hfI,hfMass,hfb⟩ := regularized_probability_density_bounds volume ρ hρI
    (fun u => (hρb u).1) hMass hB hε hε1 (fun u => (hρb u).2)
  have hfN (u : UnitAddTorus (Fin 3)) : ‖f u‖ ≤ B := by
    rw [Real.norm_of_nonneg (hε.le.trans (hfb u).1)]
    exact (hfb u).2
  let P (z : Ambient 3) := (s:ℂ)*F z+(ε:ℂ)
  have hP : ContDiff ℝ 2 P := (contDiff_const.mul hF).add contDiff_const
  have hPp (x : Ambient 3) (m : Fin 3 → ℤ) : P (x+torusLatticeVec m) = P x := by
    have h₁ := hLift (WithLp.ofLp (x+torusLatticeVec m))
    have h₂ := hLift (WithLp.ofLp x)
    have h : unitTorusQuotient (Fin 3) (WithLp.ofLp (x+torusLatticeVec m)) =
        unitTorusQuotient (Fin 3) (WithLp.ofLp x) := unitTorusQuotient_add_lattice _ m
    rw [h] at h₁
    have e : F (x+torusLatticeVec m) = F x := h₁.symm.trans h₂
    exact congrArg (fun w : ℂ => (s:ℂ)*w+(ε:ℂ)) e
  obtain ⟨L',hL'⟩ := exists_global_C2_bounds_of_periodic P hP hPp
  have hLift' (x : Fin 3 → ℝ) : (f (unitTorusQuotient _ x):ℂ) = P (WithLp.toLp 2 x) := by
    unfold f P
    rw [Complex.ofReal_add,Complex.ofReal_mul,hLift]
  have hEntropy : Integrable (fun u => f u*Real.log (f u)) := by
    have hcont : Continuous (fun t : ℝ => t*Real.log t) := Real.continuous_mul_log
    obtain ⟨K,hK⟩ := (isCompact_Icc (a:=ε) (b:=B)).exists_bound_of_continuousOn hcont.continuousOn
    exact (integrable_const K).mono' (hcont.measurable.comp hfm).aestronglyMeasurable
      (ae_of_all _ fun u => hK _ (hfb u))
  have hEnt := integral_entropy_le_frostman_scale volume f hfI hEntropy hfMass
    (zero_lt_one.trans_le hD) hr.1 (fun u => ⟨hε.trans_le (hfb u).1,(hfb u).2⟩)
  have hBnd := torus_entropy_duality_lemma43_unit f hfm B hfN hε hfb hfMass M hM 1 hm hM' hα' hαR'
  obtain ⟨hG,hA,hT,hPair⟩ := torusGreenRealHessian_pairing ρ hρ B hρN F hLift hF L hL M hM 1 hm
  obtain ⟨_,hA',_,hPair'⟩ := torusGreenRealHessian_pairing f hfm B hfN P hLift' hP L' hL' M hM 1 hm
  dsimp only at hBnd hA hT hPair hG hA' hPair'
  have hIntegrT := integrable_finsetSum Finset.univ (fun i _ => hG i i)
  refine ⟨hA,hIntegrT,hT,?_⟩
  rw [← hPair'] at hBnd
  have hAff (z : Ambient 3) :
      fderiv ℝ (fderiv ℝ (fun w => (torusGreenLiftConvolution P w).re)) z =
        s • fderiv ℝ (fderiv ℝ (fun w => (torusGreenLiftConvolution F w).re)) z :=
    torusGreenLiftConvolution_realHessian_affine F hF.continuous L (fun z => (hL z).1) s ε z
  change α'* (∫ u, ∑ i : Fin 3, ∑ j : Fin 3, M u i j *
      (-fderiv ℝ (fderiv ℝ (fun z => (torusGreenLiftConvolution P z).re))
        (unitTorusCentralSection 3 u) (EuclideanSpace.basisFun _ ℝ i) (EuclideanSpace.basisFun _ ℝ j))) ≤
      (∫ u, f u * Real.log (f u)) + C at hBnd
  simp_rw [hAff,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_neg] at hBnd
  have hMove (m x : ℝ) : m*(s*x) = s*(m*x) := by ring
  simp_rw [hMove] at hBnd
  simp_rw [← Finset.mul_sum] at hBnd
  rw [integral_const_mul,← mul_assoc,hse] at hBnd
  linarith only [hBnd,hEnt]

end Codimension
