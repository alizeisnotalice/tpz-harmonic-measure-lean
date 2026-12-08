module
public import Codimension.FixedSource
import Mathlib.Order.Filter.ENNReal
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Codimension

theorem normalizedCurvature_smul_measure {n : ℕ}
    (σ : Measure (Ambient n)) (m : ℝ≥0∞) (hm : m ≠ ⊤)
    (A : Set (Ambient n)) (e : Ambient n → Ambient n) (r : ℝ) :
    normalizedCurvature (m • σ) A e r = m*normalizedCurvature σ A e r := by
  have he : newtonPotential (m • σ) = m.toReal • newtonPotential σ := by
    funext x
    exact integral_smul_measure _ m
  have hp (x u : Ambient n) :
      positiveDirectionalCurvature (m • σ) x u = m*positiveDirectionalCurvature σ x u := by
    unfold positiveDirectionalCurvature
    rw [he,fderiv_const_smul_field]
    have hfd := congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fderiv ℝ (newtonPotential σ)) m.toReal) x
    rw [hfd]
    simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [← mul_neg,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hm]
  unfold normalizedCurvature
  simp_rw [hp]
  rw [lintegral_const_mul' _ _ hm]
  simp only [div_eq_mul_inv,mul_assoc]

theorem isFrostman_smul_measure {n : ℕ} {s : ℝ}
    {σ : Measure (Ambient n)} (h : IsFrostman s σ)
    (m : ℝ≥0∞) (hm : m ≠ ∞) : IsFrostman s (m • σ) := by
  obtain ⟨K,hK,hball⟩ := h
  refine ⟨m.toReal*K,mul_nonneg ENNReal.toReal_nonneg hK,?_⟩
  intro x r hr hr₁
  rw [Measure.smul_apply,smul_eq_mul,mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hm]
  gcongr
  exact hball x r hr hr₁

/-- It is enough to prove the fixed-source estimate for probability sources.
Neither normalization nor undoing it loses the coefficient or support. -/
theorem fixedSourceBound_of_probability {n : ℕ} {s C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ (σ : Measure (Ambient n)) [IsProbabilityMeasure σ],
      IsCompact σ.support → IsFrostman s σ →
      ∀ W : Set (Ambient n), IsOpen W → Bornology.IsBounded W →
      ∀ (E : ℝ → Set (Ambient n)) (e : ℝ → Ambient n → Ambient n),
        (∀ r ∈ Ioo (0:ℝ) 1, MeasurableSet (E r) ∧ E r ⊆ W ∧
          (∀ x ∈ E r, ∀ y ∈ σ.support, r ≤ dist x y) ∧
          Measurable (fun x : E r => e r x) ∧ ∀ x ∈ E r, ‖e r x‖ = 1) →
        Filter.limsup (fun r => normalizedCurvature σ (E r) (e r) r) (𝓝[>] 0)
          ≤ ENNReal.ofReal C) :
    FixedSourceBound n s C := by
  refine ⟨hC,?_⟩
  intro σ _ hK hσ W hW hWb E e hE
  by_cases hσ0 : σ = 0
  · subst σ
    have hz : newtonPotential (0 : Measure (Ambient n)) = (0 : Ambient n → ℝ) := by
      funext x
      simp [newtonPotential]
    simp [normalizedCurvature,positiveDirectionalCurvature,hz]
  let m := σ univ
  have hm₀ : m ≠ 0 := fun hm => hσ0 (Measure.measure_univ_eq_zero.mp hm)
  have hmt : m ≠ ∞ := measure_ne_top _ _
  let ν := m⁻¹ • σ
  letI : IsProbabilityMeasure ν := ⟨by
    rw [show ν = m⁻¹ • σ from rfl,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm₀ hmt⟩
  have hνK : ν σ.supportᶜ = 0 := by
    rw [show ν = m⁻¹ • σ from rfl,Measure.smul_apply,smul_eq_mul,Measure.measure_compl_support,mul_zero]
  have hνsub : ν.support ⊆ σ.support :=
    Measure.support_subset_of_isClosed Measure.isClosed_support (ae_iff.mpr hνK)
  have hνc : IsCompact ν.support := hK.of_isClosed_subset Measure.isClosed_support hνsub
  have hνF : IsFrostman s ν := isFrostman_smul_measure hσ m⁻¹ (ENNReal.inv_ne_top.mpr hm₀)
  have hEν (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      MeasurableSet (E r) ∧ E r ⊆ W ∧ (∀ x ∈ E r, ∀ y ∈ ν.support, r ≤ dist x y) ∧
      Measurable (fun x : E r => e r x) ∧ ∀ x ∈ E r, ‖e r x‖ = 1 := by
    obtain ⟨hEm,hEW,hS,hem,he₁⟩ := hE r hr
    exact ⟨hEm,hEW,fun x hx y hy => hS x hx y (hνsub hy),hem,he₁⟩
  have hb := hP ν hνc hνF W hW hWb E e hEν
  have hrep : σ = m • ν := by
    rw [show ν = m⁻¹ • σ from rfl,smul_smul,ENNReal.mul_inv_cancel hm₀ hmt,one_smul]
  have hcurv (r : ℝ) : normalizedCurvature σ (E r) (e r) r =
      m*normalizedCurvature ν (E r) (e r) r :=
    (congrArg (fun τ => normalizedCurvature τ (E r) (e r) r) hrep).trans
      (normalizedCurvature_smul_measure ν m hmt (E r) (e r) r)
  simp_rw [hcurv,ENNReal.limsup_const_mul_of_ne_top hmt]
  gcongr

end Codimension
