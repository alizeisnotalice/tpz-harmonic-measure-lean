module

public import Codimension.Statements
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

@[expose] public section

/-! The fixed-source comparison interface shared by Sections 2, 3 and 4. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Codimension

/-- Surface area of the Euclidean unit sphere in dimension `n`. -/
noncomputable def unitSphereArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- The Newtonian kernel with the paper's `-ΔΦ = δ₀` normalization for `n ≥ 3`.
Only its restriction away from zero is used in the separated-source estimates. -/
noncomputable def newtonKernel (n : ℕ) (x : Ambient n) : ℝ :=
  ‖x‖ ^ (2 - (n : ℝ)) / (((n : ℝ) - 2) * unitSphereArea n)

noncomputable def newtonPotential {n : ℕ} (σ : Measure (Ambient n)) (x : Ambient n) : ℝ :=
  ∫ y, newtonKernel n (x - y) ∂σ

def IsFrostman {n : ℕ} (s : ℝ) (σ : Measure (Ambient n)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Ambient n, ∀ r : ℝ, 0 < r → r ≤ 1 →
    σ (Metric.ball x r) ≤ ENNReal.ofReal (K * r ^ s)

noncomputable def positiveDirectionalCurvature {n : ℕ} (σ : Measure (Ambient n))
    (x u : Ambient n) : ℝ≥0∞ :=
  ENNReal.ofReal (-fderiv ℝ (fderiv ℝ (newtonPotential σ)) x u u)

/-- The nonnegative integral from (2.3), divided by the logarithmic scale. -/
noncomputable def normalizedCurvature {n : ℕ} (σ : Measure (Ambient n))
    (E : Set (Ambient n)) (e : Ambient n → Ambient n) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in E, positiveDirectionalCurvature σ x (e x)) /
    ENNReal.ofReal (Real.log (1 / r))

/-- Equation (2.3), with direction fields represented by maps on the ambient
space that are measurable and unit length on their observation sets. -/
def FixedSourceBound (n : ℕ) (s C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (σ : Measure (Ambient n)) [IsFiniteMeasure σ],
    IsCompact σ.support → IsFrostman s σ →
    ∀ W : Set (Ambient n), IsOpen W → Bornology.IsBounded W →
    ∀ (E : ℝ → Set (Ambient n)) (e : ℝ → Ambient n → Ambient n),
      (∀ r ∈ Ioo (0 : ℝ) 1, MeasurableSet (E r) ∧ E r ⊆ W ∧
        (∀ x ∈ E r, ∀ y ∈ σ.support, r ≤ dist x y) ∧
        Measurable (fun x : E r => e r x) ∧ ∀ x ∈ E r, ‖e r x‖ = 1) →
      Filter.limsup (fun r => normalizedCurvature σ (E r) (e r) r) (𝓝[>] 0) ≤
        (σ univ) * ENNReal.ofReal C

/-- The geometric assertion to be proved in Theorem 2.1. -/
def GeometricImplication : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ s s' C : ℝ,
    (n : ℝ) - 1 < s → s < s' → s' < n → FixedSourceBound n s C →
    ∀ D : DomainPole n, ENNReal.ofReal s' < exitDimension D → 1 - ((n : ℝ) - s) ≤ C

/-- The analytic assertion to be proved in Lemma 3.1. -/
def FisherFixedSourceBound : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ x ∈ Ioo (0 : ℝ) 1,
    FixedSourceBound n ((n : ℝ) - x) (fisherCoefficient n x)

/-- The analytic assertion to be proved in Theorem 4.1. -/
def SpectralFixedSourceBound : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, FixedSourceBound 3 (3 - x) (40 / 41 * x)

/-- Contradict the geometric implication at parameters below the proposed
deficit. This passes to the closed endpoint without an endpoint estimate. -/
theorem codimension_bound_of_source {n : ℕ} (hn : 3 ≤ n)
    (hgeo : GeometricImplication) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (C : ℝ → ℝ)
    (hsource : ∀ x ∈ Ioo (0 : ℝ) q, FixedSourceBound n ((n : ℝ) - x) (C x))
    (hstrict : ∀ x ∈ Ioo (0 : ℝ) q, C x < 1 - x) :
    q ≤ b n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hglobal : d n ≤ (n : ℝ) - q := by
    apply d_le_of_exitDimension_le (by linarith)
    intro D
    have hfin : exitDimension D ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (exitDimension_le_ambient D)
    by_contra! h
    have hq : (0 : ℝ) ≤ (n : ℝ) - q := by linarith
    have hk : (n : ℝ) - q < (exitDimension D).toReal := by
      have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).2 h
      rwa [ENNReal.toReal_ofReal hq] at hh
    have hu : (exitDimension D).toReal ≤ (n : ℝ) := by
      simpa using ENNReal.toReal_mono (by simp : (n : ℝ≥0∞) ≠ ⊤)
        (exitDimension_le_ambient D)
    obtain ⟨x, hxL, hxR⟩ := exists_between
      (show (n : ℝ) - (exitDimension D).toReal < q by linarith)
    have hx : x ∈ Ioo (0 : ℝ) q := ⟨by linarith, hxR⟩
    let s : ℝ := (n : ℝ) - x
    obtain ⟨s', hs', hs'dim⟩ := exists_between
      (show s < (exitDimension D).toReal by dsimp [s]; linarith)
    have hs'pos : 0 ≤ s' := by dsimp [s] at hs'; linarith
    have hobs : ENNReal.ofReal s' < exitDimension D := by
      apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).1
      simpa [ENNReal.toReal_ofReal hs'pos] using hs'dim
    have hnecessary := hgeo n hn s s' (C x) (by dsimp [s]; linarith) hs'
      (hs'dim.trans_le hu) (hsource x hx) D hobs
    dsimp [s] at hnecessary
    linarith [hstrict x hx]
  unfold b
  linarith

theorem theorem11_of_fixedSource (hgeo : GeometricImplication) (hfisher : FisherFixedSourceBound) :
    Theorem11 := by
  apply theorem11_of_allDimensional_bound
  intro n hn
  refine codimension_bound_of_source hn hgeo (delta_pos hn) (delta_lt_one hn)
    (fisherCoefficient n) ?_ ?_
  · exact fun x hx => hfisher n hn x ⟨hx.1, hx.2.trans (delta_lt_one hn)⟩
  · exact fun _ hx => fisherCoefficient_lt_one_sub hn hx.1 hx.2

theorem theorem12_of_fixedSource (hgeo : GeometricImplication)
    (hspectral : SpectralFixedSourceBound) : Theorem12 := by
  apply theorem12_of_threeDimensional_bound
  have hpos : 0 < threeDeficit := by norm_num [threeDeficit]
  have hlt : threeDeficit < 1 := by norm_num [threeDeficit]
  refine codimension_bound_of_source (n := 3) (by omega) hgeo hpos hlt (40 / 41 * ·) ?_ ?_
  · exact fun x hx => hspectral x ⟨hx.1, hx.2.trans hlt⟩
  · exact fun _ hx => spectralCoefficient_lt_one_sub hx.2

end Codimension
