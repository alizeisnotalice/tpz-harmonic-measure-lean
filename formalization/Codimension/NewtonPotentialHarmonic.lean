module

public import Codimension.GreenPointwise
public import Codimension.NewtonKernelTranslate
import Codimension.ParametricLaplacian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

/-! Differentiation of the Newton potential outside its compact source. -/

open MeasureTheory Set Filter Harmonic InnerProductSpace
open scoped ENNReal Laplacian Topology

namespace Codimension

private theorem contDiffOn_newtonTranslate {n k : ℕ} (K : Set (Ambient n)) :
    ContDiffOn ℝ (k : ℕ∞) (fun z : Ambient n × Ambient n => newtonKernel n (z.1 - z.2))
      (Kᶜ ×ˢ K) := by
  apply contDiffOn_newtonKernel.comp
  · fun_prop
  · intro z hz
    exact sub_ne_zero.mpr (fun he => hz.1 (he.symm ▸ hz.2))

/-- Outside the compact source, the Hessian of the Newtonian potential
is the integral of the Hessian kernels. -/
theorem fderiv_fderiv_newtonPotential_eq_integral {n : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    {x : Ambient n} (hx : x ∉ K) :
    fderiv ℝ (fderiv ℝ (newtonPotential σ)) x =
      ∫ y, fderiv ℝ (fderiv ℝ (newtonKernel n)) (x-y) ∂σ := by
  have h := fderiv_fderiv_integral_eq_integral σ hK hσ hK.isClosed.isOpen_compl
    (fun z y => newtonKernel n (z-y)) (contDiffOn_newtonTranslate (k := 2) K) hx
  change fderiv ℝ (fderiv ℝ (newtonPotential σ)) x = _ at h
  rw [h]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change fderiv ℝ (fderiv ℝ (fun z => newtonKernel n (z-y))) x =
      fderiv ℝ (fderiv ℝ (newtonKernel n)) (x-y)
    have he : fderiv ℝ (fun z => newtonKernel n (z-y)) =
        fun z => fderiv ℝ (newtonKernel n) (z-y) := funext fun z =>
      fderiv_comp_sub (f := newtonKernel n) y
    rw [he, fderiv_comp_sub (f := fderiv ℝ (newtonKernel n)) y]

/-- At every finite order, the Newton potential is continuously
differentiable outside a compact carrier of the source. -/
theorem contDiffOn_newtonPotential_off_compact {n k : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0) :
    ContDiffOn ℝ (k : ℕ∞) (newtonPotential σ) Kᶜ := by
  have h := ContDiffOn.parametric_integral
    (μ := σ) (f := fun z y : Ambient n => newtonKernel n (z - y)) (s₀ := K)
    (n := (k : ℕ∞)) hK.isClosed.isOpen_compl hK Subset.rfl
    (contDiffOn_newtonTranslate (k := k) K) (measure_ne_top σ K)
  have hrestrict : σ.restrict K = σ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ)
  have hEq : (fun z : Ambient n => ∫ y in K, newtonKernel n (z - y) ∂σ) = newtonPotential σ := by
    funext z
    rw [hrestrict, newtonPotential]
  rwa [hEq] at h

/-- The Laplacian of a Newton potential, evaluated outside a compact
carrier, equals the integral of the Laplacians of the translated kernels. -/
theorem laplacian_newtonPotential_eq_integral {n : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0)
    {x : Ambient n} (hx : x ∉ K) :
    Δ (newtonPotential σ) x = ∫ y, Δ (fun z : Ambient n => newtonKernel n (z - y)) x ∂σ := by
  have he : (fun z : Ambient n => ∫ y, newtonKernel n (z - y) ∂σ) = newtonPotential σ :=
    funext fun _ => rfl
  rw [← he]
  exact laplacian_integral_eq_integral_laplacian σ hK hσ hK.isClosed.isOpen_compl
    (fun z y => newtonKernel n (z - y)) (contDiffOn_newtonTranslate (k := 2) K) hx

/-- The Newton potential of a finite compactly carried measure is smooth
and harmonic on the complement of its carrier. -/
theorem harmonicOnNhd_newtonPotential_off_compact {n : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0) :
    HarmonicOnNhd (newtonPotential σ) Kᶜ := by
  intro x hx
  have hU := hK.isClosed.isOpen_compl
  refine ⟨(contDiffOn_newtonPotential_off_compact (k := 2) σ hK hσ x hx).contDiffAt
    (hU.mem_nhds hx), ?_⟩
  filter_upwards [hU.mem_nhds hx] with z hz
  rw [laplacian_newtonPotential_eq_integral σ hK hσ hz]
  have hzero : ∀ᵐ y ∂σ, y ∈ K := ae_iff.mpr hσ
  exact integral_eq_zero_of_ae (hzero.mono fun y hy =>
    laplacian_newtonKernel_translate_eq_zero (fun h => hz (h.symm ▸ hy)))

/-- The classical Green representative is harmonic wherever both the
boundary source and the pole are separated from the observation point. -/
theorem harmonicOnNhd_greenNewton_off_frontier {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D) :
    HarmonicOnNhd (greenNewton D p) (frontier D ∪ {p})ᶜ := by
  let σ := harmonicMeasure D p
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure hn p hD hb
  have hK : IsCompact (frontier D) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpot := harmonicOnNhd_newtonPotential_off_compact σ hK (harmonicMeasure_frontier_compl hD hp)
  have hpole := harmonicOnNhd_newtonKernel_translate p
  have hsub₁ : (frontier D ∪ {p})ᶜ ⊆ ({p} : Set (Ambient n))ᶜ :=
    compl_subset_compl.mpr subset_union_right
  have hsub₂ : (frontier D ∪ {p})ᶜ ⊆ (frontier D)ᶜ :=
    compl_subset_compl.mpr subset_union_left
  exact (hpole.mono hsub₁).sub (hpot.mono hsub₂)

theorem harmonicOnNhd_greenNewton_interior {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D) :
    HarmonicOnNhd (greenNewton D p) (D \ {p}) := by
  refine (harmonicOnNhd_greenNewton_off_frontier hn hD hb hp).mono ?_
  rintro x ⟨hx, hne⟩ (hf | he)
  · exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hD) hf hx
  · exact hne he

/-- Every finite derivative order is available off a compact source. -/
theorem contDiffOn_infty_newtonPotential_off_compact {n : ℕ} (σ : Measure (Ambient n))
    [IsFiniteMeasure σ] {K : Set (Ambient n)} (hK : IsCompact K) (hσ : σ Kᶜ = 0) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (newtonPotential σ) Kᶜ :=
  contDiffOn_infty.mpr fun _ => contDiffOn_newtonPotential_off_compact σ hK hσ

theorem contDiffOn_infty_greenNewton_off_frontier {n : ℕ} (hn : 0 < n)
    {D : Set (Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {p : Ambient n} (hp : p ∈ D) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (greenNewton D p) (frontier D ∪ {p})ᶜ := by
  let σ := harmonicMeasure D p
  let U := (frontier D ∪ {p})ᶜ
  let : IsProbabilityMeasure σ := harmonicMeasure_isProbabilityMeasure hn p hD hb
  have hK : IsCompact (frontier D) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpot := contDiffOn_infty_newtonPotential_off_compact σ hK (harmonicMeasure_frontier_compl hD hp)
  have hpole : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : Ambient n => newtonKernel n (z - p)) U := by
    apply contDiffOn_infty.mpr
    intro k
    apply contDiffOn_newtonKernel.comp
    · fun_prop
    · intro x hx
      exact sub_ne_zero.mpr (fun h => hx (Or.inr h))
  have hsub : U ⊆ (frontier D)ᶜ := compl_subset_compl.mpr subset_union_left
  exact hpole.sub (hpot.mono hsub)

end Codimension
