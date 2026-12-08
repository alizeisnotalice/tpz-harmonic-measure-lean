module

public import Harmonic.EuclideanWiener
public import Codimension.WienerDensity
import Codimension.PathStabilization
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic

public section

/-! A geometric tail for the exit time from a bounded domain. -/

open MeasureTheory ProbabilityTheory Set
open Filter
open scoped ENNReal NNReal Topology

namespace Codimension

private theorem standardGaussian_closedBand_lt_one (R : ℝ) :
    gaussianReal 0 1 (Icc (-R) R) < 1 := by
  have hpos : 0 < gaussianReal 0 1 (Icc (-R) R)ᶜ := by
    apply pos_iff_ne_zero.mpr
    intro hnull
    have hsubset : Ioo (R + 1) (R + 2) ⊆ (Icc (-R) R)ᶜ := by
      intro z hz hz'
      exact (not_lt_of_ge hz'.2) (by linarith [hz.1])
    have ht := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) hnull
    have hvol := measure_mono (μ := (volume : Measure ℝ)) hsubset
    rw [Real.volume_Ioo, ht, show R + 2 - (R + 1) = 1 by ring] at hvol
    simp at hvol
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ] at hpos
  exact tsub_pos_iff_lt.mp hpos

private def wienerUnitIncrement (k : ℕ) (g : Harmonic.Path ℝ) : ℝ :=
  g ((k + 1 : ℕ) : ℝ≥0) - g (k : ℝ≥0)

private theorem wienerUnitIncrement_hasLaw (k : ℕ) :
    HasLaw (wienerUnitIncrement k) (gaussianReal 0 1) Harmonic.wienerMeasure := by
  let s : ℝ≥0 := (k + 1 : ℕ)
  let t : ℝ≥0 := k
  have h := Harmonic.isBrownianReal_wiener.toIsPreBrownianReal.hasLaw_sub s t
  have hdist : nndist s.1 t.1 = 1 := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq]
    dsimp [s, t]
    push_cast
    rw [add_sub_cancel_left, abs_one]
  change HasLaw (wienerUnitIncrement k) (gaussianReal 0 (nndist s.1 t.1))
    Harmonic.wienerMeasure at h
  rw [hdist] at h
  exact h

private theorem wienerUnitIncrement_all_mem (j : ℕ) (R : ℝ) :
    Harmonic.wienerMeasure (⋂ k ∈ Finset.range j,
      wienerUnitIncrement k ⁻¹' Icc (-R) R) =
      (gaussianReal 0 1 (Icc (-R) R)) ^ j := by
  have hind : iIndepFun wienerUnitIncrement Harmonic.wienerMeasure :=
    Harmonic.isBrownianReal_wiener.toIsPreBrownianReal.hasIndepIncrements.nat
      (t := fun k : ℕ => (k : ℝ≥0)) (fun _ _ h => Nat.cast_le.mpr h)
  rw [hind.measure_inter_preimage_eq_mul (Finset.range j) (fun _ _ => measurableSet_Icc)]
  have hfactor (k : ℕ) :
      Harmonic.wienerMeasure (wienerUnitIncrement k ⁻¹' Icc (-R) R) =
        gaussianReal 0 1 (Icc (-R) R) :=
    (wienerUnitIncrement_hasLaw k).measure_eq measurableSet_Icc
  simp_rw [hfactor]
  simp

theorem euclideanWiener_exitTime_geometric_tail {n : ℕ} (hn : 0 < n)
    (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ∃ q : ℝ≥0∞, q < 1 ∧ ∀ j : ℕ,
      Harmonic.euclideanWiener n pole {path | (j : ℝ≥0∞) < Harmonic.exitTime D path} ≤ q ^ j := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall pole
  let R' := max R 0
  let i : Fin n := ⟨0, hn⟩
  let S : ℕ → Set (Harmonic.Path ℝ) := fun j => ⋂ k ∈ Finset.range j,
    wienerUnitIncrement k ⁻¹' Icc (-(2 * R')) (2 * R')
  let readCoordinate := fun paths : Harmonic.ScalarPaths n => paths i
  have hread : MeasurePreserving readCoordinate (Harmonic.coordinateWiener n)
      Harmonic.wienerMeasure := measurePreserving_eval (fun _ : Fin n => Harmonic.wienerMeasure) i
  refine ⟨gaussianReal 0 1 (Icc (-(2 * R')) (2 * R')), standardGaussian_closedBand_lt_one _, ?_⟩
  intro j
  have hS : MeasurableSet (S j) := by
    unfold S
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_Icc.preimage (by
        unfold wienerUnitIncrement
        exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
  have hT : MeasurableSet {path | (j : ℝ≥0∞) < Harmonic.exitTime D path} :=
    measurableSet_Ioi.preimage (Harmonic.measurable_exitTime hD)
  have hcontain : Harmonic.assemblePaths pole ⁻¹' {path | (j : ℝ≥0∞) < Harmonic.exitTime D path}
      ⊆ readCoordinate ⁻¹' S j := by
    intro paths hpath
    change (j : ℝ≥0∞) < Harmonic.exitTime D (Harmonic.assemblePaths pole paths) at hpath
    have hin (k : ℕ) (hk : k ≤ j) :
        Harmonic.assemblePaths pole paths (k : ℝ≥0) ∈ D := by
      by_contra hout
      have hle := (Harmonic.exitTime_le_iff_exists hD (Harmonic.assemblePaths pole paths)
        (k : ℝ≥0)).mpr ⟨_, le_rfl, hout⟩
      exact (not_le_of_gt hpath) (hle.trans (by exact_mod_cast hk))
    have hbdd (k : ℕ) (hk : k ≤ j) : |paths i (k : ℝ≥0)| ≤ R' := by
      have hnorm := Metric.mem_closedBall.mp (hR (hin k hk))
      rw [dist_eq_norm] at hnorm
      have hcoord := PiLp.norm_apply_le (Harmonic.assemblePaths pole paths (k : ℝ≥0) - pole) i
      simp only [PiLp.sub_apply, Harmonic.assemblePaths_coordinate, add_sub_cancel_left,
        Real.norm_eq_abs] at hcoord
      exact hcoord.trans (hnorm.trans (le_max_left R 0))
    change paths i ∈ S j
    simp only [S, mem_iInter, Finset.mem_range, mem_preimage]
    intro k hk
    have h1 := hbdd k hk.le
    have h2 := hbdd (k + 1) hk
    have hdiff : |wienerUnitIncrement k (paths i)| ≤ 2 * R' :=
      (abs_sub (paths i ((k + 1 : ℕ) : ℝ≥0)) (paths i (k : ℝ≥0))).trans (by linarith)
    exact abs_le.mp hdiff
  rw [Harmonic.euclideanWiener_eq_map, Measure.map_apply (Harmonic.measurable_assemblePaths pole) hT]
  refine (measure_mono hcontain).trans_eq ?_
  rw [← Measure.map_apply hread.measurable hS, hread.map_eq]
  exact wienerUnitIncrement_all_mem j (2 * R')

/-- The mean lifetime of the concrete Euclidean Wiener process in a bounded
open set is finite. -/
theorem euclideanWiener_lintegral_exitTime_lt_top {n : ℕ} (hn : 0 < n)
    (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ∫⁻ path, Harmonic.exitTime D path ∂Harmonic.euclideanWiener n pole < ∞ := by
  let μ := Harmonic.euclideanWiener n pole
  obtain ⟨q, hq, htail⟩ := euclideanWiener_exitTime_geometric_tail hn pole hD hb
  let S (j : ℕ) : Set ℝ := Ioc (j : ℝ) ((j : ℝ) + 1)
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ j, S j := by
    intro t ht
    have ht' : 0 < t := ht
    have hnz : ⌈t⌉₊ ≠ 0 := fun hc => ht'.not_ge (Nat.ceil_eq_zero.mp hc)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    have h₁ := Nat.ceil_lt_add_one ht'.le
    have h₂ := Nat.le_ceil t
    rw [hj, Nat.cast_succ] at h₁ h₂
    exact mem_iUnion.mpr ⟨j, by
      exact ⟨lt_of_add_lt_add_right h₁, h₂⟩⟩
  let H (t : ℝ) := μ {path | ENNReal.ofReal t ≤ Harmonic.exitTime D path}
  have hlocal (j : ℕ) : (∫⁻ t in S j, H t) ≤ q ^ j := by
    have hbnd (t : ℝ) (ht : t ∈ S j) : H t ≤ q ^ j := by
      have hlt : (j : ℝ≥0∞) < ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans_le' (Nat.cast_nonneg j))).mpr ht.1
      exact (measure_mono (fun path hp => hlt.trans_le hp)).trans (htail j)
    calc
      _ ≤ ∫⁻ _ in S j, q ^ j :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hbnd))
      _ = q ^ j := by
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  rw [lintegral_eq_lintegral_measure_ofReal_le μ (Harmonic.measurable_exitTime hD).aemeasurable]
  change (∫⁻ t in Ioi 0, H t) < ∞
  calc
    _ ≤ ∫⁻ t in ⋃ j, S j, H t := lintegral_mono_set hcover
    _ ≤ ∑' j, ∫⁻ t in S j, H t := lintegral_iUnion_le S H
    _ ≤ ∑' j : ℕ, q ^ j := tsum_le_tsum hlocal
    _ < ∞ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq)

/-- Path-time pairs strictly before exit, with time measured on the real half-line. -/
def beforeExit {n : ℕ} (D : Set (Harmonic.Ambient n)) :
    Set (Harmonic.Path (Harmonic.Ambient n) × ℝ) :=
  {z | 0 ≤ z.2 ∧ ENNReal.ofReal z.2 < Harmonic.exitTime D z.1}

theorem mem_beforeExit_iff {n : ℕ} {D : Set (Harmonic.Ambient n)}
    {z : Harmonic.Path (Harmonic.Ambient n) × ℝ} :
    z ∈ beforeExit D ↔ 0 ≤ z.2 ∧ ENNReal.ofReal z.2 < Harmonic.exitTime D z.1 := Iff.rfl

theorem measurableSet_beforeExit {n : ℕ} {D : Set (Harmonic.Ambient n)}
    (hD : IsOpen D) : MeasurableSet (beforeExit D) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd.ennreal_ofReal
      ((Harmonic.measurable_exitTime hD).comp measurable_fst))

def occupationEval {n : ℕ} (z : Harmonic.Path (Harmonic.Ambient n) × ℝ) :
    Harmonic.Ambient n := z.1 z.2.toNNReal

theorem measurable_occupationEval {n : ℕ} :
    Measurable (occupationEval (n := n)) :=
  (continuous_eval.comp (continuous_fst.prodMk
    (continuous_real_toNNReal.comp continuous_snd))).measurable

/-- The measure of time spent in spatial sets before the first exit. -/
noncomputable def killedOccupation {n : ℕ} (D : Set (Harmonic.Ambient n))
    (pole : Harmonic.Ambient n) : Measure (Harmonic.Ambient n) :=
  (((Harmonic.euclideanWiener n pole).prod volume).restrict (beforeExit D)).map occupationEval

theorem killedOccupation_eq_map {n : ℕ} (D : Set (Harmonic.Ambient n))
    (pole : Harmonic.Ambient n) :
    killedOccupation D pole =
      (((Harmonic.euclideanWiener n pole).prod volume).restrict (beforeExit D)).map occupationEval := by unfold killedOccupation; rfl

theorem killedOccupation_mono {n : ℕ} (pole : Harmonic.Ambient n)
    {D₁ D₂ : Set (Harmonic.Ambient n)} (h : D₁ ⊆ D₂) :
    killedOccupation D₁ pole ≤ killedOccupation D₂ pole := by
  refine Measure.map_mono (Measure.restrict_mono_set _ ?_) measurable_occupationEval
  intro z hz
  exact ⟨hz.1, hz.2.trans_le (exitTime_mono_domain h z.1)⟩

theorem killedOccupation_apply {n : ℕ} (pole : Harmonic.Ambient n)
    {D A : Set (Harmonic.Ambient n)} (hD : IsOpen D) (hA : MeasurableSet A) :
    killedOccupation D pole A =
      ∫⁻ path, volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧
        path t.toNNReal ∈ A} ∂Harmonic.euclideanWiener n pole := by
  have hs := (measurable_occupationEval hA).inter (measurableSet_beforeExit hD)
  rw [killedOccupation, Measure.map_apply measurable_occupationEval hA,
    Measure.restrict_apply (measurable_occupationEval hA), Measure.prod_apply hs]
  congr 1
  funext path
  congr 1
  ext t
  change (path t.toNNReal ∈ A ∧ (0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path)) ↔
    (0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ path t.toNNReal ∈ A)
  tauto

theorem killedOccupation_compl_domain {n : ℕ} (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) :
    killedOccupation D pole Dᶜ = 0 := by
  rw [killedOccupation_apply pole hD hD.measurableSet.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro path
  have hempty : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧
        path t.toNNReal ∈ Dᶜ} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hle := (Harmonic.exitTime_le_iff_exists hD path t.toNNReal).mpr ⟨_, le_rfl, ht.2.2⟩
    exact (not_le_of_gt ht.2.1) hle
  change volume {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧
    path t.toNNReal ∈ Dᶜ} = 0
  rw [hempty, measure_empty]

theorem killedOccupation_absolutelyContinuous_of_marginals
    {n : ℕ} (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)} (hD : IsOpen D)
    (ν : Measure (Harmonic.Ambient n))
    (hMarginal : ∀ t : ℝ≥0, 0 < t →
      ((Harmonic.euclideanWiener n pole).map (fun path => path t)) ≪ ν) :
    killedOccupation D pole ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_
  have hs := (measurable_occupationEval hA).inter (measurableSet_beforeExit hD)
  rw [killedOccupation, Measure.map_apply measurable_occupationEval hA,
    Measure.restrict_apply (measurable_occupationEval hA), Measure.prod_apply_symm hs]
  apply lintegral_eq_zero_of_ae_eq_zero
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with t hne
  change Harmonic.euclideanWiener n pole
    ((fun path => (path, t)) ⁻¹' (occupationEval ⁻¹' A ∩ beforeExit D)) = 0
  by_cases ht : 0 < t
  · apply measure_mono_null (t := (fun path : Harmonic.Path (Harmonic.Ambient n) =>
      path t.toNNReal) ⁻¹' A)
    · exact fun _ hz => hz.1
    · rw [← Measure.map_apply (ContinuousMap.measurable_eval _) hA]
      exact hMarginal t.toNNReal (Real.toNNReal_pos.mpr ht) hnull
  · have hempty : (fun path : Harmonic.Path (Harmonic.Ambient n) => (path, t)) ⁻¹'
        (occupationEval ⁻¹' A ∩ beforeExit D) = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun path hz => ht
        (lt_of_le_of_ne hz.2.1 (Ne.symm hne))
    rw [hempty, measure_empty]

theorem killedOccupation_absolutelyContinuous {n : ℕ} (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) :
    killedOccupation D pole ≪ volume := by
  apply killedOccupation_absolutelyContinuous_of_marginals pole hD volume
  intro t ht
  rw [(Harmonic.euclideanWiener_eval_hasLaw_gaussianHeatKernel pole ht.ne').map_eq]
  exact withDensity_absolutelyContinuous _ _

theorem killedOccupation_univ {n : ℕ} (hn : 0 < n) (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    killedOccupation D pole univ =
      ∫⁻ path, Harmonic.exitTime D path ∂Harmonic.euclideanWiener n pole := by
  rw [killedOccupation, Measure.map_apply measurable_occupationEval MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.prod_apply (measurableSet_beforeExit hD)]
  apply lintegral_congr_ae
  filter_upwards [Harmonic.euclideanWiener_ae_finiteExit hn pole hb] with path hp
  have hsection : Prod.mk path ⁻¹' beforeExit D = Ico (0 : ℝ) (Harmonic.exitTime D path).toReal := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1 hp).mp ht.2⟩
    · intro ht
      exact ⟨ht.1, (ENNReal.ofReal_lt_iff_lt_toReal ht.1 hp).mpr ht.2⟩
  rw [hsection, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hp]

theorem killedOccupation_isFiniteMeasure {n : ℕ} (hn : 0 < n) (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    IsFiniteMeasure (killedOccupation D pole) := by
  constructor
  rw [killedOccupation_univ hn pole hD hb]
  exact euclideanWiener_lintegral_exitTime_lt_top hn pole hD hb

/-- Integration against the killed occupation measure equals expected time
integration along the path before exit. -/
theorem integral_killedOccupation_eq_integral_beforeExit {n : ℕ}
    (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)} (hD : IsOpen D)
    (f : Harmonic.Ambient n → ℝ) (hf : Measurable f) (hi : Integrable f (killedOccupation D pole)) :
    ∫ x, f x ∂killedOccupation D pole =
      ∫ path, (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path},
        f (path t.toNNReal)) ∂Harmonic.euclideanWiener n pole := by
  let μ := (Harmonic.euclideanWiener n pole).prod (volume : Measure ℝ)
  let g := fun z : Harmonic.Path (Harmonic.Ambient n) × ℝ => f (occupationEval z)
  have hs := measurableSet_beforeExit hD
  have hg : IntegrableOn g (beforeExit D) μ :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_occupationEval.aemeasurable).mp hi
  have hgi : Integrable ((beforeExit D).indicator g) μ := (integrable_indicator_iff hs).mpr hg
  rw [killedOccupation, integral_map measurable_occupationEval.aemeasurable hf.aestronglyMeasurable]
  change ∫ z in beforeExit D, g z ∂μ = _
  rw [← integral_indicator hs, integral_prod _ hgi]
  apply integral_congr_ae
  refine ae_of_all _ fun path => ?_
  have hmeas : MeasurableSet {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path} :=
    hs.preimage (measurable_const.prodMk measurable_id)
  change (∫ t, (beforeExit D).indicator g (path, t)) =
    ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path}, f (path t.toNNReal)
  rw [← integral_indicator hmeas]
  rfl

/-- Removing a finite terminal time recovers the full occupation integral. -/
theorem tendsto_integral_beforeExit_cutoff {n : ℕ} (hn : 0 < n) (pole : Harmonic.Ambient n)
    {D : Set (Harmonic.Ambient n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Harmonic.Ambient n → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun j : ℕ => ∫ path,
      (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < j},
        f (path t.toNNReal)) ∂Harmonic.euclideanWiener n pole)
      atTop (𝓝 (∫ x, f x ∂killedOccupation D pole)) := by
  let μ := Harmonic.euclideanWiener n pole
  let P := μ.prod (volume : Measure ℝ)
  let Q := P.restrict (beforeExit D)
  let g := fun z : Harmonic.Path (Harmonic.Ambient n) × ℝ => f (occupationEval z)
  let A (j : ℕ) : Set (Harmonic.Path (Harmonic.Ambient n) × ℝ) := {z | z.2 < (j : ℝ)}
  have ha (j : ℕ) : MeasurableSet (A j) := measurable_snd measurableSet_Iio
  have hs := measurableSet_beforeExit hD
  have hfin := killedOccupation_isFiniteMeasure hn pole hD hb
  have hQmass : Q univ = killedOccupation D pole univ := by
    rw [killedOccupation, Measure.map_apply measurable_occupationEval MeasurableSet.univ, preimage_univ]
  let : IsFiniteMeasure Q := ⟨hQmass.trans_lt hfin.measure_univ_lt_top⟩
  have hg : Measurable g := hf.comp measurable_occupationEval
  have hgi : Integrable g Q :=
    (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ fun z => hbound _)
  have hlim : Tendsto (fun j : ℕ => ∫ z, (A j).indicator g z ∂Q) atTop
      (𝓝 (∫ z, g z ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · exact fun j => (hg.indicator (ha j)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      refine ae_of_all Q fun z => ?_
      by_cases hz : z ∈ A j
      · rw [indicator_of_mem hz]
        exact hbound _
      · rw [indicator_of_notMem hz, norm_zero]
        exact hM
    · refine ae_of_all Q fun z => tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt z.2
      filter_upwards [eventually_ge_atTop N] with j hj
      exact (indicator_of_mem (hN.trans_le (by exact_mod_cast hj)) g).symm
  have hQ (j : ℕ) : (∫ z, (A j).indicator g z ∂Q) =
      ∫ path, (∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < j},
        f (path t.toNNReal)) ∂μ := by
    have hi : Integrable ((beforeExit D).indicator ((A j).indicator g)) P :=
      (integrable_indicator_iff hs).mpr (hgi.indicator (ha j))
    change (∫ z in beforeExit D, (A j).indicator g z ∂P) = _
    rw [← integral_indicator hs, integral_prod _ hi]
    apply integral_congr_ae
    refine ae_of_all μ fun path => ?_
    change (∫ t, (beforeExit D).indicator ((A j).indicator g) (path, t)) =
      ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < j},
        f (path t.toNNReal)
    have hsection : MeasurableSet {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path ∧ t < j} :=
      (measurableSet_le measurable_const measurable_id).inter
        ((measurableSet_lt measurable_id.ennreal_ofReal measurable_const).inter measurableSet_Iio)
    rw [← integral_indicator hsection]
    apply integral_congr_ae
    refine ae_of_all volume fun t => ?_
    by_cases ht : 0 ≤ t ∧ ENNReal.ofReal t < Harmonic.exitTime D path
    · by_cases hj : t < (j : ℝ) <;> simp [beforeExit, A, g, occupationEval, ht, hj, ← and_assoc]
    · simp [beforeExit, ht, ← and_assoc]
  have hlimEq : (∫ z, g z ∂Q) = ∫ x, f x ∂killedOccupation D pole := by
    rw [killedOccupation, integral_map measurable_occupationEval.aemeasurable hf.aestronglyMeasurable]
  simpa only [hQ, hlimEq] using hlim

/-- Half the occupation density, with the normalization for Brownian generator
one half of the Laplacian. -/
@[expose] noncomputable def occupationGreenDensity {n : ℕ} (D : Set (Harmonic.Ambient n))
    (pole : Harmonic.Ambient n) (x : Harmonic.Ambient n) : ℝ :=
  ((killedOccupation D pole).rnDeriv volume x).toReal / 2

theorem integral_killedOccupation_eq_twice_greenDensity {n : ℕ} (hn : 0 < n)
    (pole : Harmonic.Ambient n) {D : Set (Harmonic.Ambient n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (f : Harmonic.Ambient n → ℝ) :
    ∫ x, f x ∂killedOccupation D pole = 2 * ∫ x, occupationGreenDensity D pole x * f x := by
  let := killedOccupation_isFiniteMeasure hn pole hD hb
  rw [← integral_toReal_rnDeriv_mul (killedOccupation_absolutelyContinuous pole hD),
    ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by unfold occupationGreenDensity; ring

end Codimension
