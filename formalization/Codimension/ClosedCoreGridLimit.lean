module

public import Codimension.GaussianGridWienerStep
public import Codimension.GridExitLimit
public import Codimension.InnerExhaustion
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set Harmonic Filter
open scoped NNReal ENNReal Topology

namespace Codimension

def closedCoreSurvives {n : ℕ} (C : Set (Ambient n)) (T : Time)
    (path : Path (Ambient n)) : Prop :=
  ∀ r ∈ Iic T, path r ∈ C

noncomputable def coreMesh (T : Time) (m : ℕ) : Time := T / (m + 1 : Time)

theorem coreMesh_terminal (T : Time) (m : ℕ) :
    (m.succ : Time) * coreMesh T m = T := by
  rw [coreMesh, Nat.cast_succ, mul_div_cancel₀]
  positivity

theorem coreMesh_ne_zero {T : Time} (hT : T ≠ 0) (m : ℕ) : coreMesh T m ≠ 0 :=
  div_ne_zero hT (by positivity)

theorem eventually_coreGridSurvives_iff_closed {n : ℕ} {C : Set (Ambient n)}
    (hC : IsClosed C) {T : Time} (hT : 0 < T) (path : Path (Ambient n))
    (hstart : path 0 ∈ C) :
    ∀ᶠ m : ℕ in atTop, coreGridSurvives C (coreMesh T m) (m+1) path ↔
      closedCoreSurvives C T path := by
  classical
  by_cases hfull : closedCoreSurvives C T path
  · refine Eventually.of_forall fun m => ⟨fun _ => hfull, fun _ j => hfull _ ?_⟩
    change ((j.1 + 1 : ℕ) : Time) * coreMesh T m ≤ T
    calc
      _ ≤ (m.succ : Time) * coreMesh T m := by
        have hj : ((j.1 + 1 : ℕ) : Time) ≤ (m.succ : Time) :=
          Nat.cast_le.mpr (Nat.succ_le_of_lt j.isLt)
        exact mul_le_mul_of_nonneg_right hj (show (0 : Time) ≤ coreMesh T m from zero_le)
      _ = _ := coreMesh_terminal T m
  · unfold closedCoreSurvives at hfull
    push Not at hfull
    obtain ⟨r, hrT, hrC⟩ := hfull
    have hr0 : 0 < r := pos_iff_ne_zero.mpr (fun h => hrC (h.symm ▸ hstart))
    let k (m : ℕ) := Nat.ceil ((r : ℝ) / coreMesh T m)
    have hmpos (m : ℕ) : 0 < coreMesh T m :=
      pos_iff_ne_zero.mpr (coreMesh_ne_zero hT.ne' m)
    have hk1 (m : ℕ) : 0 < k m := by
      have h := Nat.le_ceil ((r : ℝ) / coreMesh T m)
      have hp : 0 < (r : ℝ) / coreMesh T m := div_pos hr0 (hmpos m)
      exact_mod_cast hp.trans_le h
    have hkT (m : ℕ) : k m ≤ m+1 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (show 0 < (coreMesh T m : ℝ) from hmpos m)).2
      have hle : (r : ℝ) ≤ (T : ℝ) := hrT
      rw [show ((m + 1 : ℕ) : ℝ) * (coreMesh T m : ℝ) = (T : ℝ) by
        exact_mod_cast coreMesh_terminal T m]
      exact hle
    have hnear : Tendsto (fun m : ℕ => (k m : Time) * coreMesh T m) atTop (𝓝 r) := by
      apply NNReal.tendsto_coe.mp
      convert ceilGrid_mesh_tendsto (r := (r : ℝ)) (T := (T : ℝ)) r.coe_nonneg hT using 2
      simp only [ceilGrid_eq_mul_ceil, coreMesh, k, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add,
        NNReal.coe_natCast, NNReal.coe_one, mul_comm]
    have hout := (path.continuous.tendsto r).comp hnear
    have hout' := hout.eventually (hC.isOpen_compl.mem_nhds hrC)
    refine hout'.mono fun m hm => ?_
    constructor
    · intro hg
      let j : Fin (m+1) := ⟨k m-1, by have := hk1 m; have := hkT m; omega⟩
      have hj : j.1 + 1 = k m := by dsimp [j]; have := hk1 m; omega
      change path ((k m : Time) * coreMesh T m) ∉ C at hm
      exact False.elim (hm (by simpa only [hj] using hg j))
    · intro h
      exact False.elim (hrC (h r hrT))

theorem measurableSet_coreGridSurvives {n : ℕ} {C : Set (Ambient n)}
    (hC : MeasurableSet C) (t : Time) (m : ℕ) :
    MeasurableSet {path : Path (Ambient n) | coreGridSurvives C t m path} := by
  have he : {path : Path (Ambient n) | coreGridSurvives C t m path} =
      ⋂ j : Fin m, {path : Path (Ambient n) |
        path (((j.1 + 1 : ℕ) : Time) * t) ∈ C} := by
    ext path
    simp only [coreGridSurvives, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact MeasurableSet.iInter fun j => ContinuousMap.measurable_eval _ hC

theorem isClosed_set_closedCoreSurvives {n : ℕ} {C : Set (Ambient n)}
    (hC : IsClosed C) (T : Time) :
    IsClosed {path : Path (Ambient n) | closedCoreSurvives C T path} := by
  have he : {path : Path (Ambient n) | closedCoreSurvives C T path} =
      ⋂ r : Iic T, (fun path : Path (Ambient n) => path r.1) ⁻¹' C := by
    ext path
    simp only [mem_ofPred_eq, closedCoreSurvives, mem_iInter, mem_preimage, Subtype.forall]
  rw [he]
  exact isClosed_iInter fun _ => hC.preimage (continuous_eval_const _)

theorem measurable_joint_assemblePaths {n : ℕ} :
    Measurable (fun q : Ambient n × ScalarPaths n => assemblePaths q.1 q.2) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  change Measurable (fun q : Ambient n × ScalarPaths n =>
    q.1 + WithLp.toLp 2 (fun i => q.2 i t))
  exact measurable_fst.add ((PiLp.continuous_toLp 2 _).measurable.comp <|
    .of_eval fun i => (ContinuousMap.measurable_eval t).comp
      ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_lintegral_euclideanWiener {n : ℕ}
    {F : Path (Ambient n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x : Ambient n => ∫⁻ path, F path ∂euclideanWiener n x) := by
  have h : (fun x : Ambient n => ∫⁻ path, F path ∂euclideanWiener n x) =
      fun x => ∫⁻ paths, F (assemblePaths x paths) ∂coordinateWiener n := by
    funext x
    rw [euclideanWiener_eq_map, lintegral_map hF (measurable_assemblePaths x)]
  rw [h]
  exact (hF.comp measurable_joint_assemblePaths).lintegral_prod_right'

open Classical in
theorem tendsto_lintegral_coreGrid_to_closed {n : ℕ} {C : Set (Ambient n)}
    (hC : IsClosed C) {T : Time} (hT : 0 < T) {x : Ambient n} (hx : x ∈ C)
    {f : Ambient n → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hb : ∀ x, f x ≤ M) :
    Tendsto (fun m : ℕ => ∫⁻ path : Path (Ambient n),
      (if coreGridSurvives C (coreMesh T m) (m+1) path then f (path T) else 0)
        ∂euclideanWiener n x) atTop
      (𝓝 (∫⁻ path : Path (Ambient n),
        (if closedCoreSurvives C T path then f (path T) else 0)
          ∂euclideanWiener n x)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => M)
  · intro m
    exact Measurable.ite (measurableSet_coreGridSurvives hC.measurableSet _ _)
      (hf.comp (ContinuousMap.measurable_eval T)) measurable_const
  · intro m
    exact Eventually.of_forall fun path => by
      by_cases hp : coreGridSurvives C (coreMesh T m) (m+1) path <;> simp [hp, hb]
  · simpa
  · filter_upwards [euclideanWiener_ae_start x] with path hp
    refine tendsto_const_nhds.congr' ((eventually_coreGridSurvives_iff_closed hC hT path
      (hp.symm ▸ hx)).mono fun m hm => ?_)
    simp only [hm]

open Classical in
/-- Reciprocity for genuinely continuous survival in a closed bounded core. -/
theorem lintegral_wiener_closedCore_endpoint_symm {n : ℕ} {C : Set (Ambient n)}
    (hC : IsClosed C) (hCb : Bornology.IsBounded C) {T : Time} (hT : 0 < T)
    {f g : Ambient n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1) :
    (∫⁻ x in C, f x * (∫⁻ path : Path (Ambient n),
      (if closedCoreSurvives C T path then g (path T) else 0) ∂euclideanWiener n x)) =
    ∫⁻ x in C, g x * (∫⁻ path : Path (Ambient n),
      (if closedCoreSurvives C T path then f (path T) else 0) ∂euclideanWiener n x) := by
  let A (f : Ambient n → ℝ≥0∞) (m : ℕ) (path : Path (Ambient n)) :=
    if coreGridSurvives C (coreMesh T m) (m+1) path then f (path T) else 0
  let B (f : Ambient n → ℝ≥0∞) (path : Path (Ambient n)) :=
    if closedCoreSurvives C T path then f (path T) else 0
  have hAm {f : Ambient n → ℝ≥0∞} (hfm : Measurable f) (m : ℕ) : Measurable (A f m) :=
    Measurable.ite (measurableSet_coreGridSurvives hC.measurableSet _ _)
      (hfm.comp (ContinuousMap.measurable_eval T)) measurable_const
  have hlimit {u v : Ambient n → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
      (hu1 : ∀ x, u x ≤ 1) (hv1 : ∀ x, v x ≤ 1) :
      Tendsto (fun m : ℕ => ∫⁻ x in C, u x * (∫⁻ path, A v m path ∂euclideanWiener n x))
        atTop (𝓝 (∫⁻ x in C, u x * (∫⁻ path, B v path ∂euclideanWiener n x))) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · intro m
      exact hu.mul (measurable_lintegral_euclideanWiener (hAm hv m))
    · intro m
      refine Eventually.of_forall fun x => ?_
      have hA1 : (∫⁻ path, A v m path ∂euclideanWiener n x) ≤ 1 := by
        calc
          _ ≤ ∫⁻ _ : Path (Ambient n), (1 : ℝ≥0∞) ∂euclideanWiener n x := by
            apply lintegral_mono
            intro path
            by_cases hp : coreGridSurvives C (coreMesh T m) (m+1) path <;> simp [A, hp, hv1]
          _ = 1 := by simp
      exact (mul_le_mul' (hu1 x) hA1).trans_eq (one_mul 1)
    · rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact ((measure_mono subset_closure).trans_lt hCb.isCompact_closure.measure_lt_top).ne
    · filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
      exact ENNReal.Tendsto.const_mul
        (tendsto_lintegral_coreGrid_to_closed hC hT hx hv ENNReal.one_ne_top hv1)
        (Or.inr ((hu1 x).trans_lt ENNReal.one_lt_top).ne)
  refine tendsto_nhds_unique (hlimit hf hg hf1 hg1) ((hlimit hg hf hg1 hf1).congr' ?_)
  refine Eventually.of_forall fun m => ?_
  have hm := lintegral_wiener_coreGrid_endpoint_symm hC.measurableSet (coreMesh_ne_zero hT.ne' m)
    (m+1) hf hg
  have he : ((m + 1 : ℕ) : Time) * coreMesh T m = T := coreMesh_terminal T m
  rw [he] at hm
  refine Eq.trans ?_ hm.symm
  exact lintegral_congr fun x => mul_comm _ _

end Codimension
