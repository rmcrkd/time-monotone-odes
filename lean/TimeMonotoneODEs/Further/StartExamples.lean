/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.Examples
public import TimeMonotoneODEs.Further.ParabolaTest
public import TimeMonotoneODEs.Further.Starts
public import TimeMonotoneODEs.Further.ZeroPathExamples

/-!
# The classes of starts are different

Five classes of starts, each contained in the next: those where the field is positive, those where
a solution arrives from below, those with `f τ · > 0` at almost every level just below `ξ`, those
with (P), and the viable ones. Each theorem below gives a start in one class that is not in the one
before. All fields are strictly increasing in time, so they satisfy (Z).

## Main statements

* `BlockedBelowAbove.viable`: (P) holds only at viable starts, where the field is positive, or on
  the boundary of `{f ≤ 0}`.
* `exists_arrives_not_pos`, `exists_positiveBelowStart_not_arrives`,
  `exists_blockedBelowAbove_not_positiveBelowStart`, `exists_viable_not_blockedBelowAbove`: the
  classes are different.
* `exists_not_uniqueFrom_of_not_blocked_above`: (Z) at every level, with blocked below, is not
  enough at a start that is not blocked above.
* `uniqueFrom_id`: (P) is not necessary for a given field: `x` fails it at `(0, 0)`.

## References

* `maths/c-other-starts.md`
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- A start with (P) is viable: the field is positive there, or the start is on the boundary of
`{f ≤ 0}`. -/
theorem BlockedBelowAbove.viable (hP : BlockedBelowAbove f τ ξ) :
    0 < f τ ξ ∨ (τ, ξ) ∈ frontier {p : ℝ × ℝ | f p.1 p.2 ≤ 0} := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (not_lt.mp h), ?_⟩
  obtain ⟨c, -, hfreq⟩ := hP.blocked_below
  have hline : Tendsto (fun s : ℝ ↦ ((τ + c * s, ξ - s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (τ, ξ)) := by
    have : Continuous fun s : ℝ ↦ ((τ + c * s, ξ - s) : ℝ × ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_iff_frequently.mpr
    (hline.frequently (hfreq.mono fun s hs ↦ (not_le.mpr hs : ¬ f (τ + c * s) (ξ - s) ≤ 0)))

/-- For the field `t + 3 √(-x)`, the solution `-t²` arrives at `(0, 0)`, where the field is
zero. -/
theorem exists_arrives_not_pos : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧ StrictInTime f ∧
    ArrivesFromBelow f 0 0 ∧ f 0 0 = 0 := by
  have hc : Continuous (uncurry fun t x : ℝ ↦ t + 3 * √(-x)) := by unfold uncurry; fun_prop
  refine ⟨fun t x ↦ t + 3 * √(-x), ⟨hc, fun s t hst x ↦ by simpa using hst⟩,
    fun x s t hst ↦ by simpa using hst, ?_, by simp⟩
  refine (arrivesFromBelow_iff hc).mpr ⟨-1, by norm_num, fun t ↦ -t ^ 2, by norm_num, by norm_num,
    fun t ht ↦ ?_⟩
  have hroot : √(- -t ^ 2) = -t := by
    rw [neg_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos ht.2]
  simp only [hroot]
  convert! (hasDerivAt_pow 2 t).neg.hasDerivWithinAt (s := Icc (-1) 0) using 1
  norm_num
  ring

/-- For the field `t - x`, no solution arrives at `(0, 0)` from below, although `f 0 · > 0` at the
levels below `0`. -/
theorem exists_positiveBelowStart_not_arrives : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    StrictInTime f ∧ PositiveBelowStart f 0 0 ∧ ¬ ArrivesFromBelow f 0 0 := by
  have hf : TimeMonotone fun t x : ℝ ↦ t - x :=
    ⟨by unfold uncurry; fun_prop, fun s t hst x ↦ by simpa using hst⟩
  refine ⟨_, hf, fun x s t hst ↦ by simpa using hst,
    .of_forall (eventually_mem_nhdsWithin.mono fun x hx ↦ by simpa using hx), ?_⟩
  refine not_arrivesFromBelow_of_le_parabola (a := 1) (δ := 1) (C := 1) hf one_pos one_pos
    (by norm_num) fun x hx t _ ↦ ?_
  have : -x ≤ √(0 - x) := by
    rw [zero_sub]
    exact Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
  linarith

/-- For the field `t + x sin (1 / x)` at `x < 0`, and `t` at `x ≥ 0`, (P) holds at `(0, 0)`, but
`f 0 · < 0` on intervals of levels arbitrarily close below `0`. -/
theorem exists_blockedBelowAbove_not_positiveBelowStart : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    StrictInTime f ∧ BlockedBelowAbove f 0 0 ∧ ¬ PositiveBelowStart f 0 0 := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun x ↦ min x 0 * Real.sin x⁻¹ := ⟨_, rfl⟩
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : h 0 = 0 := by simp [hh]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun x ↦ |x|) (fun x ↦ ?_)
        (by simpa using (continuous_abs (G := ℝ)).tendsto 0)
      rw [hh, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h₁ : |min x 0| ≤ |x| := by
        rcases le_total x 0 with h | h
        · rw [min_eq_left h]
        · simp [min_eq_right h]
      exact (mul_le_mul h₁ (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)).trans_eq
        (mul_one _)
    · rw [hh]
      fun_prop (disch := assumption)
  have hf : TimeMonotone fun t x ↦ t + h x :=
    ⟨continuous_fst.add (hcont.comp continuous_snd), fun s t hst x ↦ by simpa using hst⟩
  -- at the level `-1 / u`, the field at the time `0` is `sin u / u`
  have hval {u : ℝ} (hu : 0 < u) : h (-u⁻¹) = Real.sin u / u := by
    simp only [hh]
    rw [min_eq_left (by simpa using hu.le), inv_neg, inv_inv, Real.sin_neg]
    ring
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine ⟨_, hf, fun x s t hst ↦ by simpa using hst, ⟨⟨0, le_rfl, ?_⟩, fun h₀ ↦ ?_⟩, fun hpos ↦ ?_⟩
  · -- `sin u = 1` at `u = π / 2 + 2 n π`
    have hu : Tendsto (fun n : ℕ ↦ (Real.pi / 2 + n * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left _ _ hlim)
    refine hu.frequently (Frequently.of_forall fun n ↦ ?_)
    have hn : 0 < Real.pi / 2 + n * (2 * Real.pi) := by positivity
    simp only [zero_mul, zero_add, zero_sub]
    rw [hval hn, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    positivity
  · obtain ⟨t, h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.mp h₀
    have := (le_zeroPath_iff hf).mp h₂.le
    simp only [hh, min_self, zero_mul, add_zero] at this
    exact absurd (EReal.coe_lt_coe_iff.mp h₁) this.not_gt
  · -- `sin u = -1` at `u = - π / 2 + 2 n π`
    obtain ⟨δ, hδ, hae⟩ := positiveBelowStart_iff.mp hpos
    have hu : Tendsto (fun n : ℕ ↦ (-(Real.pi / 2) + n * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left _ _ hlim)
    obtain ⟨n, hnδ, hn⟩ := ((hu.eventually (Ioo_mem_nhdsGT hδ)).and
      ((tendsto_atTop_add_const_left _ (-(Real.pi / 2)) hlim).eventually_gt_atTop 0)).exists
    have hneg : h (-(-(Real.pi / 2) + n * (2 * Real.pi))⁻¹) < 0 := by
      rw [hval hn, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
      exact div_neg_of_neg_of_pos (by norm_num) hn
    -- the field is negative on an open set there
    have hopen : IsOpen (Ioo (0 - δ) 0 ∩ {x | h x < 0}) :=
      isOpen_Ioo.inter (isOpen_lt hcont continuous_const)
    refine (hopen.measure_pos volume ⟨_, ⟨by linarith [hnδ.2], by linarith [hnδ.1]⟩, hneg⟩).ne' ?_
    refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp hae)
    exact fun hx' : x ∈ Ioo (0 - δ) 0 → 0 < 0 + h x ↦ by linarith [hx' hx.1, mem_ofPred_eq ▸ hx.2]

/-- In the motivating example with zero initial variance, the start is on the zero path, so it is
viable, but for some path `w` (P) fails there. -/
theorem exists_viable_not_blockedBelowAbove : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧ StrictInTime f ∧
    (0, 0) ∈ frontier {p : ℝ × ℝ | f p.1 p.2 ≤ 0} ∧ ¬ BlockedBelowAbove f 0 0 := by
  obtain ⟨w, hw, hw0, hnot⟩ := not_uniqueFrom_pathField one_pos one_pos one_pos
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ 1 * (1 * t - x) + 1 * w x := ⟨_, rfl⟩
  have hfm : TimeMonotone f := hf ▸ ⟨by unfold uncurry; fun_prop, fun s t hst x ↦ by
    simpa using hst⟩
  have hfs : StrictInTime f := fun x s t hst ↦ by simpa [hf] using hst
  rw [← hf] at hnot
  refine ⟨f, hfm, hfs, ?_, fun hP ↦ hnot fun T₁ T₂ φ₁ φ₂ h₁ h₂ ↦
    (uniqueness_of_blocked hfm hP (fun x _ _ ↦ hfs.eq_essLimsup hfm x) h₁ h₂).1⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (by simp [hf, hw0]), mem_closure_iff_frequently.mpr ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine hlim.frequently (Eventually.frequently (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_))
  simpa [hf, hw0] using ht

/-- Without blocked above: let `V` be the union of the intervals `(-2 q, -q)`, for
`q = 4⁻¹, 4⁻², …`. The field `√(dist x V) + (t - 1)⁺` satisfies (Z), and the start `(0, 0)` is
blocked below, through the gaps of `V`. But both `0` and `t² / 4` are solutions. -/
theorem exists_not_uniqueFrom_of_not_blocked_above : ∃ f : ℝ → ℝ → ℝ, TimeMonotone f ∧
    (∀ x, zeroPath f x = essLimsup (zeroPath f) x) ∧
      (∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (0 + c * s) (0 - s)) ∧ ¬ UniqueFrom f 0 0 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ n, q n = (1 / 4) ^ (n + 1) := ⟨_, fun _ ↦ rfl⟩
  have hq₀ (n : ℕ) : 0 < q n := by rw [hq]; positivity
  have hqs (n : ℕ) : q (n + 1) = q n / 4 := by rw [hq, hq]; ring
  have hanti : Antitone q := antitone_nat_of_succ_le fun n ↦ by linarith [hqs n, hq₀ n]
  have hlim : Tendsto q atTop (𝓝 0) := by
    simp_rw [funext hq]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨V, hV⟩ : ∃ V, V = ⋃ n, Ioo (-(2 * q n)) (-q n) := ⟨_, rfl⟩
  have hVo : IsOpen V := hV ▸ isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hmem (n : ℕ) : -(3 / 2 * q n) ∈ V :=
    hV ▸ mem_iUnion.mpr ⟨n, by linarith [hq₀ n], by linarith [hq₀ n]⟩
  have hne : V.Nonempty := ⟨_, hmem 0⟩
  have hneg {v : ℝ} (hv : v ∈ V) : v < 0 := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hV ▸ hv)
    linarith [hn.2, hq₀ n]
  -- at the levels `x ≥ 0`, the distance to `V` is `x`
  have hdist {x : ℝ} (hx : 0 ≤ x) : Metric.infDist x V = x := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n ↦ x + 3 / 2 * q n)
      (by simpa using tendsto_const_nhds.add (hlim.const_mul (3 / 2))) fun n ↦ ?_)
      ((Metric.le_infDist hne).mpr fun v hv ↦ ?_)
    · refine (Metric.infDist_le_dist_of_mem (hmem n)).trans_eq ?_
      rw [Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by linarith [hq₀ n])]
    · rw [Real.dist_eq]
      exact (by linarith [hneg hv] : x ≤ x - v).trans (le_abs_self _)
  have hg : Continuous fun x ↦ √(Metric.infDist x V) := (Metric.continuous_infDist_pt V).sqrt
  have hh : Continuous fun t : ℝ ↦ max (t - 1) 0 := by fun_prop
  have hm : Monotone fun t : ℝ ↦ max (t - 1) 0 := fun s t hst ↦
    max_le_max_right 0 (by linarith)
  refine ⟨fun t x ↦ √(Metric.infDist x V) + max (t - 1) 0, timeMonotone_add hg hh hm, ?_, ?_, ?_⟩
  · refine (add_eq_essLimsup_iff hg hh hm (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ le_max_right _ _)
      (c := 1) (by simp)).mpr fun x hx U hU h₀ ↦ ?_
    have hz {y : ℝ} : √(Metric.infDist y V) = 0 ↔ y ∈ closure V := by
      rw [Real.sqrt_eq_zero Metric.infDist_nonneg, Metric.mem_closure_iff_infDist_zero hne]
    obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hz.mp hx) _ isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hU)
    refine ((isOpen_interior.inter hVo).measure_pos volume ⟨y, hyU, hyV⟩).ne'
      (measure_mono_null ?_ h₀)
    exact fun z hz' ↦ ⟨interior_subset hz'.1, hz.mpr (subset_closure hz'.2)⟩
  · -- the level `-(3 / 4) q n` is in a gap
    refine ⟨0, le_rfl, ?_⟩
    have hs : Tendsto (fun n ↦ 3 / 4 * q n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hlim.const_mul (3 / 4), .of_forall fun n ↦ by
        have := hq₀ n
        exact mem_Ioi.mpr (by positivity)⟩
    refine hs.frequently (Eventually.of_forall fun n ↦ ?_).frequently
    have h₁ : q n / 4 ≤ Metric.infDist (0 - 3 / 4 * q n) V := by
      refine (Metric.le_infDist hne).mpr fun v hv ↦ ?_
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hV ▸ hv)
      rw [Real.dist_eq]
      rcases le_or_gt k n with hkn | hkn
      · exact (by linarith [hk.2, hanti hkn] : _ ≤ 0 - 3 / 4 * q n - v).trans (le_abs_self _)
      · refine (?_ : _ ≤ -(0 - 3 / 4 * q n - v)).trans (neg_le_abs _)
        linarith [hk.1, hanti (Nat.succ_le_of_lt hkn), hqs n]
    have h₂ : 0 < √(Metric.infDist (0 - 3 / 4 * q n) V) :=
      Real.sqrt_pos.mpr ((by linarith [hq₀ n] : 0 < q n / 4).trans_le h₁)
    exact add_pos_of_pos_of_nonneg h₂ (le_max_right _ _)
  · intro h
    have hfield {t x : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hx : 0 ≤ x) :
        √(Metric.infDist x V) + max (t - 1) 0 = √x := by
      rw [hdist hx, max_eq_right (by linarith [ht.2]), add_zero]
    have h₁ : IsSolution (fun t x ↦ √(Metric.infDist x V) + max (t - 1) 0) 0 0 1 fun _ ↦ 0 :=
      ⟨rfl, fun t ht ↦ by
        rw [hfield ht le_rfl, Real.sqrt_zero]
        exact hasDerivWithinAt_const t _ 0⟩
    have h₂ : IsSolution (fun t x ↦ √(Metric.infDist x V) + max (t - 1) 0) 0 0 1
        fun t ↦ t ^ 2 / 4 := by
      refine ⟨by simp, fun t ht ↦ ?_⟩
      rw [hfield ht (by positivity), show t ^ 2 / 4 = (t / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith [ht.1])]
      convert! ((hasDerivAt_pow 2 t).div_const 4).hasDerivWithinAt using 1
      norm_num
      ring
    have := h h₁ h₂ (show (1 / 2 : ℝ) ∈ Ico 0 (min 1 1) by norm_num)
    norm_num at this

/-- (P) is not necessary for a given field: at `(0, 0)`, the field `x` is not blocked below, but its
solutions are unique. -/
theorem uniqueFrom_id : ¬ BlockedBelowAbove (fun _ x ↦ x) 0 0 ∧
    UniqueFrom (fun _ x ↦ x) 0 0 := by
  refine ⟨fun h ↦ ?_, uniqueFrom_of_lipschitz (K := 1) (fun _ ↦ LipschitzWith.id) 0 0⟩
  obtain ⟨c, -, hc⟩ := h.blocked_below
  obtain ⟨s, hs, hs₀⟩ := (hc.and_eventually eventually_mem_nhdsWithin).exists
  linarith [mem_Ioi.mp hs₀]

end TimeMonotoneODEs
