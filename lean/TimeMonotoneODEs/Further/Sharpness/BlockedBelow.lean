/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Peano
public import TimeMonotoneODEs.Further.Sharpness.Field
public import TimeMonotoneODEs.Further.Sharpness.Profile
public import TimeMonotoneODEs.Further.Starts

/-!
# Two solutions from a start that is not blocked below

If the start `(τ, ξ)` is not blocked below, then below each line going down from it, `f ≤ 0` near
the start. So `f ≤ 0` around some path that leaves the start downward with slope `0`, and some
time-monotone field with the zero path of `f` has this path as a solution. Another solution stays
at or above `ξ` (`exists_two_solutions_of_not_blocked_below`).

The path is `ξ - Y (t - τ)`, where `Y u = ∫₀ᵘ e` and `e` is a profile (`Sharpness/Profile.lean`)
that vanishes only at `0` and grows slowly enough. At depth `y = ξ - x` below the start, the
path passes at the time `τ + Y⁻¹ y`, and `f ≤ 0` until `τ + 2 Y⁻¹ y`. The field on `{f ≤ 0}` is
`-e ((2 Y⁻¹ y - (t - τ)⁺)⁺)`: on the path it is `-e (t - τ)`, the slope of the path; it is
non-decreasing in time; and it is back at `0` by the time `τ + 2 Y⁻¹ y`.
-/

@[expose] public section

open Set Filter Topology Function Metric

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- If the start is not blocked below, some increasing `Y`, whose derivative `e` vanishes only at
`0`, has `f ≤ 0` at depth `Y v` until the time `τ + 2 v`, at every small depth. -/
theorem exists_descent (hf : TimeMonotone f)
    (h : ¬ ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s)) :
    ∃ (e : ℝ → ℝ) (Y : ℝ ≃o ℝ) (d : ℝ), Continuous e ∧ e 0 = 0 ∧ (∀ u, 0 ≤ e u) ∧
      (∀ u, e u ≤ 2) ∧ MonotoneOn e (Ici 0) ∧ Y 0 = 0 ∧ (∀ u, HasDerivAt Y (e u) u) ∧
        (∀ u ≥ 0, Y u ≤ 2 * u) ∧ 0 < d ∧ ∀ v > 0, Y v < d → f (τ + 2 * v) (ξ - Y v) ≤ 0 := by
  push Not at h
  -- below the line of slope `2ⁿ⁺²`, `f ≤ 0` to the depth `r n`
  have h' : ∀ n : ℕ, ∃ r > 0, ∀ y ∈ Ioo 0 r, f (τ + 2 ^ (n + 2) * y) (ξ - y) ≤ 0 := fun n ↦ by
    obtain ⟨r, hr, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mp (h (2 ^ (n + 2)) (by positivity))
    exact ⟨r, hr, fun y hy ↦ hsub hy⟩
  choose r hr hrf using h'
  -- the radii of the profile `e`
  set δ : ℕ → ℝ := fun n ↦ min ((1 / 2) ^ n) (r (n + 1) / 4)
  have hδ : ∀ n, 0 < δ n := fun n ↦ lt_min (by positivity) (by linarith [hr (n + 1)])
  set e : ℝ → ℝ := profile {0} δ
  have hdist : ∀ u : ℝ, infDist u {0} = |u| := fun u ↦ by simp
  have he : Continuous e := continuous_profile hδ
  have he0 : ∀ u, 0 ≤ e u := profile_nonneg hδ
  have hepos : ∀ u ≠ 0, 0 < e u := fun u hu ↦
    profile_pos hδ isClosed_singleton (singleton_nonempty 0) (by simpa using hu)
  have hemono : ∀ u v, |u| ≤ |v| → e u ≤ e v := fun u v huv ↦
    profile_le_profile hδ (by rwa [hdist, hdist])
  have hii : ∀ a b, IntervalIntegrable e MeasureTheory.volume a b := fun a b ↦
    he.intervalIntegrable a b
  -- `Y`, the integral of `e`
  set Y : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, e s
  have hY : ∀ u, HasDerivAt Y (e u) u := fun u ↦ (he.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hYsub : ∀ u v, Y v - Y u = ∫ s in u..v, e s := fun u v ↦
    intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)
  have hY0 : Y 0 = 0 := intervalIntegral.integral_same
  have hYup : ∀ u ≥ 0, Y u ≤ 2 * u := fun u hu ↦ by
    calc Y u ≤ ∫ _ in (0 : ℝ)..u, (2 : ℝ) := intervalIntegral.integral_mono_on hu (hii _ _)
          intervalIntegrable_const fun s _ ↦ profile_le_two hδ s
      _ = 2 * u := by simp [mul_comm]
  -- a bound from below: over `[u, v]` with `0 ≤ u`, `Y` grows by at least `(v - u) e u`
  have hYlow : ∀ u v, 0 ≤ u → u ≤ v → (v - u) * e u ≤ Y v - Y u := fun u v hu huv ↦ by
    rw [hYsub]
    calc (v - u) * e u = ∫ _ in u..v, e u := by simp
      _ ≤ ∫ s in u..v, e s := intervalIntegral.integral_mono_on huv
          intervalIntegrable_const (hii _ _) fun s hs ↦
            hemono _ _ (by rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans hs.1)]; exact hs.1)
  have hYstrict : StrictMono Y := fun u v huv ↦ by
    rw [← sub_pos, hYsub]
    refine intervalIntegral.integral_pos huv he.continuousOn (fun s _ ↦ he0 s) ?_
    rcases eq_or_ne u 0 with hu | hu
    · exact ⟨v, ⟨huv.le, le_rfl⟩, hepos v (by linarith)⟩
    · exact ⟨u, ⟨le_rfl, huv.le⟩, hepos u hu⟩
  have hYsurj : Surjective Y := by
    have htop : Tendsto Y atTop atTop := by
      refine tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun u hu ↦ ?_)
        ((tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_mul_const (hepos 1 one_ne_zero))
      have h1 := hYlow 1 u zero_le_one hu
      have h2 := hYlow 0 1 le_rfl zero_le_one
      rw [hY0] at h2
      simp only [id]
      linarith [he0 0]
    have hodd : ∀ u, Y (-u) = -Y u := fun u ↦ by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := u) e
      rw [neg_zero] at this
      simp only [Y]
      rw [intervalIntegral.integral_symm, ← this]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦
        le_antisymm (hemono _ _ (abs_neg s).le) (hemono _ _ (abs_neg s).ge)
    refine Continuous.surjective (continuous_iff_continuousAt.mpr fun u ↦ (hY u).continuousAt)
      htop ?_
    have : Y = fun u ↦ -Y (-u) := funext fun u ↦ by rw [hodd, neg_neg]
    rw [this]
    exact tendsto_neg_atTop_atBot.comp (htop.comp tendsto_neg_atBot_atTop)
  refine ⟨e, hYstrict.orderIsoOfSurjective Y hYsurj, δ 0, he, profile_eq_zero rfl, he0,
    profile_le_two hδ, fun u hu v _ huv ↦ hemono u v (abs_le_abs_of_nonneg hu huv), hY0, hY,
    hYup, hδ 0, fun v hv hvd ↦ ?_⟩
  change Y v < δ 0 at hvd
  change f (τ + 2 * v) (ξ - Y v) ≤ 0
  -- the first `n` with `δ n ≤ v / 2`; then `Y v ≥ (v / 2) 2⁻ⁿ`
  have hex : ∃ n, δ n ≤ v / 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hv) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, (min_le_left _ _).trans hn.le⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, δ n ≤ v / 2 ∧ ∀ k < n, ¬ δ k ≤ v / 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  have hlow : v / 2 * (1 / 2) ^ n ≤ Y v := by
    have h1 := hYlow (v / 2) v (by positivity) (by linarith)
    have h2 : (1 / 2) ^ n ≤ e (v / 2) :=
      pow_le_profile hδ (by rwa [hdist, abs_of_pos (half_pos hv)])
    have h3 : 0 ≤ Y (v / 2) := hY0 ▸ hYstrict.monotone (half_pos hv).le
    calc v / 2 * (1 / 2) ^ n ≤ v / 2 * e (v / 2) := by gcongr
      _ ≤ Y v := by linarith
  cases n with
  | zero => rw [pow_zero, mul_one] at hlow; linarith
  | succ m =>
    -- the depth `Y v ≤ 2 v` is below `r (m + 1)`, and the line of slope `2ᵐ⁺³` is past `2 v` there
    have h1 : v / 2 < r (m + 1) / 4 :=
      (not_le.mp (hmin m m.lt_succ_self)).trans_le (min_le_right _ _)
    have hYv : 0 < Y v := hY0 ▸ hYstrict hv
    refine (hf.mono _ ?_).trans (hrf (m + 1) (Y v) ⟨hYv, by linarith [hYup v hv.le]⟩)
    have h2 : (2 : ℝ) ^ (m + 1 + 2) * (v / 2 * (1 / 2) ^ (m + 1)) = 2 * v := by
      rw [pow_add, one_div_pow]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1 + 2))
    linarith

/-- If the start is not blocked below, some time-monotone field with the zero path of `f` has two
solutions from it: one falls below `ξ` at once, and one stays at or above `ξ`. -/
theorem exists_two_solutions_of_not_blocked_below (hf : TimeMonotone f)
    (h : ¬ ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s)) :
    ∃ g : ℝ → ℝ → ℝ, TimeMonotone g ∧ zeroPath g = zeroPath f ∧
      ∃ T > τ, ∃ φ₁ φ₂ : ℝ → ℝ, IsSolution g τ ξ T φ₁ ∧ IsSolution g τ ξ T φ₂ ∧
        ∀ t ∈ Ioo τ T, φ₁ t < ξ ∧ ξ ≤ φ₂ t := by
  have hstart : f τ ξ ≤ 0 := not_lt.mp fun hpos ↦
    h (BlockedBelowAbove.of_pos hf hpos).blocked_below
  obtain ⟨e, Y, d, he, he00, he0, he2, hemono, hY0, hY, hYup, hd, hdeep⟩ := exists_descent hf h
  have hYs0 : Y.symm 0 = 0 := by rw [Y.symm_apply_eq, hY0]
  -- the time left at `(t, x)`: until `τ + 2 Y⁻¹ (ξ - x)`, and none below the depth `d`
  set left : ℝ → ℝ → ℝ := fun t x ↦
    max 0 (min (2 * Y.symm (ξ - x)) (d - (ξ - x)) - max 0 (t - τ))
  have hleft : ∀ t x, 0 < left t x → f t x ≤ 0 := fun t x hpos ↦ by
    have h1 := (lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)
    have h2 := le_max_left 0 (t - τ)
    have h3 := le_max_right 0 (t - τ)
    have h4 := min_le_left (2 * Y.symm (ξ - x)) (d - (ξ - x))
    have h5 := min_le_right (2 * Y.symm (ξ - x)) (d - (ξ - x))
    have := hdeep (Y.symm (ξ - x)) (by linarith) (by rw [Y.apply_symm_apply]; linarith)
    rw [Y.apply_symm_apply, sub_sub_cancel] at this
    exact (hf.mono x (by linarith)).trans this
  set g : ℝ → ℝ → ℝ := fun t x ↦ distNonpos f t x - e (left t x)
  have hg : TimeMonotone g := by
    refine ⟨continuous_distNonpos.sub (he.comp ?_), fun s t hst x ↦
      sub_le_sub (monotone_distNonpos hf ⟨τ, ξ, hstart⟩ hst x)
        (hemono (le_max_left _ _) (le_max_left _ _) (by simp only [left]; gcongr))⟩
    have := Y.symm.continuous
    fun_prop
  have hgf : ∀ t x, g t x ≤ 0 ↔ f t x ≤ 0 := fun t x ↦ by
    refine ⟨fun hle ↦ not_lt.mp fun hpos ↦ ?_, fun hle ↦ ?_⟩
    · have h0 : left t x = 0 := le_antisymm (not_lt.mp fun h ↦ (hleft t x h).not_gt hpos)
        (le_max_left _ _)
      have := distNonpos_pos hf ⟨τ, ξ, hstart⟩ hpos
      simp only [g, h0, he00] at hle
      linarith
    · simp only [g, distNonpos_eq_zero hle]
      linarith [he0 (left t x)]
  have hgL : ∀ t ∈ Icc τ (τ + d / 4), ∀ x, |g t x| ≤ 3 := fun t _ x ↦ by
    rw [abs_le]
    constructor <;> linarith [distNonpos_nonneg (f := f) t x, distNonpos_le_one (f := f) t x,
      he0 (left t x), he2 (left t x)]
  obtain ⟨φ₂, h₂0, h₂, hge⟩ := exists_solution_ge_const hg.continuous
    (show τ ≤ τ + d / 4 by linarith) hgL (le_refl ξ) fun t _ ↦ by
      have h0 : left t ξ = 0 := by
        simp only [left, sub_self, hYs0, mul_zero, sub_zero, min_eq_left hd.le]
        exact max_eq_left (by linarith [le_max_left 0 (t - τ)])
      simpa only [g, h0, he00, sub_zero] using distNonpos_nonneg (f := f) t ξ
  refine ⟨g, hg, zeroPath_congr hgf, τ + d / 4, by linarith, fun t ↦ ξ - Y (t - τ), φ₂,
    ⟨by simp [hY0], fun t ht ↦ ?_⟩,
    ⟨h₂0, fun t ht ↦ (h₂ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩,
    fun t ht ↦ ⟨?_, hge t (Ioo_subset_Icc_self ht)⟩⟩
  · -- on the path the time left is `t - τ`, so the field is the slope of the path
    have hu : 0 ≤ t - τ := by linarith [ht.1]
    have hl : left t (ξ - Y (t - τ)) = t - τ := by
      simp only [left, sub_sub_cancel, Y.symm_apply_apply, max_eq_right hu]
      rw [min_eq_left (by linarith [hYup _ hu, ht.2]), max_eq_right (by linarith)]
      ring
    have hneg : f t (ξ - Y (t - τ)) ≤ 0 := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · simpa [← h, hY0] using hstart
      · exact hleft _ _ (by rw [hl]; linarith)
    have hgt : g t (ξ - Y (t - τ)) = -e (t - τ) := by
      simp only [g, hl, distNonpos_eq_zero hneg, zero_sub]
    rw [hgt]
    exact (((hY (t - τ)).comp_sub_const t τ).const_sub ξ).hasDerivWithinAt
  · have := Y.strictMono (show 0 < t - τ by linarith [ht.1])
    rw [hY0] at this
    linarith

end TimeMonotoneODEs
