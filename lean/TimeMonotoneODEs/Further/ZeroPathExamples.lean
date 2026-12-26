/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Further.EssLimsup
public import TimeMonotoneODEs.Uniqueness

/-!
# Examples for (Z)

How (Z) holds and fails, and what follows for the solutions.

## Main statements

* `add_eq_essLimsup_iff`: for a field `g x + h t`, with `g` and `h` not negative, (Z) says that the
  set `{g = 0}` has positive measure near each of its points.
* `exists_fatCantor`, `fatCantor_uniqueFrom`: a fat Cantor set is such a set, and gives (Z), and
  uniqueness, with a zero path that is continuous from neither side.
* `volume_cantorSet`, `ne_essLimsup_of_null`: the middle-thirds Cantor set is null, and on a null
  set of levels (Z) fails.
* `pause_eq_essLimsup_iff`: the same for a field that pauses at a level, and three cases: a step and
  an oscillation have (Z) (`pause_step`, `pause_oscillation`), and a cusp does not (`pause_cusp`).
* `not_uniqueFrom_of_sqrt`: two solutions where the field vanishes like a square root at a level;
  so in the cusp, at a hair, and for `√|x - 1|` (`not_uniqueFrom_hair`, `not_uniqueFrom_sqrt_abs`).
* `uniqueFrom_abs_sub_one`: (Z) is not necessary for a given field: `|x - 1|` fails it, and is
  Lipschitz.

## References

* `maths/d-examples.md`
* `maths/b-ess-lim-sup.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function Metric

namespace TimeMonotoneODEs

section addField

variable {g h : ℝ → ℝ}

theorem timeMonotone_add (hg : Continuous g) (hh : Continuous h) (hm : Monotone h) :
    TimeMonotone fun t x ↦ g x + h t :=
  ⟨by unfold uncurry; fun_prop, fun _ _ hst x ↦ by simpa using hm hst⟩

/-- For a field `g x + h t` with `g ≥ 0`, and `h ≥ 0` zero up to some time, (Z) holds at every level
exactly when the set `{g = 0}` has positive measure near each of its points. -/
theorem add_eq_essLimsup_iff (hg : Continuous g) (hh : Continuous h) (hm : Monotone h)
    (hg₀ : ∀ x, 0 ≤ g x) (hh₀ : ∀ t, 0 ≤ h t) {c : ℝ} (hc : h c = 0) :
    (∀ x, zeroPath (fun t x ↦ g x + h t) x = essLimsup (zeroPath fun t x ↦ g x + h t) x) ↔
      ∀ x, g x = 0 → ∀ U ∈ 𝓝 x, volume (U ∩ {y | g y = 0}) ≠ 0 := by
  have hf := timeMonotone_add hg hh hm
  have hz (t x : ℝ) : g x + h t ≤ 0 ↔ g x = 0 ∧ h t = 0 := by
    have := hg₀ x
    have := hh₀ t
    exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
  simp only [zeroPath_eq_essLimsup_iff hf, hz]
  constructor
  · intro H x hx U hU h₀
    have hlt : ((c - 1 : ℝ) : EReal) < zeroPath (fun t x ↦ g x + h t) x :=
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt c)).trans_le (le_zeroPath ((hz c x).mpr ⟨hx, hc⟩))
    refine H x _ hlt U hU (measure_mono_null ?_ h₀)
    exact fun y hy ↦ ⟨hy.1, hy.2.1⟩
  · intro H x s hs U hU h₀
    obtain ⟨hx, hs₀⟩ := (hz s x).mp ((le_zeroPath_iff hf).mp hs.le)
    refine H x hx U hU (measure_mono_null ?_ h₀)
    exact fun y hy ↦ ⟨hy.1, hy.2, hs₀⟩

/-- The case `h = 0`, an autonomous field. -/
theorem autonomous_eq_essLimsup_iff (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) :
    (∀ x, zeroPath (fun _ ↦ g) x = essLimsup (zeroPath fun _ ↦ g) x) ↔
      ∀ x, g x = 0 → ∀ U ∈ 𝓝 x, volume (U ∩ {y | g y = 0}) ≠ 0 := by
  simpa using add_eq_essLimsup_iff hg continuous_const monotone_const hg₀ (fun _ ↦ le_rfl)
    (h := fun _ ↦ 0) (c := 0) rfl

end addField

section Cantor

/-- A fat Cantor set: closed, with dense complement, and with positive measure near each of its
points. -/
theorem exists_fatCantor : ∃ C ⊆ Icc (1 : ℝ) 2, IsClosed C ∧ C.Nonempty ∧ Dense Cᶜ ∧
    ∀ x ∈ C, ∀ U ∈ 𝓝 x, volume (U ∩ C) ≠ 0 := by
  -- remove from `[1, 2]` a small open set around the rationals, and then the isolated parts
  obtain ⟨V, hVQ, hV, hVlt⟩ := (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt (μ := volume) 1
    (by rw [(countable_range _).measure_zero]; exact one_pos)
  have hKc : IsClosed (Icc (1 : ℝ) 2 \ V) := isClosed_Icc.sdiff hV
  have hK₀ : volume (Icc (1 : ℝ) 2 \ V) ≠ 0 := fun h₀ ↦ by
    have h₁ : volume (Icc (1 : ℝ) 2) ≤ volume (Icc (1 : ℝ) 2 \ V) + volume V :=
      (measure_mono fun x hx ↦ by by_cases h : x ∈ V <;> simp [h, hx.1, hx.2]).trans
        (measure_union_le _ _)
    rw [h₀, zero_add, Real.volume_Icc] at h₁
    norm_num at h₁
    exact h₁.not_gt hVlt
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = volume.restrict (Icc (1 : ℝ) 2 \ V) := ⟨_, rfl⟩
  have hsub : μ.support ⊆ Icc (1 : ℝ) 2 \ V :=
    Measure.support_subset_of_isClosed hKc (hμ ▸ ae_restrict_mem hKc.measurableSet)
  have hle (S : Set ℝ) : μ S ≤ volume S := hμ ▸ Measure.restrict_le_self S
  refine ⟨μ.support, hsub.trans sdiff_subset, Measure.isClosed_support, ?_,
    Rat.denseRange_cast.mono fun x hx h ↦ (hsub h).2 (hVQ hx), fun x hx U hU h₀ ↦ ?_⟩
  · by_contra hne
    have h₁ : μ μ.supportᶜ = 0 := Measure.measure_compl_support
    rw [not_nonempty_iff_eq_empty.mp hne, compl_empty, hμ, Measure.restrict_apply_univ] at h₁
    exact hK₀ h₁
  · refine ((μ.mem_support_iff_forall x).mp hx U hU).ne' (measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null (le_antisymm ((hle _).trans h₀.le) zero_le) μ.measure_compl_support))
    by_cases h : y ∈ μ.support
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h

/-- For a fat Cantor set `C`, the field `√(dist x C)` satisfies (Z) and has unique solutions from
every start where it is positive, but its zero path is continuous from neither side at the levels
of `C`. -/
theorem fatCantor_uniqueFrom {C : Set ℝ} (hC : IsClosed C) (hne : C.Nonempty) (hd : Dense Cᶜ)
    (hpos : ∀ x ∈ C, ∀ U ∈ 𝓝 x, volume (U ∩ C) ≠ 0) {f : ℝ → ℝ → ℝ}
    (hf : f = fun _ x ↦ √(infDist x C)) :
    TimeMonotone f ∧ (∀ x, zeroPath f x = essLimsup (zeroPath f) x) ∧
      (∀ τ, ∀ ξ ∉ C, UniqueFrom f τ ξ) ∧
        ∀ x ∈ C, ¬ Tendsto (zeroPath f) (𝓝[<] x) (𝓝 (zeroPath f x)) ∧
          ¬ Tendsto (zeroPath f) (𝓝[>] x) (𝓝 (zeroPath f x)) := by
  have hc : Continuous fun x ↦ √(infDist x C) := (continuous_infDist_pt C).sqrt
  have hz (x : ℝ) : √(infDist x C) = 0 ↔ x ∈ C := by
    rw [Real.sqrt_eq_zero infDist_nonneg, hC.mem_iff_infDist_zero hne]
  have hfm : TimeMonotone f := hf ▸ ⟨by unfold uncurry; fun_prop, fun _ _ _ _ ↦ le_rfl⟩
  have hZ : ∀ x, zeroPath f x = essLimsup (zeroPath f) x := by
    rw [hf]
    refine (autonomous_eq_essLimsup_iff hc fun x ↦ Real.sqrt_nonneg _).mpr ?_
    simp only [hz]
    exact hpos
  have hbot {y : ℝ} (hy : y ∉ C) : zeroPath f y = ⊥ := by
    have h₁ : ∀ t : ℝ, zeroPath f y < t := fun t ↦ (zeroPath_lt_iff hfm).mpr
      (hf ▸ (Real.sqrt_nonneg _).lt_of_ne fun h ↦ hy ((hz y).mp h.symm))
    exact EReal.eq_bot_iff_forall_lt _ |>.mpr h₁
  refine ⟨hfm, hZ, fun τ ξ hξ T₁ T₂ φ₁ φ₂ h₁ h₂ ↦ (uniqueness_of_pos hfm hZ
    ((zeroPath_lt_iff hfm).mp (hbot hξ ▸ EReal.bot_lt_coe τ)) h₁ h₂).1, fun x hx ↦ ?_⟩
  have hx₀ : ⊥ < zeroPath f x := (EReal.bot_lt_coe 0).trans_le
    (le_zeroPath (by rw [hf]; exact ((hz x).mpr hx).le))
  constructor <;> intro h
  · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.eventually (lt_mem_nhds hx₀))
    obtain ⟨y, hy, hyC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hl)
    exact (hsub hy).ne' (hbot hyC)
  · obtain ⟨l, hl, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.eventually (lt_mem_nhds hx₀))
    obtain ⟨y, hy, hyC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hl)
    exact (hsub hy).ne' (hbot hyC)

/-- The function equal to `1` on a fat Cantor set and to `0` elsewhere equals its essential upper
limit at every level, but it is not normal: its lower envelope is `0`. -/
theorem fatCantor_not_normal {C : Set ℝ} (hC : IsClosed C) (hne : C.Nonempty) (hd : Dense Cᶜ)
    (hpos : ∀ x ∈ C, ∀ U ∈ 𝓝 x, volume (U ∩ C) ≠ 0) {ζ : ℝ → EReal} (hζ : ζ = C.indicator 1) :
    (∀ x, ζ x = essLimsup ζ x) ∧ ∃ x, ζ x ≠ limsup (fun y ↦ liminf ζ (𝓝 y)) (𝓝 x) := by
  have h₁ {x : ℝ} (hx : x ∈ C) : ζ x = 1 := by simp [hζ, hx]
  have h₀ {x : ℝ} (hx : x ∉ C) : ζ x = 0 := by simp [hζ, hx]
  have hζ₀ (x : ℝ) : 0 ≤ ζ x := by by_cases hx : x ∈ C <;> simp [hζ, hx]
  have husc : UpperSemicontinuous ζ := hζ ▸ hC.upperSemicontinuous_indicator zero_le_one
  refine ⟨fun x ↦ le_antisymm ?_ (essLimsup_le_of_upperSemicontinuous husc x), ?_⟩
  · by_cases hx : x ∈ C
    · exact le_limsup_of_frequently_le ((frequently_nhdsNE_inf_ae.mpr (hpos x hx)).mono
        fun y hy ↦ by rw [h₁ hx, h₁ hy])
    · rw [h₀ hx]
      refine le_limsup_of_frequently_le (frequently_nhdsNE_inf_ae.mpr fun U hU ↦ ?_)
      simpa [hζ₀] using (volume.measure_pos_of_mem_nhds hU).ne'
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, fun h ↦ ?_⟩
    have hle : limsup (fun y ↦ liminf ζ (𝓝 y)) (𝓝 x) ≤ 0 := by
      refine limsup_le_of_le (h := .of_forall fun y ↦ liminf_le_of_frequently_le ?_)
      exact (mem_closure_iff_frequently.mp (hd y)).mono fun z hz ↦ (h₀ hz).le
    rw [← h, h₁ hx] at hle
    exact hle.not_gt zero_lt_one

/-- The middle-thirds Cantor set is null: it is the union of two copies of itself, each scaled by
`1 / 3`. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  have hcopy (c : ℝ) : volume (AffineMap.homothety c (1 / 3 : ℝ) '' cantorSet) =
      ENNReal.ofReal (1 / 3) * volume cantorSet := by
    rw [Measure.addHaar_image_homothety]
    simp [abs_of_pos]
  have h₁ : volume cantorSet ≤ ENNReal.ofReal (2 / 3) * volume cantorSet := by
    have h₀ : cantorSet = AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' cantorSet ∪
        AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' cantorSet := by
      refine cantorSet_eq_union_halves.trans ?_
      congr 1 <;> refine image_congr fun x _ ↦ ?_ <;>
        simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring
    calc volume cantorSet ≤ _ := (congrArg volume h₀).le.trans (measure_union_le _ _)
      _ = ENNReal.ofReal (2 / 3) * volume cantorSet := by
        rw [hcopy, hcopy, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  by_contra h₀
  have h₂ : volume cantorSet ≠ ⊤ := isCompact_cantorSet.measure_lt_top.ne
  refine h₁.not_gt ?_
  calc ENNReal.ofReal (2 / 3) * volume cantorSet < 1 * volume cantorSet :=
        ENNReal.mul_lt_mul_left h₀ h₂ (by rw [ENNReal.ofReal_lt_one]; norm_num)
    _ = volume cantorSet := one_mul _

/-- For a null closed set `C`, such as one level or the middle-thirds Cantor set, let the zero path
be `c` on `C` and `-∞` elsewhere. Then (Z) fails at every level of `C`. -/
theorem ne_essLimsup_of_null {C : Set ℝ} (hC : volume C = 0) {ζ : ℝ → EReal}
    (hbot : ∀ x ∉ C, ζ x = ⊥) {x : ℝ} (hx : ζ x ≠ ⊥) : ζ x ≠ essLimsup ζ x := fun h ↦ by
  refine hx (le_bot_iff.mp (h.trans_le (limsup_le_of_le (h := ?_))))
  exact eventually_inf.mpr ⟨univ, univ_mem, Cᶜ, compl_mem_ae_iff.mpr hC,
    fun y hy ↦ (hbot y hy.2).le⟩

end Cantor

section sqrt

theorem hasDerivAt_max_sq (t : ℝ) : HasDerivAt (fun t : ℝ ↦ max t 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [max_eq_right hs.le]
  · rw [max_self, mul_zero]
    refine hasDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine (Asymptotics.isBigO_of_le _ fun s ↦ ?_).trans_isLittleO
      (Asymptotics.isLittleO_pow_id one_lt_two)
    rw [norm_pow, norm_pow]
    gcongr
    rcases le_total s 0 with h | h <;> simp [h]
  · rw [max_eq_left ht.le]
    refine (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [max_eq_left hs.le]

/-- The path that comes to the level `c` at the time `a`, waits there until `b`, and leaves upward.
-/
noncomputable def waitingPath (c a b t : ℝ) : ℝ :=
  c - (max (a - t) 0 / 2) ^ 2 + (max (t - b) 0 / 2) ^ 2

theorem hasDerivAt_waitingPath {c a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    HasDerivAt (waitingPath c a b) (√|waitingPath c a b t - c|) t := by
  have h₁ := (hasDerivAt_max_sq (a - t)).comp t ((hasDerivAt_id t).const_sub a)
  have h₂ := (hasDerivAt_max_sq (t - b)).comp t ((hasDerivAt_id t).sub_const b)
  have h₃ := (((h₁.div_const 4).const_sub c).add (h₂.div_const 4))
  have hroot : √|waitingPath c a b t - c| = max (a - t) 0 / 2 + max (t - b) 0 / 2 := by
    have h₀ : waitingPath c a b t - c = -(max (a - t) 0 / 2) ^ 2 + (max (t - b) 0 / 2) ^ 2 := by
      rw [waitingPath]
      ring
    rw [h₀]
    rcases le_total t b with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        abs_neg, abs_pow, sq_abs]
      exact Real.sqrt_sq (by positivity)
    · rw [max_eq_right (sub_nonpos.mpr (hab.trans h))]
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_add, abs_pow, sq_abs]
      exact Real.sqrt_sq (by positivity)
  rw [hroot]
  convert! h₃ using 1
  · ext s
    simp only [waitingPath, Function.comp, Pi.add_apply, id]
    ring
  · ring

/-- A field equal to `√|x - c|` on a time interval has two solutions from a start just below the
level `c`: at `c`, one waits, and one passes at once. -/
theorem not_uniqueFrom_of_sqrt {f : ℝ → ℝ → ℝ} {c a τ T : ℝ} (hτ : τ ≤ a) (ha : a < T)
    (hf : ∀ t ∈ Ico τ T, ∀ x, f t x = √|x - c|) : ¬ UniqueFrom f τ (c - ((a - τ) / 2) ^ 2) := by
  intro h
  have hsol (b : ℝ) (hb : a ≤ b) :
      IsSolution f τ (c - ((a - τ) / 2) ^ 2) T (waitingPath c a b) := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [waitingPath, max_eq_left (sub_nonneg.mpr hτ),
        max_eq_right (sub_nonpos.mpr (hτ.trans hb))]
      ring
    · rw [hf t ht]
      exact (hasDerivAt_waitingPath hb t).hasDerivWithinAt
  obtain ⟨t, hat, htT⟩ := exists_between ha
  have := h (hsol a le_rfl) (hsol t hat.le) (show t ∈ Ico τ (min T T) from
    ⟨hτ.trans hat.le, by rwa [min_self]⟩)
  simp only [waitingPath, max_eq_right (sub_nonpos.mpr hat.le), max_eq_left (sub_pos.mpr hat).le,
    sub_self, max_self] at this
  nlinarith [sub_pos.mpr hat]

/-- The field `√|x - 1|` fails (Z) at the level `1`, and has two solutions from `(0, 0)`. -/
theorem not_uniqueFrom_sqrt_abs : ¬ UniqueFrom (fun _ x ↦ √|x - 1|) 0 0 := by
  have := not_uniqueFrom_of_sqrt (f := fun _ x ↦ √|x - 1|) (c := 1) (a := 2) (τ := 0) (T := 3)
    (by norm_num) (by norm_num) fun _ _ _ ↦ rfl
  norm_num at this
  exact this

/-- At a hair, a level blocked until `s` when all others are open, a solution may wait, or pass. -/
theorem not_uniqueFrom_hair {c s : ℝ} (hc : 0 ≤ c) (hs : 2 * √c < s) :
    ¬ UniqueFrom (fun t x ↦ √|x - c| + max (t - s) 0) 0 0 := by
  have := not_uniqueFrom_of_sqrt (f := fun t x ↦ √|x - c| + max (t - s) 0) (c := c)
    (a := 2 * √c) (τ := 0) (T := s) (by positivity) hs fun t ht x ↦ by
      rw [max_eq_right (sub_nonpos.mpr ht.2.le), add_zero]
  rwa [sub_zero, mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hc, sub_self] at this

end sqrt

section pause

/-- A time that pauses at the value `1` during `[1, 2]`. -/
noncomputable def pause (t : ℝ) : ℝ := min t 1 + max (t - 2) 0

theorem monotone_pause : Monotone pause := fun s t hst ↦
  add_le_add (min_le_min_right 1 hst) (max_le_max_right 0 (by linarith))

theorem timeMonotone_pause {m : ℝ → ℝ} (hm : Continuous m) :
    TimeMonotone fun t x ↦ pause t - m x :=
  ⟨by unfold uncurry pause; fun_prop, fun _ _ hst x ↦ by simpa using monotone_pause hst⟩

variable {m : ℝ → ℝ}

/-- For the field `pause t - m x` with `m 1 = 1`, (Z) holds at the level `1` exactly when `m ≥ 1` on
a set of positive measure near `1`. -/
theorem pause_eq_essLimsup_iff (hm : Continuous m) (h₁ : m 1 = 1) :
    zeroPath (fun t x ↦ pause t - m x) 1 = essLimsup (zeroPath fun t x ↦ pause t - m x) 1 ↔
      ∀ U ∈ 𝓝 (1 : ℝ), volume (U ∩ {x | 1 ≤ m x}) ≠ 0 := by
  have hf := timeMonotone_pause hm
  rw [zeroPath_eq_essLimsup_iff hf]
  constructor
  · intro H U hU
    have h₂ : ((3 / 2 : ℝ) : EReal) < zeroPath (fun t x ↦ pause t - m x) 1 :=
      (EReal.coe_lt_coe_iff.mpr (by norm_num)).trans_le
        (le_zeroPath (t := 2) (by norm_num [pause, h₁]))
    have h₃ : pause (3 / 2) = 1 := by norm_num [pause]
    simpa only [h₃, sub_nonpos] using H _ h₂ U hU
  · intro H s hs U hU h₀
    have h₂ : pause s ≤ 1 := by simpa [h₁] using (le_zeroPath_iff hf).mp hs.le
    refine H U hU (measure_mono_null ?_ h₀)
    exact fun y hy ↦ ⟨hy.1, sub_nonpos.mpr (h₂.trans hy.2)⟩

/-- A step: `m` is below `1` on the left and above it on the right. (Z) holds. -/
theorem pause_step : zeroPath (fun t x ↦ pause t - (1 - √(1 - x) + √(x - 1))) 1 =
    essLimsup (zeroPath fun t x ↦ pause t - (1 - √(1 - x) + √(x - 1))) 1 := by
  refine (pause_eq_essLimsup_iff (by fun_prop) (by simp)).mpr fun U hU h₀ ↦ ?_
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds hU)
  have h₁ : volume (Ico 1 u) = 0 := by
    refine measure_mono_null ?_ h₀
    refine fun x hx ↦ ⟨hsub hx, ?_⟩
    simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hx.1)]
  rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at h₁
  linarith [mem_Ioi.mp hu]

/-- An oscillation: on the right, `m` crosses `1` infinitely often. (Z) holds. -/
theorem pause_oscillation :
    Continuous (fun x ↦ 1 - √(1 - x) + √(x - 1) * Real.cos (Real.log (x - 1))) ∧
      zeroPath (fun t x ↦ pause t - (1 - √(1 - x) + √(x - 1) * Real.cos (Real.log (x - 1)))) 1 =
        essLimsup (zeroPath fun t x ↦
          pause t - (1 - √(1 - x) + √(x - 1) * Real.cos (Real.log (x - 1)))) 1 := by
  have hr : Continuous fun y : ℝ ↦ √y * Real.cos (Real.log y) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · have h₀ : Tendsto (fun y : ℝ ↦ √y) (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_sqrt.tendsto 0
      rw [ContinuousAt, Real.sqrt_zero, zero_mul]
      refine squeeze_zero_norm (fun y ↦ ?_) h₀
      rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg y)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg y) (Real.abs_cos_le_one _)
    · fun_prop (disch := exact hy)
  have hm : Continuous fun x : ℝ ↦ 1 - √(1 - x) + √(x - 1) * Real.cos (Real.log (x - 1)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - √(1 - x)).add
      (hr.comp (continuous_id.sub continuous_const))
  refine ⟨hm, (pause_eq_essLimsup_iff hm (by simp)).mpr fun U hU h₀ ↦ ?_⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds hU)
  -- the cosine is positive for `log (x - 1)` in `(-2πn, -2πn + 1)`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.exp (1 - n * (2 * Real.pi)) < u - 1 := by
    have h₁ : Tendsto (fun n : ℕ ↦ Real.exp (1 - n * (2 * Real.pi))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos)))
    exact (h₁.eventually (gt_mem_nhds (sub_pos.mpr hu))).exists
  have h₁ : volume (Ioo (1 + Real.exp (-(n * (2 * Real.pi))))
      (1 + Real.exp (1 - n * (2 * Real.pi)))) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) h₀
    have hx₀ : 0 < x - 1 := by linarith [hx.1, Real.exp_pos (-(n * (2 * Real.pi)))]
    refine ⟨hsub ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
    have h₂ : -(n * (2 * Real.pi)) < Real.log (x - 1) :=
      (Real.lt_log_iff_exp_lt hx₀).mpr (by linarith [hx.1])
    have h₃ : Real.log (x - 1) < 1 - n * (2 * Real.pi) :=
      (Real.log_lt_iff_lt_exp hx₀).mpr (by linarith [hx.2])
    have h₄ : 0 ≤ Real.cos (Real.log (x - 1)) := by
      rw [← Real.cos_add_nat_mul_two_pi _ n]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have h₅ : √(1 - x) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simpa [h₅] using mul_nonneg (Real.sqrt_nonneg _) h₄
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h₁
  linarith [Real.exp_lt_exp.mpr (by linarith : -(n * (2 * Real.pi)) < 1 - n * (2 * Real.pi))]

/-- A cusp: `m < 1` at every level but `1`. (Z) fails, and from the start `(1, 15 / 16)`, where the
field is positive, there are two solutions. -/
theorem pause_cusp :
    zeroPath (fun t x ↦ pause t - (1 - √|x - 1|)) 1 ≠
        essLimsup (zeroPath fun t x ↦ pause t - (1 - √|x - 1|)) 1 ∧
      0 < pause 1 - (1 - √|(15 / 16 : ℝ) - 1|) ∧
        ¬ UniqueFrom (fun t x ↦ pause t - (1 - √|x - 1|)) 1 (15 / 16) := by
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · refine (pause_eq_essLimsup_iff (by fun_prop) (by simp)).mp h univ univ_mem
      (measure_mono_null (t := {1}) (fun x hx ↦ ?_) (measure_singleton 1))
    have h₁ : √|x - 1| ≤ 0 := by linarith [hx.2.out]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (Real.sqrt_eq_zero'.mp
      (le_antisymm h₁ (Real.sqrt_nonneg _))))
  · have : 0 < √|(15 / 16 : ℝ) - 1| := Real.sqrt_pos.mpr (by norm_num)
    have h₁ : pause 1 = 1 := by norm_num [pause]
    linarith
  · have := not_uniqueFrom_of_sqrt (f := fun t x ↦ pause t - (1 - √|x - 1|)) (c := 1)
      (a := 3 / 2) (τ := 1) (T := 2) (by norm_num) (by norm_num) fun t ht x ↦ by
        rw [pause, min_eq_right ht.1, max_eq_right (sub_nonpos.mpr ht.2.le)]
        ring
    norm_num at this ⊢
    exact this

end pause

section Lipschitz

/-- The classical criterion: a field that is Lipschitz in `x` has unique solutions. -/
theorem uniqueFrom_of_lipschitz {f : ℝ → ℝ → ℝ} {K : NNReal} (hf : ∀ t, LipschitzWith K (f t))
    (τ ξ : ℝ) : UniqueFrom f τ ξ := by
  intro T₁ T₂ φ₁ φ₂ h₁ h₂ t ht
  have key {T : ℝ} {φ : ℝ → ℝ} (h : IsSolution f τ ξ T φ) (htT : t < T) :
      ContinuousOn φ (Icc τ t) ∧ ∀ s ∈ Ico τ t, HasDerivWithinAt φ (f s (φ s)) (Ici s) s := by
    refine ⟨fun s hs ↦ ((h.deriv s ⟨hs.1, hs.2.trans_lt htT⟩).continuousWithinAt).mono
      fun r hr ↦ ⟨hr.1, hr.2.trans_lt htT⟩, fun s hs ↦ ?_⟩
    exact ((h.deriv s ⟨hs.1, hs.2.trans htT⟩).mono
      (Ico_subset_Ico_left hs.1)).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE (hs.2.trans htT))
  obtain ⟨c₁, d₁⟩ := key h₁ (ht.2.trans_le (min_le_left _ _))
  obtain ⟨c₂, d₂⟩ := key h₂ (ht.2.trans_le (min_le_right _ _))
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ)
    (fun s _ ↦ (hf s).lipschitzOnWith) c₁ d₁ (fun _ _ ↦ mem_univ _) c₂ d₂
    (fun _ _ ↦ mem_univ _) (h₁.init.trans h₂.init.symm) ⟨ht.1, le_rfl⟩

/-- (Z) is not necessary for a given field: `|x - 1|` fails (Z) at the level `1`, but its solutions
are unique. -/
theorem uniqueFrom_abs_sub_one :
    zeroPath (fun _ x ↦ |x - 1|) 1 ≠ essLimsup (zeroPath fun _ x ↦ |x - 1|) 1 ∧
      ∀ τ ξ, UniqueFrom (fun _ x ↦ |x - 1|) τ ξ := by
  have hf : TimeMonotone fun _ x : ℝ ↦ |x - 1| :=
    ⟨by unfold uncurry; fun_prop, fun _ _ _ _ ↦ le_rfl⟩
  refine ⟨fun h ↦ ?_, uniqueFrom_of_lipschitz (K := 1) fun _ ↦ LipschitzWith.of_dist_le_mul ?_⟩
  · refine (zeroPath_eq_essLimsup_iff hf).mp h 0
      ((EReal.coe_lt_coe_iff.mpr zero_lt_one).trans_le (le_zeroPath (by simp))) univ univ_mem
      (measure_mono_null (t := {1}) (fun x hx ↦ ?_) (measure_singleton 1))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hx.2)
  · intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le (x - 1) (y - 1)

end Lipschitz

end TimeMonotoneODEs
