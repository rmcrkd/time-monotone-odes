/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.LimitSharpness
public import TimeMonotoneODEs.Appendices.UniformLimit
public import TimeMonotoneODEs.Appendices.ZeroPath

/-!
# The fast-reversion limit

For a continuous path `w` with `w 0 = 0`, and `v > 0`, the equation
`x' = v + a (t - x + γ w x)`, `x (0) = 0`, has exactly one maximal solution. If `v = 0`, it has
exactly one that stays at or above `0`. As `a → ∞`, its inverse tends to the running maximum of
`y - γ w y`, uniformly on compact sets.

The hypothesis `v = 0 → ∀ t ≥ 0, 0 ≤ φ t` selects this solution if `v = 0`, and says nothing if
`v > 0`.

## Main statements

* `fastReversion_existsUnique`: there is exactly one maximal solution; for `v = 0`, exactly one that
  stays at or above `0`.
* `fastReversion_strictMonoOn`, `fastReversion_unbounded`: it is strictly increasing as long as it
  is finite, and passes every level. So its first time at the level `x` is its inverse at `x`.
* `fastReversion`: the limit of the inverses.

## References

* `maths/4-fast-reversion.md`
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

/-- A maximal solution for a field that is strictly increasing in time is strictly increasing as
long as it is finite, if it is non-decreasing: at a constant level the field would vanish over a
period of time. -/
theorem IsMaximalSolution.strictMonoOn {f : ℝ → ℝ → ℝ} {τ ξ : ℝ} {φ : ℝ → EReal}
    (hφ : IsMaximalSolution f τ ξ φ) (hs : StrictInTime f) (hmono : MonotoneOn φ (Ici τ)) :
    StrictMonoOn φ {t | τ ≤ t ∧ φ t ≠ ⊤} := by
  rintro s ⟨hτs, -⟩ t ⟨hτt, ht⟩ hst
  refine (hmono hτs hτt hst.le).lt_of_ne fun heq ↦ ?_
  have hξ : (ξ : EReal) ≤ φ t := hφ.init ▸ hmono self_mem_Ici hτt hτt
  obtain ⟨c, hc⟩ : ∃ c : ℝ, φ t = c :=
    ⟨_, (EReal.coe_toReal ht ((EReal.bot_lt_coe ξ).trans_le hξ).ne').symm⟩
  have hconst : ∀ u ∈ Ioo s t, φ u = c := fun u hu ↦ hc ▸ le_antisymm
    (hmono (hτs.trans hu.1.le) hτt hu.2.le) (heq ▸ hmono hτs (hτs.trans hu.1.le) hu.1.le)
  have hzero : ∀ u ∈ Ioo s t, f u c = 0 := fun u hu ↦ by
    have hu' : τ < u := hτs.trans_lt hu.1
    have hd := (hφ.deriv u hu'.le c (hconst u hu)).hasDerivAt (Ici_mem_nhds hu')
    refine hd.unique ((hasDerivAt_const u c).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
    simp [hconst r hr]
  obtain ⟨p, hsp, hpt⟩ := exists_between hst
  obtain ⟨q, hpq, hqt⟩ := exists_between hpt
  have := hs c hpq
  simp only [hzero p ⟨hsp, hpt⟩, hzero q ⟨hsp.trans hpq, hqt⟩, lt_irrefl] at this

variable {w : ℝ → ℝ} {γ v a : ℝ}

/-- The limit field `t - x + γ w x`. -/
def reversionField (γ : ℝ) (w : ℝ → ℝ) (t x : ℝ) : ℝ := t - x + γ * w x

theorem timeMonotone_reversionField (hw : Continuous w) : TimeMonotone (reversionField γ w) :=
  ⟨by unfold reversionField uncurry; fun_prop, fun s t hst x ↦ by
    simp only [reversionField]; linarith⟩

theorem strictInTime_reversionField : StrictInTime (reversionField γ w) := fun x s t hst ↦ by
  simp only [reversionField]; linarith

section solution

variable (hw : Continuous w) (hw0 : w 0 = 0) (hv : 0 ≤ v) (ha : 0 < a)
include hw ha

theorem timeMonotone_heston : TimeMonotone fun t x ↦ v + a * reversionField γ w t x :=
  ⟨continuous_const.add (continuous_const.mul (timeMonotone_reversionField hw).continuous),
    fun _ _ hst x ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left ((timeMonotone_reversionField hw).mono x hst) ha.le) v⟩

omit hw in
theorem strictInTime_heston : StrictInTime fun t x ↦ v + a * reversionField γ w t x :=
  fun x _ _ hst ↦ add_lt_add_right
    (mul_lt_mul_of_pos_left (strictInTime_reversionField x hst) ha) v

include hw0 hv

omit hw in
theorem heston_pos {t : ℝ} (ht : 0 < t) : 0 < v + a * reversionField γ w t 0 := by
  simpa [reversionField, hw0] using add_pos_of_nonneg_of_pos hv (mul_pos ha ht)

/-- The solution stays at or above `0`: if `v > 0`, by Result 1, and if `v = 0`, by assumption. -/
theorem heston_mem_Icc_barrier {φ : ℝ → EReal}
    (hφ : IsMaximalSolution (fun t x ↦ v + a * reversionField γ w t x) 0 0 φ)
    (hge : v = 0 → ∀ t ≥ 0, 0 ≤ φ t) {t : ℝ} (ht : 0 ≤ t) :
    φ t ∈ Icc ((0 : ℝ) : EReal) (barrier (fun t x ↦ v + a * reversionField γ w t x) 0 t) := by
  have hf := timeMonotone_heston (γ := γ) (v := v) hw ha
  have hZ := (strictInTime_heston (γ := γ) (w := w) (v := v) ha).zeroPathEqEssLimsup hf
  rcases hv.eq_or_lt with h | h
  · exact hφ.mem_Icc_barrier_of_ge hf (fun x _ ↦ hZ x) (fun t ht ↦ heston_pos hw0 hv ha ht)
      (hge h.symm) ht
  · exact hφ.mem_Icc_barrier hf (.of_pos hf (by simp [reversionField, hw0, h]))
      hZ ht

/-- There is exactly one maximal solution; if `v = 0`, exactly one that stays at or above `0`. -/
theorem fastReversion_existsUnique :
    ∃ φ, IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 φ ∧ (∀ t ≥ 0, 0 ≤ φ t) ∧
      ∀ ψ, IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 ψ →
        (v = 0 → ∀ t ≥ 0, 0 ≤ ψ t) → EqOn ψ φ (Ici 0) := by
  have hf := timeMonotone_heston (γ := γ) (v := v) hw ha
  obtain ⟨φ, hφ, hge, huniq⟩ := existsUnique_isMaximalSolution_of_ge hf
    (fun x _ ↦ (strictInTime_heston ha).zeroPathEqEssLimsup hf x)
    fun t ht ↦ heston_pos (γ := γ) hw0 hv ha ht
  exact ⟨φ, hφ, hge, fun ψ hψ h ↦ huniq ψ hψ fun t ht ↦
    (heston_mem_Icc_barrier hw hw0 hv ha hψ h ht).1⟩

/-- The solution is strictly increasing as long as it is finite. -/
theorem fastReversion_strictMonoOn {φ : ℝ → EReal}
    (hφ : IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 φ)
    (hge : v = 0 → ∀ t ≥ 0, 0 ≤ φ t) : StrictMonoOn φ {t | 0 ≤ t ∧ φ t ≠ ⊤} :=
  hφ.strictMonoOn (strictInTime_heston ha) (hφ.monotoneOn (timeMonotone_heston hw ha)
    fun _ ht ↦ heston_mem_Icc_barrier hw hw0 hv ha hφ hge ht)

end solution

/-- The solutions for `a = 1 / ε` are a family as in Result 2, for the fields
`t - x + γ w x + ε v`. -/
theorem singularFamily_reversion (hw : Continuous w) (hw0 : w 0 = 0) (hv : 0 ≤ v)
    {φ : ℝ → ℝ → EReal}
    (hφ : ∀ a > 0, IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 (φ a))
    (hge : v = 0 → ∀ a > 0, ∀ t ≥ 0, 0 ≤ φ a t) :
    SingularFamily (reversionField γ w) 0 0 (fun ε t x ↦ reversionField γ w t x + ε * v)
      fun ε ↦ φ ε⁻¹ := by
  have heq (ε : ℝ) (hε : 0 < ε) : (fun t x ↦ (reversionField γ w t x + ε * v) / ε) =
      fun t x ↦ v + ε⁻¹ * reversionField γ w t x := by
    funext t x
    field_simp
    ring
  refine .of_add_const (timeMonotone_reversionField hw) ?_ (fun ε hε ↦ ?_) fun ε hε t ht ↦ ?_
  · simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun ε : ℝ ↦ ε * v)
  · rw [heq ε hε]
    exact hφ _ (inv_pos.mpr hε)
  · rw [← barrier_div_const hε, heq ε hε]
    exact heston_mem_Icc_barrier hw hw0 hv (inv_pos.mpr hε) (hφ _ (inv_pos.mpr hε))
      (fun h ↦ hge h _ (inv_pos.mpr hε)) ht

/-- Every level is passed: at the level `x` the barrier of the limit field is above `x` at the
times after the maximum of `y - γ w y` over `[0, x]`. -/
theorem lt_barrier_reversionField (hw : Continuous w) {x t : ℝ} (hx : 0 ≤ x)
    (ht : ∀ y ∈ Icc 0 x, y - γ * w y < t) : (x : EReal) < barrier (reversionField γ w) 0 t :=
  (lt_barrier_iff (timeMonotone_reversionField hw) hx).mpr fun y hy ↦
    (zeroPath_lt_iff (timeMonotone_reversionField hw)).mpr (by
      simp only [reversionField]; linarith [ht y hy])

theorem bddAbove_image_reversion (hw : Continuous w) (x : ℝ) :
    BddAbove ((fun y ↦ y - γ * w y) '' Icc 0 x) :=
  (isCompact_Icc.image (by fun_prop)).bddAbove

/-- The first time of the limit barrier at the level `x` is the running maximum of `y - γ w y`. -/
theorem firstTime_barrier_reversionField (hw : Continuous w) (hw0 : w 0 = 0) {x : ℝ}
    (hx : 0 ≤ x) : firstTime (barrier (reversionField γ w) 0) 0 x =
      sSup ((fun y ↦ y - γ * w y) '' Icc 0 x) := by
  have hbdd := bddAbove_image_reversion (γ := γ) hw x
  have hle {y : ℝ} (hy : y ∈ Icc 0 x) : y - γ * w y ≤ sSup ((fun y ↦ y - γ * w y) '' Icc 0 x) :=
    le_csSup hbdd (mem_image_of_mem _ hy)
  have h0 : 0 ≤ sSup ((fun y ↦ y - γ * w y) '' Icc 0 x) := by
    simpa [hw0] using hle ⟨le_rfl, hx⟩
  have hpass {t : ℝ} (ht : sSup ((fun y ↦ y - γ * w y) '' Icc 0 x) < t) :=
    lt_barrier_reversionField hw hx fun y hy ↦ (hle hy).trans_lt ht
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht ↦
    firstTime_le (h0.trans ht.le) (hpass ht).le) ?_
  refine le_firstTime ⟨_, by linarith, (hpass (lt_add_one _)).le⟩ fun t ht hxt ↦ ?_
  refine csSup_le ((nonempty_Icc.mpr hx).image _) ?_
  -- below `x` the field is positive at the time `t`, so at `x` it is at least zero
  have hnn : ∀ y ∈ Icc 0 x, 0 ≤ reversionField γ w t y := fun y hy ↦
    nonneg_of_le_barrier (τ := 0) (timeMonotone_reversionField hw)
      (by simp [reversionField, hw0]) ht hy.1 ((EReal.coe_le_coe_iff.mpr hy.2).trans hxt)
  rintro _ ⟨y, hy, rfl⟩
  have := hnn y hy
  simp only [reversionField] at this
  linarith

/-- The solution passes every level. -/
theorem fastReversion_unbounded (hw : Continuous w) (hw0 : w 0 = 0) (hv : 0 ≤ v)
    {φ : ℝ → ℝ → EReal}
    (hφ : ∀ a > 0, IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 (φ a))
    (hge : v = 0 → ∀ a > 0, ∀ t ≥ 0, 0 ≤ φ a t) (ha : 0 < a) (x : ℝ) :
    ∃ t ≥ 0, (x : EReal) < φ a t := by
  have h := singularFamily_reversion hw hw0 hv hφ hge
  obtain ⟨m, hm⟩ := bddAbove_image_reversion (γ := γ) hw x
  -- after the time `s`, the field is at least `1` on `[0, x]`
  obtain ⟨s, hs⟩ : ∃ s, s = max 0 (m + 1) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ le_max_left _ _
  have hsm : m + 1 ≤ s := hs ▸ le_max_right _ _
  have hax : 0 ≤ a⁻¹ * |x| := mul_nonneg (inv_pos.mpr ha).le (abs_nonneg x)
  refine ⟨s + a⁻¹ * |x| + 1, by positivity, not_le.mp fun hcon ↦ ?_⟩
  have h1 := h.mul_sub_le (c := 1) (s := s) (t := s + a⁻¹ * |x| + 1) (inv_pos.mpr ha) hs0
    (by linarith) (fun y hy ↦ ?_) (by simpa only [inv_inv] using hcon)
  · have h2 : a⁻¹ * (x - 0) ≤ a⁻¹ * |x| :=
      mul_le_mul_of_nonneg_left (by simpa using le_abs_self x) (inv_pos.mpr ha).le
    linarith
  · have h3 : y - γ * w y ≤ m := hm (mem_image_of_mem _ hy)
    have h4 : 0 ≤ a⁻¹ * v := mul_nonneg (inv_pos.mpr ha).le hv
    simp only [reversionField]
    linarith

/-- **The fast-reversion limit.** Let `φ a` solve `x' = v + a (t - x + γ w x)`, `x (0) = 0`; if
`v = 0`, let it also stay at or above `0`. As `a → ∞`, its inverse tends to the running
maximum of `y - γ w y`, uniformly on compact sets. -/
theorem fastReversion (hw : Continuous w) (hw0 : w 0 = 0) (hv : 0 ≤ v) {φ : ℝ → ℝ → EReal}
    (hφ : ∀ a > 0, IsMaximalSolution (fun t x ↦ v + a * (t - x + γ * w x)) 0 0 (φ a))
    (hge : v = 0 → ∀ a > 0, ∀ t ≥ 0, 0 ≤ φ a t) (X : ℝ) :
    TendstoUniformlyOn (fun a ↦ firstTime (φ a) 0) (fun x ↦ sSup ((fun y ↦ y - γ * w y) '' Icc 0 x))
      atTop (Icc 0 X) := by
  have hf := timeMonotone_reversionField (γ := γ) hw
  have hs := strictInTime_reversionField (γ := γ) (w := w)
  rcases lt_or_ge X 0 with hX | hX
  · simp [Icc_eq_empty hX.not_ge, tendstoUniformlyOn_empty]
  obtain ⟨m, hm⟩ := bddAbove_image_reversion (γ := γ) hw X
  have h := singularFamily_reversion hw hw0 hv hφ hge
  have hlim := singularLimit_firstTime (X := X) h
    (singularLimit_graph_of_barriers h (hs.strictBarrierEqRightLim hf))
    (hs.strictMonoOn_barrier hf fun t ht ↦ by simpa [reversionField, hw0] using ht)
    ⟨max 0 (m + 1), le_max_left _ _, lt_barrier_reversionField hw hX fun y hy ↦
      ((hm (mem_image_of_mem _ hy)).trans_lt (lt_add_one m)).trans_le (le_max_right _ _)⟩
  have h := hlim.congr_right fun x hx ↦ firstTime_barrier_reversionField hw hw0 hx.1
  intro u hu
  simpa only [inv_inv] using tendsto_inv_atTop_nhdsGT_zero.eventually (h u hu)

end TimeMonotoneODEs
