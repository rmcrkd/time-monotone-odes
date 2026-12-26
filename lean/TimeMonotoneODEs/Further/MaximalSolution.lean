/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.ForMathlib.Peano
public import TimeMonotoneODEs.Further.Starts
public import TimeMonotoneODEs.SingularLimit.Bounds

/-!
# Maximal solutions

From every start with `f τ ξ ≥ 0`, a time-monotone field has a maximal solution between `ξ` and the
barrier; it may blow up. It is the smallest solution. Under (P) and (Z), it is the only one.

## Main statements

* `exists_isMaximalSolution`: a maximal solution exists, between `ξ` and the barrier.
* `IsMaximalSolution.mem_Icc_barrier`: under (P) and (Z), every maximal solution is between them.
* `IsMaximalSolution.eqOn`: under (P) and (Z), any two maximal solutions agree.
* `existsUnique_isMaximalSolution_of_ge`: if the field is positive on the level `ξ` after `τ`, then
  under (Z) there is exactly one maximal solution that stays at or above `ξ`.
* `exists_isSolution_forall`: if the barrier is finite, there is a solution for all times.

## Implementation notes

The field is held constant outside the levels `[ξ, ξ + n]`. It is then bounded for bounded times,
and so has a smallest solution `u n` for all times. The paths `u n` agree as long as they are below
`ξ + n`, and together they are the maximal solution.

## References

* `maths/2-uniqueness.md`, after Theorem 1; `maths/c-other-starts.md`
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

section smallest

variable {G : ℝ → ℝ → ℝ}

/-- A solution stays at or below a strict supersolution. -/
theorem le_of_strict_supersolution {χ ψ ψ' : ℝ → ℝ} {a b ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ s ∈ Icc a b, HasDerivWithinAt χ (G s (χ s)) (Icc a b) s)
    (hψ : ∀ s ∈ Icc a b, HasDerivWithinAt ψ (ψ' s) (Icc a b) s ∧ G s (ψ s) + ε ≤ ψ' s)
    (h₀ : χ a ≤ ψ a) {t : ℝ} (ht : t ∈ Icc a b) : χ t ≤ ψ t := by
  by_contra hcon
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s ↦ ψ s - χ s) (ψ' s - G s (χ s)) (Icc a b) s :=
    fun s hs ↦ (hψ s hs).1.fun_sub (hχ s hs)
  obtain ⟨r, hr, hr0, hneg⟩ := exists_first_crossing (g := fun s ↦ ψ s - χ s)
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)) (by simpa using h₀) (by simpa using hcon) ht.1
  have hrb : r < b := hr.2.trans_le ht.2
  have hrI : r ∈ Icc a b := ⟨hr.1, hrb.le⟩
  have heq : ψ r = χ r := sub_eq_zero.mp hr0
  -- at the first crossing `r` the supersolution is steeper
  obtain ⟨η, hη, hup⟩ := gt_right_of_deriv_gt (k := 0)
    ((hd r hrI).mono fun s hs ↦ (⟨hr.1.trans hs.1, hs.2.le⟩ : s ∈ Icc a b))
    (by have := (hψ r hrI).2; rw [heq] at this; linarith) hrb
  obtain ⟨s, hs, hsη, hsneg⟩ := hneg η hη
  have := hup s ⟨hs.1, hsη⟩
  simp only [heq, sub_self, zero_mul, add_zero] at this
  linarith

/-- A continuous field that is bounded for bounded times has a largest solution for all times. -/
theorem exists_largest_solution (hG : Continuous (uncurry G)) (a x₀ : ℝ)
    (hL : ∀ T, ∃ L, ∀ t ∈ Icc a T, ∀ y, |G t y| ≤ L) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ ∀ T,
      (∀ t ∈ Icc a T, HasDerivWithinAt φ (G t (φ t)) (Icc a T) t) ∧
      ∀ χ : ℝ → ℝ, χ a = x₀ → (∀ t ∈ Icc a T, HasDerivWithinAt χ (G t (χ t)) (Icc a T) t) →
        ∀ t ∈ Icc a T, χ t ≤ φ t := by
  -- the largest solution `Φ T` on `[a, T]`
  have hex (T : ℝ) : ∃ φ : ℝ → ℝ, φ a = x₀ ∧ (a ≤ T →
      (∀ t ∈ Icc a T, HasDerivWithinAt φ (G t (φ t)) (Icc a T) t) ∧
      ∀ c ≤ T, ∀ χ : ℝ → ℝ, χ a = x₀ →
        (∀ t ∈ Icc a c, HasDerivWithinAt χ (G t (χ t)) (Icc a c) t) →
          ∀ t ∈ Icc a c, χ t ≤ φ t) := by
    rcases lt_or_ge T a with hT | hT
    · exact ⟨fun _ ↦ x₀, rfl, fun h ↦ absurd h hT.not_ge⟩
    obtain ⟨L, hL⟩ := hL T
    obtain ⟨φ, hφa, hφ, hφψ⟩ := exists_solution_of_bounded hG hT hL x₀
    refine ⟨φ, hφa, fun _ ↦ ⟨hφ, fun c hc χ hχa hχ t ht ↦ ?_⟩⟩
    by_contra hcon
    obtain ⟨ε, hε, ψ, ψ', hψa, hψt, hψ⟩ := hφψ t ⟨ht.1, ht.2.trans hc⟩ _ (not_le.mp hcon)
    refine hψt.not_ge (le_of_strict_supersolution (ψ' := ψ') hε hχ (fun s hs ↦ ?_)
      (hχa.trans hψa.symm).le ht)
    have h := hψ s ⟨hs.1, hs.2.trans hc⟩
    exact ⟨h.1.mono (Icc_subset_Icc_right hc), h.2⟩
  choose Φ hΦa hΦ using hex
  -- they agree where both are defined
  have heq (T : ℝ) : EqOn (fun t ↦ Φ t t) (Φ T) (Icc a T) := fun t ht ↦ by
    have h₁ := hΦ t ht.1
    have h₂ := hΦ T (ht.1.trans ht.2)
    have hsub : Icc a t ⊆ Icc a T := Icc_subset_Icc_right ht.2
    exact le_antisymm (h₂.2 t ht.2 _ (hΦa t) h₁.1 t ⟨ht.1, le_rfl⟩)
      (h₁.2 t le_rfl _ (hΦa T) (fun s hs ↦ (h₂.1 s (hsub hs)).mono hsub) t ⟨ht.1, le_rfl⟩)
  refine ⟨fun t ↦ Φ t t, hΦa a, fun T ↦ ⟨fun t ht ↦ ?_, fun χ hχa hχ t ht ↦ ?_⟩⟩
  · have h := ((hΦ T (ht.1.trans ht.2)).1 t ht).congr_of_mem (heq T) ht
    rwa [← heq T ht] at h
  · exact ((hΦ T (ht.1.trans ht.2)).2 T le_rfl χ hχa hχ t ht).trans_eq (heq T ht).symm

/-- A continuous field that is bounded for bounded times has a smallest solution for all times. -/
theorem exists_smallest_solution (hG : Continuous (uncurry G)) (a x₀ : ℝ)
    (hL : ∀ T, ∃ L, ∀ t ∈ Icc a T, ∀ y, |G t y| ≤ L) :
    ∃ φ : ℝ → ℝ, φ a = x₀ ∧ ∀ T,
      (∀ t ∈ Icc a T, HasDerivWithinAt φ (G t (φ t)) (Icc a T) t) ∧
      ∀ χ : ℝ → ℝ, χ a = x₀ → (∀ t ∈ Icc a T, HasDerivWithinAt χ (G t (χ t)) (Icc a T) t) →
        ∀ t ∈ Icc a T, φ t ≤ χ t := by
  obtain ⟨φ, hφa, hφ⟩ := exists_largest_solution (G := fun t y ↦ -G t (-y))
    (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, -p.2))).neg a (-x₀)
    fun T ↦ (hL T).imp fun L h t ht y ↦ by rw [abs_neg]; exact h t ht _
  refine ⟨fun t ↦ -φ t, by simp [hφa], fun T ↦ ⟨fun t ht ↦ ?_, fun χ hχa hχ t ht ↦ ?_⟩⟩
  · simpa using ((hφ T).1 t ht).fun_neg
  · have := (hφ T).2 (fun t ↦ -χ t) (by simp [hχa])
      (fun s hs ↦ by simpa using (hχ s hs).fun_neg) t ht
    linarith

end smallest

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- The field held constant outside the levels `[ξ, ξ + n]`. -/
def clampField (f : ℝ → ℝ → ℝ) (ξ : ℝ) (n : ℕ) (t x : ℝ) : ℝ := f t (max ξ (min x (ξ + n)))

theorem clampField_eq {n : ℕ} {x : ℝ} (hx : x ∈ Icc ξ (ξ + n)) (t : ℝ) :
    clampField f ξ n t x = f t x := by
  rw [clampField, min_eq_left hx.2, max_eq_right hx.1]

theorem TimeMonotone.clampField (hf : TimeMonotone f) (n : ℕ) : TimeMonotone (clampField f ξ n) :=
  ⟨hf.continuous.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, max ξ (min p.2 (ξ + n)))),
    fun _ _ hst x ↦ hf.mono _ hst⟩

/-- The smallest solution for the field held constant outside `[ξ, ξ + n]` exists for all times. It
is at least `ξ`, non-decreasing, and at or below every zero level. -/
theorem exists_clamped_solution (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) (n : ℕ) :
    ∃ u : ℝ → ℝ, u τ = ξ ∧ MonotoneOn u (Ici τ) ∧ ∀ T,
      (∀ t ∈ Icc τ T, HasDerivWithinAt u (clampField f ξ n t (u t)) (Icc τ T) t) ∧
      (∀ χ : ℝ → ℝ, χ τ = ξ →
        (∀ t ∈ Icc τ T, HasDerivWithinAt χ (clampField f ξ n t (χ t)) (Icc τ T) t) →
          ∀ t ∈ Icc τ T, u t ≤ χ t) ∧
      ∀ t ∈ Icc τ T, ∀ y ∈ Icc ξ (ξ + n), f t y ≤ 0 → u t ≤ y := by
  have hn : ξ ≤ ξ + n := by simp
  have hg := hf.clampField (ξ := ξ) n
  have hbdd (T : ℝ) : ∃ L, ∀ t ∈ Icc τ T, ∀ y, |clampField f ξ n t y| ≤ L := by
    obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc τ T ×ˢ Icc ξ (ξ + n))).exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨L, fun t ht y ↦ hL (t, _) ⟨ht, le_max_left _ _, max_le hn (min_le_right _ _)⟩⟩
  obtain ⟨u, huτ, hu⟩ := exists_smallest_solution hg.continuous τ ξ hbdd
  have hzero : ∀ T, ∀ t ∈ Icc τ T, ∀ y ≥ ξ, clampField f ξ n t y ≤ 0 → u t ≤ y := by
    intro T t ht y hy hy0
    obtain ⟨L, hL⟩ := hbdd t
    obtain ⟨χ, hχτ, hχ, hχy⟩ := exists_solution_le_const hg.continuous ht.1 hL hy
      fun s hs ↦ (hg.mono y hs.2).trans hy0
    exact ((hu t).2 χ hχτ hχ t ⟨ht.1, le_rfl⟩).trans (hχy t ⟨ht.1, le_rfl⟩)
  have hge : ∀ t ≥ τ, ξ ≤ u t := fun t ht ↦
    const_le_of_deriv_nonneg (hu t).1 huτ.ge (fun s hs hlt ↦ by
      rw [clampField, min_eq_left (hlt.le.trans hn), max_eq_left hlt.le]
      exact h₀.trans (hf.mono ξ hs.1)) ⟨ht, le_rfl⟩
  refine ⟨u, huτ, fun s hs t ht hst ↦ ?_, fun T ↦ ⟨(hu T).1, (hu T).2, fun t ht y hy hy0 ↦
    hzero T t ht y hy.1 (by rwa [clampField_eq hy])⟩⟩
  have hsol : IsSolution (clampField f ξ n) τ ξ (t + 1) u := ⟨huτ, fun r hr ↦
    ((hu (t + 1)).1 r (Ico_subset_Icc_self hr)).mono Ico_subset_Icc_self⟩
  exact monotoneOn_of_withinBounds hg
    (by rwa [clampField_eq (⟨le_rfl, hn⟩ : ξ ∈ Icc ξ (ξ + n))]) hsol
    (fun r hr ↦ ⟨hge r hr.1, coe_le_barrier_iff.mpr fun y hy ↦
      hzero r r ⟨hr.1, le_rfl⟩ y hy.1 hy.2⟩) ⟨hs, by linarith⟩ ⟨ht, by linarith⟩ hst

/-- **Existence.** From a start with `f τ ξ ≥ 0`, there is a maximal solution between `ξ` and the
barrier. In particular, it does not blow up if the barrier is finite. -/
theorem exists_isMaximalSolution (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) :
    ∃ φ, IsMaximalSolution f τ ξ φ ∧ ∀ t ≥ τ, φ t ∈ Icc (ξ : EReal) (barrier f ξ t) := by
  choose u huτ humono hu using exists_clamped_solution hf h₀
  have hge (n : ℕ) {t : ℝ} (ht : τ ≤ t) : ξ ≤ u n t :=
    (huτ n).ge.trans (humono n self_mem_Ici ht ht)
  have hd (n : ℕ) {t : ℝ} (ht : τ ≤ t) :
      HasDerivWithinAt (u n) (clampField f ξ n t (u n t)) (Ici τ) t := by
    refine ((hu n (t + 1)).1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  have hcont (n : ℕ) : ContinuousOn (u n) (Ici τ) := fun t ht ↦ (hd n ht).continuousWithinAt
  -- a path that is at most `ξ + n` and `ξ + m` up to `t` solves both clamped equations
  have hle {n m : ℕ} {t : ℝ} (ht : τ ≤ t) (hn : u m t ≤ ξ + n) (hm : u m t ≤ ξ + m) :
      u n t ≤ u m t := by
    refine (hu n t).2.1 (u m) (huτ m) (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
    have hs' := humono m hs.1 ht hs.2
    have h := (hu m t).1 s hs
    rwa [clampField_eq ⟨hge m hs.1, hs'.trans hm⟩,
      ← clampField_eq (f := f) (n := n) ⟨hge m hs.1, hs'.trans hn⟩] at h
  have heq {n m : ℕ} {t : ℝ} (ht : τ ≤ t) (hn : u n t < ξ + n) (hm : u m t < ξ + m) :
      u n t = u m t := by
    rcases le_total n m with h | h
    · have h' : (n : ℝ) ≤ m := Nat.cast_le.mpr h
      have h1 := hle (n := m) ht (by linarith) hn.le
      exact le_antisymm (hle ht (by linarith) hm.le) h1
    · have h' : (m : ℝ) ≤ n := Nat.cast_le.mpr h
      have h1 := hle (n := n) ht (by linarith) hm.le
      exact le_antisymm h1 (hle ht (by linarith) hn.le)
  -- the path: `u n t` for any `n` with `u n t < ξ + n`, and infinite if there is none
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → EReal, ∀ t, φ t = ⨅ (n : ℕ) (_ : u n t < ξ + n), (u n t : EReal) :=
    ⟨_, fun _ ↦ rfl⟩
  have hfin {n : ℕ} {t : ℝ} (ht : τ ≤ t) (hn : u n t < ξ + n) : φ t = u n t := by
    rw [hφ]
    exact le_antisymm (iInf₂_le n hn) (le_iInf₂ fun m hm ↦ by rw [heq ht hn hm])
  have hfin' {t : ℝ} (h : φ t ≠ ⊤) : ∃ n : ℕ, u n t < ξ + n := by
    by_contra h'
    push Not at h'
    exact h (by rw [hφ]; exact iInf₂_eq_top.mpr fun n hn ↦ absurd hn (h' n).not_gt)
  have hξ {t : ℝ} (ht : τ ≤ t) : (ξ : EReal) ≤ φ t := by
    rw [hφ]
    exact le_iInf₂ fun n _ ↦ EReal.coe_le_coe_iff.mpr (hge n ht)
  have hnear {n : ℕ} {t : ℝ} (ht : τ ≤ t) (hn : u n t < ξ + n) :
      ∀ᶠ s in 𝓝[Ici τ] t, φ s = u n s := by
    filter_upwards [(hcont n t ht).eventually (gt_mem_nhds hn), self_mem_nhdsWithin]
      with s hs hτs using hfin hτs hs
  refine ⟨φ, ⟨?_, fun t ht ↦ ?_, fun t ht x hx ↦ ?_, fun s hs hinf t hst ↦ ?_⟩, fun t ht ↦
    ⟨hξ ht, le_sInf ?_⟩⟩
  · rw [hfin (n := 1) le_rfl (by rw [huτ]; simp), huτ]
  · by_cases h : φ t = ⊤
    · -- `u n t ≥ ξ + n` for every `n`, so near `t` the path is above every level
      rw [ContinuousWithinAt, h, EReal.tendsto_nhds_top_iff_real]
      intro M
      obtain ⟨n, hn⟩ := exists_nat_gt (M - ξ + 1)
      have hnt : ξ + n ≤ u n t := not_lt.mp fun h' ↦ EReal.coe_ne_top _ ((hfin ht h').symm.trans h)
      filter_upwards [(hcont n t ht).eventually (lt_mem_nhds (by linarith : M < u n t)),
        self_mem_nhdsWithin] with s hs hτs
      by_cases hs' : φ s = ⊤
      · exact hs' ▸ EReal.coe_lt_top M
      obtain ⟨k, hk⟩ := hfin' hs'
      rw [hfin hτs hk, EReal.coe_lt_coe_iff]
      by_contra hcon
      exact (hs.trans_le (hle hτs (by linarith) hk.le)).not_ge (not_lt.mp hcon)
    · obtain ⟨n, hn⟩ := hfin' h
      exact (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
        (hcont n t ht)).congr_of_eventuallyEq (hnear ht hn) (hfin ht hn)
  · obtain ⟨n, hn⟩ := hfin' (hx ▸ EReal.coe_ne_top x)
    have hxu : u n t = x := EReal.coe_injective ((hfin ht hn).symm.trans hx)
    have hd := hd n ht
    rw [clampField_eq ⟨hge n ht, hn.le⟩, hxu] at hd
    exact hd.congr_of_eventuallyEq ((hnear ht hn).mono fun s hs ↦ by simp [hs]) (by simp [hx, hxu])
  · have hs' : φ s = ⊤ := hinf.resolve_right ((EReal.bot_lt_coe ξ).trans_le (hξ hs)).ne'
    rw [hs']
    by_contra h
    obtain ⟨n, hn⟩ := hfin' h
    have hsn := (humono n hs (hs.trans hst) hst).trans_lt hn
    exact EReal.coe_ne_top _ ((hfin hs hsn).symm.trans hs')
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (y - ξ)
    have h := (hu n t).2.2 t ⟨ht, le_rfl⟩ y ⟨hy.1, by linarith⟩ hy.2
    rw [hfin ht (by linarith : u n t < ξ + n)]
    exact EReal.coe_le_coe_iff.mpr h

namespace IsMaximalSolution

variable {φ ψ : ℝ → EReal}

/-- As long as a maximal solution is finite, it is a solution. -/
theorem isSolution (hφ : IsMaximalSolution f τ ξ φ) {T : ℝ}
    (hfin : ∀ s ∈ Ico τ T, φ s ≠ ⊤ ∧ φ s ≠ ⊥) : IsSolution f τ ξ T fun s ↦ (φ s).toReal :=
  ⟨by simp [hφ.init], fun s hs ↦ (hφ.deriv s hs.1 _
    (EReal.coe_toReal (hfin s hs).1 (hfin s hs).2).symm).mono Ico_subset_Ici_self⟩

/-- Up to the time `t`, or up to a blow-up before it, a maximal solution is finite. -/
theorem exists_finite_before (hφ : IsMaximalSolution f τ ξ φ) {t : ℝ} (ht : τ ≤ t) :
    ∃ u ∈ Icc τ t, (u = t ∨ φ u = ⊤ ∨ φ u = ⊥) ∧ ∀ s ∈ Ico τ u, φ s ≠ ⊤ ∧ φ s ≠ ⊥ := by
  by_cases h : ∃ s ∈ Icc τ t, φ s = ⊤ ∨ φ s = ⊥
  · have hcl : IsCompact (Icc τ t ∩ φ ⁻¹' {⊤, ⊥}) :=
      isCompact_Icc.of_isClosed_subset ((hφ.continuousOn.mono Icc_subset_Ici_self)
        |>.preimage_isClosed_of_isClosed isClosed_Icc (toFinite _).isClosed) inter_subset_left
    obtain ⟨u, hu, hmin⟩ := hcl.exists_isLeast (h.imp fun s hs ↦ ⟨hs.1, by simpa using hs.2⟩)
    refine ⟨u, hu.1, Or.inr (by simpa using hu.2), fun s hs ↦ not_or.mp fun h' ↦ ?_⟩
    exact (hmin ⟨⟨hs.1, hs.2.le.trans hu.1.2⟩, by simpa using h'⟩).not_gt hs.2
  · exact ⟨t, ⟨ht, le_rfl⟩, Or.inl rfl, fun s hs ↦ not_or.mp fun h' ↦ h ⟨s, ⟨hs.1, hs.2.le⟩, h'⟩⟩

theorem tendsto_left (hφ : IsMaximalSolution f τ ξ φ) {u : ℝ} (hu : τ < u) :
    Tendsto φ (𝓝[<] u) (𝓝 (φ u)) :=
  (hφ.continuousOn u hu.le).mono_left
    (nhdsWithin_le_iff.mpr (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hu)))

/-- A maximal solution is between `ξ` and the barrier at all times, if it is as long as it is
finite. -/
theorem mem_Icc_barrier_of_withinBounds (hφ : IsMaximalSolution f τ ξ φ) (hf : TimeMonotone f)
    (hW : ∀ u, IsSolution f τ ξ u (fun s ↦ (φ s).toReal) → (∀ s ∈ Ico τ u, φ s ≠ ⊤ ∧ φ s ≠ ⊥) →
      WithinBounds f τ ξ u fun s ↦ (φ s).toReal) {t : ℝ} (ht : τ ≤ t) :
    φ t ∈ Icc (ξ : EReal) (barrier f ξ t) := by
  obtain ⟨u, hu, hinf, hfin⟩ := hφ.exists_finite_before ht
  have htu : φ t = φ u := by
    rcases hinf with rfl | h
    · rfl
    · exact hφ.blowUp u hu.1 h t hu.2
  rw [htu]
  rcases hu.1.eq_or_lt with rfl | hτu
  · rw [hφ.init]
    exact ⟨le_rfl, le_barrier t⟩
  refine isClosed_Icc.mem_of_tendsto (hφ.tendsto_left hτu) ?_
  filter_upwards [Ioo_mem_nhdsLT hτu] with s hs
  have hs' : s ∈ Ico τ u := ⟨hs.1.le, hs.2⟩
  have h := hW u (hφ.isSolution hfin) hfin s hs'
  rw [EReal.coe_toReal (hfin s hs').1 (hfin s hs').2, ← EReal.coe_le_coe_iff,
    EReal.coe_toReal (hfin s hs').1 (hfin s hs').2] at h
  exact ⟨h.1, h.2.trans (monotone_barrier hf (hs.2.le.trans hu.2))⟩

/-- Under (P) and (Z), every maximal solution is between `ξ` and the barrier. -/
theorem mem_Icc_barrier (hφ : IsMaximalSolution f τ ξ φ) (hf : TimeMonotone f)
    (hP : BlockedBelowAbove f τ ξ) (hZ : ZeroPathEqEssLimsup f τ ξ) {t : ℝ} (ht : τ ≤ t) :
    φ t ∈ Icc (ξ : EReal) (barrier f ξ t) :=
  hφ.mem_Icc_barrier_of_withinBounds hf (fun _ h _ ↦ h.withinBounds hf hP hZ) ht

/-- If (Z) holds above `ξ`, and the field is positive on the level `ξ` after `τ`, then a maximal
solution that stays at or above `ξ` is between `ξ` and the barrier. -/
theorem mem_Icc_barrier_of_ge (hφ : IsMaximalSolution f τ ξ φ) (hf : TimeMonotone f)
    (hZ : ∀ x > ξ, zeroPath f x = essLimsup (zeroPath f) x) (hξ : ∀ t > τ, 0 < f t ξ)
    (hge : ∀ t ≥ τ, (ξ : EReal) ≤ φ t) {t : ℝ} (ht : τ ≤ t) :
    φ t ∈ Icc (ξ : EReal) (barrier f ξ t) :=
  hφ.mem_Icc_barrier_of_withinBounds hf (fun _ h hfin ↦ h.withinBounds_of_ge hf hZ hξ
    fun s hs ↦ EReal.coe_le_coe_iff.mp
      ((hge s hs.1).trans_eq (EReal.coe_toReal (hfin s hs).1 (hfin s hs).2).symm)) ht

/-- Two maximal solutions between `ξ` and the barrier agree. -/
theorem eqOn_of_mem_Icc_barrier (hφ : IsMaximalSolution f τ ξ φ) (hψ : IsMaximalSolution f τ ξ ψ)
    (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) (hbφ : ∀ t ≥ τ, φ t ∈ Icc (ξ : EReal) (barrier f ξ t))
    (hbψ : ∀ t ≥ τ, ψ t ∈ Icc (ξ : EReal) (barrier f ξ t)) : EqOn φ ψ (Ici τ) := by
  intro t ht
  obtain ⟨u, hu, hinf, hfin⟩ := hφ.exists_finite_before ht
  obtain ⟨v, hv, hinf', hfin'⟩ := hψ.exists_finite_before ht
  wlog huv : u ≤ v generalizing φ ψ u v
  · exact (this hψ hφ hbψ hbφ v hv hinf' hfin' u hu hinf hfin (le_of_not_ge huv)).symm
  have hW {χ : ℝ → EReal} {r : ℝ} (hb : ∀ t ≥ τ, χ t ∈ Icc (ξ : EReal) (barrier f ξ t))
      (hfin : ∀ s ∈ Ico τ r, χ s ≠ ⊤ ∧ χ s ≠ ⊥) : WithinBounds f τ ξ r fun s ↦ (χ s).toReal :=
    fun s hs ↦ by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfin s hs).1 (hfin s hs).2]
      exact hb s hs.1
  -- the two agree before `u`, so at `u`
  have heq : φ u = ψ u := by
    rcases hu.1.eq_or_lt with rfl | hτu
    · rw [hφ.init, hψ.init]
    refine tendsto_nhds_unique (hφ.tendsto_left hτu) ((hψ.tendsto_left hτu).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hτu] with s hs
    have hs' : s ∈ Ico τ u := ⟨hs.1.le, hs.2⟩
    have hs'' : s ∈ Ico τ v := ⟨hs.1.le, hs.2.trans_le huv⟩
    have h := eqOn_of_withinBounds hf h₀ (hφ.isSolution hfin) (hW hbφ hfin)
      (hψ.isSolution hfin') (hW hbψ hfin') ⟨hs'.1, lt_min hs'.2 hs''.2⟩
    rw [← EReal.coe_toReal (hfin s hs').1 (hfin s hs').2,
      ← EReal.coe_toReal (hfin' s hs'').1 (hfin' s hs'').2]
    exact congrArg _ h.symm
  rcases hinf with rfl | h
  · exact heq
  · rw [hφ.blowUp u hu.1 h t hu.2, hψ.blowUp u hu.1 (heq ▸ h) t hu.2, heq]

/-- **Uniqueness.** Under (P) and (Z), any two maximal solutions agree. -/
theorem eqOn (hφ : IsMaximalSolution f τ ξ φ) (hψ : IsMaximalSolution f τ ξ ψ)
    (hf : TimeMonotone f) (hP : BlockedBelowAbove f τ ξ) (hZ : ZeroPathEqEssLimsup f τ ξ) :
    EqOn φ ψ (Ici τ) :=
  hφ.eqOn_of_mem_Icc_barrier hψ hf (hP.nonneg hf) (fun _ ↦ hφ.mem_Icc_barrier hf hP hZ)
    fun _ ↦ hψ.mem_Icc_barrier hf hP hZ

end IsMaximalSolution

/-- **Existence and uniqueness at or above the start.** Let (Z) hold above `ξ`, and let the field be
positive on the level `ξ` after `τ`. Then there is exactly one maximal solution that stays at or
above `ξ`. The field below `ξ` plays no part. -/
theorem existsUnique_isMaximalSolution_of_ge (hf : TimeMonotone f)
    (hZ : ∀ x > ξ, zeroPath f x = essLimsup (zeroPath f) x) (hξ : ∀ t > τ, 0 < f t ξ) :
    ∃ φ, IsMaximalSolution f τ ξ φ ∧ (∀ t ≥ τ, (ξ : EReal) ≤ φ t) ∧
      ∀ ψ, IsMaximalSolution f τ ξ ψ → (∀ t ≥ τ, (ξ : EReal) ≤ ψ t) → EqOn ψ φ (Ici τ) := by
  have h₀ := hf.nonneg_of_forall_gt hξ
  obtain ⟨φ, hφ, hb⟩ := exists_isMaximalSolution hf h₀
  exact ⟨φ, hφ, fun t ht ↦ (hb t ht).1, fun ψ hψ hge ↦ hψ.eqOn_of_mem_Icc_barrier hφ hf h₀
    (fun _ ↦ hψ.mem_Icc_barrier_of_ge hf hZ hξ hge) hb⟩

/-- If the barrier is finite, one function solves the equation on `[τ, T)` for every `T`. -/
theorem exists_isSolution_forall (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hB : ∀ t ≥ τ, barrier f ξ t ≠ ⊤) : ∃ φ, ∀ T, IsSolution f τ ξ T φ := by
  obtain ⟨φ, hφ, hb⟩ := exists_isMaximalSolution hf h₀
  exact ⟨_, fun T ↦ hφ.isSolution fun s hs ↦ ⟨((hb s hs.1).2.trans_lt (hB s hs.1).lt_top).ne,
    ((EReal.bot_lt_coe ξ).trans_le (hb s hs.1).1).ne'⟩⟩

end TimeMonotoneODEs
