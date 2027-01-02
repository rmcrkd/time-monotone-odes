/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.LimitSharpness
public import TimeMonotoneODEs.Appendices.ZeroPath

/-!
# Which paths are singular limits

Every non-decreasing path is one: it is the barrier of a time-monotone field with (C). The field is
the distance to the completed graph along the lines `t + x = c`, positive below the graph and
negative above it. Each of these lines crosses the graph once, as in Minty's theorem on maximal
monotone operators.

## Main statements

* `exists_field_barrier_eq`: the field, which is Lipschitz in the level.
* `exists_singularLimit_eq`: the solutions of `ε x' = f (t, x)` converge to the path.

## References

* `maths/appendices/g-solution-space.md`, Proposition 9
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

variable {τ ξ : ℝ}

/-- **Which paths are barriers.** Every non-decreasing, left-continuous path after the time `τ`,
with values in `[ξ, ∞]`, is the barrier of a time-monotone field with (C) that is Lipschitz in the
level. -/
theorem exists_field_barrier_eq {B : ℝ → EReal} (hm : MonotoneOn B (Ioi τ))
    (hc : ∀ t > τ, ContinuousWithinAt B (Iio t) t) (hξ : ∀ t > τ, (ξ : EReal) ≤ B t) :
    ∃ f, TimeMonotone f ∧ (∀ t, LipschitzWith 1 (f t)) ∧ 0 ≤ f τ ξ ∧
      (∀ t > τ, barrier f ξ t = B t) ∧ StrictBarrierEqRightLim f τ ξ := by
  -- up to the time `τ`, let the path be `ξ`
  obtain ⟨A, hA⟩ : ∃ A : ℝ → EReal, ∀ t, A t = if t ≤ τ then (ξ : EReal) else B t :=
    ⟨_, fun _ ↦ rfl⟩
  have hAl {t : ℝ} (h : t ≤ τ) : A t = ξ := by rw [hA, ite_eq_left h]
  have hAr {t : ℝ} (h : τ < t) : A t = B t := by rw [hA, ite_eq_right h.not_ge]
  have hAξ (t : ℝ) : (ξ : EReal) ≤ A t :=
    (le_or_gt t τ).elim (fun h ↦ (hAl h).ge) fun h ↦ hAr h ▸ hξ t h
  have hAm : Monotone A := fun s t hst ↦ by
    rcases le_or_gt s τ with h | h
    · exact hAl h ▸ hAξ t
    · rw [hAr h, hAr (h.trans_le hst)]
      exact hm h (h.trans_le hst) hst
  have hAc {t : ℝ} {y : EReal} (h : ∀ s < t, A s ≤ y) : A t ≤ y := by
    rcases le_or_gt t τ with ht | ht
    · exact (hAl ht).trans_le ((hAξ (t - 1)).trans (h _ (sub_one_lt t)))
    · refine hAr ht ▸ le_of_tendsto (hc t ht) ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs using hAr hs.1 ▸ h s hs.2
  -- the line `t + x = c` crosses the completed graph at the time `P c`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Set ℝ, ∀ c s, s ∈ Q c ↔ A s ≤ ((c - s : ℝ) : EReal) :=
    ⟨fun c ↦ {s | A s ≤ ((c - s : ℝ) : EReal)}, fun _ _ ↦ Iff.rfl⟩
  have hQd {c r s : ℝ} (hs : s ∈ Q c) (h : r ≤ s) : r ∈ Q c := (hQ c r).mpr <|
    (hAm h).trans (((hQ c s).mp hs).trans (EReal.coe_le_coe_iff.mpr (by linarith)))
  have hQne (c : ℝ) : (Q c).Nonempty := ⟨min τ (c - ξ), (hQ _ _).mpr <| by
    rw [hAl (min_le_left _ _), EReal.coe_le_coe_iff]
    linarith [min_le_right τ (c - ξ)]⟩
  have hQb (c : ℝ) : BddAbove (Q c) := ⟨c - ξ, fun s hs ↦ by
    linarith [EReal.coe_le_coe_iff.mp ((hAξ s).trans ((hQ c s).mp hs))]⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, ∀ c, P c = sSup (Q c) := ⟨_, fun _ ↦ rfl⟩
  have hPlt {c s : ℝ} (h : s < P c) : s ∈ Q c := by
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup (hQne c) (hP c ▸ h)
    exact hQd hr hsr.le
  have hPle {c s : ℝ} : s ≤ P c ↔ s ∈ Q c := by
    refine ⟨fun h ↦ h.lt_or_eq.elim hPlt ?_, fun h ↦ hP c ▸ le_csSup (hQb c) h⟩
    rintro rfl
    refine (hQ _ _).mpr (EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ hAc fun s hs ↦ ?_)
    have hz := EReal.coe_lt_coe_iff.mp hz
    refine (hAm (le_max_left s (c - z))).trans (((hQ c _).mp (hPlt (max_lt hs ?_))).trans ?_)
    · linarith
    · exact EReal.coe_le_coe_iff.mpr (by linarith [le_max_right s (c - z)])
  have hPm : Monotone P := fun c d h ↦ hPle.mpr <| (hQ _ _).mpr <|
    ((hQ _ _).mp (hPle.mp le_rfl)).trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hPh {c d : ℝ} (h : c ≤ d) : P d ≤ P c + (d - c) := sub_le_iff_le_add.mp <| hPle.mpr <|
    (hQ _ _).mpr <| (hAm (by linarith)).trans <| ((hQ _ _).mp (hPle.mp le_rfl)).trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
  have hPL : LipschitzWith 1 P := LipschitzWith.of_le_add fun c d ↦ by
    rcases le_total c d with h | h
    · exact (hPm h).trans (le_add_of_nonneg_right dist_nonneg)
    · exact (hPh h).trans_eq (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)])
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ t x, f t x = t - P (t + x) := ⟨_, fun _ _ ↦ rfl⟩
  have hf0 {t x : ℝ} : f t x ≤ 0 ↔ A t ≤ x := by
    rw [hf, sub_nonpos, hPle, hQ, add_sub_cancel_left]
  have hfneg {s t x : ℝ} (hts : t < s) (h : A s ≤ ((t + x - s : ℝ) : EReal)) : f t x < 0 := by
    rw [hf, sub_neg]
    exact hts.trans_le (hPle.mpr ((hQ _ _).mpr h))
  have hbar : barrier f ξ = A := funext fun t ↦ by
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ hf0.mp hx.2)
    rcases eq_or_ne (A t) ⊤ with h | h
    · exact h ▸ le_top
    have e := EReal.coe_toReal h ((EReal.bot_lt_coe ξ).trans_le (hAξ t)).ne'
    exact (iInf₂_le (A t).toReal
      ⟨EReal.coe_le_coe_iff.mp (e ▸ hAξ t), hf0.mpr e.ge⟩).trans_eq e
  refine ⟨f, ⟨?_, fun s t hst x ↦ ?_⟩, fun t ↦ ?_, ?_, fun t ht ↦ hbar ▸ hAr ht, fun t _ ↦ ?_⟩
  · simp only [uncurry_def, hf]
    exact continuous_fst.sub (hPL.continuous.comp (continuous_fst.add continuous_snd))
  · rw [hf, hf]
    linarith [hPh (add_le_add_left hst x)]
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [hf, hf, dist_sub_left]
    simpa using hPL.dist_le_mul (t + x) (t + y)
  · rw [hf, sub_nonneg]
    by_contra! h
    obtain ⟨s, hs, hsP⟩ := exists_between h
    have := EReal.coe_le_coe_iff.mp ((hAξ s).trans ((hQ _ _).mp (hPlt hsP)))
    linarith
  -- just above the right limit, the field is negative
  rw [hbar]
  refine le_antisymm (not_lt.mp fun h ↦ ?_) (le_iInf₂ fun x ⟨_, hx⟩ ↦ ?_)
  · obtain ⟨y, hy, hy'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨z, hyz, hz⟩ := EReal.lt_iff_exists_real_btwn.mp hy'
    have hyz := EReal.coe_lt_coe_iff.mp hyz
    obtain ⟨s, hsy, hs⟩ := (((hAm.tendsto_rightLim t).eventually_lt_const hy).and
      (Ioo_mem_nhdsGT (by linarith : t < t + (z - y)))).exists
    refine hz.not_ge (iInf₂_le_of_le (y + (s - t)) ⟨?_, hfneg hs.1 ?_⟩ ?_)
    · linarith [EReal.coe_le_coe_iff.mp ((hAξ s).trans hsy.le), hs.1]
    · exact hsy.le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    · exact EReal.coe_le_coe_iff.mpr (by linarith [hs.2])
  · rw [hf, sub_neg] at hx
    obtain ⟨s, hts, hs⟩ := exists_between hx
    exact (hAm.rightLim_le hts).trans (((hQ _ _).mp (hPlt hs)).trans
      (EReal.coe_le_coe_iff.mpr (by linarith)))

/-- **Which paths are singular limits.** Every path of this kind is the limit of the solutions of
`ε x' = f (t, x)`, for one time-monotone field that is Lipschitz in the level: their graphs converge
to its completed graph. -/
theorem exists_singularLimit_eq {B : ℝ → EReal} (hm : MonotoneOn B (Ioi τ))
    (hc : ∀ t > τ, ContinuousWithinAt B (Iio t) t) (hξ : ∀ t > τ, (ξ : EReal) ≤ B t) :
    ∃ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → EReal), TimeMonotone f ∧ (∀ t, LipschitzWith 1 (f t)) ∧
      (∀ t > τ, barrier f ξ t = B t) ∧
      (∀ ε > 0, IsMaximalSolution (fun t x ↦ f t x / ε) τ ξ (φ ε)) ∧
      TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ) := by
  obtain ⟨f, hf, hL, h₀, hB, hC⟩ := exists_field_barrier_eq hm hc hξ
  obtain ⟨φ, hφ⟩ := exists_singularFamily_add_const hf h₀ (c := fun _ ↦ 0) tendsto_const_nhds
    fun _ _ ↦ le_rfl
  exact ⟨f, φ, hf, hL, hB, fun ε hε ↦ by simpa using hφ.solution ε hε, singularLimit_graph hφ hC⟩

end TimeMonotoneODEs
