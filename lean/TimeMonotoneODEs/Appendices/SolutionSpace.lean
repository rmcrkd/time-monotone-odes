/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.MaximalSolution
public import TimeMonotoneODEs.Appendices.Monotone
public import TimeMonotoneODEs.Appendices.SolutionSpace.Field

/-!
# The solution space

Every non-decreasing `C¹` path that is defined for all later times, or tends to `∞` in finite time,
is the unique solution of a time-monotone equation with (Z).

## Main statements

* `IsMonotonePath.exists_field`: the field, with a non-decreasing zero path, so with (Z).
* `IsMonotonePath.exists_continuous_zeroPath_iff`: the zero path can be continuous if and only if
  the path is strictly increasing.
* `IsMaximalSolution.isMonotonePath`: the converse.
* `exists_separable_field`: fields `ϑ t - w x`.
* `IsSolution.not_continuousWithinAt_zeroPath`: where a solution is constant after a rise, the zero
  path jumps.
* `uniqueFrom_of_antitone`: Peano's uniqueness theorem, for fields that are non-increasing in the
  level; `IsMaximalSolution.uniqueFrom_of_antitone_near`: the same near a solution.

## References

* `maths/appendices/g-solution-space.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Two functions with the same start agree if the distance between them never grows. -/
theorem eqOn_of_mul_deriv_nonpos {φ₁ φ₂ v₁ v₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : ∀ s ∈ Ico a b, HasDerivWithinAt φ₁ (v₁ s) (Ico a b) s)
    (h₂ : ∀ s ∈ Ico a b, HasDerivWithinAt φ₂ (v₂ s) (Ico a b) s) (ha : φ₁ a = φ₂ a)
    (h : ∀ s ∈ Ico a b, (φ₁ s - φ₂ s) * (v₁ s - v₂ s) ≤ 0) : EqOn φ₁ φ₂ (Ico a b) := fun t ht ↦ by
  have hd {s : ℝ} (hs : s ∈ Ico a b) : HasDerivWithinAt (fun s ↦ (φ₁ s - φ₂ s) ^ 2)
      (2 * (φ₁ s - φ₂ s) * (v₁ s - v₂ s)) (Ico a b) s := by
    simpa [Pi.pow_def, Pi.sub_def] using ((h₁ s hs).sub (h₂ s hs)).pow 2
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico a b)
    (fun s hs ↦ (hd hs).continuousWithinAt)
    (fun s hs ↦ (hd (interior_subset hs)).mono interior_subset) fun s hs ↦ by
      linarith [h s (interior_subset hs)]
  have := hanti ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
  simpa [ha, sub_eq_zero, sq_nonpos_iff] using this

/-- **Peano's uniqueness theorem.** If `f t ·` is non-increasing for every `t`, solutions are unique
from every start. -/
theorem uniqueFrom_of_antitone (hf : ∀ t, Antitone (f t)) (τ ξ : ℝ) : UniqueFrom f τ ξ :=
  fun T₁ T₂ φ₁ φ₂ h₁ h₂ ↦ eqOn_of_mul_deriv_nonpos
    (fun s hs ↦ (h₁.deriv s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩).mono
      (Ico_subset_Ico_right (min_le_left _ _)))
    (fun s hs ↦ (h₂.deriv s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩).mono
      (Ico_subset_Ico_right (min_le_right _ _))) (h₁.init.trans h₂.init.symm) fun s _ ↦ by
      rcases le_total (φ₁ s) (φ₂ s) with h | h <;> nlinarith [hf s h]

/-- Peano's uniqueness theorem near a solution: it is enough that the field is non-increasing in the
level from one unit below the solution. -/
theorem IsMaximalSolution.uniqueFrom_of_antitone_near {φ : ℝ → EReal}
    (hφ : IsMaximalSolution f τ ξ φ) (hbot : ∀ t ≥ τ, ⊥ < φ t)
    (hf : ∀ t ≥ τ, ∀ x y : ℝ, x ≤ y → φ t ≤ ((x + 1 : ℝ) : EReal) → f t y ≤ f t x) :
    UniqueFrom f τ ξ := by
  have hcoe {t : ℝ} (ht : τ ≤ t) (h : φ t < ⊤) : ((φ t).toReal : EReal) = φ t :=
    EReal.coe_toReal h.ne (hbot t ht).ne'
  -- the times at which a solution agrees with `φ` are closed, and open to the right
  have key {T : ℝ} {ψ : ℝ → ℝ} (hψ : IsSolution f τ ξ T ψ) {t : ℝ} (ht : t ∈ Ico τ T) :
      φ t = ψ t := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (s := {s | φ s = ψ s}) ?_
      (hφ.init.trans (congrArg _ hψ.init.symm)) (fun s ⟨hs, hsI⟩ y hy ↦ ?_) ⟨ht.1, le_rfl⟩
    · rw [inter_comm]
      exact ((hφ.continuousOn.mono Icc_subset_Ici_self).prodMk
        (continuous_coe_real_ereal.comp_continuousOn (hψ.continuousOn.mono fun s hs ↦
          ⟨hs.1, hs.2.trans_lt ht.2⟩))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    have hs : φ s = ψ s := hs
    have hsT : s < T := hsI.2.trans ht.2
    have hsub : Ici s ⊆ Ici τ := Ici_subset_Ici.mpr hsI.1
    have htop : ∀ᶠ r in 𝓝[≥] s, φ r < ⊤ :=
      ((hφ.continuousOn s hsI.1).mono hsub).eventually_lt_const (hs ▸ EReal.coe_lt_top _)
    have hnear : ∀ᶠ r in 𝓝[≥] s, |(φ r).toReal - ψ r| < 1 := by
      refine (((hφ.deriv s hsI.1 _ hs).continuousWithinAt.mono hsub).sub
        ((hψ.continuousOn s ⟨hsI.1, hsT⟩).mono_of_mem_nhdsWithin (mem_of_superset
          (Ico_mem_nhdsGE hsT) (Ico_subset_Ico_left hsI.1)))).abs.eventually_lt_const ?_
      simp [hs]
    obtain ⟨e, he, hsube⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((htop.and hnear).and (Ico_mem_nhdsGE (lt_min hy hsT)))
    have he : s < e := he
    have heq := eqOn_of_mul_deriv_nonpos (φ₁ := fun r ↦ (φ r).toReal) (φ₂ := ψ)
      (fun r hr ↦ (hφ.deriv r (hsI.1.trans hr.1) _ (hcoe (hsI.1.trans hr.1)
        (hsube hr).1.1).symm).mono fun u hu ↦ hsub hu.1)
      (fun r hr ↦ (hψ.deriv r ⟨hsI.1.trans hr.1, (hsube hr).2.2.trans_le (min_le_right _ _)⟩).mono
        fun u hu ↦ ⟨hsI.1.trans hu.1, (hsube hu).2.2.trans_le (min_le_right _ _)⟩)
      (by simp [hs]) fun r hr ↦ by
        have hrτ := hsI.1.trans hr.1
        obtain ⟨⟨hrt, hr1⟩, -⟩ := hsube hr
        have hr1 := abs_lt.mp hr1
        have h1 {x : ℝ} (hx : (φ r).toReal ≤ x + 1) : φ r ≤ ((x + 1 : ℝ) : EReal) :=
          hcoe hrτ hrt ▸ EReal.coe_le_coe_iff.mpr hx
        rcases le_total (φ r).toReal (ψ r) with h | h <;>
          nlinarith [hf r hrτ _ _ h (h1 (by linarith))]
    have hm : (s + e) / 2 ∈ Ico s e := ⟨by linarith, by linarith⟩
    refine ⟨(s + e) / 2, ?_, by linarith, ((hsube hm).2.2.trans_le (min_le_left _ _)).le⟩
    exact (hcoe (hsI.1.trans hm.1) (hsube hm).1.1).symm.trans (congrArg _ (heq hm))
  exact fun T₁ T₂ φ₁ φ₂ h₁ h₂ t ht ↦ EReal.coe_eq_coe_iff.mp <|
    (key h₁ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).symm.trans
      (key h₂ ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)

/-- A non-decreasing `C¹` path from `(τ, ξ)`, defined for all later times, or tending to `∞` in
finite time. As for maximal solutions, it is a path on `[τ, ∞)` with values in the extended reals,
and it stays infinite once it has blown up. -/
structure IsMonotonePath (τ ξ : ℝ) (φ : ℝ → EReal) : Prop where
  init : φ τ = ξ
  continuousOn : ContinuousOn φ (Ici τ)
  monotoneOn : MonotoneOn φ (Ici τ)
  contDiffOn : ContDiffOn ℝ 1 (fun t ↦ (φ t).toReal) {t | τ ≤ t ∧ φ t ≠ ⊤}

/-- The Godunov flux `G` of the slope of the path, as a function of the level: `G a x` is the least
slope of the path between the levels `a` and `x`, or the greatest if `x ≤ a`. It is considered only
for the levels `a` that the path comes to or passes. -/
theorem IsMonotonePath.exists_flux {φ : ℝ → EReal} (hφ : IsMonotonePath τ ξ φ) :
    ∃ G : ℝ → ℝ → ℝ, ContinuousOn (uncurry G) {q | ∃ s ≥ τ, (q.1 : EReal) ≤ φ s} ∧
      (∀ a : ℝ, (∃ s ≥ τ, (a : EReal) ≤ φ s) → Antitone (G a) ∧ (∀ a' ≤ a, ∀ x, G a' x ≤ G a x) ∧
        ∀ x < a, 0 < G a x) ∧
      (∀ a x, 0 ≤ G a x) ∧ ∀ t ≥ τ, ∀ x : ℝ, φ t = x →
        HasDerivWithinAt (fun s ↦ (φ s).toReal) (G x x) (Ici τ) t := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, ∀ t, p t = (φ t).toReal := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = {t | τ ≤ t ∧ φ t ≠ ⊤} := ⟨_, rfl⟩
  have hge {t : ℝ} (ht : τ ≤ t) : (ξ : EReal) ≤ φ t :=
    hφ.init ▸ hφ.monotoneOn self_mem_Ici ht ht
  have hpφ {t : ℝ} (ht : t ∈ D) : (p t : EReal) = φ t := by
    rw [hD] at ht
    rw [hp, EReal.coe_toReal ht.2 ((EReal.bot_lt_coe ξ).trans_le (hge ht.1)).ne']
  have hDτ : D ⊆ Ici τ := hD ▸ fun t ht ↦ ht.1
  have hτD : τ ∈ D := hD ▸ ⟨le_rfl, hφ.init ▸ EReal.coe_ne_top ξ⟩
  have hpm : MonotoneOn p D := fun s hs t ht hst ↦ EReal.coe_le_coe_iff.mp <| by
    rw [hpφ hs, hpφ ht]
    exact hφ.monotoneOn (hDτ hs) (hDτ ht) hst
  have hDo : D.OrdConnected := ⟨fun s hs t ht r hr ↦ hD ▸ ⟨(hDτ hs).trans hr.1, fun h ↦
    (hD ▸ ht).2 (top_le_iff.mp (h ▸ hφ.monotoneOn ((hDτ hs).trans hr.1) (hDτ ht) hr.2))⟩⟩
  have hDn {t : ℝ} (ht : t ∈ D) : D ∈ 𝓝[Ici τ] t := by
    have h := (hφ.continuousOn t (hDτ ht)).eventually_lt_const (hD ▸ ht).2.lt_top
    filter_upwards [h, self_mem_nhdsWithin] with s hs hs'
    exact hD ▸ ⟨hs', hs.ne⟩
  -- the path comes to every level between its start and its values
  have hivt {x : ℝ} (hx : ∃ t ≥ τ, (x : EReal) ≤ φ t) : ∃ s ∈ D, x ≤ p s := by
    obtain ⟨t, ht, hx⟩ := hx
    rcases le_total x ξ with h | h
    · exact ⟨τ, hτD, by rwa [hp, hφ.init, EReal.toReal_coe]⟩
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht (hφ.continuousOn.mono Icc_subset_Ici_self)
      ⟨hφ.init.trans_le (EReal.coe_le_coe_iff.mpr h), hx⟩
    exact ⟨s, hD ▸ ⟨hs.1, e ▸ EReal.coe_ne_top x⟩, by rw [hp, e, EReal.toReal_coe]⟩
  have hu : UniqueDiffOn ℝ D := by
    obtain ⟨e, he, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hDn hτD)
    refine uniqueDiffOn_convex hDo.convex ((nonempty_Ioo.mpr he).mono ?_)
    exact interior_Ico (a := τ) (b := e) ▸ interior_mono hsub
  have hC : ContDiffOn ℝ 1 p D := hD ▸ (funext hp ▸ hφ.contDiffOn)
  have hd {t : ℝ} (ht : t ∈ D) := (hC.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  obtain ⟨g, M, hg₀, hgp, hpM, hgc, hgM, hgpos⟩ := exists_slope_of_level hDo ⟨hτD, hDτ⟩
    (fun t ht ↦ hd ht) (hC.continuousOn_derivWithin hu le_rfl) hpm fun ⟨C, hC⟩ ↦
      hDτ.antisymm fun t ht ↦ by
        by_contra h
        have htop : φ t = ⊤ := by
          by_contra h'
          exact h (hD ▸ ⟨ht, h'⟩)
        obtain ⟨s, hs, hCs⟩ := hivt (x := C + 1) ⟨t, ht, htop ▸ le_top⟩
        linarith [hC (mem_image_of_mem p hs)]
  obtain ⟨G, hGc, hGa, hGx, hGg, hG₀, hGle⟩ := TimeMonotoneODEs.exists_flux hg₀ hgc hgM
  have haM {a : ℝ} (ha : ∃ s ≥ τ, (a : EReal) ≤ φ s) : (a : EReal) < M := by
    obtain ⟨s, hs, h⟩ := hivt ha
    exact (EReal.coe_le_coe_iff.mpr h).trans_lt (hpM s hs)
  refine ⟨G, hGc.mono fun q ↦ haM, fun a ha ↦ ⟨hGx a (haM ha), fun a' h x ↦ hGa a' a x h (haM ha),
    fun x hx ↦ ?_⟩, hG₀, fun t ht x hx ↦ ?_⟩
  · obtain ⟨s, hs, has⟩ := hivt ha
    obtain ⟨y, hy, hgy⟩ := hgpos x a s hs has hx
    exact hgy.trans_le (hGle a x y (haM ha) hy)
  · have htD : t ∈ D := hD ▸ ⟨ht, hx ▸ EReal.coe_ne_top x⟩
    obtain rfl : p t = x := by rw [hp, hx, EReal.toReal_coe]
    rw [hGg _ (hpM t htD), hgp t htD, ← funext hp]
    exact (hd htD).mono_of_mem_nhdsWithin (hDn htD)

/-- The field of a path: the Godunov flux of the slope, as a function of the level, from the path to
the level `x`. Ahead of the path, its distance is taken off, so that the zero path is continuous if
the path is strictly increasing. -/
theorem IsMonotonePath.exists_field_aux {φ : ℝ → EReal} (hφ : IsMonotonePath τ ξ φ) :
    ∃ f, TimeMonotone f ∧ Monotone (zeroPath f) ∧ IsMaximalSolution f τ ξ φ ∧ UniqueFrom f τ ξ ∧
      ((∀ t ≥ τ, φ t ≠ ⊤) → ∀ t, Antitone (f t)) ∧
      (StrictMonoOn φ {t | τ ≤ t ∧ φ t ≠ ⊤} → Continuous (zeroPath f)) := by
  have hge {t : ℝ} (ht : τ ≤ t) : (ξ : EReal) ≤ φ t :=
    hφ.init ▸ hφ.monotoneOn self_mem_Ici ht ht
  have hbot {t : ℝ} (ht : τ ≤ t) : φ t ≠ ⊥ := ((EReal.bot_lt_coe ξ).trans_le (hge ht)).ne'
  obtain ⟨G, hGc, hGa, hG₀, hGd⟩ := hφ.exists_flux
  -- the path is continued to earlier times, as a line
  obtain ⟨A, hA⟩ : ∃ A : ℝ → EReal, ∀ t, A t = if t ≤ τ then ((ξ + (t - τ) : ℝ) : EReal) else
    φ (max t τ) := ⟨_, fun _ ↦ rfl⟩
  have hAl {t : ℝ} (h : t ≤ τ) : A t = ((ξ + (t - τ) : ℝ) : EReal) := by rw [hA, ite_eq_left h]
  have hAr {t : ℝ} (h : τ ≤ t) : A t = φ t := by
    rcases h.eq_or_lt with rfl | h
    · rw [hAl le_rfl, sub_self, add_zero, hφ.init]
    · rw [hA, ite_eq_right h.not_ge, max_eq_left h.le]
  have hAc : Continuous A := by
    rw [funext hA]
    exact Continuous.if_le (continuous_coe_real_ereal.comp (by fun_prop))
      (hφ.continuousOn.comp_continuous (by fun_prop) fun t ↦ le_max_right t τ)
      continuous_id continuous_const fun t ht ↦ by simp [ht, hφ.init]
  have hAm : Monotone A := fun s t hst ↦ by
    rcases le_total t τ with h | h
    · rw [hAl h, hAl (hst.trans h), EReal.coe_le_coe_iff]
      linarith
    rcases le_total s τ with h' | h'
    · rw [hAl h', hAr h]
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hge h)
    · rw [hAr h, hAr h']
      exact hφ.monotoneOn h' h hst
  have hAbot (t : ℝ) : ⊥ < A t := by
    rcases le_total t τ with h | h
    · exact hAl h ▸ EReal.bot_lt_coe _
    · exact hAr h ▸ (hbot h).bot_lt
  -- if the path blows up, only the levels up to `x + 1` count behind it
  obtain ⟨B, hBc, hB, hBt, hBφ⟩ : ∃ B : ℝ → EReal, Continuous B ∧
      (∀ x, ((x + 1 : ℝ) : EReal) ≤ B x) ∧ (∀ t x, min (A t) (B x) ≠ ⊤) ∧
      ((∀ t ≥ τ, φ t ≠ ⊤) → ∀ x, B x = ⊤) := by
    by_cases h : ∀ t ≥ τ, φ t ≠ ⊤
    · refine ⟨fun _ ↦ ⊤, continuous_const, fun _ ↦ le_top, fun t x ↦ ?_, fun _ _ ↦ rfl⟩
      rw [min_eq_left le_top]
      rcases le_total t τ with h' | h'
      · exact hAl h' ▸ EReal.coe_ne_top _
      · exact hAr h' ▸ h t h'
    · exact ⟨fun x ↦ ((x + 1 : ℝ) : EReal), continuous_coe_real_ereal.comp (by fun_prop),
        fun _ ↦ le_rfl, fun t x ↦ ((min_le_right _ _).trans_lt (EReal.coe_lt_top _)).ne,
        fun h' ↦ absurd h' h⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ → ℝ, ∀ t x, (a t x : EReal) = min (A t) (B x) :=
    ⟨fun t x ↦ (min (A t) (B x)).toReal, fun t x ↦ EReal.coe_toReal (hBt t x)
      (lt_min (hAbot t) ((EReal.bot_lt_coe _).trans_le (hB x))).ne'⟩
  have hac : Continuous (uncurry a) := EReal.isEmbedding_coe.continuous_iff.mpr <| by
    simp only [Function.comp_def, uncurry_def, ha]
    exact (hAc.comp continuous_fst).min (hBc.comp continuous_snd)
  have ham {s t : ℝ} (hst : s ≤ t) (x : ℝ) : a s x ≤ a t x := EReal.coe_le_coe_iff.mp <| by
    rw [ha, ha]
    exact min_le_min_right _ (hAm hst)
  have hap (t x : ℝ) : ∃ s ≥ τ, (a t x : EReal) ≤ φ s :=
    ⟨max t τ, le_max_right t τ, by
      rw [ha, ← hAr (le_max_right t τ)]
      exact (min_le_left _ _).trans (hAm (le_max_left t τ))⟩
  have haA {t x : ℝ} (h : A t ≤ ((x + 1 : ℝ) : EReal)) : (a t x : EReal) = A t := by
    rw [ha, min_eq_left (h.trans (hB x))]
  have hle1 {t x : ℝ} (h : A t ≤ x) : A t ≤ ((x + 1 : ℝ) : EReal) :=
    h.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hax {t x : ℝ} (h : x < A t) : x < a t x := EReal.coe_lt_coe_iff.mp <| by
    rw [ha]
    exact lt_min h ((EReal.coe_lt_coe_iff.mpr (lt_add_one x)).trans_le (hB x))
  -- the field `F`, and its positive part
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, ∀ t x, F t x = G (a t x) x - max (x - a t x) 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hFm : TimeMonotone F := by
    refine ⟨?_, fun s t hst x ↦ ?_⟩
    · simp only [uncurry_def, hF]
      have hac' : Continuous fun q : ℝ × ℝ ↦ a q.1 q.2 := hac
      exact (hGc.comp_continuous (hac'.prodMk continuous_snd) fun q ↦ hap q.1 q.2).sub
        (by fun_prop)
    · rw [hF, hF]
      have := (hGa _ (hap t x)).2.1 _ (ham hst x) x
      have := ham hst x
      gcongr
  have hFx {t x y : ℝ} (hxy : x ≤ y) (h : a t x = a t y) : F t y ≤ F t x := by
    rw [hF, hF, h]
    have := (hGa _ (hap t y)).1 hxy
    gcongr
  have hFA {t x y : ℝ} (hxy : x ≤ y) (h : A t ≤ ((x + 1 : ℝ) : EReal)) : F t y ≤ F t x :=
    hFx hxy <| EReal.coe_eq_coe_iff.mp <| (haA h).trans
      (haA (h.trans (EReal.coe_le_coe_iff.mpr (by linarith)))).symm
  have hFpos {t x : ℝ} (h : F t x ≤ 0) : A t ≤ x := by
    by_contra! hx
    have hx := hax hx
    rw [hF, max_eq_right (by linarith), sub_zero] at h
    exact h.not_gt ((hGa _ (hap t x)).2.2 x hx)
  have hζ : zeroPath (fun t x ↦ max (F t x) 0) = zeroPath F := by
    ext x
    simp [zeroPath]
  have hsol : IsMaximalSolution (fun t x ↦ max (F t x) 0) τ ξ φ := by
    refine ⟨hφ.init, hφ.continuousOn, fun t ht x hx ↦ ?_, fun s hs hsφ t ht ↦ ?_⟩
    · have h : a t x = x := EReal.coe_eq_coe_iff.mp <|
        (haA (hle1 ((hAr ht).trans hx).le)).trans ((hAr ht).trans hx)
      refine (hGd t ht x hx).congr_deriv ?_
      rw [hF, h, sub_self, max_self, sub_zero, max_eq_left (hG₀ _ _)]
    · rcases hsφ with h | h
      · exact h ▸ top_le_iff.mp (h ▸ hφ.monotoneOn hs (hs.trans ht) ht)
      · exact absurd h (hbot hs)
  refine ⟨fun t x ↦ max (F t x) 0, ⟨hFm.continuous.max continuous_const, fun s t h x ↦
    max_le_max_right 0 (hFm.mono x h)⟩, ?_, hsol, ?_, fun h t x y hxy ↦ ?_, fun hs ↦ ?_⟩
  · rw [hζ]
    exact fun x y hxy ↦ iSup₂_le fun t ht ↦ le_zeroPath ((hFA hxy (hle1 (hFpos ht))).trans ht)
  · exact hsol.uniqueFrom_of_antitone_near (fun t ht ↦ (hbot ht).bot_lt) fun t ht x y hxy h ↦
      max_le_max_right 0 (hFA hxy ((hAr ht).trans_le h))
  · refine max_le_max_right 0 (hFx hxy (EReal.coe_eq_coe_iff.mp ?_))
    rw [ha, ha, hBφ h, hBφ h]
  · rw [hζ]
    refine continuous_iff_continuousAt.mpr fun x ↦ continuousAt_zeroPath hFm fun t ht ↦ ?_
    obtain ⟨t', htt', ht'⟩ := EReal.lt_iff_exists_real_btwn.mp ht
    have hlt : t < t' := EReal.coe_lt_coe_iff.mp htt'
    have hle := (le_zeroPath_iff hFm).mp ht'.le
    have hAx := hFpos hle
    have hAt : A t < A t' := by
      rcases le_or_gt t' τ with h | h
      · rw [hAl h, hAl (hlt.le.trans h), EReal.coe_lt_coe_iff]
        linarith
      have ht'D : φ t' ≠ ⊤ := hAr h.le ▸ (hAx.trans_lt (EReal.coe_lt_top x)).ne
      have hs' {r : ℝ} (hr : τ ≤ r) (hrt : r < t') : φ r < φ t' :=
        hs ⟨hr, fun e ↦ ht'D (top_le_iff.mp (e ▸ hφ.monotoneOn hr h.le hrt.le))⟩ ⟨h.le, ht'D⟩ hrt
      rw [hAr h.le]
      rcases le_total t τ with h' | h'
      · exact (hAm h').trans_lt (hAr le_rfl ▸ hs' le_rfl h)
      · exact hAr h' ▸ hs' h' hlt
    have h₁ := haA (hle1 hAx)
    have h₂ := haA (hle1 (hAt.le.trans hAx))
    have h₃ : a t x < a t' x := EReal.coe_lt_coe_iff.mp (by rwa [h₁, h₂])
    have h₄ : a t' x ≤ x := EReal.coe_le_coe_iff.mp (h₁ ▸ hAx)
    rw [hF, max_eq_left (by linarith)] at hle ⊢
    linarith [(hGa _ (hap t' x)).2.1 _ h₃.le x, le_max_left (x - a t x) 0]

/-- The path can be continued to earlier times, along a parabola. -/
theorem IsMonotonePath.exists_extension {φ : ℝ → EReal} (hφ : IsMonotonePath τ ξ φ) :
    ∃ ξ₀ < ξ, ∃ ψ, IsMonotonePath (τ - 1) ξ₀ ψ ∧ EqOn ψ φ (Ici τ) ∧
      (∀ t ∈ Icc (τ - 1) τ, ψ t ≠ ⊤) ∧ StrictMonoOn ψ (Icc (τ - 1) τ) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, ∀ t, p t = (φ t).toReal := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = {t | τ ≤ t ∧ φ t ≠ ⊤} := ⟨_, rfl⟩
  have hDτ : D ⊆ Ici τ := hD ▸ fun t ht ↦ ht.1
  have hτD : τ ∈ D := hD ▸ ⟨le_rfl, hφ.init ▸ EReal.coe_ne_top ξ⟩
  have hge {t : ℝ} (ht : τ ≤ t) : (ξ : EReal) ≤ φ t :=
    hφ.init ▸ hφ.monotoneOn self_mem_Ici ht ht
  have hDo : D.OrdConnected := ⟨fun s hs t ht r hr ↦ hD ▸ ⟨(hDτ hs).trans hr.1, fun h ↦
    (hD ▸ ht).2 (top_le_iff.mp (h ▸ hφ.monotoneOn ((hDτ hs).trans hr.1) (hDτ ht) hr.2))⟩⟩
  obtain ⟨e, he, hsube⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp <|
    (((hφ.continuousOn τ self_mem_Ici).eventually_lt_const (hD ▸ hτD).2.lt_top).and
      self_mem_nhdsWithin).mono fun t ht ↦ (hD ▸ ⟨ht.2, ht.1.ne⟩ : t ∈ D)
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_convex hDo.convex ((nonempty_Ioo.mpr he).mono
    (interior_Ico (a := τ) (b := e) ▸ interior_mono hsube))
  have hC : ContDiffOn ℝ 1 p D := hD ▸ (funext hp ▸ hφ.contDiffOn)
  have hk := hC.continuousOn_derivWithin hu le_rfl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = derivWithin p D τ := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := hκ ▸ MonotoneOn.derivWithin_nonneg fun s hs t ht hst ↦ by
    rw [hp, hp]
    exact EReal.toReal_le_toReal (hφ.monotoneOn (hDτ hs) (hDτ ht) hst)
      ((EReal.bot_lt_coe ξ).trans_le (hge (hDτ hs))).ne' (hD ▸ ht).2
  -- the parabola has the value and the slope of the path at the time `τ`
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, ∀ t, q t = ξ + κ * (t - τ) - (t - τ) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hqd (t : ℝ) : HasDerivAt q (κ - 2 * (t - τ)) t := by
    rw [funext hq]
    have h := (hasDerivAt_id' t).sub_const τ
    exact (((h.const_mul κ).const_add ξ).sub (h.pow 2)).congr_deriv (by simp)
  have hqm {s t : ℝ} (hst : s < t) (ht : t ≤ τ) : q s < q t := by
    rw [hq, hq]
    nlinarith [mul_pos (sub_pos.mpr hst) (by linarith : 0 < κ + (τ - s) + (τ - t))]
  have hqτ : q τ = ξ := by simp [hq]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → EReal, ∀ t, ψ t = if t ≤ τ then (q t : EReal) else φ (max t τ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hl {t : ℝ} (h : t ≤ τ) : ψ t = q t := by rw [hψ, ite_eq_left h]
  have hr {t : ℝ} (h : τ ≤ t) : ψ t = φ t := by
    rcases h.eq_or_lt with rfl | h
    · rw [hl le_rfl, hqτ, hφ.init]
    · rw [hψ, ite_eq_right h.not_ge, max_eq_left h.le]
  refine ⟨q (τ - 1), hqτ ▸ hqm (by linarith) le_rfl, ψ, ⟨hl (by linarith), ?_, ?_, ?_⟩,
    fun t ht ↦ hr ht, fun t ht ↦ hl ht.2 ▸ EReal.coe_ne_top _, fun s hs t ht hst ↦ by
      rw [hl hs.2, hl ht.2, EReal.coe_lt_coe_iff]
      exact hqm hst ht.2⟩
  · rw [funext hψ]
    exact (Continuous.if_le (continuous_coe_real_ereal.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hqd t).continuousAt))
      (hφ.continuousOn.comp_continuous (by fun_prop) fun t ↦ le_max_right t τ)
      continuous_id continuous_const fun t ht ↦ by
        simp [show t = τ from ht, hqτ, hφ.init]).continuousOn
  · intro s _ t _ hst
    rcases le_total t τ with h | h
    · rw [hl h, hl (hst.trans h), EReal.coe_le_coe_iff]
      exact hst.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hst ↦ (hqm hst h).le
    rcases le_total s τ with h' | h'
    · rw [hl h', hr h]
      refine (EReal.coe_le_coe_iff.mpr ?_).trans (hge h)
      exact hqτ ▸ h'.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h' ↦ (hqm h' le_rfl).le
    · exact hr h ▸ hr h' ▸ hφ.monotoneOn h' h hst
  -- so the path is `C¹` across the time `τ`
  have hE : {t | τ - 1 ≤ t ∧ ψ t ≠ ⊤} = Icc (τ - 1) τ ∪ D := by
    ext t
    rcases le_total t τ with h | h
    · simp only [mem_ofPred_eq, hl h, mem_union, mem_Icc, h, and_true]
      exact ⟨fun h ↦ .inl h.1, fun h' ↦ ⟨h'.elim id fun h' ↦ by linarith [mem_Ici.mp (hDτ h')],
        EReal.coe_ne_top _⟩⟩
    · simp only [mem_ofPred_eq, hr h, mem_union, mem_Icc, hD]
      exact ⟨fun h' ↦ .inr ⟨h, h'.2⟩, fun h' ↦ h'.elim (fun h' ↦ ⟨h'.1, by
        rw [le_antisymm h'.2 h, hφ.init]; exact EReal.coe_ne_top ξ⟩) fun h' ↦
          ⟨by linarith, h'.2⟩⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, ∀ t, K t = derivWithin p D (max t τ) - 2 * (min t τ - τ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hKl : EqOn K (fun t ↦ κ - 2 * (t - τ)) (Icc (τ - 1) τ) := fun t ht ↦ by
    rw [hK, max_eq_right ht.2, min_eq_left ht.2, hκ]
  have hKr : EqOn K (derivWithin p D) D := fun t ht ↦ by
    simp [hK, max_eq_left (hDτ ht), min_eq_right (hDτ ht)]
  rw [hE]
  have hd {t : ℝ} (ht : t ∈ Icc (τ - 1) τ ∪ D) :
      HasDerivWithinAt (fun t ↦ (ψ t).toReal) (K t) (Icc (τ - 1) τ ∪ D) t := by
    refine .union ?_ ?_
    · by_cases h : t ∈ Icc (τ - 1) τ
      · rw [hKl h]
        exact (hqd t).hasDerivWithinAt.congr_of_mem
          (fun s hs ↦ by rw [hl hs.2, EReal.toReal_coe]) h
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
    · by_cases h : t ∈ D
      · rw [hKr h]
        exact (hC.differentiableOn one_ne_zero t h).hasDerivWithinAt.congr_of_mem
          (fun s hs ↦ by rw [hr (hDτ hs), hp]) h
      · refine HasFDerivWithinAt.of_notMem_closure fun hc ↦ h ?_
        have h₁ : τ ≤ t := closure_minimal hDτ isClosed_Ici hc
        exact ht.elim (fun ht ↦ le_antisymm ht.2 h₁ ▸ hτD) id
  have hu' : UniqueDiffOn ℝ (Icc (τ - 1) τ ∪ D) := fun t ht ↦ ht.elim
    (fun h ↦ (uniqueDiffOn_Icc (by linarith) t h).mono subset_union_left)
    fun h ↦ (hu t h).mono subset_union_right
  refine (contDiffOn_one_iff_derivWithin hu').mpr ⟨fun t ht ↦ (hd ht).differentiableWithinAt,
    ContinuousOn.congr ?_ fun t ht ↦ (hd ht).derivWithin (hu' t ht)⟩
  rw [funext hK]
  refine (hk.comp (by fun_prop) fun t ht ↦ ?_).sub (by fun_prop)
  exact ht.elim (fun h ↦ (max_eq_right h.2).symm ▸ hτD) fun h ↦ (max_eq_left (hDτ h)).symm ▸ h

/-- **The solution space.** Every non-decreasing `C¹` path that is defined for all later times, or
tends to `∞` in finite time, is the unique solution from its start for some time-monotone field
whose zero path is non-decreasing, and a solution arrives at the start from below. If the path stays
finite, the field can be non-increasing in the level. If the path is strictly increasing, the zero
path can be continuous. -/
theorem IsMonotonePath.exists_field {φ : ℝ → EReal} (hφ : IsMonotonePath τ ξ φ) :
    ∃ f, TimeMonotone f ∧ Monotone (zeroPath f) ∧ ArrivesFromBelow f τ ξ ∧
      IsMaximalSolution f τ ξ φ ∧ UniqueFrom f τ ξ ∧
      ((∀ t ≥ τ, φ t ≠ ⊤) → ∀ t, Antitone (f t)) ∧
      (StrictMonoOn φ {t | τ ≤ t ∧ φ t ≠ ⊤} → Continuous (zeroPath f)) := by
  obtain ⟨ξ₀, hξ, ψ, hψ, heq, hfin, hstr⟩ := hφ.exists_extension
  obtain ⟨f, hf, hm, hs, -, ha, hc⟩ := hψ.exists_field_aux
  have hτ : τ - 1 ≤ τ := by linarith
  have harr : ArrivesFromBelow f τ ξ := by
    obtain ⟨T, hT, hsol, -⟩ := hs.exists_isSolution
      (fun t ht ↦ hψ.init ▸ hψ.monotoneOn self_mem_Ici ht ht) hτ (hfin τ ⟨hτ, le_rfl⟩)
    exact ⟨τ - 1, ξ₀, T, _, hsol, ⟨by linarith, hT⟩, hξ, by
      rw [heq self_mem_Ici, hφ.init, EReal.toReal_coe]⟩
  refine ⟨f, hf, hm, harr, ⟨hφ.init, hφ.continuousOn, fun t ht x hx ↦ ?_, fun s hs' h t ht ↦ ?_⟩,
    uniqueness_of_arrives hf (zeroPathEqEssLimsup_of_rightContinuous hf fun x ↦
      continuousWithinAt_zeroPath_of_monotone hf hm x) harr, fun h ↦ ha fun t ht ↦ ?_,
    fun h ↦ hc ?_⟩
  · exact ((hs.deriv t (hτ.trans ht) x (heq ht ▸ hx)).mono (Ici_subset_Ici.mpr hτ)).congr_of_mem
      (fun s hs ↦ by rw [heq hs]) ht
  · rw [← heq hs', ← heq (mem_Ici.mpr (le_trans hs' ht))]
    exact hs.blowUp s (hτ.trans hs') (heq hs' ▸ h) t ht
  · exact (le_total t τ).elim (fun h' ↦ hfin t ⟨ht, h'⟩) fun h' ↦ heq h' ▸ h t h'
  · intro s hs t ht hst
    rcases le_total t τ with ht' | ht'
    · exact hstr ⟨hs.1, hst.le.trans ht'⟩ ⟨ht.1, ht'⟩ hst
    have htD : t ∈ {t | τ ≤ t ∧ φ t ≠ ⊤} := ⟨ht', heq ht' ▸ ht.2⟩
    rcases le_or_gt τ s with hs' | hs'
    · exact heq hs' ▸ heq ht' ▸ h ⟨hs', heq hs' ▸ hs.2⟩ htD hst
    · refine (hstr ⟨hs.1, hs'.le⟩ ⟨hτ, le_rfl⟩ hs').trans_le ?_
      exact heq self_mem_Ici ▸ heq ht' ▸ hφ.monotoneOn self_mem_Ici ht' ht'

/-- **Fields `ϑ t - w x`.** Let the path `p` take every level, with the slope `k`, and let `ϑ` be
continuous, non-decreasing, and constant while the path is. Then `p` solves `x' = ϑ t - w x` for a
continuous `w`. It is the only solution from each of its points if `ϑ` is strictly increasing, by
forward uniqueness, or if `ϑ - k` is non-decreasing, by Peano's theorem. -/
theorem exists_separable_field {p k ϑ : ℝ → ℝ} (hd : ∀ t, HasDerivAt p (k t) t) (hk : Continuous k)
    (hm : Monotone p) (hbot : Tendsto p atBot atBot) (htop : Tendsto p atTop atTop)
    (hϑ : Continuous ϑ) (hϑm : Monotone ϑ) (hϑp : ∀ s t, p s = p t → ϑ s = ϑ t) :
    ∃ w, Continuous w ∧ (∀ t, w (p t) = ϑ t - k t) ∧ TimeMonotone (fun t x ↦ ϑ t - w x) ∧
      (∀ s T, IsSolution (fun t x ↦ ϑ t - w x) s (p s) T p) ∧
      (StrictMono ϑ ∨ Monotone (fun t ↦ ϑ t - k t) →
        ∀ s, UniqueFrom (fun t x ↦ ϑ t - w x) s (p s)) := by
  obtain ⟨w, hwc, hw⟩ := exists_eq_comp_path hd hk hm hbot htop hϑ hϑp
  have hs (s T : ℝ) : IsSolution (fun t x ↦ ϑ t - w x) s (p s) T p :=
    ⟨rfl, fun t _ ↦ (hd t).hasDerivWithinAt.congr_deriv (by rw [hw]; ring)⟩
  have hf : TimeMonotone (fun t x ↦ ϑ t - w x) :=
    ⟨by simp only [uncurry_def]; fun_prop, fun _ _ h x ↦ sub_le_sub_right (hϑm h) (w x)⟩
  refine ⟨w, hwc, hw, hf, hs, fun h s ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_⟩
  · have hstrict : StrictInTime (fun t x ↦ ϑ t - w x) := fun x _ _ hst ↦ sub_lt_sub_right (h hst) _
    refine uniqueness_of_arrives hf (hstrict.zeroPathEqEssLimsup hf)
      ⟨s - 1, p (s - 1), s + 1, p, hs _ _, ⟨by linarith, by linarith⟩, ?_, rfl⟩
    exact (hm (by linarith)).lt_of_ne fun e ↦ (h (sub_one_lt s)).ne (hϑp _ _ e)
  · refine uniqueFrom_of_antitone (f := fun t x ↦ ϑ t - w x) (fun t x y hxy ↦ ?_) s (p s)
    refine sub_le_sub_left ?_ (ϑ t)
    have hp : Surjective p :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).surjective htop hbot
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨b, rfl⟩ := hp y
    rcases le_total a b with hab | hab
    · exact hw a ▸ hw b ▸ h hab
    · rw [le_antisymm hxy (hm hab)]

/-- **The converse.** From a start where the field is positive, or where a solution arrives from
below, every maximal solution is a path of this kind. This does not need (Z). -/
theorem IsMaximalSolution.isMonotonePath {φ : ℝ → EReal} (hφ : IsMaximalSolution f τ ξ φ)
    (hf : TimeMonotone f) (h : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) : IsMonotonePath τ ξ φ := by
  have hmono {T : ℝ} {ψ : ℝ → ℝ} (hψ : IsSolution f τ ξ T ψ) : MonotoneOn ψ (Ico τ T) :=
    h.elim (hψ.monotoneOn_of_pos hf) (hψ.monotoneOn_of_arrives hf)
  have hge : ∀ t ≥ τ, (ξ : EReal) ≤ φ t := fun t ht ↦ by
    obtain ⟨u, hu, hut, hfin⟩ := hφ.exists_finite_before ht
    have hsol := hφ.isSolution hfin
    have hξu : (ξ : EReal) ≤ φ u := by
      rcases hu.1.eq_or_lt with rfl | hτu
      · exact hφ.init.ge
      refine ge_of_tendsto (hφ.tendsto_left hτu) ?_
      filter_upwards [Ioo_mem_nhdsLT hτu] with s hs
      have hsI : s ∈ Ico τ u := ⟨hs.1.le, hs.2⟩
      rw [← EReal.coe_toReal (hfin s hsI).1 (hfin s hsI).2, EReal.coe_le_coe_iff]
      exact hsol.init.ge.trans (hmono hsol ⟨le_rfl, hτu⟩ hsI hsI.1)
    rcases hut with rfl | hu' | hu'
    · exact hξu
    · exact hφ.blowUp u hu.1 (.inl hu') t hu.2 ▸ hξu
    · exact absurd (hu' ▸ hξu) (EReal.bot_lt_coe ξ).not_ge
  refine ⟨hφ.init, hφ.continuousOn, fun s hs t ht hst ↦ ?_, ?_⟩
  · by_cases htop : φ t = ⊤
    · exact htop ▸ le_top
    obtain ⟨T, hT, hsol, hcoe⟩ := hφ.exists_isSolution hge ht htop
    have hsI : s ∈ Ico τ T := ⟨hs, hst.trans_lt hT⟩
    rw [← hcoe s hsI, ← hcoe t ⟨ht, hT⟩, EReal.coe_le_coe_iff]
    exact hmono hsol hsI ⟨ht, hT⟩ hst
  · refine contDiffOn_of_locally_contDiffOn fun t ht ↦ ?_
    obtain ⟨T, hT, hsol, -⟩ := hφ.exists_isSolution hge ht.1 ht.2
    have hu := uniqueDiffOn_Ico τ T
    refine ⟨Iio T, isOpen_Iio, hT, ContDiffOn.mono ((contDiffOn_one_iff_derivWithin hu).mpr
      ⟨fun s hs ↦ (hsol.deriv s hs).differentiableWithinAt, ?_⟩) fun s hs ↦ ⟨hs.1.1, hs.2⟩⟩
    exact (hf.continuous.comp_continuousOn (continuousOn_id.prodMk hsol.continuousOn)).congr
      fun s hs ↦ (hsol.deriv s hs).derivWithin (hu s hs)

/-- If a solution rises to a level and is then constant for some time, the zero path is not
left-continuous at that level. -/
theorem IsSolution.not_continuousWithinAt_zeroPath (hf : TimeMonotone f) {T a b y : ℝ}
    {φ : ℝ → ℝ} (hφ : IsSolution f τ ξ T φ) (ha : τ ≤ a) (hab : a < b) (hb : b < T) (hy : ξ < y)
    (hw : ∀ t ∈ Icc a b, φ t = y) : ¬ ContinuousWithinAt (zeroPath f) (Iio y) y := fun hc ↦ by
  have hby : f b y = 0 := by
    have h := (hφ.deriv b ⟨ha.trans hab.le, hb⟩).mono
      (fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_lt hb⟩ : Icc a b ⊆ Ico τ T)
    rw [hw b ⟨hab.le, le_rfl⟩] at h
    exact slope_eq_zero hab ⟨hab.le, le_rfl⟩ hw h
  have hlt : (a : EReal) < zeroPath f y :=
    (EReal.coe_lt_coe_iff.mpr hab).trans_le (le_zeroPath hby.le)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (hc.eventually_const_lt hlt) (Ioo_mem_nhdsLT hy))
  have hnull := hφ.volume_nonpos_levels hf ⟨ha, hab.trans hb⟩
  rw [hw a ⟨le_rfl, hab.le⟩] at hnull
  refine absurd (measure_mono_null (fun z hz ↦ ?_) hnull : volume (Ioo l y) = 0) (by simpa using hl)
  exact ⟨(hsub hz).2, (le_zeroPath_iff hf).mp (hsub hz).1.le⟩

/-- **Which paths have a continuous zero path.** The path is the unique solution for some
time-monotone field with a continuous zero path, from a start at which a solution arrives from
below, if and only if it is strictly increasing. -/
theorem IsMonotonePath.exists_continuous_zeroPath_iff {φ : ℝ → EReal} (hφ : IsMonotonePath τ ξ φ) :
    (∃ f, TimeMonotone f ∧ ArrivesFromBelow f τ ξ ∧ IsMaximalSolution f τ ξ φ ∧
      UniqueFrom f τ ξ ∧ Continuous (zeroPath f)) ↔ StrictMonoOn φ {t | τ ≤ t ∧ φ t ≠ ⊤} := by
  refine ⟨fun ⟨f, hf, harr, hsol, _, hc⟩ s ⟨hs, _⟩ t ⟨ht, htop⟩ hst ↦ ?_, fun h ↦ ?_⟩
  · -- otherwise the path is constant after a rise, if we start from the solution that arrives
    refine (hφ.monotoneOn hs ht hst.le).lt_of_ne fun e ↦ ?_
    have hge {r : ℝ} (hr : τ ≤ r) : (ξ : EReal) ≤ φ r := hφ.init ▸ hφ.monotoneOn self_mem_Ici hr hr
    obtain ⟨T, hT, hψ, hcoe⟩ := hsol.exists_isSolution (fun _ ↦ hge) ht htop
    obtain ⟨t₀, x₀, T₀, χ, hχ, hτ, hx₀, hχτ⟩ := harr
    obtain ⟨ω, hω, hωφ⟩ := hχ.join (Ioo_subset_Ico_self hτ) (hχτ.symm ▸ hψ)
    refine hω.not_continuousWithinAt_zeroPath hf (hτ.1.le.trans hs) hst hT (y := (φ t).toReal) ?_
      (fun r hr ↦ (hωφ ⟨hs.trans hr.1, hr.2.trans_lt hT⟩).trans (congrArg _ ?_))
      hc.continuousAt.continuousWithinAt
    · refine hx₀.trans_le (EReal.coe_le_coe_iff.mp ?_)
      exact (hge ht).trans_eq (hcoe t ⟨ht, hT⟩).symm
    · exact le_antisymm (hφ.monotoneOn (hs.trans hr.1) ht hr.2)
        (e ▸ hφ.monotoneOn hs (hs.trans hr.1) hr.1)
  · obtain ⟨f, hf, -, harr, hs, hu, -, hc⟩ := hφ.exists_field
    exact ⟨f, hf, harr, hs, hu, hc h⟩

end TimeMonotoneODEs
