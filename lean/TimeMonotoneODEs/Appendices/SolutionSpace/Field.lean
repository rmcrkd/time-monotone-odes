/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.ZeroPath

/-!
# The slope of a path as a function of the level

The slope of a non-decreasing `C¹` path `p` is a continuous function `g` of the level: `p' = g ∘ p`.
The Godunov flux of `g`, from `p t` to `x`, is non-decreasing in `t` and non-increasing in `x`.

## Main statements

* `godunovFlux`: the least value of a function between two levels, or the greatest.
* `exists_flux`: the flux of a function `g ≥ 0` that is continuous below a level.
* `exists_slope_of_level`: the slope as a function of the level.
* `exists_eq_comp_path`: the same for the difference of a function and the slope.

## References

* `maths/appendices/g-solution-space.md`
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

section flux

/-- The *Godunov flux* of `g`: the least value of `g` on `[a, b]` if `a ≤ b`, and the greatest
value of `g` on `[b, a]` if `b ≤ a`. -/
noncomputable def godunovFlux (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a ≤ b then sInf (g '' uIcc a b) else sSup (g '' uIcc a b)

variable {g : ℝ → ℝ} {a a' b b' u : ℝ}

@[simp] theorem godunovFlux_self (g : ℝ → ℝ) (a : ℝ) : godunovFlux g a a = g a := by
  simp [godunovFlux]

theorem continuous_godunovFlux (hg : Continuous g) : Continuous (uncurry (godunovFlux g)) := by
  have h (a b : ℝ) : g '' uIcc a b = (fun u ↦ g (AffineMap.lineMap a b u)) '' Icc (0 : ℝ) 1 := by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap, image_image]
  have hc : Continuous ↿fun (p : ℝ × ℝ) (u : ℝ) ↦ g (AffineMap.lineMap p.1 p.2 u) := by
    simp only [AffineMap.lineMap_apply_module', HasUncurry.uncurry, id]
    fun_prop
  refine (Continuous.if_le ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuous_sInf hc)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuous_sSup hc)
    continuous_fst continuous_snd (fun p hp ↦ ?_)).congr fun p ↦ ?_
  · simp [hp]
  · simp only [uncurry_def, godunovFlux, h]

theorem godunovFlux_le (hg : Continuous g) (hu : u ∈ Icc a b) : godunovFlux g a b ≤ g u := by
  have hab := hu.1.trans hu.2
  rw [godunovFlux, ite_eq_left hab, uIcc_of_le hab]
  exact csInf_le (isCompact_Icc.bddBelow_image hg.continuousOn) (mem_image_of_mem g hu)

theorem le_godunovFlux (hg : Continuous g) (hu : u ∈ Icc b a) : g u ≤ godunovFlux g a b := by
  rcases (hu.1.trans hu.2).eq_or_lt with rfl | hba
  · simp [le_antisymm hu.2 hu.1]
  rw [godunovFlux, ite_eq_right hba.not_ge, uIcc_of_ge hba.le]
  exact le_csSup (isCompact_Icc.bddAbove_image hg.continuousOn) (mem_image_of_mem g hu)

theorem exists_godunovFlux_eq (hg : Continuous g) (a b : ℝ) :
    ∃ u ∈ uIcc a b, g u = godunovFlux g a b := by
  rw [godunovFlux]
  split_ifs
  · exact (isCompact_uIcc.image hg).sInf_mem (nonempty_uIcc.image g)
  · exact (isCompact_uIcc.image hg).sSup_mem (nonempty_uIcc.image g)

theorem monotone_godunovFlux (hg : Continuous g) (b : ℝ) :
    Monotone fun a ↦ godunovFlux g a b := fun a a' h ↦ by
  rcases le_total a' b with h' | h'
  · obtain ⟨u, hu, e⟩ := exists_godunovFlux_eq hg a' b
    rw [uIcc_of_le h'] at hu
    exact (godunovFlux_le hg ⟨h.trans hu.1, hu.2⟩).trans_eq e
  rcases le_total a b with ha | ha
  · exact (godunovFlux_le hg ⟨ha, le_rfl⟩).trans (le_godunovFlux hg ⟨le_rfl, h'⟩)
  · obtain ⟨u, hu, e⟩ := exists_godunovFlux_eq hg a b
    rw [uIcc_of_ge ha] at hu
    exact e.symm.trans_le (le_godunovFlux hg ⟨hu.1, hu.2.trans h⟩)

theorem antitone_godunovFlux (hg : Continuous g) (a : ℝ) :
    Antitone (godunovFlux g a) := fun b b' h ↦ by
  rcases le_total a b with h' | h'
  · obtain ⟨u, hu, e⟩ := exists_godunovFlux_eq hg a b
    rw [uIcc_of_le h'] at hu
    exact e ▸ godunovFlux_le hg ⟨hu.1, hu.2.trans h⟩
  rcases le_total a b' with ha | ha
  · exact (godunovFlux_le hg ⟨le_rfl, ha⟩).trans (le_godunovFlux hg ⟨h', le_rfl⟩)
  · obtain ⟨u, hu, e⟩ := exists_godunovFlux_eq hg a b'
    rw [uIcc_of_ge ha] at hu
    exact e ▸ le_godunovFlux hg ⟨h.trans hu.1, hu.2⟩

theorem godunovFlux_congr {g' : ℝ → ℝ} (h : EqOn g g' (uIcc a b)) :
    godunovFlux g a b = godunovFlux g' a b := by
  rw [godunovFlux, godunovFlux, h.image_eq]

/-- The Godunov flux of a function `g ≥ 0` that is continuous below the level `M`, where it has the
lower limit `0`. From the level `M` on, the flux is `0`. -/
theorem exists_flux {M : EReal} (h₀ : ∀ y, 0 ≤ g y)
    (hc : ∀ c : ℝ, (c : EReal) < M → ContinuousOn g (Iic c))
    (hM : M ≠ ⊤ → ∀ c : ℝ, (c : EReal) < M → ∀ ε > 0, ∃ y : ℝ, c < y ∧ (y : EReal) < M ∧ g y < ε) :
    ∃ G : ℝ → ℝ → ℝ, ContinuousOn (uncurry G) {p | (p.1 : EReal) < M} ∧
      (∀ a a' b : ℝ, a ≤ a' → (a' : EReal) < M → G a b ≤ G a' b) ∧
      (∀ a : ℝ, (a : EReal) < M → Antitone (G a)) ∧ (∀ a : ℝ, (a : EReal) < M → G a a = g a) ∧
      (∀ a b, 0 ≤ G a b) ∧ ∀ a b y : ℝ, (a : EReal) < M → y ∈ Icc b a → g y ≤ G a b := by
  classical
  -- below a level `c < M`, the function is the same as a continuous one
  have hcut {c : ℝ} (h : (c : EReal) < M) : Continuous fun y ↦ g (min y c) :=
    (hc c h).comp_continuous (by fun_prop) fun y ↦ min_le_right y c
  have hcg {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
      godunovFlux g a b = godunovFlux (fun y ↦ g (min y c)) a b :=
    godunovFlux_congr fun y hy ↦ by simp [min_eq_left (hy.2.trans (max_le ha hb))]
  have hmax {a b : ℝ} (ha : (a : EReal) < M) (hb : (b : EReal) < M) :
      ((max a b : ℝ) : EReal) < M := by
    rcases max_choice a b with h | h <;> rwa [h]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, ∀ a b,
      G a b = if (b : EReal) < M then godunovFlux g a b else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hn (a b : ℝ) : 0 ≤ G a b := by
    rw [hG, godunovFlux]
    split_ifs
    · exact Real.sInf_nonneg (forall_mem_image.mpr fun y _ ↦ h₀ y)
    · exact Real.sSup_nonneg (forall_mem_image.mpr fun y _ ↦ h₀ y)
    · exact le_rfl
  have hanti (a : ℝ) (ha : (a : EReal) < M) : Antitone (G a) := fun b b' h ↦ by
    by_cases hb' : (b' : EReal) < M
    · have hb := (EReal.coe_le_coe_iff.mpr h).trans_lt hb'
      rw [hG, hG, ite_eq_left hb', ite_eq_left hb, hcg (le_max_left a b') (le_max_right a b'),
        hcg (le_max_left a b') (h.trans (le_max_right a b'))]
      exact antitone_godunovFlux (hcut (hmax ha hb')) a h
    · rw [hG a b', ite_eq_right hb']
      exact hn a b
  have hmono (a a' b : ℝ) (h : a ≤ a') (ha : (a' : EReal) < M) : G a b ≤ G a' b := by
    rw [hG, hG]
    split_ifs with hb
    · rw [hcg (h.trans (le_max_left a' b)) (le_max_right a' b),
        hcg (le_max_left a' b) (le_max_right a' b)]
      exact monotone_godunovFlux (hcut (hmax ha hb)) b h
    · exact le_rfl
  refine ⟨G, fun ⟨a, b⟩ ha ↦ ContinuousAt.continuousWithinAt ?_, hmono, hanti, fun a ha ↦ ?_, hn,
    fun a b y ha hy ↦ ?_⟩
  · have ha : (a : EReal) < M := ha
    by_cases hb : (b : EReal) < M
    · obtain ⟨c, hc, hcM⟩ := EReal.lt_iff_exists_real_btwn.mp (hmax ha hb)
      have hc := max_lt_iff.mp (EReal.coe_lt_coe_iff.mp hc)
      refine (continuous_godunovFlux (hcut hcM)).continuousAt.congr ?_
      filter_upwards [prod_mem_nhds (Iio_mem_nhds hc.1) (Iio_mem_nhds hc.2)] with ⟨r, y⟩ ⟨hr, hy⟩
      have hyM : (y : EReal) < M := (EReal.coe_lt_coe_iff.mpr hy).trans hcM
      simp only [uncurry_def, hG, ite_eq_left hyM]
      exact (hcg (le_of_lt hr) (le_of_lt hy)).symm
    · have hMt : M ≠ ⊤ := fun h ↦ hb (h ▸ EReal.coe_lt_top b)
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨a', haa', ha'⟩ := EReal.lt_iff_exists_real_btwn.mp ha
      obtain ⟨y, hy, hyM, hyε⟩ := hM hMt a' ha' ε hε
      have hyb : y < b := EReal.coe_lt_coe_iff.mp (hyM.trans_le (not_lt.mp hb))
      filter_upwards [prod_mem_nhds (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp haa'))
        (Ioi_mem_nhds hyb)] with ⟨r, z⟩ ⟨hr, hz⟩
      have hry : r ≤ y := (lt_trans hr hy).le
      have h₁ : G r z ≤ G y y := (hmono r y z hry hyM).trans (hanti y hyM (le_of_lt hz))
      rw [hG y y, ite_eq_left hyM, godunovFlux_self] at h₁
      simp only [uncurry_def, hG a b, ite_eq_right hb, Real.dist_eq, sub_zero,
        abs_of_nonneg (hn r z)]
      exact h₁.trans_lt hyε
  · rw [hG, ite_eq_left ha, godunovFlux_self]
  · have hb : (b : EReal) < M := (EReal.coe_le_coe_iff.mpr (hy.1.trans hy.2)).trans_lt ha
    rw [hG, ite_eq_left hb, hcg le_rfl (hy.1.trans hy.2)]
    simpa [min_eq_left hy.2] using le_godunovFlux (hcut ha) hy

end flux

section path

variable {p k : ℝ → ℝ} {τ : ℝ} {D : Set ℝ}

/-- While a path is constant, its slope is `0`. -/
theorem slope_eq_zero {a s s' u y : ℝ} (hs : s < s') (hu : u ∈ Icc s s')
    (h : ∀ r ∈ Icc s s', p r = y) (hd : HasDerivWithinAt p a (Icc s s') u) : a = 0 :=
  (uniqueDiffOn_Icc hs u hu).eq_deriv _ hd ((hasDerivWithinAt_const u _ y).congr_of_mem h hu)

/-- A function of the level is continuous if it is continuous along a path. -/
theorem continuousOn_of_comp_path {h G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hm : MonotoneOn p (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hG : ∀ t ∈ Icc a b, G (p t) = h t) : ContinuousOn G (Icc (p a) (p b)) := by
  have hmaps : MapsTo p (Icc a b) (Icc (p a) (p b)) := fun t ht ↦
    ⟨hm ⟨le_rfl, hab⟩ ht ht.1, hm ht ⟨hab, le_rfl⟩ ht.2⟩
  have hq : IsQuotientMap (hmaps.restrict p _ _) :=
    IsQuotientMap.of_surjective_continuous
      (fun y ↦ by
        obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab hp y.property
        exact ⟨⟨t, ht⟩, Subtype.ext e⟩) (hp.mapsToRestrict hmaps)
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact (continuousOn_iff_continuous_domRestrict.mp hh).congr fun t ↦ (hG t t.property).symm

/-- **The slope as a function of the level.** Let `p` be a non-decreasing `C¹` path on an interval
`D` that starts at `τ`, and let `D` be `[τ, ∞)` if the path is bounded. Then its slope is `g ∘ p`
for some `g ≥ 0` and is continuous, as a function of the level, below some `M` above the path. If
`M < ⊤`, the slope has the lower limit `0` at `M`. -/
theorem exists_slope_of_level (hD : D.OrdConnected) (hτ : IsLeast D τ)
    (hd : ∀ t ∈ D, HasDerivWithinAt p (k t) D t) (hk : ContinuousOn k D) (hm : MonotoneOn p D)
    (hb : BddAbove (p '' D) → D = Ici τ) :
    ∃ (g : ℝ → ℝ) (M : EReal), (∀ y, 0 ≤ g y) ∧ (∀ t ∈ D, g (p t) = k t) ∧
      (∀ t ∈ D, (p t : EReal) < M) ∧ (∀ c : ℝ, (c : EReal) < M → ContinuousOn g (Iic c)) ∧
      (M ≠ ⊤ → ∀ c : ℝ, (c : EReal) < M → ∀ ε > 0, ∃ y : ℝ, c < y ∧ (y : EReal) < M ∧ g y < ε) ∧
      ∀ x y, ∀ t ∈ D, y ≤ p t → x < y → ∃ z ∈ Icc x y, 0 < g z := by
  classical
  have hsub {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) : Icc s t ⊆ D := hD.out hs ht
  have hp : ContinuousOn p D := fun t ht ↦ (hd t ht).continuousWithinAt
  have hflat {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) (e : p s = p t) :
      ∀ u ∈ Icc s t, k u = 0 := fun u hu ↦
    slope_eq_zero hst hu (fun r hr ↦ le_antisymm (hm (hsub hs ht hr) ht hr.2)
      (e ▸ hm hs (hsub hs ht hr) hr.1)) ((hd u (hsub hs ht hu)).mono (hsub hs ht))
  have hfib {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (e : p s = p t) : k s = k t := by
    rcases lt_trichotomy s t with h | rfl | h
    · rw [hflat hs ht h e s ⟨le_rfl, h.le⟩, hflat hs ht h e t ⟨h.le, le_rfl⟩]
    · rfl
    · rw [hflat ht hs h e.symm s ⟨h.le, le_rfl⟩, hflat ht hs h e.symm t ⟨le_rfl, h.le⟩]
  have hk₀ {t : ℝ} (ht : t ∈ D) : 0 ≤ k t := by
    by_cases h : ∃ s ∈ D, s ≠ t
    · obtain ⟨s, hs, hne⟩ := h
      have hu : uIcc s t ⊆ D := hD.uIcc_subset hs ht
      have := ((hd t ht).mono hu).derivWithin
        ((uniqueDiffOn_Icc (min_lt_max.mpr hne)) t right_mem_uIcc)
      exact this ▸ (hm.mono hu).derivWithin_nonneg
    · push Not at h
      have hDt : D = {t} := eq_singleton_iff_unique_mem.mpr ⟨ht, h⟩
      have h1 : τ + 1 ∈ D := hb (by simp [hDt]) ▸ (by simp : τ + 1 ∈ Ici τ)
      linarith [h _ h1, h _ hτ.1]
  -- the slope at a level that the path comes to, and `0` at the other levels
  obtain ⟨g₀, hg₀p, hg₀⟩ : ∃ g₀ : ℝ → ℝ, (∀ t ∈ D, g₀ (p t) = k t) ∧
      ∀ y, (∀ t ∈ D, p t ≠ y) → g₀ y = 0 := by
    refine ⟨fun y ↦ if h : ∃ t ∈ D, p t = y then k h.choose else 0, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
    · have h : ∃ s ∈ D, p s = p t := ⟨t, ht, rfl⟩
      simp only [dite_eq_left h]
      exact hfib h.choose_spec.1 ht h.choose_spec.2
    · simp only [dite_eq_right (fun h : ∃ t ∈ D, p t = y ↦ h.elim fun t ht ↦ hy t ht.1 ht.2)]
  have hg₀n (y : ℝ) : 0 ≤ g₀ y := by
    by_cases h : ∃ t ∈ D, p t = y
    · obtain ⟨t, ht, rfl⟩ := h
      exact hg₀p t ht ▸ hk₀ ht
    · exact (hg₀ y fun t ht e ↦ h ⟨t, ht, e⟩).ge
  have hge {t : ℝ} (ht : t ∈ D) : p τ ≤ p t := hm hτ.1 ht (hτ.2 ht)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ y, g y = g₀ (max y (p τ)) + max (p τ - y) 0 := ⟨_, fun _ ↦ rfl⟩
  have hgp {t : ℝ} (ht : t ∈ D) : g (p t) = k t := by
    rw [hg, max_eq_left (hge ht), max_eq_right (sub_nonpos.mpr (hge ht)), add_zero, hg₀p t ht]
  have hgn (y : ℝ) : 0 ≤ g y := hg y ▸ add_nonneg (hg₀n _) (le_max_right _ _)
  have hgt {t : ℝ} (ht : t ∈ D) : ContinuousOn g (Iic (p t)) := by
    have h : ContinuousOn g₀ (Icc (p τ) (p t)) := continuousOn_of_comp_path (hτ.2 ht)
      (hp.mono (hsub hτ.1 ht)) (hm.mono (hsub hτ.1 ht)) (hk.mono (hsub hτ.1 ht))
      fun s hs ↦ hg₀p s (hsub hτ.1 ht hs)
    rw [funext hg]
    exact (h.comp (by fun_prop) fun y hy ↦ ⟨le_max_right _ _, max_le hy (hge ht)⟩).add
      (by fun_prop)
  have hpos (x y t' : ℝ) (ht' : t' ∈ D) (hy : y ≤ p t') (hx : x < y) :
      ∃ z ∈ Icc x y, 0 < g z := by
    rcases lt_or_ge x (p τ) with h | h
    · refine ⟨x, ⟨le_rfl, hx.le⟩, hg x ▸ ?_⟩
      linarith [hg₀n (max x (p τ)), le_max_left (p τ - x) 0]
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (hτ.2 ht') (hp.mono (hsub hτ.1 ht'))
      ⟨h.trans hx.le, hy⟩
    replace ht := hsub hτ.1 ht' ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (hτ.2 ht) (hp.mono (hsub hτ.1 ht)) ⟨h, hx.le⟩
    have hsD := hsub hτ.1 ht hs
    by_contra! hz
    have hI := hsub hsD ht
    refine hx.not_ge (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) (hp.mono hI)
      (fun r hr ↦ (hd r (hI (interior_subset hr))).mono (interior_subset.trans hI)) (fun r hr ↦ ?_)
      ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2)
    have hr := interior_subset hr
    exact hgp (hI hr) ▸ hz (p r) ⟨hm hsD (hI hr) hr.1, hm (hI hr) ht hr.2⟩
  by_cases hbd : BddAbove (p '' D)
  swap
  · refine ⟨g, ⊤, hgn, fun t ↦ hgp, fun t _ ↦ EReal.coe_lt_top _, fun c _ ↦ ?_,
      fun h ↦ absurd rfl h, hpos⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hct⟩ := not_bddAbove_iff.mp hbd c
    exact (hgt ht).mono (Iic_subset_Iic.mpr hct.le)
  obtain rfl := hb hbd
  by_cases hmax : ∃ t ∈ Ici τ, ∀ s ∈ Ici τ, p s ≤ p t
  · obtain ⟨t, ht, hmax⟩ := hmax
    have ht' : t + 1 ∈ Ici τ := (show τ ≤ t + 1 by linarith [show τ ≤ t from ht])
    have hz : k t = 0 := hflat ht ht' (lt_add_one t)
      (le_antisymm (hm ht ht' (by linarith)) (hmax _ ht')) t ⟨le_rfl, by linarith⟩
    have hz' : ∀ y ∈ Ici (p t), g y = 0 := fun y hy ↦ by
      rcases (show p t ≤ y from hy).eq_or_lt with rfl | h
      · rw [hgp ht, hz]
      · have h' := (hge ht).trans h.le
        rw [hg, max_eq_left h', max_eq_right (sub_nonpos.mpr h'), add_zero]
        exact hg₀ y fun s hs ↦ ((hmax s hs).trans_lt h).ne
    refine ⟨g, ⊤, hgn, fun t ↦ hgp, fun t _ ↦ EReal.coe_lt_top _, fun c _ ↦ ?_,
      fun h ↦ absurd rfl h, hpos⟩
    refine ((hgt ht).union_of_isClosed (continuousOn_const.congr hz') isClosed_Iic
      isClosed_Ici).mono fun y _ ↦ le_total y (p t)
  · push Not at hmax
    have hlt {t : ℝ} (ht : t ∈ Ici τ) : p t < sSup (p '' Ici τ) := by
      obtain ⟨s, hs, h⟩ := hmax t ht
      exact h.trans_le (le_csSup hbd (mem_image_of_mem p hs))
    have hex {c : ℝ} (hc : (c : EReal) < (sSup (p '' Ici τ) : ℝ)) : ∃ t ∈ Ici τ, c < p t := by
      obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ :=
        exists_lt_of_lt_csSup (nonempty_Ici.image p) (EReal.coe_lt_coe_iff.mp hc)
      exact ⟨t, ht, h⟩
    refine ⟨g, (sSup (p '' Ici τ) : ℝ), hgn, fun t ↦ hgp,
      fun t ht ↦ EReal.coe_lt_coe_iff.mpr (hlt ht), fun c hc ↦ ?_, fun _ c hc ε hε ↦ ?_, hpos⟩
    · obtain ⟨t, ht, h⟩ := hex hc
      exact (hgt ht).mono (Iic_subset_Iic.mpr h.le)
    · -- if the slope stayed above `ε`, the path would not be bounded
      obtain ⟨t, ht, h⟩ := hex hc
      by_contra! hno
      have hI : Ici t ⊆ Ici τ := Ici_subset_Ici.mpr ht
      have hle : ∀ s ≥ t, ε * (s - t) ≤ p s - p t := fun s hs ↦ by
        refine (convex_Ici t).mul_sub_le_image_sub_of_le_deriv (hp.mono hI) (fun r hr ↦ ?_)
          (fun r hr ↦ ?_) t le_rfl s hs hs
        all_goals
          rw [interior_Ici] at hr
          have hrτ : τ < r := (show τ ≤ t from ht).trans_lt hr
          have hdr := (hd r hrτ.le).hasDerivAt (Ici_mem_nhds hrτ)
        · exact hdr.differentiableAt.differentiableWithinAt
        · rw [hdr.deriv, ← hgp (show r ∈ Ici τ from hrτ.le)]
          exact hno _ (h.trans_le (hm ht hrτ.le (le_of_lt hr)))
            (EReal.coe_lt_coe_iff.mpr (hlt hrτ.le))
      have hs : t ≤ t + (sSup (p '' Ici τ) - p t) / ε := by
        have := div_nonneg (sub_nonneg.mpr (hlt ht).le) hε.le
        linarith
      have := hle _ hs
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hε.ne'] at this
      linarith [hlt (hI hs)]

/-- If `ϑ` is continuous, and constant while the path is, then `ϑ` less the slope of the path is a
continuous function `w` of the level. -/
theorem exists_eq_comp_path {ϑ : ℝ → ℝ} (hd : ∀ t, HasDerivAt p (k t) t) (hk : Continuous k)
    (hm : Monotone p) (hbot : Tendsto p atBot atBot) (htop : Tendsto p atTop atTop)
    (hϑ : Continuous ϑ) (hϑp : ∀ s t, p s = p t → ϑ s = ϑ t) :
    ∃ w, Continuous w ∧ ∀ t, w (p t) = ϑ t - k t := by
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hs : Surjective p := hp.surjective htop hbot
  have hfib : ∀ s t, s < t → p s = p t → ϑ s - k s = ϑ t - k t := fun s t h e ↦ by
    have hz {u : ℝ} (hu : u ∈ Icc s t) : k u = 0 := slope_eq_zero h hu
      (fun r hr ↦ le_antisymm (hm hr.2) (e ▸ hm hr.1)) (hd u).hasDerivWithinAt
    rw [hϑp s t e, hz ⟨le_rfl, h.le⟩, hz ⟨h.le, le_rfl⟩]
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ t, w (p t) = ϑ t - k t := by
    refine ⟨fun x ↦ ϑ (surjInv hs x) - k (surjInv hs x), fun t ↦ ?_⟩
    rcases lt_trichotomy (surjInv hs (p t)) t with h | h | h
    · exact hfib _ _ h (surjInv_eq hs _)
    · simp only [h]
    · exact (hfib _ _ h (surjInv_eq hs _).symm).symm
  refine ⟨w, continuous_iff_continuousAt.mpr fun x ↦ ?_, hw⟩
  obtain ⟨a, ha⟩ := hs (x - 1)
  obtain ⟨b, hb⟩ := hs (x + 1)
  have hab : a ≤ b := le_of_not_gt fun h ↦ by linarith [hm h.le]
  exact (continuousOn_of_comp_path hab hp.continuousOn (hm.monotoneOn _)
    (hϑ.sub hk).continuousOn fun t _ ↦ hw t).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))

end path

end TimeMonotoneODEs
