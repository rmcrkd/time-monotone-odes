/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.ArrivalTest
public import TimeMonotoneODEs.Appendices.MaximalSolution

/-!
# Lower and upper polygons

Fix a ratio `q > 1`. From a point where `f = r > 0`, draw a straight line of slope `r / q`, and stop
when `f`, read along the line, has risen to `q r` or fallen to `r / q`: this is a corner, and the
next line starts there. These lines form a lower polygon. With the slope `q r` they form an upper
one. A solution runs between them.

## Main definitions

* `IsLine f q k p p'`: a line from `p` to `p'` of slope `k * f p`, on which `f` stays between
  `f p / q` and `q * f p`. It belongs to a lower polygon if `k = q⁻¹`, and to an upper one if
  `k = q`.

## Main statements

* `lowerPolygon_last`, `upperPolygon_first`: the upper polygon comes to each level first, and the
  lower one last, and `f` is largest on the lower polygon there, and smallest on the upper one.
* `ArrivesFromBelow.of_lowerPolygon`: a solution arrives where the corners of a lower polygon
  converge.
* `exists_eq_of_upperPolygon`: a solution climbs through every level to which the upper polygon
  climbs.

## References

* `maths/appendices/e-arrival-test.md`, Proposition 5
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {q k T : ℝ} {p : ℕ → ℝ × ℝ} {φ : ℝ → ℝ}

/-- The level at the time `s` of the line from the point `p` with slope `k * f p`. -/
def lineAt (f : ℝ → ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  p.2 + k * f p.1 p.2 * (s - p.1)

/-- A line from `p`, where the field is positive, to `p'`, with slope `k * f p`. Along it the field
stays between `f p / q` and `q * f p`. -/
structure IsLine (f : ℝ → ℝ → ℝ) (q k : ℝ) (p p' : ℝ × ℝ) : Prop where
  pos : 0 < f p.1 p.2
  lt : p.1 < p'.1
  eq : p'.2 = lineAt f k p p'.1
  mem : ∀ s ∈ Icc p.1 p'.1, f s (lineAt f k p s) ∈ Icc (f p.1 p.2 / q) (q * f p.1 p.2)

section oneLine

variable {a b c y m : ℝ}

/-- A solution from on or above the start of a line stays on or above it, if the slope of the line
is positive and at most the field along it. -/
theorem line_le_solution (hf : TimeMonotone f) (hm : 0 < m)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (f t (φ t)) (Icc a b) t) (h₀ : y ≤ φ a)
    (hle : ∀ s ∈ Icc a b, m ≤ f s (y + m * (s - a))) {t : ℝ} (ht : t ∈ Icc a b) :
    y + m * (t - a) ≤ φ t := by
  by_contra hcon
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s ↦ φ s - (y + m * (s - a)))
      (f s (φ s) - m) (Icc a b) s := fun s hs ↦ by
    simpa using (hφ s hs).fun_sub
      ((((hasDerivWithinAt_id s _).sub_const a).const_mul m).const_add y)
  -- `r` is the last time at which the solution is on the line; just after it, the solution rises
  obtain ⟨r, hr, hr0, hafter⟩ := exists_last_crossing (g := fun s ↦ φ s - (y + m * (s - a)))
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)) (by simpa using h₀) (by linarith) ht.1
  have hrb : r < b := hr.2.trans_le ht.2
  have hφr : φ r = y + m * (r - a) := by linarith
  have hyr : y ≤ φ r := by
    rw [hφr]
    linarith [mul_nonneg hm.le (sub_nonneg.mpr hr.1)]
  obtain ⟨η, hη, hup⟩ := gt_right_of_deriv_gt
    ((hφ r ⟨hr.1, hrb.le⟩).mono fun s hs ↦ ⟨hr.1.trans hs.1, hs.2.le⟩)
    (hm.trans_le (hφr ▸ hle r ⟨hr.1, hrb.le⟩)) hrb
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hr.2 (lt_add_of_pos_right r hη))
  have hut : u < t := hu'.trans_le (min_le_left _ _)
  have hsub : Icc r u ⊆ Icc a b := Icc_subset_Icc hr.1 (hut.le.trans ht.2)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r u)
    (fun s hs ↦ (hd s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs ↦ (hd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)) fun s hs ↦ by
      rw [interior_Icc] at hs
      -- the line has passed the level `φ s` at an earlier time `s'`
      have h₁ := hafter s ⟨hs.1, hs.2.le.trans hut.le⟩
      have h₂ := hup s ⟨hs.1, hs.2.trans (hu'.trans_le (min_le_right _ _))⟩
      obtain ⟨s', hs'⟩ : ∃ s', s' = a + (φ s - y) / m := ⟨_, rfl⟩
      have hs'eq : y + m * (s' - a) = φ s := by rw [hs']; field_simp; ring
      have has' : a ≤ s' := by
        rw [hs']
        linarith [div_nonneg (by linarith : 0 ≤ φ s - y) hm.le]
      have hs's : s' ≤ s := by
        by_contra hlt
        linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right (not_le.mp hlt) a) hm]
      have := hle s' ⟨has', hs's.trans (hs.2.le.trans (hut.le.trans ht.2))⟩
      rw [hs'eq] at this
      linarith [hf.mono (φ s) hs's]
  have h₁ := hmono (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  have h₂ := hafter u ⟨hu, hut.le⟩
  simp only at h₁
  linarith

/-- A solution from on or below the start of a line stays on or below it, if the slope of the line
is positive and at least the field along it. -/
theorem solution_le_line (hf : TimeMonotone f) (hm : 0 < m) (hcb : c ≤ b)
    (hφ : ∀ t ∈ Icc a c, HasDerivWithinAt φ (f t (φ t)) (Icc a c) t) (h₀ : φ a ≤ y)
    (hle : ∀ s ∈ Icc a b, f s (y + m * (s - a)) ≤ m) {t : ℝ} (ht : t ∈ Icc a c) :
    φ t ≤ y + m * (t - a) := by
  by_contra hcon
  have hd : ∀ s ∈ Icc a c, HasDerivWithinAt (fun s ↦ y + m * (s - a) - φ s)
      (m - f s (φ s)) (Icc a c) s := fun s hs ↦ by
    simpa using
      ((((hasDerivWithinAt_id s _).sub_const a).const_mul m).const_add y).fun_sub (hφ s hs)
  -- `r` is the last time at which the solution is on the line
  obtain ⟨r, hr, hr0, hafter⟩ := exists_last_crossing (g := fun s ↦ y + m * (s - a) - φ s)
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2)) (by simpa using h₀) (by linarith) ht.1
  have hrc : r < c := hr.2.trans_le ht.2
  -- just after `r`, the solution is below the end of the line
  have hend : φ r < y + m * (b - a) := by
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right (hrc.trans_le hcb) a) hm]
  have hev : ∀ᶠ s in 𝓝[>] r, φ s < y + m * (b - a) :=
    (((hφ r ⟨hr.1, hrc.le⟩).continuousWithinAt.mono (Icc_subset_Icc_left hr.1)
      |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hrc)).mono Ioi_subset_Ici_self).eventually
        (gt_mem_nhds hend)
  obtain ⟨v, hv, hvsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hr.2 (mem_Ioi.mp hv))
  have hut : u < t := hu'.trans_le (min_le_left _ _)
  have hsub : Icc r u ⊆ Icc a c := Icc_subset_Icc hr.1 (hut.le.trans ht.2)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r u)
    (fun s hs ↦ (hd s (hsub hs)).continuousWithinAt.mono hsub)
    (fun s hs ↦ (hd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)) fun s hs ↦ by
      rw [interior_Icc] at hs
      -- the line passes the level `φ s` at a later time `s'`
      have h₁ := hafter s ⟨hs.1, hs.2.le.trans hut.le⟩
      have h₂ : φ s < y + m * (b - a) := hvsub ⟨hs.1, hs.2.trans (hu'.trans_le (min_le_right _ _))⟩
      obtain ⟨s', hs'⟩ : ∃ s', s' = a + (φ s - y) / m := ⟨_, rfl⟩
      have hs'eq : y + m * (s' - a) = φ s := by rw [hs']; field_simp; ring
      have hss' : s ≤ s' := by
        by_contra hlt
        linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right (not_le.mp hlt) a) hm]
      have hs'b : s' ≤ b := by
        by_contra hlt
        linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right (not_le.mp hlt) a) hm]
      have := hle s' ⟨(hr.1.trans hs.1.le).trans hss', hs'b⟩
      rw [hs'eq] at this
      linarith [hf.mono (φ s) hss']
  have h₁ := hmono (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  have h₂ := hafter u ⟨hu, hut.le⟩
  simp only at h₁
  linarith

theorem lineAt_strictMono {p : ℝ × ℝ} (hk : 0 < k) (hp : 0 < f p.1 p.2) :
    StrictMono (lineAt f k p) := fun s t hst ↦ by
  unfold lineAt
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hst p.1) (mul_pos hk hp)]

theorem lineAt_self (f : ℝ → ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) : lineAt f k p p.1 = p.2 := by
  simp [lineAt]

theorem IsLine.level_lt {p p' : ℝ × ℝ} (h : IsLine f q k p p') (hk : 0 < k) : p.2 < p'.2 := by
  rw [h.eq, ← lineAt_self f k p]
  exact lineAt_strictMono hk h.pos (by simpa [lineAt] using h.lt)

end oneLine

section lines

/-- The solution is on or above the lower polygon. -/
theorem lowerPolygon_le (hf : TimeMonotone f) (hq : 1 < q) {n : ℕ}
    (hp : ∀ i < n, IsLine f q q⁻¹ (p i) (p (i + 1))) (hφ₀ : (p 0).2 ≤ φ (p 0).1)
    (hφ : ∀ t ∈ Icc (p 0).1 T, HasDerivWithinAt φ (f t (φ t)) (Icc (p 0).1 T) t) :
    (∀ i ≤ n, (p 0).1 ≤ (p i).1 ∧ ((p i).1 ≤ T → (p i).2 ≤ φ (p i).1)) ∧
      ∀ i < n, ∀ s ∈ Icc (p i).1 (p (i + 1)).1, s ≤ T → lineAt f q⁻¹ (p i) s ≤ φ s := by
  have hline : ∀ i < n, (p 0).1 ≤ (p i).1 → ((p i).1 ≤ T → (p i).2 ≤ φ (p i).1) →
      ∀ s ∈ Icc (p i).1 (p (i + 1)).1, s ≤ T → lineAt f q⁻¹ (p i) s ≤ φ s := by
    intro i hi h₀ h s hs hsT
    refine line_le_solution hf (mul_pos (by positivity) (hp i hi).pos)
      (fun t ht ↦ (hφ t ⟨h₀.trans ht.1, ht.2.trans hsT⟩).mono (Icc_subset_Icc h₀ hsT))
      (h (hs.1.trans hsT)) (fun t ht ↦ ?_) (right_mem_Icc.mpr hs.1)
    have := ((hp i hi).mem t ⟨ht.1, ht.2.trans hs.2⟩).1
    rwa [div_eq_inv_mul] at this
  have hcorner : ∀ i ≤ n, (p 0).1 ≤ (p i).1 ∧ ((p i).1 ≤ T → (p i).2 ≤ φ (p i).1) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ ⟨le_rfl, fun _ ↦ hφ₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨h₁, h₂⟩ := ih (by lia)
      have hl := hp i (by lia)
      exact ⟨h₁.trans hl.lt.le, fun hT ↦ hl.eq ▸
        hline i (by lia) h₁ h₂ _ (right_mem_Icc.mpr hl.lt.le) hT⟩
  exact ⟨hcorner, fun i hi ↦ hline i hi (hcorner i hi.le).1 (hcorner i hi.le).2⟩

/-- The solution is on or below the upper polygon, so before each corner it is below its level. -/
theorem le_upperPolygon (hf : TimeMonotone f) (hq : 1 < q) {n : ℕ}
    (hp : ∀ i < n, IsLine f q q (p i) (p (i + 1))) (hφ₀ : φ (p 0).1 ≤ (p 0).2)
    (hφ : ∀ t ∈ Icc (p 0).1 T, HasDerivWithinAt φ (f t (φ t)) (Icc (p 0).1 T) t) :
    (∀ i ≤ n, (p 0).1 ≤ (p i).1 ∧ ((p i).1 ≤ T → φ (p i).1 ≤ (p i).2) ∧
      ∀ t ∈ Icc (p 0).1 T, t < (p i).1 → φ t < (p i).2) ∧
      ∀ i < n, ∀ s ∈ Icc (p i).1 (p (i + 1)).1, s ≤ T → φ s ≤ lineAt f q (p i) s := by
  have hq₀ : 0 < q := by linarith
  have hline : ∀ i < n, (p 0).1 ≤ (p i).1 → ((p i).1 ≤ T → φ (p i).1 ≤ (p i).2) →
      ∀ s ∈ Icc (p i).1 (p (i + 1)).1, s ≤ T → φ s ≤ lineAt f q (p i) s := by
    intro i hi h₀ h s hs hsT
    exact solution_le_line hf (mul_pos hq₀ (hp i hi).pos) hs.2
      (fun t ht ↦ (hφ t ⟨h₀.trans ht.1, ht.2.trans hsT⟩).mono (Icc_subset_Icc h₀ hsT))
      (h (hs.1.trans hsT)) (fun t ht ↦ ((hp i hi).mem t ht).2) (right_mem_Icc.mpr hs.1)
  have hcorner : ∀ i ≤ n, (p 0).1 ≤ (p i).1 ∧ ((p i).1 ≤ T → φ (p i).1 ≤ (p i).2) ∧
      ∀ t ∈ Icc (p 0).1 T, t < (p i).1 → φ t < (p i).2 := by
    intro i
    induction i with
    | zero => exact fun _ ↦ ⟨le_rfl, fun _ ↦ hφ₀, fun t ht hlt ↦ absurd ht.1 (not_le.mpr hlt)⟩
    | succ i ih =>
      intro hi
      obtain ⟨h₁, h₂, h₃⟩ := ih (by lia)
      have hl := hp i (by lia)
      refine ⟨h₁.trans hl.lt.le, fun hT ↦ hl.eq ▸
        hline i (by lia) h₁ h₂ _ (right_mem_Icc.mpr hl.lt.le) hT, fun t ht hlt ↦ ?_⟩
      rcases lt_or_ge t (p i).1 with h | h
      · exact (h₃ t ht h).trans (hl.level_lt hq₀)
      · rw [hl.eq]
        exact (hline i (by lia) h₁ h₂ t ⟨h, hlt.le⟩ ht.2).trans_lt
          (lineAt_strictMono hq₀ hl.pos hlt)
  exact ⟨hcorner, fun i hi ↦ hline i hi (hcorner i hi.le).1 (hcorner i hi.le).2.1⟩

/-- **Proposition 5, the lower polygon.** Let a solution and a lower polygon leave the same point.
At each level to which both have climbed, the solution with `f > 0` on the way, the solution comes
first, and `f` is at most its value on the lower polygon. -/
theorem lowerPolygon_last (hf : TimeMonotone f) (hq : 1 < q) {n : ℕ}
    (hp : ∀ i < n, IsLine f q q⁻¹ (p i) (p (i + 1))) (hφ : IsSolution f (p 0).1 (p 0).2 T φ)
    {t : ℝ} (ht : t ∈ Ico (p 0).1 T) (hpos : ∀ r ∈ Icc (p 0).1 t, 0 < f r (φ r)) {i : ℕ}
    (hi : i < n) {s : ℝ} (hs : s ∈ Icc (p i).1 (p (i + 1)).1) (h : φ t = lineAt f q⁻¹ (p i) s) :
    t ≤ s ∧ f t (φ t) ≤ f s (φ t) := by
  have hd : ∀ r ∈ Icc (p 0).1 t, HasDerivWithinAt φ (f r (φ r)) (Icc (p 0).1 t) r := fun r hr ↦
    (hφ.deriv r ⟨hr.1, hr.2.trans_lt ht.2⟩).mono fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
  obtain ⟨h₁, h₂⟩ := lowerPolygon_le hf hq hp hφ.init.ge hd
  have hts : t ≤ s := by
    by_contra hlt
    have hst := not_le.mp hlt
    have hmono : StrictMonoOn φ (Icc (p 0).1 t) := strictMonoOn_of_hasDerivWithinAt_pos
      (convex_Icc _ _) (fun r hr ↦ (hd r hr).continuousWithinAt)
      (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
      fun r hr ↦ hpos r (interior_subset hr)
    have := hmono ⟨(h₁ i hi.le).1.trans hs.1, hst.le⟩ (right_mem_Icc.mpr ht.1) hst
    exact absurd (h₂ i hi s hs hst.le) (not_le.mpr (h ▸ this))
  exact ⟨hts, hf.mono _ hts⟩

/-- **Proposition 5, the upper polygon.** Let an upper polygon leave a point on or above a solution.
At each level to which both have climbed, the upper polygon comes first, and `f` is at least its
value on the polygon. -/
theorem upperPolygon_first (hf : TimeMonotone f) (hq : 1 < q) {n : ℕ}
    (hp : ∀ i < n, IsLine f q q (p i) (p (i + 1))) (hφ₀ : φ (p 0).1 ≤ (p 0).2)
    {t : ℝ} (ht : (p 0).1 ≤ t)
    (hφ : ∀ r ∈ Icc (p 0).1 t, HasDerivWithinAt φ (f r (φ r)) (Icc (p 0).1 t) r) {i : ℕ}
    (hi : i < n) {s : ℝ} (hs : s ∈ Icc (p i).1 (p (i + 1)).1) (h : φ t = lineAt f q (p i) s) :
    s ≤ t ∧ f s (φ t) ≤ f t (φ t) := by
  have hq₀ : 0 < q := by linarith
  obtain ⟨h₁, h₂⟩ := le_upperPolygon hf hq hp hφ₀ hφ
  have hl := hp i hi
  have hst : s ≤ t := by
    by_contra hlt
    have hts := not_le.mp hlt
    rcases lt_or_ge t (p i).1 with h' | h'
    · have h₃ := (h₁ i hi.le).2.2 t (right_mem_Icc.mpr ht) h'
      have h₄ := (lineAt_strictMono (f := f) hq₀ hl.pos).monotone hs.1
      rw [lineAt_self] at h₄
      linarith
    · have h₃ := h₂ i hi t ⟨h', hts.le.trans hs.2⟩ le_rfl
      linarith [lineAt_strictMono (f := f) hq₀ hl.pos hts]
  exact ⟨hst, hf.mono _ hst⟩

/-- **Proposition 5, part 1.** If infinitely many corners of the lower polygon converge to `(τ, ξ)`,
then `f τ ξ = 0` and a solution arrives there from below. -/
theorem ArrivesFromBelow.of_lowerPolygon (hf : TimeMonotone f) (hq : 1 < q) {τ ξ : ℝ}
    (hp : ∀ n, IsLine f q q⁻¹ (p n) (p (n + 1)))
    (hcorner : ∀ n, f (p (n + 1)).1 (p (n + 1)).2 = q * f (p n).1 (p n).2 ∨
      f (p (n + 1)).1 (p (n + 1)).2 = f (p n).1 (p n).2 / q)
    (hlim : Tendsto p atTop (𝓝 (τ, ξ))) : f τ ξ = 0 ∧ ArrivesFromBelow f τ ξ := by
  have hq₀ : 0 < q := by linarith
  have hr : Tendsto (fun n ↦ f (p n).1 (p n).2) atTop (𝓝 (f τ ξ)) :=
    (hf.continuous.tendsto (τ, ξ)).comp hlim
  -- from one corner to the next, `f` changes by a fixed share of its value
  have hzero : f τ ξ = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto' hr fun n ↦ (hp n).pos.le)
    have hstep : ∀ n, (1 - q⁻¹) * f (p n).1 (p n).2 ≤
        |f (p (n + 1)).1 (p (n + 1)).2 - f (p n).1 (p n).2| := fun n ↦ by
      have hpos := (hp n).pos
      have hqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq₀.ne'
      have hqi₀ : 0 < q⁻¹ := by positivity
      rcases hcorner n with h | h <;> rw [h]
      · refine le_trans ?_ (le_abs_self _)
        have : 0 ≤ (q - 1 - (1 - q⁻¹)) := by nlinarith [sq_nonneg (q - 1)]
        nlinarith
      · refine le_trans (le_of_eq ?_) (neg_abs_le _ |> neg_le.mp)
        rw [div_eq_inv_mul]
        ring
    have h := le_of_tendsto_of_tendsto' (hr.const_mul (1 - q⁻¹))
      ((hr.comp (tendsto_add_atTop_nat 1)).sub hr).abs hstep
    simp only [sub_self, abs_zero] at h
    exact nonpos_of_mul_nonpos_right h (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))
  have htime : StrictMono fun n ↦ (p n).1 := strictMono_nat_of_lt_succ fun n ↦ (hp n).lt
  have hlevel : StrictMono fun n ↦ (p n).2 := strictMono_nat_of_lt_succ fun n ↦
    (hp n).level_lt (by positivity)
  have hlt : ∀ n, (p n).1 < τ := fun n ↦ (htime n.lt_succ_self).trans_le
    (htime.monotone.ge_of_tendsto ((continuous_fst.tendsto _).comp hlim) _)
  have hlt' : (p 0).2 < ξ := (hlevel Nat.zero_lt_one).trans_le
    (hlevel.monotone.ge_of_tendsto ((continuous_snd.tendsto _).comp hlim) _)
  -- a solution between the levels `(p 0).2` and `ξ`, on or above the lower polygon
  obtain ⟨φ, hφ₀, hφ, hφI⟩ := exists_solution_mem_Icc hf.continuous (hlt 0).le
    ⟨le_rfl, hlt'.le⟩ (fun t ht ↦ (hp 0).pos.le.trans (hf.mono _ ht.1))
    fun t ht ↦ (hf.mono ξ ht.2).trans hzero.le
  have hge : ∀ n, (p n).2 ≤ φ (p n).1 := fun n ↦
    ((lowerPolygon_le hf hq (n := n) (fun i _ ↦ hp i) hφ₀.ge hφ).1 n le_rfl).2 (hlt n).le
  have hφlim : Tendsto (fun n ↦ φ (p n).1) atTop (𝓝 (φ τ)) :=
    ((hφ τ (right_mem_Icc.mpr (hlt 0).le)).continuousWithinAt.tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).comp hlim,
        Eventually.of_forall fun n ↦ ⟨htime.monotone n.zero_le, (hlt n).le⟩⟩)
  exact ⟨hzero, (arrivesFromBelow_iff hf.continuous).mpr ⟨(p 0).1, hlt 0, φ, hφ₀.trans_lt hlt',
    le_antisymm (hφI τ (right_mem_Icc.mpr (hlt 0).le)).2
      (le_of_tendsto_of_tendsto' ((continuous_snd.tendsto _).comp hlim) hφlim hge), hφ⟩⟩

/-- Each level to which the lines climb is on one of them. -/
theorem exists_lineAt_eq {n : ℕ} (hp : ∀ i ≤ n, IsLine f q k (p i) (p (i + 1))) {y : ℝ}
    (hy : y ∈ Icc (p 0).2 (p (n + 1)).2) :
    ∃ i ≤ n, ∃ s ∈ Icc (p i).1 (p (i + 1)).1, lineAt f k (p i) s = y := by
  have hon : ∀ i ≤ n, y ∈ Icc (p i).2 (p (i + 1)).2 →
      ∃ s ∈ Icc (p i).1 (p (i + 1)).1, lineAt f k (p i) s = y := fun i hi hyi ↦ by
    have hc : ContinuousOn (lineAt f k (p i)) (Icc (p i).1 (p (i + 1)).1) := by
      unfold lineAt
      fun_prop
    have := intermediate_value_Icc (hp i hi).lt.le hc
    rw [lineAt_self, ← (hp i hi).eq] at this
    exact this hyi
  induction n with
  | zero => exact ⟨0, le_rfl, hon 0 le_rfl hy⟩
  | succ n ih =>
    rcases le_total y (p (n + 1)).2 with h | h
    · obtain ⟨i, hi, hs⟩ := ih (fun i hi ↦ hp i (by lia)) ⟨hy.1, h⟩ fun i hi ↦ hon i (by lia)
      exact ⟨i, by lia, hs⟩
    · exact ⟨n + 1, le_rfl, hon _ le_rfl ⟨h, hy.2⟩⟩

/-- For some `m > 0`, the line of slope `m` from the start of an upper polygon is later than it is,
and the field along it is at least `m`. -/
theorem exists_slope_of_upperPolygon (hf : TimeMonotone f) (hq : 1 < q) {n : ℕ}
    (hp : ∀ i ≤ n, IsLine f q q (p i) (p (i + 1))) :
    ∃ m > 0, m * ((p (n + 1)).1 - (p 0).1) ≤ (p (n + 1)).2 - (p 0).2 ∧
      ∀ s ≥ (p 0).1, (p 0).2 + m * (s - (p 0).1) ≤ (p (n + 1)).2 →
        m ≤ f s ((p 0).2 + m * (s - (p 0).1)) := by
  have hq₀ : 0 < q := by linarith
  -- the claim for one more line, from the point `p i`
  have hstep : ∀ i ≤ n, ∀ m > 0, m ≤ f (p i).1 (p i).2 / q →
      m * ((p i).1 - (p 0).1) ≤ (p i).2 - (p 0).2 →
      m * ((p (i + 1)).1 - (p 0).1) ≤ (p (i + 1)).2 - (p 0).2 ∧
      ∀ s ≥ (p 0).1, (p i).2 ≤ (p 0).2 + m * (s - (p 0).1) →
        (p 0).2 + m * (s - (p 0).1) ≤ (p (i + 1)).2 →
          m ≤ f s ((p 0).2 + m * (s - (p 0).1)) := by
    intro i hi m hm hmr h₀
    have hl := hp i hi
    have hmq : m ≤ q * f (p i).1 (p i).2 := hmr.trans (by
      rw [div_le_iff₀ hq₀]
      nlinarith [mul_pos hq₀ hl.pos, hl.pos])
    have hslope : ∀ u ≥ (p i).1, m * (u - (p 0).1) ≤ lineAt f q (p i) u - (p 0).2 := fun u hu ↦ by
      unfold lineAt
      nlinarith [mul_le_mul_of_nonneg_right hmq (sub_nonneg.mpr hu)]
    refine ⟨hl.eq ▸ hslope _ hl.lt.le, fun s _ hs₁ hs₂ ↦ ?_⟩
    have hc : ContinuousOn (lineAt f q (p i)) (Icc (p i).1 (p (i + 1)).1) := by
      unfold lineAt
      fun_prop
    have hiv := intermediate_value_Icc hl.lt.le hc
    rw [lineAt_self, ← hl.eq] at hiv
    obtain ⟨u, hu, hueq⟩ := hiv ⟨hs₁, hs₂⟩
    have hus : u ≤ s := by
      have := hslope u hu.1
      rw [hueq] at this
      exact le_of_sub_nonneg (by nlinarith)
    rw [← hueq]
    exact (hmr.trans (hl.mem u hu).1).trans (hf.mono _ hus)
  induction n with
  | zero =>
    obtain ⟨h₁, h₂⟩ := hstep 0 le_rfl _ (div_pos (hp 0 le_rfl).pos hq₀) le_rfl (by simp)
    refine ⟨_, div_pos (hp 0 le_rfl).pos hq₀, h₁, fun s hs ↦ h₂ s hs ?_⟩
    linarith [mul_nonneg (div_pos (hp 0 le_rfl).pos hq₀).le (sub_nonneg.mpr hs)]
  | succ n ih =>
    obtain ⟨m, hm, h₁, h₂⟩ := ih (fun i hi ↦ hp i (by lia)) fun i hi ↦ hstep i (by lia)
    obtain ⟨m', hm', hle⟩ : ∃ m', m' = min m (f (p (n + 1)).1 (p (n + 1)).2 / q) ∧ m' ≤ m :=
      ⟨_, rfl, min_le_left _ _⟩
    have hm'₀ : 0 < m' := hm' ▸ lt_min hm (div_pos (hp _ le_rfl).pos hq₀)
    have h0n : 0 ≤ (p (n + 1)).1 - (p 0).1 := by
      have : ∀ i ≤ n + 1, (p 0).1 ≤ (p i).1 := fun i ↦ by
        induction i with
        | zero => simp
        | succ i ih' => exact fun hi ↦ (ih' (by lia)).trans (hp i (by lia)).lt.le
      linarith [this (n + 1) le_rfl]
    obtain ⟨h₃, h₄⟩ := hstep (n + 1) le_rfl m' hm'₀ (hm' ▸ min_le_right _ _)
      ((mul_le_mul_of_nonneg_right hle h0n).trans h₁)
    refine ⟨m', hm'₀, h₃, fun s hs hsle ↦ ?_⟩
    rcases le_total (p (n + 1)).2 ((p 0).2 + m' * (s - (p 0).1)) with h | h
    · exact h₄ s hs h hsle
    · -- the steeper line of slope `m` passes the same level earlier
      obtain ⟨u, hu⟩ : ∃ u, u = (p 0).1 + m' / m * (s - (p 0).1) := ⟨_, rfl⟩
      have hu₀ : (p 0).1 ≤ u := by
        rw [hu]
        linarith [mul_nonneg (div_pos hm'₀ hm).le (sub_nonneg.mpr hs)]
      have hus : u ≤ s := by
        rw [hu]
        linarith [mul_le_mul_of_nonneg_right ((div_le_one hm).mpr hle) (sub_nonneg.mpr hs)]
      have hueq : m * (u - (p 0).1) = m' * (s - (p 0).1) := by
        rw [hu]
        field_simp
        ring
      have := h₂ u hu₀ (by rwa [hueq])
      rw [hueq] at this
      exact hle.trans (this.trans (hf.mono _ hus))

/-- **Proposition 5, part 2.** A maximal solution climbs, with `f > 0`, through every level to which
the upper polygon from its start climbs. -/
theorem exists_eq_of_upperPolygon (hf : TimeMonotone f) (hq : 1 < q) {n : ℕ}
    (hp : ∀ i ≤ n, IsLine f q q (p i) (p (i + 1))) {φ : ℝ → EReal}
    (hφ : IsMaximalSolution f (p 0).1 (p 0).2 φ) {y : ℝ} (hy : y ∈ Icc (p 0).2 (p (n + 1)).2) :
    ∃ t ≥ (p 0).1, φ t = y ∧ 0 < f t y := by
  obtain ⟨t, ht, hty⟩ : ∃ t ≥ (p 0).1, φ t = y := by
    by_contra! hcon
    -- otherwise the solution stays below `y`
    have hlt : ∀ t ≥ (p 0).1, φ t < y := fun t ht ↦ by
      by_contra hge
      obtain ⟨u, hu, huy⟩ := isPreconnected_Ici.intermediate_value (self_mem_Ici (a := (p 0).1)) ht
        hφ.continuousOn ⟨hφ.init.trans_le (EReal.coe_le_coe_iff.mpr hy.1), not_lt.mp hge⟩
      exact hcon u hu huy
    obtain ⟨m, hm, -, hslope⟩ := exists_slope_of_upperPolygon hf hq hp
    obtain ⟨b, hb⟩ : ∃ b, b = (p 0).1 + (y - (p 0).2) / m := ⟨_, rfl⟩
    have hb₀ : (p 0).1 ≤ b := by
      rw [hb]
      linarith [div_nonneg (sub_nonneg.mpr hy.1) hm.le]
    have hby : (p 0).2 + m * (b - (p 0).1) = y := by
      rw [hb]
      field_simp
      ring
    obtain ⟨u, hu, hinf, hfin⟩ := hφ.exists_finite_before hb₀
    have hsol := hφ.isSolution hfin
    -- up to the time `u`, it is above the line of slope `m`
    have habove : ∀ s ∈ Ico (p 0).1 u, (((p 0).2 + m * (s - (p 0).1) : ℝ) : EReal) ≤ φ s := by
      intro s hs
      rw [← EReal.coe_toReal (hfin s hs).1 (hfin s hs).2, EReal.coe_le_coe_iff]
      refine line_le_solution hf hm (fun r hr ↦ (hsol.deriv r ⟨hr.1, hr.2.trans_lt hs.2⟩).mono
        fun v hv ↦ ⟨hv.1, hv.2.trans_lt hs.2⟩) hsol.init.ge (fun r hr ↦ hslope r hr.1 ?_)
        (right_mem_Icc.mpr hs.1)
      refine le_trans ?_ hy.2
      rw [← hby]
      linarith [mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hr.2.trans (hs.2.le.trans hu.2)) (p 0).1) hm.le]
    have hu' : (((p 0).2 + m * (u - (p 0).1) : ℝ) : EReal) ≤ φ u := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, hφ.init]
        simp
      · have hcl : Continuous fun s : ℝ ↦ (((p 0).2 + m * (s - (p 0).1) : ℝ) : EReal) :=
          continuous_coe_real_ereal.comp (by fun_prop)
        refine le_of_tendsto_of_tendsto ((hcl.tendsto u).mono_left nhdsWithin_le_nhds)
          (hφ.tendsto_left h) ?_
        filter_upwards [Ioo_mem_nhdsLT h] with s hs using habove s ⟨hs.1.le, hs.2⟩
    rcases hinf with rfl | h | h
    · rw [hby] at hu'
      exact absurd hu' (not_le.mpr (hlt _ hb₀))
    · exact absurd (hlt u hu.1) (by simp [h])
    · exact absurd (h ▸ hu') (by simpa only [le_bot_iff] using EReal.coe_ne_bot _)
  refine ⟨t, ht, hty, ?_⟩
  -- the solution is finite up to the time `t`, and later at the level `y` than the upper polygon
  have hfin : ∀ s ∈ Icc (p 0).1 t, φ s ≠ ⊤ ∧ φ s ≠ ⊥ := fun s hs ↦ by
    refine not_or.mp fun h ↦ ?_
    have := hφ.blowUp s hs.1 h t hs.2
    rcases h with h | h <;> simp [h, hty] at this
  obtain ⟨i, hi, s, hs, hsy⟩ := exists_lineAt_eq hp hy
  have h := (upperPolygon_first (φ := fun s ↦ (φ s).toReal) hf hq (n := n + 1)
    (fun i hi ↦ hp i (by lia)) (by simp [hφ.init]) ht
    (fun r hr ↦ (hφ.deriv r hr.1 _ (EReal.coe_toReal (hfin r hr).1 (hfin r hr).2).symm).mono
      Icc_subset_Ici_self) (by lia : i < n + 1) hs (by simp [hty, hsy])).2
  simp only [hty, EReal.toReal_coe] at h
  have hmem := ((hp i hi).mem s hs).1
  rw [hsy] at hmem
  exact ((div_pos (hp i hi).pos (by linarith)).trans_le hmem).trans_le h

end lines

end TimeMonotoneODEs
