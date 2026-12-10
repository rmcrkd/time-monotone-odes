/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# A field with a given zero path

For an upper semicontinuous `ζ`, `zeroPathField ζ σ h` is the distance to the hypograph of `ζ`,
capped at `1`, or `h` switched on after time `σ`, whichever is larger. It is continuous and
non-decreasing in time, and not positive exactly on the hypograph, so its zero path is `ζ`
(`zeroPath_zeroPathField`). `Sharpness.lean` uses it with the profile of `Sharpness/Profile.lean`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Function Metric

namespace TimeMonotoneODEs

section field

variable {ζ : ℝ → EReal} {σ : ℝ} {h h' : ℝ → ℝ}

/-- The hypograph of `ζ`: the region on or below its graph, drawn with `t` against `y`. -/
def hypograph (ζ : ℝ → EReal) : Set (ℝ × ℝ) := {p | (p.1 : EReal) ≤ ζ p.2}

/-- The field built from a profile `h`: the distance to the hypograph of `ζ`, capped at `1`, or the
profile switched on after time `σ`, whichever is larger. -/
noncomputable def zeroPathField (ζ : ℝ → EReal) (σ : ℝ) (h : ℝ → ℝ) (t y : ℝ) : ℝ :=
  max (min 1 (infDist (t, y) (hypograph ζ))) (min 1 (max 0 (t - σ)) * h y)

theorem isClosed_hypograph (hζ : UpperSemicontinuous ζ) : IsClosed (hypograph ζ) :=
  (upperSemicontinuous_iff_IsClosed_hypograph.mp hζ).preimage
    (continuous_snd.prodMk (continuous_coe_real_ereal.comp continuous_fst))

/-- The hypograph is closed under moving back in time, so the distance to it is non-decreasing in
time. -/
theorem infDist_hypograph_mono (hne : (hypograph ζ).Nonempty) (y : ℝ) :
    Monotone fun t ↦ infDist (t, y) (hypograph ζ) := by
  intro t t' htt'
  refine (le_infDist hne).mpr fun p hp ↦ ?_
  have hp' : (p.1 - (t' - t), p.2) ∈ hypograph ζ :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hp
  calc infDist (t, y) (hypograph ζ) ≤ dist (t, y) (p.1 - (t' - t), p.2) :=
        infDist_le_dist_of_mem hp'
    _ = dist (t', y) p := by
        simp only [Prod.dist_eq, Real.dist_eq, show t - (p.1 - (t' - t)) = t' - p.1 by ring]

theorem ramp_nonneg (t : ℝ) : 0 ≤ min 1 (max 0 (t - σ)) := le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (t : ℝ) : min 1 (max 0 (t - σ)) ≤ 1 := min_le_left _ _

theorem continuous_zeroPathField (hh : Continuous h) :
    Continuous (uncurry (zeroPathField ζ σ h)) :=
  (continuous_const.min (continuous_infDist_pt _)).max
    ((continuous_const.min (continuous_const.max (continuous_fst.sub continuous_const))).mul
      (hh.comp continuous_snd))

theorem zeroPathField_nonneg (t y : ℝ) : 0 ≤ zeroPathField ζ σ h t y :=
  le_max_of_le_left (le_min zero_le_one infDist_nonneg)

theorem zeroPathField_mono (hne : (hypograph ζ).Nonempty) (hh : ∀ y, 0 ≤ h y) (y : ℝ) :
    Monotone fun t ↦ zeroPathField ζ σ h t y := fun _ _ htt' ↦
  max_le_max (min_le_min le_rfl (infDist_hypograph_mono hne y htt'))
    (mul_le_mul_of_nonneg_right (min_le_min le_rfl (max_le_max le_rfl (by linarith))) (hh y))

theorem zeroPathField_le_of_le (hle : ∀ y, h y ≤ h' y) (t y : ℝ) :
    zeroPathField ζ σ h t y ≤ zeroPathField ζ σ h' t y :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (hle y) (ramp_nonneg t))

theorem abs_zeroPathField_sub_le (t y : ℝ) :
    |zeroPathField ζ σ h t y - zeroPathField ζ σ h' t y| ≤ |h y - h' y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (ramp_nonneg t)]
  exact mul_le_of_le_one_left (abs_nonneg _) (ramp_le_one t)

/-- If the profile is `K`-Lipschitz, the field is `(1 + K)`-Lipschitz in the level. -/
theorem abs_zeroPathField_sub_le_mul {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y z, |h y - h z| ≤ K * |y - z|) (t y z : ℝ) :
    |zeroPathField ζ σ h t y - zeroPathField ζ σ h t z| ≤ (1 + K) * |y - z| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    have := (lipschitz_infDist_pt (hypograph ζ)).dist_le_mul (t, y) (t, z)
    simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, NNReal.coe_one, one_mul] at this
    rw [max_eq_right (abs_nonneg _)] at this
    nlinarith [abs_nonneg (y - z)]
  · rw [← mul_sub, abs_mul, abs_of_nonneg (ramp_nonneg t)]
    nlinarith [ramp_le_one (σ := σ) t, ramp_nonneg (σ := σ) t, hK y z, abs_nonneg (y - z),
      abs_nonneg (h y - h z)]

theorem abs_zeroPathField_le {M : ℝ} (hh : ∀ y, 0 ≤ h y) (hM : ∀ y, h y ≤ M) (t y : ℝ) :
    |zeroPathField ζ σ h t y| ≤ max 1 M := by
  rw [abs_of_nonneg (zeroPathField_nonneg t y)]
  exact max_le_max (min_le_left _ _) ((mul_le_of_le_one_left (hh y) (ramp_le_one t)).trans (hM y))

/-- After a time `τ' > σ`, the field is at least `min (1, τ' - σ)` times the profile. -/
theorem le_zeroPathField (hh : ∀ y, 0 ≤ h y) {τ' t : ℝ} (ht : τ' ≤ t) (y : ℝ) :
    min 1 (max 0 (τ' - σ)) * h y ≤ zeroPathField ζ σ h t y :=
  le_max_of_le_right (mul_le_mul_of_nonneg_right
    (min_le_min le_rfl (max_le_max le_rfl (by linarith))) (hh y))

/-- If the profile vanishes wherever `ζ ≥ σ`, the field is not positive exactly on the hypograph. -/
theorem zeroPathField_nonpos_iff (hζ : UpperSemicontinuous ζ) (hne : (hypograph ζ).Nonempty)
    (hvan : ∀ y, h y ≠ 0 → ζ y < σ) {t y : ℝ} :
    zeroPathField ζ σ h t y ≤ 0 ↔ (t : EReal) ≤ ζ y := by
  constructor
  · intro hle
    have h1 : infDist (t, y) (hypograph ζ) ≤ 0 := by
      by_contra hpos
      exact absurd hle (not_le.mpr (lt_max_of_lt_left (lt_min one_pos (not_le.mp hpos))))
    exact ((isClosed_hypograph hζ).mem_iff_infDist_zero hne).mpr (le_antisymm h1 infDist_nonneg)
  · intro hty
    refine max_le (by rw [infDist_zero_of_mem (show (t, y) ∈ hypograph ζ from hty)]; simp) ?_
    by_cases hy : h y = 0
    · rw [hy, mul_zero]
    · have hts : t ≤ σ := EReal.coe_le_coe_iff.mp (hty.trans (hvan y hy).le)
      rw [max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]

theorem sSup_coe_le (e : EReal) :
    sSup ((fun t : ℝ ↦ (t : EReal)) '' {t | (t : EReal) ≤ e}) = e := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · by_contra hlt
    obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
    exact absurd (le_sSup (mem_image_of_mem _ (show t ∈ {t : ℝ | (t : EReal) ≤ e} from h2.le)))
      (not_le.mpr h1)

theorem zeroPath_zeroPathField (hζ : UpperSemicontinuous ζ) (hne : (hypograph ζ).Nonempty)
    (hvan : ∀ y, h y ≠ 0 → ζ y < σ) : zeroPath (zeroPathField ζ σ h) = ζ := by
  funext y
  have hset : {t | zeroPathField ζ σ h t y ≤ 0} = {t : ℝ | (t : EReal) ≤ ζ y} :=
    Set.ext fun t ↦ zeroPathField_nonpos_iff hζ hne hvan
  rw [zeroPath, hset, sSup_coe_le]

end field

end TimeMonotoneODEs
