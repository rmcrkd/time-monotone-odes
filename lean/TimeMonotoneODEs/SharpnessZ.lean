module

public import TimeMonotoneODEs.Approximation
public import TimeMonotoneODEs.Profile

/-!
# Sharpness of (Z)

The statement "sharpness of (Z)" of `maths/uniqueness.md`, as `sharpness`: if (Z) fails at a level
`x`, that is the zero path `ζ` exceeds its essential upper limit at `x`, then some field in the
class with zero path `ζ` has two different solutions from a start `(τ', ξ')` with `ξ' < x` at which
(P) holds. One of the solutions leaves the bounds.

The construction. Take times `σ < τ' < T < ζ x`, with `σ` above the essential upper limit. Near `x`
the levels `y` with `ζ y ≥ σ` form a null set; with the levels away from `x` they form a closed set
`B`. The profile `h` (`profile`, in `Profile.lean`) is continuous and vanishes exactly on `B`, and
`1 / h` is integrable near `x`. The field (`zeroPathField`) is the distance to the hypograph of
`ζ`, capped at `1`, or the profile switched on after time `σ`, whichever is larger. It is not
positive exactly on the hypograph, so its zero path is `ζ`.

Mathlib has no Peano theorem, so the two solutions are limits of solutions of Lipschitz
approximations (`Approximation.lean`), with the profile replaced by its partial sums:
* plus a bound on the tail, from above. Along these solutions `∫ dy / h` grows at least at a fixed
  rate, so their limit rises above `x` before `T`, while `x` is still a zero level;
* from below. These approximations vanish at the level `x`, so their solutions stay at or below
  `x`, and so does their limit.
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

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Sharpness of (Z) (`maths/uniqueness.md`): if (Z) fails at a level `x`, some time-monotone field
with the same zero path has two different solutions from a start below `x` at which (P) holds; one
of them leaves the bounds. -/
theorem sharpness (hf : TimeMonotone f) {x : ℝ} (hx : zeroPath f x ≠ essLimsup (zeroPath f) x) :
    ∃ (g : ℝ → ℝ → ℝ) (τ ξ : ℝ), ξ < x ∧ TimeMonotone g ∧ PositiveBelowStart g τ ξ ∧
      zeroPath g = zeroPath f ∧ ∃ (T : ℝ) (φ₁ φ₂ : ℝ → ℝ), IsSolution g τ ξ T φ₁ ∧
        IsSolution g τ ξ T φ₂ ∧ ¬ WithinBounds g τ ξ T φ₁ ∧ ¬ EqOn φ₁ φ₂ (Ico τ T) := by
  set ζ := zeroPath f
  have hζ : UpperSemicontinuous ζ := upperSemicontinuous_zeroPath hf
  have hlt : essLimsup ζ x < ζ x :=
    lt_of_le_of_ne (essLimsup_le_of_upperSemicontinuous hζ x) (Ne.symm hx)
  -- times `σ < τ' < T < ζ x`, with `σ` above the essential upper limit
  obtain ⟨σ, hσ, hσx⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨τ', hστ', hτ'x⟩ := EReal.lt_iff_exists_real_btwn.mp hσx
  obtain ⟨T, hτ'T, hTx⟩ := EReal.lt_iff_exists_real_btwn.mp hτ'x
  have hστ : σ < τ' := EReal.coe_lt_coe_iff.mp hστ'
  have hτT : τ' < T := EReal.coe_lt_coe_iff.mp hτ'T
  -- near `x`, the levels `y` with `ζ y ≥ σ` form a null set
  obtain ⟨ε, hε, hnull⟩ : ∃ ε > 0, volume {y | y ∈ ball x ε ∧ (σ : EReal) ≤ ζ y} = 0 := by
    unfold essLimsup at hσ
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff.mp (eventually_lt_of_limsup_lt hσ)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨ε, hε, measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null (measure_singleton x) (mem_ae_iff.mp hV))⟩
    by_contra hyx
    simp only [mem_union, mem_singleton_iff, mem_compl_iff, not_or, not_not] at hyx
    have hy' : y ∈ U ∩ V := ⟨hball ⟨hy.1, hyx.1⟩, hyx.2⟩
    rw [← hUV] at hy'
    exact absurd hy.2 (not_le.mpr hy')
  -- the closed set `B` of blocked levels: away from `x`, or with `ζ ≥ σ`; it is null on `[a, b]`
  obtain ⟨a, ha⟩ : ∃ a, a = x - ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x + ε / 2 := ⟨_, rfl⟩
  set B : Set ℝ := (ball x ε)ᶜ ∪ ζ ⁻¹' Ici (σ : EReal)
  have hBc : IsClosed B := isOpen_ball.isClosed_compl.union (hζ.isClosed_preimage _)
  have hxB : x ∈ B := Or.inr (show (σ : EReal) ≤ ζ x from hσx.le)
  have hIball : Icc a b ⊆ ball x ε := fun y hy ↦ by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hBnull : volume (B ∩ Icc a b) = 0 := measure_mono_null (fun y hy ↦ by
    rcases hy.1 with h | h
    · exact absurd (hIball hy.2) h
    · exact ⟨hIball hy.2, h⟩) hnull
  have hvan : ∀ y, y ∉ B → ζ y < σ := fun y hy ↦ not_le.mp fun h ↦ hy (Or.inr h)
  -- the profile: zero exactly on `B`, with `1 / profile` integrable on `[a, b]`
  choose δ hδ hδ2 hδvol using exists_radius hBc hBnull
  have hBne : B.Nonempty := ⟨x, hxB⟩
  have hint : IntegrableOn (fun y ↦ 1 / profile B δ y) (Icc a b) :=
    integrableOn_inv_profile hδ hδ2 hBne hδvol
  have hpos : ∀ y, y ∉ B → 0 < profile B δ y := fun y ↦ profile_pos hδ hBc hBne
  -- the field `g`, and its approximations from above (`upperProfile`) and below (`partialProfile`)
  have hne : (hypograph ζ).Nonempty := ⟨(τ', x), hτ'x.le⟩
  have hgvan : ∀ y, profile B δ y ≠ 0 → ζ y < σ := fun y hy ↦
    hvan y fun hyB ↦ hy (profile_eq_zero hyB)
  have hcg : Continuous (uncurry (zeroPathField ζ σ (profile B δ))) :=
    continuous_zeroPathField (continuous_profile hδ)
  have hcu : ∀ n, Continuous (uncurry (zeroPathField ζ σ (upperProfile B δ n))) := fun n ↦
    continuous_zeroPathField (continuous_upperProfile n)
  have hcl : ∀ n, Continuous (uncurry (zeroPathField ζ σ (partialProfile B δ n))) := fun n ↦
    continuous_zeroPathField (continuous_partialProfile n)
  have hK0 : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k / δ k := fun n ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg (by positivity) (hδ k).le
  have hKu := fun n ↦ abs_zeroPathField_sub_le_mul (ζ := ζ) (σ := σ) (hK0 n)
    (abs_upperProfile_sub_sub_le (B := B) hδ n)
  have hKl := fun n ↦ abs_zeroPathField_sub_le_mul (ζ := ζ) (σ := σ) (hK0 n)
    (abs_partialProfile_sub_le (B := B) hδ n)
  have hLu : ∀ n, ∀ t ∈ Icc τ' T, ∀ y, |zeroPathField ζ σ (upperProfile B δ n) t y| ≤ 4 :=
    fun n t _ y ↦ (abs_zeroPathField_le (fun y ↦ (upperProfile_pos hδ n y).le)
      (upperProfile_le_four hδ n) t y).trans (by norm_num)
  have hLl : ∀ n, ∀ t ∈ Icc τ' T, ∀ y, |zeroPathField ζ σ (partialProfile B δ n) t y| ≤ 4 :=
    fun n t _ y ↦ (abs_zeroPathField_le (M := 2) (partialProfile_nonneg hδ n) (fun y ↦
      (partialProfile_le hδ n y).trans (profile_le_two hδ y)) t y).trans (by norm_num)
  -- the start `ξ' < x`, off `B`, and a level `x₁ > x`, with `∫ dy / profile < κ` on `[ξ', x₁]`
  obtain ⟨c, hc_def⟩ : ∃ c, c = min 1 (max 0 (τ' - σ)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; exact lt_min one_pos (lt_max_of_lt_right (by linarith))
  obtain ⟨t₁, ht₁_def⟩ : ∃ t₁, t₁ = (τ' + T) / 2 := ⟨_, rfl⟩
  have ht₁ : t₁ ∈ Ico τ' T := ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκ_def⟩ : ∃ κ, κ = c * t₁ - c * τ' := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκ_def, ← mul_sub]; exact mul_pos hc (by linarith)
  have hxI : x ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hP : ContinuousAt (fun y ↦ ∫ s in a..y, 1 / profile B δ s) x := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rwa [uIcc_of_le (by linarith : a ≤ b)] :
        IntegrableOn (fun y ↦ 1 / profile B δ y) (uIcc a b))
    rw [uIcc_of_le (by linarith : a ≤ b)] at this
    exact this.continuousAt (Icc_mem_nhds hxI.1 hxI.2)
  obtain ⟨η, hη, hηP⟩ := Metric.continuousAt_iff.mp hP (κ / 2) (by positivity)
  obtain ⟨η', hη'_def⟩ : ∃ η', η' = min η (ε / 2) := ⟨_, rfl⟩
  have hη'η : η' ≤ η := by rw [hη'_def]; exact min_le_left _ _
  have hη'ε : η' ≤ ε / 2 := by rw [hη'_def]; exact min_le_right _ _
  have hη' : 0 < η' := by rw [hη'_def]; exact lt_min hη (by linarith)
  obtain ⟨ξ', hξ'I, hξ'B⟩ : (Ioo (x - η') x \ B).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) fun h0 ↦ ?_
    have hsub : Ioo (x - η') x ∩ B ⊆ B ∩ Icc a b := fun y hy ↦
      ⟨hy.2, by linarith [hy.1.1], by linarith [hy.1.2]⟩
    have h1 := measure_le_inter_add_sdiff (μ := volume) (Ioo (x - η') x) B
    rw [measure_mono_null hsub hBnull, h0, add_zero, Real.volume_Ioo] at h1
    exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr (by linarith)))
  obtain ⟨x₁, hx₁_def⟩ : ∃ x₁, x₁ = x + η' / 2 := ⟨_, rfl⟩
  have hξ'x : ξ' < x := hξ'I.2
  have hξ'x₁ : ξ' ≤ x₁ := by linarith
  have hsubI : Icc ξ' x₁ ⊆ Icc a b := Icc_subset_Icc (by linarith [hξ'I.1]) (by linarith)
  have hsmall : ∫ s in ξ'..x₁, 1 / profile B δ s < κ := by
    have hii : ∀ y ∈ Icc a b, IntervalIntegrable (fun s ↦ 1 / profile B δ s) volume a y :=
      fun y hy ↦ (hint.mono_set (by
        rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)).intervalIntegrable
    rw [← intervalIntegral.integral_interval_sub_left (hii x₁ (hsubI ⟨hξ'x₁, le_rfl⟩))
      (hii ξ' (hsubI ⟨le_rfl, hξ'x₁⟩))]
    have h1 := hηP (show dist x₁ x < η by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h2 := hηP (show dist ξ' x < η by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξ'I.1])
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith [h1.2, h2.1]
  -- the approximate solutions, from above (`φu`) and from below (`φl`)
  choose φu hφu0 hφu using fun n ↦
    exists_solution_of_lipschitz (hcu n) (hKu n) (hLu n) hτT.le ξ'
  choose φl hφl0 hφl using fun n ↦
    exists_solution_of_lipschitz (hcl n) (hKl n) (hLl n) hτT.le ξ'
  have hconst : ∀ c : ℝ, ∀ t ∈ Icc τ' T, HasDerivWithinAt (fun _ ↦ c) 0 (Icc τ' T) t :=
    fun c t _ ↦ hasDerivWithinAt_const t _ c
  -- from above, the solutions decrease in `n` and stay at or above `ξ'`
  have hu_anti : ∀ n, ∀ t ∈ Icc τ' T, φu (n + 1) t ≤ φu n t := fun n t ht ↦
    le_of_hasDerivWithinAt_of_lipschitz (hKu n) (hφu (n + 1)) (hφu n)
      (fun s _ ↦ zeroPathField_le_of_le (upperProfile_succ_le n) s _)
      (fun s _ ↦ le_rfl) (by rw [hφu0, hφu0]) ht
  have hu_ge : ∀ n, ∀ t ∈ Icc τ' T, ξ' ≤ φu n t := fun n t ht ↦
    le_of_hasDerivWithinAt_of_lipschitz (hKu n) (hconst ξ') (hφu n)
      (fun s _ ↦ zeroPathField_nonneg s ξ')
      (fun s _ ↦ le_rfl) (by rw [hφu0]) ht
  -- from below, the solutions increase in `n` and stay at or below `x`
  have hl_mono : ∀ n, ∀ t ∈ Icc τ' T, φl n t ≤ φl (n + 1) t := fun n t ht ↦
    le_of_hasDerivWithinAt_of_lipschitz (hKl (n + 1)) (hφl n) (hφl (n + 1))
      (fun s _ ↦ zeroPathField_le_of_le (partialProfile_le_succ hδ n) s _)
      (fun s _ ↦ le_rfl) (by rw [hφl0, hφl0]) ht
  have hl_le : ∀ n, ∀ t ∈ Icc τ' T, φl n t ≤ x := fun n t ht ↦
    le_of_hasDerivWithinAt_of_lipschitz (hKl n) (hφl n) (hconst x) (fun s _ ↦ le_rfl)
      (fun s hs ↦ by
        -- `x` is a zero level up to `T`, and the approximations vanish at `x`
        rw [zeroPathField, infDist_zero_of_mem (show (s, x) ∈ hypograph ζ from
          (EReal.coe_le_coe_iff.mpr hs.2).trans hTx.le), partialProfile_eq_zero hxB]
        simp) (by rw [hφl0]; exact hξ'x.le) ht
  -- the limits solve the equation for `g`
  have hφ₁lim : ∀ t ∈ Icc τ' T, Tendsto (fun n ↦ φu n t) atTop (𝓝 (⨅ n, φu n t)) :=
    fun t ht ↦ tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ hu_anti n t ht)
      ⟨ξ', by rintro _ ⟨n, rfl⟩; exact hu_ge n t ht⟩
  have hφ₂lim : ∀ t ∈ Icc τ' T, Tendsto (fun n ↦ φl n t) atTop (𝓝 (⨆ n, φl n t)) :=
    fun t ht ↦ tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ hl_mono n t ht)
      ⟨x, by rintro _ ⟨n, rfl⟩; exact hl_le n t ht⟩
  have hε2 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
  have hd₁ := hasDerivWithinAt_of_tendsto hcg hcu hε2
    (fun n t y ↦ (abs_zeroPathField_sub_le t y).trans (abs_upperProfile_sub_le hδ n y))
    hLu hφu0 hφu hφ₁lim
  have hd₂ := hasDerivWithinAt_of_tendsto hcg hcl hε2
    (fun n t y ↦ (abs_zeroPathField_sub_le t y).trans
      (abs_partialProfile_sub_le_two_mul hδ n y)) hLl hφl0 hφl hφ₂lim
  -- the upper limit is at or above `x₁` at the time `t₁`
  have hφ₁t₁ : x₁ ≤ ⨅ n, φu n t₁ := by
    refine le_ciInf fun n ↦ ?_
    -- along `φu n`, `∫_{ξ'}^{φu n t} dy / upperProfile` grows at rate at least `c`
    have hkc : Continuous fun s ↦ 1 / upperProfile B δ n s :=
      continuous_const.div (continuous_upperProfile n) fun s ↦ (upperProfile_pos hδ n s).ne'
    have hH : ∀ y, HasDerivAt (fun y ↦ ∫ s in ξ'..y, 1 / upperProfile B δ n s)
        (1 / upperProfile B δ n y) y := fun y ↦ (hkc.integral_hasStrictDerivAt ξ' y).hasDerivAt
    have hmono : MonotoneOn (fun t ↦ (∫ s in ξ'..φu n t, 1 / upperProfile B δ n s) - c * t)
        (Icc τ' T) := by
      have hd : ∀ t ∈ Icc τ' T, HasDerivWithinAt
          (fun t ↦ (∫ s in ξ'..φu n t, 1 / upperProfile B δ n s) - c * t)
          (1 / upperProfile B δ n (φu n t) * zeroPathField ζ σ (upperProfile B δ n) t (φu n t) -
            c * 1) (Icc τ' T) t := fun t ht ↦
        ((hH (φu n t)).comp_hasDerivWithinAt t (hφu n t ht)).sub
          ((hasDerivWithinAt_id t _).const_mul c)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ' T)
        (f' := fun t ↦ 1 / upperProfile B δ n (φu n t) *
          zeroPathField ζ σ (upperProfile B δ n) t (φu n t) - c * 1)
        (fun t ht ↦ (hd t ht).continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht ⊢
        exact (hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
      · rw [interior_Icc] at ht
        have hlow := le_zeroPathField (ζ := ζ) (σ := σ)
          (fun y ↦ (upperProfile_pos (B := B) hδ n y).le)
          ht.1.le (φu n t)
        rw [← hc_def] at hlow
        rw [mul_one, sub_nonneg, one_div_mul_eq_div, le_div_iff₀ (upperProfile_pos hδ n _)]
        exact hlow
    have h1 := hmono ⟨le_rfl, hτT.le⟩ ⟨ht₁.1, ht₁.2.le⟩ ht₁.1
    simp only [hφu0, intervalIntegral.integral_same] at h1
    -- `∫_{ξ'}^{x₁} dy / upperProfile ≤ ∫_{ξ'}^{x₁} dy / profile < κ`
    have h2 : (∫ s in ξ'..x₁, 1 / upperProfile B δ n s) ≤ ∫ s in ξ'..x₁, 1 / profile B δ s := by
      refine intervalIntegral.integral_mono_ae_restrict hξ'x₁ (hkc.intervalIntegrable _ _)
        ((hint.mono_set (by rw [uIcc_of_le hξ'x₁]; exact hsubI)).intervalIntegrable) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      refine measure_mono_null (fun y hy ↦ ?_) hBnull
      have hy' : ¬ (y ∈ Icc ξ' x₁ → 1 / upperProfile B δ n y ≤ 1 / profile B δ y) := hy
      obtain ⟨hyI, hyle⟩ := Classical.not_imp.mp hy'
      refine ⟨by_contra fun hyB ↦ hyle ?_, hsubI hyI⟩
      exact one_div_le_one_div_of_le (hpos y hyB) (profile_le_partialProfile_add hδ n y)
    by_contra hlt
    have h3 : (∫ s in ξ'..φu n t₁, 1 / upperProfile B δ n s) ≤
        ∫ s in ξ'..x₁, 1 / upperProfile B δ n s := by
      rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hkc.intervalIntegrable _ _)
        (hkc.intervalIntegrable _ _)]
      exact intervalIntegral.integral_nonneg (not_le.mp hlt).le fun s _ ↦
        (one_div_pos.mpr (upperProfile_pos hδ n s)).le
    linarith
  have hφ₂t₁ : ⨆ n, φl n t₁ ≤ x := ciSup_le fun n ↦ hl_le n t₁ (Ico_subset_Icc_self ht₁)
  have hx₁ : x < x₁ := by linarith
  -- assemble
  refine ⟨zeroPathField ζ σ (profile B δ), τ', ξ', hξ'x,
    ⟨hcg, fun _ _ hst y ↦ zeroPathField_mono hne (profile_nonneg hδ) y hst⟩, ?_,
    zeroPath_zeroPathField hζ hne hgvan, T, fun t ↦ ⨅ n, φu n t, fun t ↦ ⨆ n, φl n t,
    ⟨by simp only [hφu0, ciInf_const],
      fun t ht ↦ (hd₁ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩,
    ⟨by simp only [hφl0, ciSup_const],
      fun t ht ↦ (hd₂ t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self⟩, ?_, ?_⟩
  · -- (P): near `ξ'` the profile is positive, and `g τ' ≥ c · profile`
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (hBc.isOpen_compl.mem_nhds hξ'B)
    refine positiveBelowStart_iff.mpr ⟨r / 2, by positivity, fun y hy ↦ ?_⟩
    have hyB : y ∉ B := hrB (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have := le_zeroPathField (ζ := ζ) (σ := σ) (τ' := τ') (profile_nonneg (B := B) hδ) le_rfl y
    rw [← hc_def] at this
    exact lt_of_lt_of_le (mul_pos hc (hpos y hyB)) this
  · -- the upper solution rises above the level `x` while `x` is a zero level
    intro hw
    have hzero : x ∈ zeroLevels (zeroPathField ζ σ (profile B δ)) ξ' t₁ :=
      ⟨hξ'x.le, (zeroPathField_nonpos_iff hζ hne hgvan).mpr
        ((EReal.coe_le_coe_iff.mpr ht₁.2.le).trans hTx.le)⟩
    have := (hw t₁ ht₁).2 x hzero
    dsimp only at this
    linarith
  · intro heq
    have := heq ht₁
    dsimp only at this
    linarith

end TimeMonotoneODEs
