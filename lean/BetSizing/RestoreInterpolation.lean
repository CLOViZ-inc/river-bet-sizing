import BetSizing.RestoreGeometry

namespace BetSizing

open scoped BigOperators
open Set

noncomputable section

/-- Taylor's formula with Lagrange remainder, to first order. -/
private theorem restore_taylor_error {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {B M b t : ℝ}
    (hd : ∀ s ∈ Icc 0 B, |iteratedDeriv 2 f s| ≤ M)
    (hb : b ∈ Icc 0 B) (ht : t ∈ Icc 0 B) :
    |f t - (f b + (t - b) * deriv f b)| ≤ M * (t - b) ^ 2 / 2 := by
  by_cases he : b = t
  · subst t
    have : 0 ≤ M := (abs_nonneg _).trans (hd b hb)
    simp
  obtain ⟨s, hs, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he hf.contDiffOn
  have hsB : s ∈ Icc 0 B := uIcc_subset_Icc hb ht (uIoo_subset_uIcc_self hs)
  have htay : taylorWithinEval f 1 (uIcc b t) b t = f b + (t - b) * deriv f b := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have hu := uniqueDiffOn_uIcc he
    rw [iteratedDerivWithin_one, ((hf.differentiable (by norm_num)) b).derivWithin (hu b left_mem_uIcc)]
    simp
  rw [htay] at h
  rw [h]
  have := hd s hsB
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t - b))]
  norm_num
  nlinarith [sq_nonneg (t - b)]

def restoreWeight (l u b : ℝ) : ℝ := (u - b) / (u - l)

theorem restore_weight_properties {l b u : ℝ} (hb : b ∈ Ioo l u) :
    0 ≤ restoreWeight l u b ∧ 0 ≤ 1 - restoreWeight l u b ∧
      restoreWeight l u b * (l - b) + (1 - restoreWeight l u b) * (u - b) = 0 := by
  have h : 0 < u - l := sub_pos.mpr (hb.1.trans hb.2)
  refine ⟨div_nonneg (sub_nonneg.mpr hb.2.le) h.le, ?_, ?_⟩
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ h).mpr (by linarith [hb.1])
  · unfold restoreWeight
    field_simp [h.ne']
    ring

/-- One bound works for every scalar function in a finite family on the full interval. -/
theorem restore_uniform_chord {α : Type*} [Fintype α] (f : α → ℝ → ℝ)
    (hf : ∀ a, ContDiff ℝ 2 (f a)) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a l b u, 0 ≤ l → b ∈ Ioo l u → u ≤ B →
      |restoreWeight l u b * f a l + (1 - restoreWeight l u b) * f a u - f a b|
        ≤ K * (u - l) ^ 2 := by
  classical
  have hbound (a : α) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 B, |iteratedDeriv 2 (f a) s| ≤ M := by
    have hc := ((hf a).continuous_iteratedDeriv 2 (by norm_num)).abs
    obtain ⟨m, hm⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
    exact ⟨max 0 m, le_max_left _ _, fun s hs =>
      (hm (mem_image_of_mem _ hs)).trans (le_max_right _ _)⟩
  choose M hM hMd using hbound
  let K := ∑ a, M a
  have hK : 0 ≤ K := Finset.sum_nonneg fun a _ => hM a
  refine ⟨K, hK, fun a l b u hl hb hu => ?_⟩
  have ha : M a ≤ K := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ a)
  obtain ⟨hwt, hwt', hoff⟩ := restore_weight_properties hb
  let wt := restoreWeight l u b
  have hbB : b ∈ Icc 0 B := ⟨hl.trans hb.1.le, hb.2.le.trans hu⟩
  have hlB : l ∈ Icc 0 B := ⟨hl, hb.1.le.trans hbB.2⟩
  have huB : u ∈ Icc 0 B := ⟨hbB.1.trans hb.2.le, hu⟩
  let rem := fun t => f a t - (f a b + (t - b) * deriv (f a) b)
  have hr (s : ℝ) (hs : s ∈ Icc l u) : |rem s| ≤ K * (u - l) ^ 2 := by
    have h1 := restore_taylor_error (hf a) (hMd a) hbB (show s ∈ Icc 0 B from
      ⟨hl.trans hs.1, hs.2.trans hu⟩)
    have h2 : (s - b) ^ 2 ≤ (u - l) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_pos (sub_pos.mpr (hb.1.trans hb.2))]
      exact abs_le.mpr ⟨by linarith [hs.1, hb.2], by linarith [hs.2, hb.1]⟩
    change |rem s| ≤ _ at h1
    calc
      _ ≤ M a * (s - b) ^ 2 / 2 := h1
      _ ≤ M a * (s - b) ^ 2 := by nlinarith [mul_nonneg (hM a) (sq_nonneg (s - b))]
      _ ≤ K * (u - l) ^ 2 := mul_le_mul ha h2 (sq_nonneg _) hK
  have hid : wt * f a l + (1 - wt) * f a u - f a b = wt * rem l + (1 - wt) * rem u := by
    change wt * (l - b) + (1 - wt) * (u - b) = 0 at hoff
    dsimp only [rem]
    linear_combination deriv (f a) b * hoff
  change |wt * f a l + (1 - wt) * f a u - f a b| ≤ _
  rw [hid]
  calc
    _ ≤ |wt * rem l| + |(1 - wt) * rem u| := abs_add_le _ _
    _ = wt * |rem l| + (1 - wt) * |rem u| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hwt, abs_of_nonneg hwt']
    _ ≤ wt * (K * (u - l) ^ 2) + (1 - wt) * (K * (u - l) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hr l ⟨le_rfl, hb.1.le.trans hb.2.le⟩) hwt)
        (mul_le_mul_of_nonneg_left (hr u ⟨hb.1.le.trans hb.2.le, le_rfl⟩) hwt')
    _ = _ := by ring

end
end BetSizing
