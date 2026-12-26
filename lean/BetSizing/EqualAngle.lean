import BetSizing.Independent

/-! # Corollary 4: the equal-angle menu -/

namespace BetSizing

open scoped BigOperators
noncomputable section

namespace EqualAngleProof

theorem theta_zero : theta 0 = 0 := by simp [theta]

theorem theta_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ theta s :=
  Real.arcsin_nonneg.2 (bluffRatio_nonneg hs)

theorem theta_lt {s : ℝ} (hs : 0 ≤ s) : theta s < Real.pi / 2 := by
  refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) fun h => ?_
  have h1 := Real.arcsin_eq_pi_div_two.1 h
  rw [le_div_iff₀ (by linarith)] at h1
  linarith

theorem theta_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : theta s < theta t := by
  have ht : 0 < t := hs.trans_lt hst
  apply Real.arcsin_lt_arcsin
  · have := bluffRatio_nonneg hs
    unfold bluffRatio at this
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith

/-- The size with angle `a`. -/
def size (a : ℝ) : ℝ := Real.sin a / (1 - Real.sin a)

theorem sin_lt_one {a : ℝ} (h0 : 0 ≤ a) (h1 : a < Real.pi / 2) : Real.sin a < 1 := by
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl h1

theorem size_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a < Real.pi / 2) : 0 ≤ size a :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
    (sub_nonneg.2 (sin_lt_one h0 h1).le)

theorem theta_size {a : ℝ} (h0 : 0 ≤ a) (h1 : a < Real.pi / 2) : theta (size a) = a := by
  have h := sin_lt_one h0 h1
  have e : size a / (1 + size a) = Real.sin a := by
    have : 1 - Real.sin a ≠ 0 := by linarith
    unfold size
    rw [show 1 + Real.sin a / (1 - Real.sin a) = 1 / (1 - Real.sin a) by field_simp; ring]
    field_simp
  unfold theta
  rw [e, Real.arcsin_sin (by linarith [Real.pi_pos]) h1.le]

theorem size_theta {s : ℝ} (hs : 0 ≤ s) : size (theta s) = s := by
  have h : 0 < 1 + s := by linarith
  have e : Real.sin (theta s) = s / (1 + s) := by
    apply Real.sin_arcsin
    · linarith [div_nonneg hs h.le]
    · rw [div_le_one h]
      linarith
  unfold size
  rw [e, show 1 - s / (1 + s) = 1 / (1 + s) by field_simp; ring]
  field_simp

theorem size_strictMono {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b < Real.pi / 2) :
    size a < size b := by
  by_contra! h
  rcases h.eq_or_lt with h | h
  · have := congrArg theta h
    rw [theta_size h0 (hab.trans h1), theta_size (h0.trans hab.le) h1] at this
    linarith
  · have := theta_strictMono (size_nonneg (h0.trans hab.le) h1) h
    rw [theta_size h0 (hab.trans h1), theta_size (h0.trans hab.le) h1] at this
    linarith

section
variable {B : ℝ} {k : ℕ}

theorem angle_nonneg (hB : 0 < B) (i : ℕ) : 0 ≤ i * theta B / k := by
  have := theta_nonneg hB.le
  positivity

theorem angle_lt (hB : 0 < B) (hk : 1 ≤ k) {i : ℕ} (hi : i ≤ k) : i * theta B / k < Real.pi / 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi
  refine lt_of_le_of_lt ?_ (theta_lt hB.le)
  rw [div_le_iff₀ hk', mul_comm]
  exact mul_le_mul_of_nonneg_left hi' (theta_nonneg hB.le)

theorem theta_pos (hB : 0 < B) : 0 < theta B := by
  have := theta_strictMono le_rfl hB
  rwa [theta_zero] at this

theorem step_lt (hB : 0 < B) (hk : 1 ≤ k) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    size (i * theta B / k) < size (j * theta B / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  exact size_strictMono (angle_nonneg hB i)
    ((div_lt_div_iff_of_pos_right hk').2 (mul_lt_mul_of_pos_right hij' (theta_pos hB)))
    (angle_lt hB hk hj)

theorem mem_angleMenu {s : ℝ} :
    s ∈ angleMenu B k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ size (i * theta B / k) = s := by
  simp only [angleMenu, Finset.mem_image, Finset.mem_Icc, size, and_assoc]

theorem size_zero : size ((0 : ℕ) * theta B / k) = 0 := by simp [size]

theorem size_last (hB : 0 < B) (hk : 1 ≤ k) : size (k * theta B / k) = B := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [mul_div_cancel_left₀ _ hk', size_theta hB.le]

theorem angleMenu_menu (hB : 0 < B) (hk : 1 ≤ k) : Menu B (angleMenu B k) := by
  refine ⟨mem_angleMenu.2 ⟨k, hk, le_rfl, size_last hB hk⟩, ?_⟩
  intro s hs
  obtain ⟨i, h1, hi, rfl⟩ := mem_angleMenu.1 hs
  constructor
  · have := step_lt hB hk (show 0 < i by omega) hi
    rwa [size_zero] at this
  · rcases hi.eq_or_lt with rfl | h
    · exact (size_last hB hk).le
    · exact ((step_lt hB hk h le_rfl).trans_eq (size_last hB hk)).le

theorem angleMenu_card (hB : 0 < B) (hk : 1 ≤ k) : (angleMenu B k).card = k := by
  unfold angleMenu
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj hij
    have hi' := (Finset.mem_Icc.1 hi).2
    have hj' := (Finset.mem_Icc.1 hj).2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (step_lt hB hk h hj').ne hij
    · exact (step_lt hB hk h hi').ne' hij

/-- All gaps of the equal-angle menu have the same angle. -/
theorem angleMenu_gap (hB : 0 < B) (hk : 1 ≤ k) {l u : ℝ} (hg : IsGap (angleMenu B k) l u) :
    theta u - theta l = theta B / k := by
  have hmem {s : ℝ} (hs : s ∈ insert 0 (angleMenu B k)) : ∃ i, i ≤ k ∧ size (i * theta B / k) = s := by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨0, Nat.zero_le _, size_zero⟩
    · obtain ⟨i, -, hi, h⟩ := mem_angleMenu.1 hs
      exact ⟨i, hi, h⟩
  obtain ⟨i, hi, rfl⟩ := hmem hg.1
  obtain ⟨j, hj, rfl⟩ := hmem hg.2.1
  have hlt := hg.2.2.1
  have hij : i < j := by
    by_contra! h
    rcases h.eq_or_lt with rfl | h
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (step_lt hB hk h hi)
  have hj1 : j = i + 1 := by
    by_contra hne
    have h1 : i + 1 < j := by omega
    have hin : size ((i + 1 : ℕ) * theta B / k) ∈ insert 0 (angleMenu B k) :=
      Finset.mem_insert_of_mem (mem_angleMenu.2 ⟨i + 1, by omega, by omega, rfl⟩)
    rcases hg.2.2.2 _ hin with h | h
    · exact h.not_gt (step_lt hB hk (Nat.lt_succ_self i) (by omega))
    · exact h.not_gt (step_lt hB hk h1 hj)
  rw [theta_size (angle_nonneg hB i) (angle_lt hB hk hi),
    theta_size (angle_nonneg hB j) (angle_lt hB hk hj), hj1]
  push_cast
  ring

/-- Some gap of a menu with `k` sizes has at least the average angle. -/
theorem exists_wide_gap {S : Finset ℝ} (hS : Menu B S) (hk : 1 ≤ k) (hc : S.card = k) :
    ∃ l u, IsGap S l u ∧ theta B / k ≤ theta u - theta l := by
  classical
  have h0S : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS.2 0 h).1
  have hcard : (insert 0 S).card = k + 1 := by rw [Finset.card_insert_of_notMem h0S, hc]
  let f := (insert 0 S).orderEmbOfFin hcard
  let g (i : ℕ) : ℝ := if h : i < k + 1 then f ⟨i, h⟩ else 0
  have hg (i : ℕ) (h : i < k + 1) : g i = f ⟨i, h⟩ := dite_eq_left h
  have hmem (i : Fin (k + 1)) : f i ∈ insert 0 S := Finset.orderEmbOfFin_mem _ hcard i
  have hsurj {s : ℝ} (hs : s ∈ insert 0 S) : ∃ i, f i = s := by
    have h := Finset.range_orderEmbOfFin (insert 0 S) hcard
    have : s ∈ Set.range f := by rw [h]; exact hs
    exact this
  have hf0 : f ⟨0, by omega⟩ = 0 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := hsurj (Finset.mem_insert_self 0 S)
      rw [← hi]
      exact f.monotone (Nat.zero_le _)
    · rcases Finset.mem_insert.1 (hmem ⟨0, by omega⟩) with h | h
      · exact h.ge
      · exact (hS.2 _ h).1.le
  have hfk : f ⟨k, by omega⟩ = B := by
    apply le_antisymm
    · rcases Finset.mem_insert.1 (hmem ⟨k, by omega⟩) with h | h
      · exact h.le.trans (hS.2 B hS.1).1.le
      · exact (hS.2 _ h).2
    · obtain ⟨i, hi⟩ := hsurj (Finset.mem_insert_of_mem hS.1)
      rw [← hi]
      exact f.monotone (Nat.lt_succ_iff.1 i.isLt)
  have hsum : ∑ i ∈ Finset.range k, (theta (g (i + 1)) - theta (g i)) = theta B := by
    rw [Finset.sum_range_sub (fun i => theta (g i)), hg 0 (by omega), hg k (by omega), hf0, hfk,
      theta_zero, sub_zero]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range k)
    (f := fun _ => theta B / k) (g := fun i => theta (g (i + 1)) - theta (g i))
    (Finset.nonempty_range_iff.2 (by omega)) (by
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk'])
  have hik := Finset.mem_range.1 hi
  refine ⟨g i, g (i + 1), ⟨?_, ?_, ?_, ?_⟩, hle⟩
  · rw [hg i (by omega)]; exact hmem _
  · rw [hg (i + 1) (by omega)]; exact hmem _
  · rw [hg i (by omega), hg (i + 1) (by omega)]
    exact f.strictMono (Nat.lt_succ_self i)
  · intro s hs
    obtain ⟨j, rfl⟩ := hsurj hs
    rw [hg i (by omega), hg (i + 1) (by omega)]
    rcases Nat.lt_or_ge i j.val with h | h
    · exact Or.inr (f.monotone (show i + 1 ≤ j.val from h))
    · exact Or.inl (f.monotone (show j.val ≤ i from h))

end

end EqualAngleProof

open EqualAngleProof in
/-- Corollary 4 of the paper. -/
theorem equalAngle : Statements.EqualAngle := by
  intro B k hB hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hA := theta_pos hB
  have hA2 := theta_lt hB.le
  have hpi := Real.pi_pos
  have hmenu := angleMenu_menu hB hk
  have hmax : maxGap (angleMenu B k) indepBound = Real.sin (theta B / (2 * k)) ^ 2 := by
    obtain ⟨l, u, hg, he⟩ := exists_maxGap hmenu indepBound
    rw [he, indepBound, angleMenu_gap hB hk hg]
    congr 2
    field_simp
  have hhalf : theta B / (2 * k) ≤ theta B / 2 :=
    div_le_div_of_nonneg_left hA.le (by norm_num) (by linarith)
  have hpos : 0 < theta B / (2 * k) := by positivity
  have hsin : 0 ≤ Real.sin (theta B / (2 * k)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith)
  have hq : Real.pi / 4 / k ≤ Real.pi / 4 := div_le_self (by positivity) hk'
  refine ⟨hmenu, angleMenu_card hB hk, hmax ▸ (independent B _ hmenu).1, ?_, ?_, ?_⟩
  · intro S w hS hc hw
    obtain ⟨l, u, hg, hle⟩ := exists_wide_gap hS hk hc
    have hl := hg.nonneg hS
    have hu := hl.trans hg.2.2.1.le
    have h1 : Real.sin (theta B / (2 * k)) ≤ Real.sin ((theta u - theta l) / 2) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith
      · linarith [theta_lt hu, theta_nonneg hl]
      · have : theta B / (2 * k) = theta B / k / 2 := by field_simp
        linarith
    exact (pow_le_pow_left₀ hsin h1 2).trans
      ((le_maxGap indepBound hg).trans (hw.1 (independent B S hS).1.1))
  · apply pow_lt_pow_left₀ _ hsin (by norm_num)
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith
    · linarith
    · rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · have h0 : 0 ≤ Real.pi / 4 / k := by positivity
    rw [← div_div]
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)) (Real.sin_le h0) 2

end
end BetSizing
