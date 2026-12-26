import BetSizing.EqualAngle

/-! # The equal-angle menu is the only best menu -/

namespace BetSizing

open scoped BigOperators
noncomputable section

open EqualAngleProof in
/-- If the worst loss of `S` is that of the equal-angle menu, no gap of `S` has more than the average angle. All angles are
then equal, and they determine the sizes. -/
theorem equalAngleUnique : Statements.EqualAngleUnique := by
  classical
  intro B k S hB hk hS hc hw
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hA := theta_pos hB
  have hpi := Real.pi_pos
  set δ := theta B / k with hδ
  have hδ0 : 0 < δ := div_pos hA hk0
  have hmax : maxGap S indepBound = Real.sin (δ / 2) ^ 2 := by
    rw [(independent B S hS).1.isLUB.unique hw, hδ]
    congr 2
    field_simp
  have hstep {l u : ℝ} (hg : IsGap S l u) : theta u - theta l ≤ δ := by
    by_contra! hlt
    have hl := hg.nonneg hS
    have hu := hl.trans hg.2.2.1.le
    have h1 : Real.sin (δ / 2) < Real.sin ((theta u - theta l) / 2) := by
      apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
      · linarith
      · linarith [theta_lt hu, theta_nonneg hl]
      · linarith
    have h0 : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [theta_lt hu, theta_nonneg hl])
    have h2 := pow_lt_pow_left₀ h1 h0 (two_ne_zero)
    have h3 := le_maxGap indepBound hg
    rw [hmax] at h3
    exact absurd h3 (not_le.2 h2)
  -- the sizes in increasing order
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
  have hge {s : ℝ} (hs : s ∈ insert 0 S) : 0 ≤ s := by
    rcases Finset.mem_insert.1 hs with rfl | h
    · exact le_rfl
    · exact (hS.2 _ h).1.le
  have hg0 : g 0 = 0 := by
    rw [hg 0 (by omega)]
    apply le_antisymm _ (hge (hmem _))
    obtain ⟨i, hi⟩ := hsurj (Finset.mem_insert_self 0 S)
    rw [← hi]
    exact f.monotone (Nat.zero_le _)
  have hgk : g k = B := by
    rw [hg k (by omega)]
    apply le_antisymm
    · rcases Finset.mem_insert.1 (hmem ⟨k, by omega⟩) with h | h
      · exact h.le.trans hB.le
      · exact (hS.2 _ h).2
    · obtain ⟨i, hi⟩ := hsurj (Finset.mem_insert_of_mem hS.1)
      rw [← hi]
      exact f.monotone (Nat.lt_succ_iff.1 i.isLt)
  have hgap (i : ℕ) (hi : i < k) : IsGap S (g i) (g (i + 1)) := by
    rw [hg i (by omega), hg (i + 1) (by omega)]
    refine ⟨hmem _, hmem _, f.strictMono (Nat.lt_succ_self i), fun s hs => ?_⟩
    obtain ⟨j, rfl⟩ := hsurj hs
    rcases Nat.lt_or_ge i j.val with h | h
    · exact Or.inr (f.monotone (show i + 1 ≤ j.val from h))
    · exact Or.inl (f.monotone (show j.val ≤ i from h))
  have hsteps (i m : ℕ) (h : i + m ≤ k) : theta (g (i + m)) ≤ theta (g i) + m * δ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep (hgap (i + m) (by omega))
      rw [← add_assoc]
      push_cast
      linarith
  have hang (i : ℕ) (hi : i ≤ k) : theta (g i) = i * theta B / k := by
    have h1 := hsteps 0 i (by omega)
    have h2 := hsteps i (k - i) (by omega)
    rw [zero_add, hg0, theta_zero] at h1
    rw [Nat.add_sub_cancel' hi, hgk, Nat.cast_sub hi] at h2
    have h3 : (k : ℝ) * δ = theta B := mul_div_cancel₀ _ hk0.ne'
    have h4 : (i : ℝ) * theta B / k = i * δ := mul_div_assoc _ _ _
    rw [h4]
    linarith
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨i, hi⟩ := hsurj (Finset.mem_insert_of_mem hs)
    have hik : i.val ≤ k := Nat.lt_succ_iff.1 i.isLt
    have hgi : g i.val = s := (hg i.val i.isLt).trans hi
    refine mem_angleMenu.2 ⟨i.val, ?_, hik, ?_⟩
    · by_contra h
      have : i.val = 0 := by omega
      rw [this, hg0] at hgi
      exact h0S (hgi ▸ hs)
    · rw [← hang _ hik, hgi, size_theta (hS.2 s hs).1.le]
  · rw [angleMenu_card hB hk, hc]

end
end BetSizing
