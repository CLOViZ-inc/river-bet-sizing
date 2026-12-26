import BetSizing.RaiseBasic
import BetSizing.Statements

namespace BetSizing

open scoped BigOperators
open River

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The weak prefix of a weighted hand range can be cut at any prescribed mass. -/
theorem exists_weakCut (a x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {t : ℝ}
    (ht : 0 ≤ t) (htx : t ≤ ∑ i, x i) :
    ∃ f : ι → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ x i) ∧ (∑ i, f i) = t ∧
      ∀ i i', a i < a i' → 0 < f i' → f i = x i := by
  classical
  let rank : ι → ℕ := fun i => (Finset.univ.filter fun k => a k < a i).card
  have hrank : ∀ i i', a i < a i' → rank i < rank i' := by
    intro i i' hii
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hii, ?_⟩
    intro eq
    have h : i ∈ Finset.univ.filter (fun k => a k < a i') := by simp [hii]
    rw [← eq] at h
    simpa using h
  let F (z : ℝ) (i : ι) := x i * max 0 (min 1 (z - (rank i : ℝ)))
  have hF : Continuous (fun z => ∑ i, F z i) := by
    unfold F
    fun_prop
  let U : ℝ := Fintype.card ι + 1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hzero : (∑ i, F 0 i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [F]
  have htop : (∑ i, F U i) = ∑ i, x i := by
    apply Finset.sum_congr rfl
    intro i _
    have hcard : rank i ≤ Fintype.card ι := Finset.card_filter_le _ _
    have h : 1 ≤ U - (rank i : ℝ) := by
      have : (rank i : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
      dsimp [U]
      linarith
    simp [F, min_eq_left h]
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hU hF.continuousOn
    (show t ∈ Set.Icc (∑ i, F 0 i) (∑ i, F U i) by rw [hzero, htop]; exact ⟨ht, htx⟩)
  refine ⟨F z, fun i => ⟨mul_nonneg (hx i) (le_max_left _ _), ?_⟩, hz, ?_⟩
  · exact mul_le_of_le_one_right (hx i) (max_le (by norm_num) (min_le_left _ _))
  · intro i i' hii hp
    have hstep : (rank i : ℝ) + 1 ≤ rank i' := by exact_mod_cast hrank i i' hii
    have hz' : (rank i' : ℝ) < z := by
      by_contra! h
      have he : min 1 (z - (rank i' : ℝ)) ≤ 0 := (min_le_right _ _).trans (by linarith)
      simp [F, max_eq_left he] at hp
    simp [F, min_eq_left (show 1 ≤ z - (rank i : ℝ) by linarith)]

/-- The part of a weak prefix beaten by an OOP hand is the smaller of the two masses. -/
theorem weakCut_equity (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.E i j = if a i < d j then 1 else 0)
    {x f : ι → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ x i)
    (hweak : ∀ i i', a i < a i' → 0 < f i' → f i = x i) (j : κ) :
    G.e f j = min (∑ i, f i) (G.e x j) := by
  classical
  by_cases h : ∃ i, d j ≤ a i ∧ 0 < f i
  · obtain ⟨i', hd, hi'⟩ := h
    have heq : G.e f j = G.e x j := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i < d j
      · rw [hweak i i' (hi.trans_le hd) hi']
      · simp [hG, hi]
    rw [heq, min_eq_right]
    rw [← heq]
    exact Finset.sum_le_sum fun i _ => by
      by_cases hi : a i < d j <;> simp [hG, hi, (hf i).1]
  · have heq : G.e f j = ∑ i, f i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i < d j
      · simp [hG, hi]
      · have hz : f i = 0 := le_antisymm (le_of_not_gt fun hp => h ⟨i, le_of_not_gt hi, hp⟩) (hf i).1
        simp [hz]
    rw [← heq, min_eq_left (G.e_mono (fun i => (hf i).2) j)]

/-- Strongest callers of a prescribed mass, with their equity against every OOP hand. -/
theorem exists_strongCut (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.E i j = if a i < d j then 1 else 0)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) (htx : t ≤ ∑ i, x i) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ x i) ∧ (∑ i, c i) = t ∧
      (∀ i i', a i < a i' → 0 < c i → c i' = x i') ∧
      ∀ j, G.e c j = max 0 (G.e x j - (∑ i, x i) + t) := by
  have hn : 0 ≤ (∑ i, x i) - t := sub_nonneg.mpr htx
  obtain ⟨f, hf, hsum, hweak⟩ :=
    exists_weakCut a x hx hn (sub_le_self _ ht)
  have hsplit : f + (x - f) = x := by ext i; simp
  refine ⟨x - f, fun i => ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, sub_sub_cancel]
  · intro i i' hlt hi
    change 0 < x i - f i at hi
    have hz : f i' = 0 := le_antisymm (le_of_not_gt fun hpos => by
      have := hweak i i' hlt hpos
      linarith) (hf i').1
    simp [hz]
  · intro j
    have he := G.e_plus f (x - f) j
    rw [hsplit, weakCut_equity G a d hG hf hweak j, hsum] at he
    rcases le_total (G.e x j) ((∑ i, x i) - t) with h | h
    · rw [min_eq_right h] at he
      rw [max_eq_left (by linarith)]
      linarith
    · rw [min_eq_left h] at he
      rw [max_eq_right (by linarith)]
      linarith

/-- Any set of callers contains at least its excess over the winning hands in losers. -/
theorem caller_equity_lower (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.E i j = if a i < d j then 1 else 0)
    {x c : ι → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ x i) (j : κ) :
    max 0 (G.e x j - (∑ i, x i) + ∑ i, c i) ≤ G.e c j := by
  apply max_le
  · simpa [G.e_z] using G.e_mono (x := 0) (fun i => (hc i).1) j
  · have h : (∑ i, (x i - c i)) ≥ G.e x j - G.e c j := by
      simp only [River.e, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : a i < d j
      · simp [hG, hi]
      · simp [hG, hi, (hc i).2]
    rw [Finset.sum_sub_distrib] at h
    linarith

theorem balanced : Statements.Balanced := by
  classical
  intro ι κ _ _ G a d hG b R hb hR hcompact x c hx hc
  have hN : ∀ i j, G.N i j = 1 := fun i j => (hG i j).2.1
  have hE : ∀ i j, G.E i j = if a i < d j then 1 else 0 := fun i j => (hG i j).2.2
  have hn (z : ι → ℝ) (j : κ) : G.n z j = ∑ i, z i := by simp [River.n, hN]
  have hbounded : BoundedRaises R b :=
    ⟨hb.le, fun r hr => (hR r hr).le, hcompact.bddAbove.mono (Set.subset_insert b R)⟩
  let M := ∑ i, x i
  let g (r : ℝ) := (1 + b) / (1 + b + r)
  let C (r : ℝ) := ∑ i, c r i
  let D : Set ℝ := insert M ((fun r => C r / g r) '' R)
  let X := sInf D
  have hg (r : ℝ) (hr : r ∈ R) : 0 < g r ∧ g r ≤ 1 := by
    have hr0 := hb.trans (hR r hr)
    exact ⟨by dsimp [g]; positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hD : ∀ z ∈ D, 0 ≤ z := by
    rintro z (rfl | ⟨r, hr, rfl⟩)
    · exact Finset.sum_nonneg fun i _ => hx i
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hc r i).1) (hg r hr).1.le
  have hDne : D.Nonempty := ⟨M, Set.mem_insert _ _⟩
  have hDbdd : BddBelow D := ⟨0, hD⟩
  have hX : 0 ≤ X := le_csInf hDne hD
  have hXM : X ≤ M := csInf_le hDbdd (Set.mem_insert _ _)
  have hXC (r : ℝ) (hr : r ∈ R) : g r * X ≤ C r := by
    rw [mul_comm]
    exact (le_div_iff₀ (hg r hr).1).mp (csInf_le hDbdd (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩))
  obtain ⟨f, hf, hfsum, hweak⟩ := exists_weakCut a x hx (sub_nonneg.mpr hXM) (sub_le_self M hX)
  let y := x - f
  have hy : ∀ i, 0 ≤ y i := fun i => sub_nonneg.mpr (hf i).2
  have hysum : (∑ i, y i) = X := by simp [y, Finset.sum_sub_distrib, hfsum, M]
  have hsplit : f + y = x := by ext i; simp [y]
  have hey (j : κ) : G.e y j = max 0 (G.e x j - (M - X)) := by
    have he := G.e_plus f y j
    rw [hsplit, weakCut_equity G a d hE hf hweak j, hfsum] at he
    rcases le_total (G.e x j) (M - X) with h | h
    · rw [min_eq_right h] at he
      rw [max_eq_left (by linarith)]
      linarith
    · rw [min_eq_left h] at he
      rw [max_eq_right (by linarith)]
      linarith
  have hcuts : ∀ r ∈ R, ∃ v : ι → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ y i) ∧
      (∑ i, v i) = g r * X ∧ (∀ i i', a i < a i' → 0 < v i → v i' = y i') ∧
      ∀ j, G.e v j = max 0 (G.e y j - X + g r * X) := by
    intro r hr
    have hmass := mul_le_of_le_one_left hX (hg r hr).2
    simpa only [hysum] using
      exists_strongCut G a d hE y hy (mul_nonneg (hg r hr).1.le hX) (hysum ▸ hmass)
  choose v hv hvsum hvstrong hve using hcuts
  let c' (r : ℝ) := if hr : r ∈ R then v r hr else 0
  have hc' : c' ∈ callers y := by
    intro r i
    by_cases hr : r ∈ R
    · simpa [c', hr] using hv r hr i
    · simp [c', hr, hy i]
  refine ⟨f, c', hf, hweak, hc', ?_, ?_, ?_⟩
  · intro r hr
    change (∑ i, c' r i) = g r * ∑ i, y i
    rw [hysum]
    simp only [c', dite_eq_left hr]
    exact hvsum r hr
  · intro r hr i i' hii hi
    simp [c', hr] at hi ⊢
    exact hvstrong r hr i i' hii hi
  · intro j
    have hOld := G.responses_bdd hbounded hx hc j
    let A := G.e x j
    let P := G.raisePay R b x c j
    have hfold : P ≤ M := by simpa [hn, M, P] using G.raisePay_le_fold hOld
    have hcall : P ≤ (1 + b) * M - (1 + 2 * b) * A := by
      simpa [hn, M, A, P] using G.raisePay_le_call hOld
    have hC (r : ℝ) (hr : r ∈ R) :
        P ≤ -b * M + (1 + b) * (C r / g r) := by
      have hr0 := hb.trans (hR r hr)
      have he : 0 ≤ G.e (c r) j := by
        simpa [G.e_z] using G.e_mono (x := 0) (fun i => (hc r i).1) j
      have hpay := G.raisePay_le_raise hOld hr
      rw [hn, hn] at hpay
      have heq : (1 + b) * (C r / g r) = (1 + b + r) * C r := by
        dsimp [g]
        field_simp (disch := positivity)
      rw [heq]
      nlinarith [mul_nonneg (show 0 ≤ 1 + 2 * r by positivity) he]
    have hPX : P ≤ -b * M + (1 + b) * X := by
      have H : (P + b * M) / (1 + b) ≤ X := by
        apply le_csInf hDne
        rintro z (rfl | ⟨r, hr, rfl⟩)
        · apply (div_le_iff₀ (by positivity)).2
          linarith
        · apply (div_le_iff₀ (by positivity)).2
          linarith [hC r hr]
      linarith [(div_le_iff₀ (by positivity)).mp H]
    have hcheck : G.n f j - G.e f j = M - X - min (M - X) A := by
      rw [hn, weakCut_equity G a d hE hf hweak j, hfsum]
    rw [hcheck]
    apply sub_le_iff_le_add'.mp
    apply G.le_raisePay
    · rw [hn, hysum]
      have := mul_nonneg hb.le (sub_nonneg.mpr hXM)
      have := min_le_left (M - X) A
      linarith
    · rw [hn, hysum, hey]
      by_cases h : A ≤ M - X
      · rw [max_eq_left (by dsimp [A] at h ⊢; linarith)]
        have := mul_nonneg hb.le hX
        have := mul_nonneg hb.le (sub_nonneg.mpr hXM)
        have := min_le_left (M - X) A
        linarith
      · have h' : M - X ≤ A := le_of_not_ge h
        rw [min_eq_left h', max_eq_right (by dsimp [A] at h' ⊢; linarith)]
        change P - (M - X - (M - X)) ≤ _
        have := mul_nonneg hb.le (sub_nonneg.mpr hXM)
        dsimp [A] at hcall
        nlinarith
    · intro r hr
      have hr0 := hb.trans (hR r hr)
      have hgr : (1 + b + r) * (g r * X) = (1 + b) * X := by
        dsimp [g]
        field_simp (disch := positivity)
      rw [hn, hysum, hn]
      simp only [c', dite_eq_left hr, hvsum r hr, hve r hr, hgr]
      by_cases h : G.e y j - X + g r * X ≤ 0
      · rw [max_eq_left h]
        have := mul_nonneg hb.le (sub_nonneg.mpr hXM)
        have := min_le_left (M - X) A
        linarith
      · rw [max_eq_right (le_of_not_ge h)]
        have hp : 0 < G.e y j - X + g r * X := lt_of_not_ge h
        have hA : M - X < A := by
          by_contra! hh
          have hy0 : G.e y j = 0 := by
            rw [hey, max_eq_left (by dsimp [A] at hh; linarith)]
          have := mul_le_of_le_one_left hX (hg r hr).2
          linarith
        have hye : G.e y j = A - (M - X) := by
          rw [hey, max_eq_right (by dsimp [A] at hA ⊢; linarith)]
        rw [min_eq_left hA.le, hye]
        have he := caller_equity_lower G a d hE (hc r) j
        have he' : A - M + C r ≤ G.e (c r) j := (le_max_right _ _).trans he
        have ho := G.raisePay_le_raise hOld hr
        rw [hn, hn] at ho
        have hi := mul_le_mul_of_nonneg_left he' (show 0 ≤ 1 + 2 * r by positivity)
        have hd := mul_nonneg (sub_nonneg.mpr (hR r hr).le) (sub_nonneg.mpr (hXC r hr))
        have hm := mul_nonneg hb.le (sub_nonneg.mpr hXM)
        nlinarith

end

end BetSizing
