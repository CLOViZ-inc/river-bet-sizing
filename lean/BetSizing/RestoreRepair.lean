import BetSizing.Basic

namespace BetSizing

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Removing nonnegative hand weights costs at most the largest payoff slope
times the removed weight. -/
private theorem bet_le_trim (G : River ι κ) {B L s : ℝ} (hs : 0 ≤ s) (hsB : s ≤ B)
    (hN : ∀ i j, G.N i j ≤ L) {x y : ι → ℝ} (hy : ∀ i, y i ≤ x i) :
    G.bet s x ≤ G.bet s y + (1 + B) * L * G.Q * ∑ i, (x i - y i) := by
  let D := ∑ i, (x i - y i)
  have hn (j : κ) : G.n x j - G.n y j ≤ L * D := by
    unfold River.n
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_right (hN i j) (sub_nonneg.mpr (hy i))
  have he (j : κ) : G.e y j ≤ G.e x j :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (G.E_nonneg i j)
  have hLD (j : κ) : 0 ≤ L * D := by
    apply le_trans _ (hn j)
    unfold River.n
    exact sub_nonneg.mpr (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hy i) ((G.E_nonneg i j).trans (G.E_le i j)))
  have h (j : κ) :
      min (G.n x j) ((1 + s) * G.n x j - (1 + 2 * s) * G.e x j) ≤
        min (G.n y j) ((1 + s) * G.n y j - (1 + 2 * s) * G.e y j) + (1 + B) * L * D := by
    rw [← min_add_add_right]
    apply min_le_min
    · nlinarith [hn j, mul_nonneg (show 0 ≤ B by linarith) (hLD j)]
    · nlinarith [mul_le_mul_of_nonneg_left (hn j) (show 0 ≤ 1 + s by linarith),
        mul_le_mul_of_nonneg_left (he j) (show 0 ≤ 1 + 2 * s by linarith),
        mul_le_mul_of_nonneg_right hsB (hLD j)]
  unfold River.bet River.Q
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset κ))
    (fun j _ => mul_le_mul_of_nonneg_left (h j) (G.q_pos j).le)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hh
  convert hh using 1
  dsimp [D]
  ring

/-- Repair a rounded pair of bets by trimming each hand and checking the remainder. -/
theorem restore_repair (G : River ι κ) {B L l b u ε : ℝ} {S : Finset ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ B) (hlS : l ∈ insert 0 S) (huS : u ∈ insert 0 S)
    (hN : ∀ i j, G.N i j ≤ L) (hε : 0 ≤ ε) {x v w : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (huse : ∀ i, v i + w i - x i ≤ ε) (hpay : G.bet b x ≤ G.bet l v + G.bet u w + ε * G.Q) :
    ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
      G.bet b x ≤ ∑ s ∈ insert 0 S, G.bet s (y s) +
        (1 + (1 + B) * L * Fintype.card ι) * G.Q * ε := by
  classical
  let v' : ι → ℝ := fun i => min (v i) (x i)
  let w' : ι → ℝ := fun i => min (w i) (x i - v' i)
  let z : ι → ℝ := fun i => x i - v' i - w' i
  have hv' (i : ι) : 0 ≤ v' i := le_min (hv i) (hx i)
  have hv'x (i : ι) : v' i ≤ x i := min_le_right _ _
  have hv'v (i : ι) : v' i ≤ v i := min_le_left _ _
  have hw' (i : ι) : 0 ≤ w' i := le_min (hw i) (sub_nonneg.mpr (hv'x i))
  have hw'w (i : ι) : w' i ≤ w i := min_le_left _ _
  have hz (i : ι) : 0 ≤ z i := sub_nonneg.mpr (min_le_right _ _)
  have htrim (i : ι) : (v i - v' i) + (w i - w' i) ≤ ε := by
    by_cases hvi : v i ≤ x i
    · dsimp [v', w']
      rw [min_eq_left hvi]
      rcases min_choice (w i) (x i - v i) with h | h <;> rw [h]
      · linarith
      · linarith [huse i]
    · dsimp [v', w']
      rw [min_eq_right (le_of_not_ge hvi), sub_self, min_eq_right (hw i)]
      linarith [huse i]
  have hsum :
      (∑ i, (v i - v' i)) + (∑ i, (w i - w' i)) ≤ Fintype.card ι * ε := by
    rw [← Finset.sum_add_distrib]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => htrim i)
  have hL : 0 ≤ L := by
    by_contra! h
    have hmass : G.mass ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (G.p_pos i).le (G.q_pos j).le) ((hN i j).trans h.le)
    exact (not_le_of_gt G.mass_pos) hmass
  have hQ : 0 ≤ G.Q := Finset.sum_nonneg fun j _ => (G.q_pos j).le
  have hcoef : 0 ≤ (1 + B) * L * G.Q :=
    mul_nonneg (mul_nonneg (by linarith) hL) hQ
  have HP := bet_le_trim G hl (hlu.le.trans hu) hN hv'v
  have HQ := bet_le_trim G (hl.trans hlu.le) hu hN hw'w
  have hpay' : G.bet b x ≤ G.bet l v' + G.bet u w' +
      (1 + (1 + B) * L * Fintype.card ι) * G.Q * ε := by
    have hd := mul_le_mul_of_nonneg_left hsum hcoef
    nlinarith only [hpay, HP, HQ, hd]
  have hzbet : 0 ≤ G.bet 0 z := by
    rw [G.bet_zero hz]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (G.q_pos j).le
    apply sub_nonneg.mpr
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (G.E_le i j) (hz i)
  let atSize := fun (t : ℝ) (a : ι → ℝ) (s : ℝ) => if s = t then a else 0
  let y := fun s => atSize l v' s + atSize u w' s + atSize 0 z s
  have h0 : (0 : ℝ) ∈ insert 0 S := Finset.mem_insert_self _ _
  have hsumAt (t : ℝ) (ht : t ∈ insert 0 S) (a : ι → ℝ) (i : ι) :
      ∑ s ∈ insert 0 S, atSize t a s i = a i := by
    change (∑ s ∈ insert 0 S, (if s = t then a else 0) i) = _
    have he (s : ℝ) : (if s = t then a else 0) i = if s = t then a i else 0 := by
      split <;> rfl
    simp [he, ht]
  have hsumBet (t : ℝ) (ht : t ∈ insert 0 S) (a : ι → ℝ) :
      ∑ s ∈ insert 0 S, G.bet s (atSize t a s) = G.bet t a := by
    have hz' (s : ℝ) : G.bet s 0 = 0 := by simp [River.bet, River.n, River.e]
    simp [atSize, apply_ite, hz', ht]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro s i
    have ha (t : ℝ) (a : ι → ℝ) (h : 0 ≤ a i) : 0 ≤ atSize t a s i := by
      by_cases hs : s = t <;> simp [atSize, hs, h]
    exact add_nonneg (add_nonneg (ha _ _ (hv' i)) (ha _ _ (hw' i))) (ha _ _ (hz i))
  · intro i
    simp only [y, Pi.add_apply, Finset.sum_add_distrib,
      hsumAt l hlS, hsumAt u huS, hsumAt 0 h0, z]
    ring
  · have hmerge : G.bet l v' + G.bet u w' + G.bet 0 z ≤ ∑ s ∈ insert 0 S, G.bet s (y s) := by
      rw [← hsumBet l hlS, ← hsumBet u huS, ← hsumBet 0 h0, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ =>
        (add_le_add (G.bet_add_le s _ _) le_rfl).trans (G.bet_add_le s _ _)
    linarith

/-- Sum replacement errors against the total IP hand weight across the old plan. -/
theorem restore_loss_of_replace (G : River ι κ) {B δ : ℝ} {S : Finset ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ b, 0 < b → b ≤ B → b ∉ S → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        G.bet b x ≤ ∑ s ∈ insert 0 S, G.bet s (y s) + δ * ∑ i, x i) :
    G.loss B S ≤ δ * G.P / G.mass := by
  classical
  unfold River.loss
  apply sub_le_iff_le_add.mpr
  apply G.valueAll_le
  intro F hF
  apply G.value_le
  intro x hx
  have hreplace (b : ℝ) (hb : b ∈ insert 0 F) :
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x b i) ∧
        G.bet b (x b) ≤ ∑ s ∈ insert 0 S, G.bet s (y s) + δ * ∑ i, x b i := by
    by_cases hbS : b ∈ insert 0 S
    · let y := fun s => if s = b then x b else 0
      have hz (s : ℝ) : G.bet s 0 = 0 := by simp [River.bet, River.n, River.e]
      refine ⟨y, ?_, ?_, ?_⟩
      · intro s i
        by_cases hs : s = b <;> simp [y, hs, hx.1]
      · intro i
        have he (s : ℝ) : y s i = if s = b then x b i else 0 := by
          dsimp [y]
          split <;> rfl
        simp [he, hbS]
      · rw [show (∑ s ∈ insert 0 S, G.bet s (y s)) = G.bet b (x b) by
          simp [y, apply_ite, hz, hbS]]
        exact le_add_of_nonneg_right (mul_nonneg hδ (Finset.sum_nonneg fun i _ => hx.1 b i))
    · have hb0 : b ≠ 0 := fun he => hbS (he ▸ Finset.mem_insert_self 0 S)
      have hbF : b ∈ F := (Finset.mem_insert.mp hb).resolve_left hb0
      exact h b (hF b hbF).1 (hF b hbF).2 (fun hm => hbS (Finset.mem_insert_of_mem hm)) (x b) (hx.1 b)
  have hsub (b : ↥(insert 0 F)) := hreplace (b : ℝ) b.property
  choose y hy hxy hbet using hsub
  let z : ℝ → ι → ℝ := fun s => ∑ b, y b s
  have hz : z ∈ G.plans S := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · simp only [z, Finset.sum_apply]
      exact Finset.sum_nonneg fun b _ => hy b s i
    simp only [z, Finset.sum_apply]
    rw [Finset.sum_comm]
    simp_rw [hxy]
    exact (Finset.sum_coe_sort (insert 0 F) (fun b => x b i)).trans (hx.2 i)
  have hmass : 0 < G.mass := G.mass_pos
  calc
    (∑ b ∈ insert 0 F, G.bet b (x b)) =
        ∑ b : ↥(insert 0 F), G.bet b (x b) := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ b, ((∑ s ∈ insert 0 S, G.bet s (y b s)) + δ * ∑ i, x b i) :=
      Finset.sum_le_sum fun b _ => hbet b
    _ = (∑ s ∈ insert 0 S, ∑ b, G.bet s (y b s)) + δ * G.P := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum,
        Finset.sum_comm (s := Finset.univ)]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        (Finset.sum_coe_sort (insert 0 F) (fun b => x b i)).trans (hx.2 i)
    _ ≤ (∑ s ∈ insert 0 S, G.bet s (z s)) + δ * G.P :=
      add_le_add (Finset.sum_le_sum fun s _ => G.bet_sum_le Finset.univ s (fun b => y b s)) le_rfl
    _ ≤ (δ * G.P / G.mass + G.value S) * G.mass := by
      have hh := (div_le_iff₀ hmass).mp (G.le_value hz)
      rw [add_mul, div_mul_cancel₀ _ hmass.ne']
      linarith

end
end BetSizing
