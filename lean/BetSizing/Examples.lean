import BetSizing.Certificate
import BetSizing.ExamplesCritical

/-! # The two small examples of the paper

`rankingNeeded`: five IP hands against six OOP hands without a common ranking (section 2).
`thirteen`: the 13-deal river (section 5). Lower bounds on values come from explicit plans (`le_value`), upper bounds from
explicit call strategies with one price per IP hand (`value_le_prices`, weak duality). The exact LP solutions were found
with Python and are checked here in exact arithmetic. -/

namespace BetSizing.Examples

open scoped BigOperators
open Set

noncomputable section
set_option maxHeartbeats 4000000

/-- The plan that bets everything at the single size `t`. -/
def allIn {ι : Type*} (p : ι → ℝ) (t : ℝ) : ℝ → ι → ℝ := fun s => if s = t then p else 0

theorem allIn_mem {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ) {t : ℝ} (ht : t ≠ 0) :
    allIn G.p t ∈ G.plans {t} := by
  refine ⟨fun s i => ?_, fun i => ?_⟩
  · unfold allIn
    split
    · exact (G.p_pos i).le
    · exact le_rfl
  · rw [Finset.sum_insert (by simpa using ht.symm), Finset.sum_singleton]
    simp [allIn, ht.symm]

theorem allIn_value {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ) {t : ℝ} (ht : t ≠ 0) :
    G.bet t G.p / G.mass ≤ G.value {t} := by
  have h := G.le_value (allIn_mem G ht)
  rw [Finset.sum_insert (by simpa using ht.symm), Finset.sum_singleton] at h
  simpa [allIn, ht.symm, ht] using h

/-! ## Section 2: the ranking is needed -/

section Ranking

variable (G : River (Fin 5) (Fin 6)) (hp : ∀ i, G.p i = 1) (hq : ∀ j, G.q j = 1)
  (hN : ∀ i j, G.N i j = 1) (hE : ∀ i j, G.E i j = if j.val = i.val ∨ j.val = 5 then 1 else 0)
include hp hq hN hE

omit hE in
theorem rank_mass : G.mass = 30 := by
  simp only [River.mass, hp, hq, hN]
  norm_num

/-- All hands bet `1/3`: the value of `{1/3}` is at least `7/9`. -/
theorem rank_low : 7 / 9 ≤ G.value {1 / 3} := by
  refine le_trans ?_ (allIn_value G (by norm_num))
  rw [rank_mass G hp hq hN]
  have hb : G.bet (1 / 3) G.p = 70 / 3 := by
    simp only [River.bet, River.n, River.e, hp, hq, hN, hE, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.ext_iff]
  rw [hb]
  norm_num

/-- OOP calls `1` with the sixth hand only: the value of `{1}` is at most `2/3`. -/
theorem rank_up : G.value {1} ≤ 2 / 3 := by
  have h := G.value_le_prices (S := {1}) (U := fun _ => 4) (fun i => ?_) (fun s hs => ?_)
  · rw [rank_mass G hp hq hN] at h
    refine h.trans (le_of_eq ?_)
    simp only [hp]
    norm_num
  · simp only [River.checkPay, hq, hN, hE, Fin.sum_univ_six]
    fin_cases i <;> simp <;> norm_num
  · rw [Finset.mem_singleton.mp hs]
    refine ⟨fun j => if j = 5 then 1 else 0, fun j => ?_, fun i => ?_⟩
    · dsimp only
      split <;> norm_num
    · simp only [River.handPay, hq, hN, hE, Fin.sum_univ_six]
      fin_cases i <;> simp <;> norm_num

end Ranking

/-! ## Section 5: the 13-deal river -/

/-- Clearing the denominators of `chordPlus`. -/
theorem chordPlus_le {l u gl gu w U b : ℝ} (hlu : l < u) (hb : 0 ≤ b)
    (h : ((u - b) * gl + (b - l) * gu) * (1 + b) + (b - l) * (u - b) * w ≤ U * ((u - l) * (1 + b))) :
    chordPlus l u gl gu w b ≤ U := by
  have hd : 0 < (u - l) * (1 + b) := mul_pos (sub_pos.mpr hlu) (by linarith)
  have e : chordPlus l u gl gu w b =
      (((u - b) * gl + (b - l) * gu) * (1 + b) + (b - l) * (u - b) * w) / ((u - l) * (1 + b)) := by
    have h1 : u - l ≠ 0 := sub_ne_zero.mpr hlu.ne'
    have h2 : 1 + b ≠ 0 := by linarith
    unfold chordPlus
    field_simp
  rw [e, div_le_iff₀ hd]
  exact h

section Thirteen

variable (G : River (Fin 4) (Fin 5)) (hp : G.p = ![1, 1 / 2, 1 / 2, 1 / 2]) (hq : G.q = ![1, 1, 1, 1, 1 / 5])
  (hN : G.N = ![![1, 1, 0, 1, 1], ![1, 0, 1, 0, 1], ![0, 1, 1, 0, 1], ![0, 0, 1, 1, 1]])
  (hE : G.E = ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 1, 1]])
include hp hq hN hE

omit hE in
theorem th_mass : G.mass = 13 / 2 := by
  simp only [River.mass, hp, hq, hN, Fin.sum_univ_four, Fin.sum_univ_five]
  norm_num

omit hp in
/-- `checkPay = (3, 1, 1, 0)`, below every price used below. -/
theorem th_check (U : Fin 4 → ℝ) (h0 : 3 ≤ U 0) (h1 : 1 ≤ U 1) (h2 : 1 ≤ U 2) (h3 : 0 ≤ U 3) (i : Fin 4) :
    G.checkPay i ≤ U i := by
  simp only [River.checkPay, hq, hN, hE, Fin.sum_univ_five]
  fin_cases i <;> simp <;> norm_num <;> assumption

/-- All hands bet the pot: `V({1}) ≥ 11/13`. -/
theorem th_v1_low : 11 / 13 ≤ G.value {1} := by
  refine le_trans ?_ (allIn_value G (by norm_num))
  rw [th_mass G hp hq hN]
  have hb : G.bet 1 G.p = 11 / 2 := by
    simp only [River.bet, River.n, River.e, hp, hq, hN, hE, Fin.sum_univ_four, Fin.sum_univ_five]
    norm_num
  rw [hb]
  norm_num

theorem th_v1_up : G.value {1} ≤ 11 / 13 := by
  have h := G.value_le_prices (S := {1}) (U := ![16 / 5, 1, 9 / 5, 9 / 5])
    (th_check G hq hN hE _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (fun s hs => ?_)
  · rw [th_mass G hp hq hN] at h
    refine h.trans (le_of_eq ?_)
    simp only [hp, Fin.sum_univ_four]
    norm_num
  · rw [Finset.mem_singleton.mp hs]
    refine ⟨![2 / 5, 0, 0, 0, 1], fun j => ?_, fun i => ?_⟩
    · fin_cases j <;> norm_num
    · simp only [River.handPay, hq, hN, hE, Fin.sum_univ_five]
      fin_cases i <;> simp <;> norm_num

/-- The plan of the menu 25%, 50%, 200%. -/
def plan3 : ℝ → Fin 4 → ℝ := fun s =>
  if s = 1 / 2 then ![1 / 2, 1 / 6, 1 / 6, 1 / 6] else if s = 2 then ![1 / 2, 1 / 3, 1 / 3, 1 / 3] else 0

theorem th_v3_low : 313 / 390 ≤ G.value {1 / 4, 1 / 2, 2} := by
  have hx : plan3 ∈ G.plans {1 / 4, 1 / 2, 2} := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · unfold plan3
      split_ifs <;> fin_cases i <;> norm_num
    · rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
        Finset.sum_singleton, hp]
      fin_cases i <;> norm_num [plan3]
  have h := G.le_value hx
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_singleton, th_mass G hp hq hN] at h
  refine le_trans (le_of_eq ?_) h
  have e0 : plan3 0 = 0 := by norm_num [plan3]
  have e1 : plan3 (1 / 4) = 0 := by norm_num [plan3]
  have e2 : plan3 (1 / 2) = ![1 / 2, 1 / 6, 1 / 6, 1 / 6] := by norm_num [plan3]
  have e3 : plan3 2 = ![1 / 2, 1 / 3, 1 / 3, 1 / 3] := by norm_num [plan3]
  rw [e0, e1, e2, e3, River.bet_zero_vector, River.bet_zero_vector]
  simp only [River.bet, River.n, River.e, hq, hN, hE, Fin.sum_univ_four, Fin.sum_univ_five]
  norm_num

theorem th_v3_up : G.value {1 / 4, 1 / 2, 2} ≤ 313 / 390 := by
  have h := G.value_le_prices (S := {1 / 4, 1 / 2, 2}) (U := ![52 / 15, 8 / 5, 3 / 2, 2 / 5])
    (th_check G hq hN hE _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (fun s hs => ?_)
  · rw [th_mass G hp hq hN] at h
    refine h.trans (le_of_eq ?_)
    simp only [hp, Fin.sum_univ_four]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · refine ⟨![41 / 125, 51 / 125, 6 / 25, 1, 1], fun j => ?_, fun i => ?_⟩
      · fin_cases j <;> norm_num
      · simp only [River.handPay, hq, hN, hE, Fin.sum_univ_five]
        fin_cases i <;> simp <;> norm_num
    · refine ⟨![8 / 15, 3 / 5, 1, 0, 1], fun j => ?_, fun i => ?_⟩
      · fin_cases j <;> norm_num
      · simp only [River.handPay, hq, hN, hE, Fin.sum_univ_five]
        fin_cases i <;> simp <;> norm_num
    · refine ⟨![0, 1 / 30, 0, 2 / 5, 1], fun j => ?_, fun i => ?_⟩
      · fin_cases j <;> norm_num
      · simp only [River.handPay, hq, hN, hE, Fin.sum_univ_five]
        fin_cases i <;> simp <;> norm_num

/-- The certificate with the sizes `0, 1, 2` and a free call vector at size `0`: `V([0,2]) ≤ 11/13`. -/
theorem th_all_up : G.valueAll 2 ≤ 11 / 13 := by
  let c0 : Fin 5 → ℝ := ![23 / 40, 23 / 40, 1 / 2, 7 / 10, 1]
  let c1 : Fin 5 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4, 1]
  let c2 : Fin 5 → ℝ := ![7 / 120, 7 / 120, 0, 4 / 15, 1]
  have hc0 : ∀ j, 0 ≤ c0 j ∧ c0 j ≤ 1 := by intro j; fin_cases j <;> norm_num [c0]
  have hc1 : ∀ j, 0 ≤ c1 j ∧ c1 j ≤ 1 := by intro j; fin_cases j <;> norm_num [c1]
  have hc2 : ∀ j, 0 ≤ c2 j ∧ c2 j ≤ 1 := by intro j; fin_cases j <;> norm_num [c2]
  let U : Fin 4 → ℝ := ![71 / 20, 31 / 20, 31 / 20, 4 / 5]
  apply G.valueAll_le
  intro F hF
  refine (G.value_le_prices (U := U)
    (th_check G hq hN hE _ (by norm_num [U]) (by norm_num [U]) (by norm_num [U]) (by norm_num [U]))
    (fun s hs => ?_)).trans (le_of_eq ?_)
  · obtain ⟨hs0, hs2⟩ := hF s hs
    by_cases h1 : s ≤ 1
    · refine ⟨phCall 0 1 c0 c1 s, phCall_bounds le_rfl one_pos ⟨hs0.le, h1⟩ hc0 hc1, fun i => ?_⟩
      rw [handPay_phCall G i c0 c1 hs0.le one_pos]
      apply chordPlus_le one_pos hs0.le
      simp only [River.handPay, hq, hN, hE, Fin.sum_univ_five, c0, c1, U]
      fin_cases i <;> simp <;> norm_num <;> nlinarith [sq_nonneg (s - 1)]
    · have h1' : 1 < s := lt_of_not_ge h1
      refine ⟨phCall 1 2 c1 c2 s, phCall_bounds zero_le_one one_lt_two ⟨h1'.le, hs2⟩ hc1 hc2, fun i => ?_⟩
      rw [handPay_phCall G i c1 c2 (by linarith) one_lt_two]
      apply chordPlus_le one_lt_two (by linarith)
      simp only [River.handPay, hq, hN, hE, Fin.sum_univ_five, c1, c2, U]
      fin_cases i <;> simp <;> norm_num <;> nlinarith [sq_nonneg (s - 1)]
  · rw [th_mass G hp hq hN]
    simp only [hp, Fin.sum_univ_four, U]
    norm_num

end Thirteen

theorem _root_.BetSizing.thirteen : Statements.Thirteen := by
  refine ⟨?_, ?_⟩
  · -- The game exists.
    refine ⟨⟨![1, 1 / 2, 1 / 2, 1 / 2], ![1, 1, 1, 1, 1 / 5], thN, thE, ?_, ?_, ?_, ?_, ?_⟩,
      rfl, rfl, rfl, rfl⟩
    · intro i; fin_cases i <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [thE]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [thE, thN]
    · simp only [Fin.sum_univ_four, Fin.sum_univ_five, thN]
      norm_num
  · rintro G ⟨hp, hq, hN, hE⟩
    have hN' : G.N = thN := hN
    have hE' : G.E = thE := hE
    have hall : G.valueAll 2 = 11 / 13 := le_antisymm (th_all_up G hp hq hN hE)
      ((th_v1_low G hp hq hN hE).trans
        (G.value_le_valueAll (by intro s hs; rw [Finset.mem_singleton.mp hs]; norm_num)))
    have h1 : G.value {1} = 11 / 13 := le_antisymm (th_v1_up G hp hq hN hE) (th_v1_low G hp hq hN hE)
    have h3 : G.value {1 / 4, 1 / 2, 2} = 313 / 390 :=
      le_antisymm (th_v3_up G hp hq hN hE) (th_v3_low G hp hq hN hE)
    refine ⟨by rw [hN', hE']; exact thirteen_critical, hall, h1, h3, ?_⟩
    unfold River.loss
    rw [hall, h3]
    norm_num

end
end BetSizing.Examples
