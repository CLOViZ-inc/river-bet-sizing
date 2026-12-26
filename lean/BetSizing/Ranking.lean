import BetSizing.Examples

/-! # The river without a common ranking, exactly (section 2) -/

namespace BetSizing.Examples

open scoped BigOperators

noncomputable section
set_option maxHeartbeats 4000000

/-- The river exists. -/
def unranked : River (Fin 5) (Fin 6) where
  p _ := 1
  q _ := 1
  N _ _ := 1
  E i j := if j.val = i.val ∨ j.val = 5 then 1 else 0
  p_pos _ := one_pos
  q_pos _ := one_pos
  E_nonneg i j := by split <;> norm_num
  E_le i j := by split <;> norm_num
  mass_pos := by norm_num

section

variable (G : River (Fin 5) (Fin 6)) (hp : ∀ i, G.p i = 1) (hq : ∀ j, G.q j = 1)
  (hN : ∀ i j, G.N i j = 1) (hE : ∀ i j, G.E i j = if j.val = i.val ∨ j.val = 5 then 1 else 0)
include hp hq hN hE

/-- All hands bet `1`: with `rank_up`, the value of `{1}` is `2/3`. -/
theorem rank_one : G.value {1} = 2 / 3 := by
  refine le_antisymm (rank_up G hp hq hN hE) (le_trans ?_ (allIn_value G (by norm_num)))
  rw [rank_mass G hp hq hN]
  have hb : G.bet 1 G.p = 20 := by
    simp only [River.bet, River.n, River.e, hp, hq, hN, hE, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.ext_iff]
  rw [hb]
  norm_num

/-- OOP calls both sizes with the sixth hand only: with `rank_low`, the value of `{1/3,1}` is `7/9`. -/
theorem rank_two : G.value {1 / 3, 1} = 7 / 9 := by
  apply le_antisymm
  · have h := G.value_le_prices (S := {1 / 3, 1}) (U := fun _ => 14 / 3) (fun i => ?_) (fun s hs => ?_)
    · rw [rank_mass G hp hq hN] at h
      refine h.trans (le_of_eq ?_)
      simp only [hp]
      norm_num
    · simp only [River.checkPay, hq, hN, hE, Fin.sum_univ_six]
      fin_cases i <;> simp <;> norm_num
    · refine ⟨fun j => if j = 5 then 1 else 0, fun j => ?_, fun i => ?_⟩
      · dsimp only
        split <;> norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp only [River.handPay, hq, hN, hE, Fin.sum_univ_six] <;>
          fin_cases i <;> simp <;> norm_num
  · exact (rank_low G hp hq hN hE).trans (G.value_mono (by simp))

end

theorem indepBound_pot : indepBound 0 1 = 1 / 2 - √3 / 4 := by
  have ht1 : theta 1 = Real.pi / 6 := by
    unfold theta
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, ← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have ht0 : theta 0 = 0 := by simp [theta]
  unfold indepBound
  rw [ht1, ht0, Real.sin_sq_eq_half_sub, show 2 * ((Real.pi / 6 - 0) / 2) = Real.pi / 6 by ring,
    Real.cos_pi_div_six]
  ring

theorem tiesBound_pot : tiesBound {1} 0 1 = (2 - √3) / 3 := by
  have hH : HS {1} 0 1 = 3 / 2 := by
    unfold HS
    have hs : {s : ℝ | s ∈ ({1} : Finset ℝ) ∧ 1 ≤ s} = {1} := by
      ext s
      simp only [Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h.ge⟩⟩
    have : insert ((0 : ℝ) + 1) ((fun s => Hs s 0 1) '' {s | s ∈ ({1} : Finset ℝ) ∧ 1 ≤ s}) = {1, 3 / 2} := by
      rw [hs, Set.image_singleton]
      norm_num [Hs]
    rw [this, sSup_pair]
    exact sup_eq_right.mpr (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold tiesBound
  rw [hH]
  norm_num
  linarith

/-- The statement about the need for a ranking, with the exact values. -/
theorem _root_.BetSizing.rankingNeeded : Statements.RankingNeeded := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : (1.732 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : √3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨⟨unranked, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · rintro G ⟨hp, hq, hN, hE⟩
    have h1 := rank_one G hp hq hN hE
    have h2 := rank_two G hp hq hN hE
    have h4 := G.value_le_valueAll (B := 1) (S := {1 / 3, 1}) (by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num)
    unfold River.loss
    constructor <;> linarith
  · rw [indepBound_pot, abs_lt]
    constructor <;> linarith
  · rw [tiesBound_pot, abs_lt]
    constructor <;> linarith

end

end BetSizing.Examples
