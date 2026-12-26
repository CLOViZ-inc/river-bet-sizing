import BetSizing.RaiseBasic

/-! # Theorem 11 (3): a game in which `{B}` gains nothing over checking and `b` does

IP holds a weak hand with probability `b/(1+2b)` and a strong one otherwise. OOP holds a hand between them, or with
probability `t = 1/(2(1+B))` a trap that beats both. -/

namespace BetSizing

open scoped BigOperators
open River

noncomputable section

set_option maxHeartbeats 1600000

/-- Strengths of the IP hands. -/
def sbA : Fin 2 → ℝ := ![0, 2]

/-- Strengths of the OOP hands. -/
def sbD : Fin 2 → ℝ := ![1, 3]

/-- The game. -/
def sbGame (b B : ℝ) (hb : 0 < b) (hB : 0 < B) : River (Fin 2) (Fin 2) where
  p := ![b / (1 + 2 * b), (1 + b) / (1 + 2 * b)]
  q := ![(1 + 2 * B) / (2 * (1 + B)), 1 / (2 * (1 + B))]
  N := fun _ _ => 1
  E := fun i j => if sbA i < sbD j then 1 else 0
  p_pos := by intro i; fin_cases i <;> simp <;> positivity
  q_pos := by intro j; fin_cases j <;> simp <;> positivity
  E_nonneg := by intro i j; split_ifs <;> norm_num
  E_le := by intro i j; split_ifs <;> norm_num
  mass_pos := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    positivity

variable {b B : ℝ} (hb : 0 < b) (hB : 0 < B)

theorem sbGame_indep : (sbGame b B hb hB).IndepNoTies :=
  ⟨sbA, sbD, fun i j => by
    refine ⟨?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [sbA, sbD]⟩

theorem sbGame_n (x : Fin 2 → ℝ) (j : Fin 2) : (sbGame b B hb hB).n x j = x 0 + x 1 := by
  simp [River.n, sbGame, Fin.sum_univ_two]

theorem sbGame_e0 (x : Fin 2 → ℝ) : (sbGame b B hb hB).e x 0 = x 0 := by
  simp [River.e, sbGame, Fin.sum_univ_two, sbA, sbD]

theorem sbGame_e1 (x : Fin 2 → ℝ) : (sbGame b B hb hB).e x 1 = x 0 + x 1 := by
  simp [River.e, sbGame, Fin.sum_univ_two, sbA, sbD]
  norm_num

theorem sbGame_mass : (sbGame b B hb hB).mass = 1 := by
  simp only [River.mass, sbGame, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one]
  field_simp
  ring

theorem sbGame_q0 : (sbGame b B hb hB).q 0 = (1 + 2 * B) / (2 * (1 + B)) := rfl
theorem sbGame_q1 : (sbGame b B hb hB).q 1 = 1 / (2 * (1 + B)) := rfl
theorem sbGame_p0 : (sbGame b B hb hB).p 0 = b / (1 + 2 * b) := rfl
theorem sbGame_p1 : (sbGame b B hb hB).p 1 = (1 + b) / (1 + 2 * b) := rfl

/-- The worth of checking. -/
theorem sbGame_check (y : Fin 2 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (sbGame b B hb hB).bet 0 y = (1 + 2 * B) / (2 * (1 + B)) * y 1 := by
  simp only [River.bet, Fin.sum_univ_two, sbGame_n, sbGame_e0, sbGame_e1, sbGame_q0, sbGame_q1]
  have h0 := hy 0
  have h1 := hy 1
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  ring

/-- Betting `B` (without raises) gains nothing over checking. -/
theorem sbGame_betB (y : Fin 2 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (sbGame b B hb hB).bet B y ≤ (1 + 2 * B) / (2 * (1 + B)) * y 1 := by
  simp only [River.bet, Fin.sum_univ_two, sbGame_n, sbGame_e0, sbGame_e1, sbGame_q0, sbGame_q1]
  have h0 := hy 0
  have h1 := hy 1
  have hB1 : 0 < 1 + B := by linarith
  have ht : (1 : ℝ) / (2 * (1 + B)) * min (y 0 + y 1) ((1 + B) * (y 0 + y 1) - (1 + 2 * B) * (y 0 + y 1)) ≤
      1 / (2 * (1 + B)) * (-B * (y 0 + y 1)) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_of_eq (by ring))) (by positivity)
  have hq : 0 ≤ (1 + 2 * B) / (2 * (1 + B)) := by positivity
  rcases le_total ((1 + B) * y 0) (B * y 1) with h | h
  · have hm := mul_le_mul_of_nonneg_left (min_le_left (y 0 + y 1)
      ((1 + B) * (y 0 + y 1) - (1 + 2 * B) * y 0)) hq
    have key : (1 + 2 * B) / (2 * (1 + B)) * (y 0 + y 1) + 1 / (2 * (1 + B)) * (-B * (y 0 + y 1)) -
        (1 + 2 * B) / (2 * (1 + B)) * y 1 = ((1 + B) * y 0 - B * y 1) / (2 * (1 + B)) := by
      field_simp; ring
    have : ((1 + B) * y 0 - B * y 1) / (2 * (1 + B)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)
    linarith
  · have hm := mul_le_mul_of_nonneg_left (min_le_right (y 0 + y 1)
      ((1 + B) * (y 0 + y 1) - (1 + 2 * B) * y 0)) hq
    have key : (1 + 2 * B) / (2 * (1 + B)) * ((1 + B) * (y 0 + y 1) - (1 + 2 * B) * y 0) +
        1 / (2 * (1 + B)) * (-B * (y 0 + y 1)) - (1 + 2 * B) / (2 * (1 + B)) * y 1 =
        B * (B * y 1 - (1 + B) * y 0) / (1 + B) := by
      field_simp; ring
    have : B * (B * y 1 - (1 + B) * y 0) / (1 + B) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.le (by linarith)) hB1.le
    linarith

/-- The value of checking everything. -/
theorem sbGame_value_empty (R : ℝ → Set ℝ) :
    (sbGame b B hb hB).valueR R ∅ = (1 + 2 * B) / (2 * (1 + B)) * ((1 + b) / (1 + 2 * b)) := by
  classical
  set G := sbGame b B hb hB
  have hp : ∀ i, 0 ≤ G.p i := fun i => (G.p_pos i).le
  apply le_antisymm
  · apply G.valueR_le_of_forall
    intro x hx
    have hx0 : x 0 = G.p := by
      ext i; have := hx.2 i; simpa using this
    rw [show G.mass = 1 from sbGame_mass hb hB, mul_one, Finset.sum_empty, add_zero, hx0, sbGame_check hb hB _ hp, sbGame_p1]
  · have hx : (fun s : ℝ => if s = 0 then G.p else 0) ∈ G.plans ∅ :=
      ⟨fun s i => by dsimp only; split_ifs <;> simp [hp i], fun i => by simp⟩
    have := G.le_valueR (R := R) (by simp) (by simp) hx
    have hm : G.mass = 1 := sbGame_mass hb hB
    simp only [ite_true, Finset.sum_empty, add_zero, hm, div_one] at this
    rwa [sbGame_check hb hB _ hp, sbGame_p1] at this

omit hb hB in
/-- Theorem 11 (3), the fourth conjunct of `Statements.SmallBets`. -/
theorem smallBets_game {R : ℝ → Set ℝ} (hR : RaiseRule R) (hRle : ∀ s, 0 < s → ∀ r ∈ R s, r ≤ B)
    (hB2 : 1 / 2 < B) (hbc : 1 / (2 * B - 1) < b) (hbB : b < B) :
    ∃ G : River (Fin 2) (Fin 2), G.IndepNoTies ∧ G.valueR R {B} = G.valueR R ∅ ∧
      G.valueR R ∅ < G.valueR R {b} := by
  classical
  have h2B : 0 < 2 * B - 1 := by linarith
  have hb : 0 < b := lt_trans (by positivity) hbc
  have hB : 0 < B := hb.trans hbB
  have hbc' : 1 < (2 * B - 1) * b := by rwa [div_lt_iff₀ h2B, mul_comm] at hbc
  set G := sbGame b B hb hB with hGdef
  have hm : G.mass = 1 := sbGame_mass hb hB
  have hp : ∀ i, 0 ≤ G.p i := fun i => (G.p_pos i).le
  have hE := sbGame_value_empty hb hB R
  rw [← hGdef] at hE
  set c0 := (1 + 2 * B) / (2 * (1 + B)) * ((1 + b) / (1 + 2 * b)) with hc0
  refine ⟨G, sbGame_indep hb hB, le_antisymm ?_ ?_, ?_⟩
  · -- `{B}` gains nothing
    rw [hE]
    apply G.valueR_le_of_forall
    intro x hx
    have hB0 : (B : ℝ) ≠ 0 := hB.ne'
    have hsum : x 0 1 + x B 1 = (1 + b) / (1 + 2 * b) := by
      have := hx.2 1
      rw [Finset.sum_insert (by simpa using hB0.symm), Finset.sum_singleton] at this
      rw [this]; rfl
    rw [hm, mul_one, Finset.sum_singleton, sbGame_check hb hB _ (hx.1 0)]
    have h1 := (G.betR_le (boundedRaises_of_rule hR hB) (hx.1 B)).trans (sbGame_betB hb hB _ (hx.1 B))
    rw [hc0, ← hsum]
    linarith
  · exact G.valueR_mono_menu (by simp) (by simp [hB.ne]) (by
      intro s hs; rw [Finset.mem_singleton.mp hs]; exact boundedRaises_of_rule hR hB)
      (Finset.empty_subset _)
  · rw [hE]
    have hb0 : b ≠ 0 := hb.ne'
    have hx : (fun s : ℝ => if s = b then G.p else 0) ∈ G.plans {b} := by
      refine ⟨fun s i => by dsimp only; split_ifs <;> simp [hp i], fun i => ?_⟩
      rw [Finset.sum_insert (by simpa using hb0.symm), Finset.sum_singleton]
      simp [hb0.symm]
    have hv := G.le_valueR (R := R) (by simpa using hb0.symm) (by
      intro s hs; rw [Finset.mem_singleton.mp hs]; exact boundedRaises_of_rule hR hb) hx
    simp only [Finset.sum_singleton, ite_true, hm, div_one] at hv
    have hz : G.bet 0 0 = 0 := by
      rw [show (0 : Fin 2 → ℝ) = fun _ => 0 from rfl, sbGame_check hb hB _ (fun _ => le_rfl)]; ring
    rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hb0), hz, zero_add] at hv
    -- the callers of the raises
    set g : ℝ → ℝ := fun r => (1 + b) / (1 + b + r) with hg
    let c : ℝ → Fin 2 → ℝ := fun r i => if b ≤ r ∧ i = 1 then g r else 0
    have hc : c ∈ callers G.p := by
      intro r i
      by_cases h : b ≤ r ∧ i = 1
      · obtain ⟨hr, rfl⟩ := h
        simp only [c, hr, and_self, ite_true]
        refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
        rw [sbGame_p1]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      · simp only [c, h, ite_false]; exact ⟨le_rfl, hp i⟩
    have hpay := G.le_betR (boundedRaises_of_rule hR hb) hp hc
    have hp01 : G.p 0 + G.p 1 = 1 := by
      rw [sbGame_p0, sbGame_p1]; field_simp; ring
    set T := -b - (B - b) * (1 + b) / (1 + B + b) with hT
    have hT0 : 0 ≤ (B - b) * (1 + b) / (1 + B + b) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hcn : ∀ r, b < r → ∀ j, G.n (c r) j = g r := by
      intro r hr j; rw [sbGame_n]; simp [c, hr.le]
    have hce0 : ∀ r, G.e (c r) 0 = 0 := by intro r; rw [sbGame_e0]; simp [c]
    have hce1 : ∀ r, b < r → G.e (c r) 1 = g r := by
      intro r hr; rw [sbGame_e1]; simp [c, hr.le]
    have hj0 : 1 ≤ G.raisePay (R b) b G.p c 0 := by
      apply G.le_raisePay
      · rw [sbGame_n, hp01]
      · rw [sbGame_n, hp01, sbGame_e0, sbGame_p0]; field_simp; ring_nf; rfl
      · intro r hr
        have hbr := (hR b hb).1 r hr
        rw [sbGame_n, hp01, hcn r hbr, hce0]
        simp only [hg]
        rw [mul_div_cancel₀ _ (by linarith : (1 + b + r) ≠ 0)]
        linarith
    have hj1 : T ≤ G.raisePay (R b) b G.p c 1 := by
      apply G.le_raisePay
      · rw [sbGame_n, hp01]; linarith [hT, hT0]
      · rw [sbGame_n, hp01, sbGame_e1, hp01]; linarith [hT, hT0]
      · intro r hr
        have hbr := (hR b hb).1 r hr
        have hrB := hRle b hb r hr
        rw [sbGame_n, hp01, hcn r hbr, hce1 r hbr, hg, hT]
        have key : (r - b) * ((1 + b) / (1 + b + r)) ≤ (B - b) * (1 + b) / (1 + B + b) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hrB (by positivity : (0 : ℝ) ≤ (1 + b) * (1 + 2 * b))]
        nlinarith
    rw [Fin.sum_univ_two, sbGame_q0, sbGame_q1] at hpay
    have hq0 : 0 ≤ (1 + 2 * B) / (2 * (1 + B)) := by positivity
    have hq1 : 0 ≤ 1 / (2 * (1 + B)) := by positivity
    have hlow := add_le_add (mul_le_mul_of_nonneg_left hj0 hq0) (mul_le_mul_of_nonneg_left hj1 hq1)
    have key : (1 + 2 * B) / (2 * (1 + B)) * 1 + 1 / (2 * (1 + B)) * T - c0 =
        (B - b) * ((2 * B - 1) * b - 1) / (2 * (1 + B) * (1 + 2 * b) * (1 + B + b)) := by
      rw [hT, hc0]; field_simp; ring
    have hpos : 0 < (B - b) * ((2 * B - 1) * b - 1) / (2 * (1 + B) * (1 + 2 * b) * (1 + B + b)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith

end

end BetSizing
