import BetSizing.RaiseBound
import BetSizing.RaiseBasic
import BetSizing.Statements

/-! # Proposition 10: the bound of a gap is attained

IP holds a weak hand with probability `b/(1+2b)` and a strong one otherwise. OOP holds a hand between them, or with
probability `t` a trap that beats both. Against a size `s` of the menu, OOP raising only all-in, IP gains at most
`Γ(s) = s/(1+s) - t (s + B(1+4s))/(1+B+s)` per unit of the strong hand over checking. The value of `t` makes
`Γ(l) = Γ(u)`, so no size outside the gap `(l,u)` gains more than `Γ(l)`, while the balanced bet `b` gains `Γ(b)`. -/

namespace BetSizing

open scoped BigOperators
open River

noncomputable section

set_option maxHeartbeats 1600000

/-- Strengths of the IP hands. -/
def rsA : Fin 2 → ℝ := ![0, 2]

/-- Strengths of the OOP hands. -/
def rsD : Fin 2 → ℝ := ![1, 3]

/-- The game: the trap has probability `t`. -/
def rsGame (b t : ℝ) (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1) : River (Fin 2) (Fin 2) where
  p := ![b / (1 + 2 * b), (1 + b) / (1 + 2 * b)]
  q := ![1 - t, t]
  N := fun _ _ => 1
  E := fun i j => if rsA i < rsD j then 1 else 0
  p_pos := by intro i; fin_cases i <;> simp <;> positivity
  q_pos := by intro j; fin_cases j <;> simp [ht0, ht1]
  E_nonneg := by intro i j; split_ifs <;> norm_num
  E_le := by intro i j; split_ifs <;> norm_num
  mass_pos := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have : 0 < 1 - t := by linarith
    positivity

section game

variable {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)

theorem rsGame_indep : (rsGame b t hb ht0 ht1).IndepNoTies :=
  ⟨rsA, rsD, fun i j => by
    refine ⟨?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [rsA, rsD]⟩

theorem rsGame_n (x : Fin 2 → ℝ) (j : Fin 2) : (rsGame b t hb ht0 ht1).n x j = x 0 + x 1 := by
  simp [River.n, rsGame, Fin.sum_univ_two]

theorem rsGame_e0 (x : Fin 2 → ℝ) : (rsGame b t hb ht0 ht1).e x 0 = x 0 := by
  simp [River.e, rsGame, Fin.sum_univ_two, rsA, rsD]

theorem rsGame_e1 (x : Fin 2 → ℝ) : (rsGame b t hb ht0 ht1).e x 1 = x 0 + x 1 := by
  simp [River.e, rsGame, Fin.sum_univ_two, rsA, rsD]
  norm_num

theorem rsGame_mass : (rsGame b t hb ht0 ht1).mass = 1 := by
  simp only [River.mass, rsGame, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  field_simp
  ring

theorem rsGame_q0 : (rsGame b t hb ht0 ht1).q 0 = 1 - t := rfl
theorem rsGame_q1 : (rsGame b t hb ht0 ht1).q 1 = t := rfl
theorem rsGame_p0 : (rsGame b t hb ht0 ht1).p 0 = b / (1 + 2 * b) := rfl
theorem rsGame_p1 : (rsGame b t hb ht0 ht1).p 1 = (1 + b) / (1 + 2 * b) := rfl

theorem rsGame_check (y : Fin 2 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (rsGame b t hb ht0 ht1).bet 0 y = (1 - t) * y 1 := by
  simp only [River.bet, Fin.sum_univ_two, rsGame_n, rsGame_e0, rsGame_e1, rsGame_q0, rsGame_q1]
  have h0 := hy 0
  have h1 := hy 1
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  ring

end game

/-- The gain per unit of the strong hand of a size `s`. -/
def rsGamma (B t s : ℝ) : ℝ := s / (1 + s) - t * (s + B * (1 + 4 * s)) / (1 + B + s)

/-- One option `m` of the middle hand (fold or call). If the raise to `B` is open, the callers `cs` of the strong hand
and `cw` of the weak hand decide the raise payoffs; multiplied by `D = 1+s+B`. -/
theorem rs_hand {s B t n xs cw cs m Pm Pt : ℝ} (hs : 0 ≤ s) (hsB : s ≤ B) (ht0 : 0 ≤ t)
    (htD : t * (1 + 2 * B) ≤ 1 + s + B) (hcw : 0 ≤ cw)
    (hPm : Pm ≤ m) (hPt : Pt ≤ -s * n)
    (hR : s < B → Pm ≤ -s * n + (1 + s + B) * cs - (B - s) * cw ∧ Pt ≤ -s * n - (B - s) * (cw + cs)) :
    ((1 - t) * Pm + t * Pt - (1 - t) * xs) * (1 + s + B) ≤
      (1 - t) * (m - xs) * (1 + s + B) - t * (s * n * (1 + s + B) + (B - s) * (m + s * n)) := by
  have hD : 0 < 1 + s + B := by linarith
  have hBs : 0 ≤ B - s := by linarith
  rcases hsB.lt_or_eq with hlt | heq
  · obtain ⟨hRm, hRt⟩ := hR hlt
    set Rm := -s * n + (1 + s + B) * cs - (B - s) * cw
    have hcsD : (1 + s + B) * cs = Rm + s * n + (B - s) * cw := by simp only [Rm]; ring
    rcases le_total m Rm with h | h
    · -- OOP does not raise profitably
      have h1 : m + s * n ≤ (1 + s + B) * (cw + cs) := by nlinarith
      have h2 : t * Pt * (1 + s + B) ≤ t * (-s * n - (B - s) * (cw + cs)) * (1 + s + B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRt ht0) hD.le
      have h3 : t * (B - s) * (m + s * n) ≤ t * (B - s) * ((1 + s + B) * (cw + cs)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0 hBs)
      have h4 : (1 - t) * Pm * (1 + s + B) ≤ (1 - t) * m * (1 + s + B) := by
        have : 0 ≤ 1 - t := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPm this) hD.le
      nlinarith
    · -- OOP raises
      have h1 : Rm + s * n ≤ (1 + s + B) * (cw + cs) := by nlinarith
      have h2 : t * Pt * (1 + s + B) ≤ t * (-s * n - (B - s) * (cw + cs)) * (1 + s + B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRt ht0) hD.le
      have h3 : t * (B - s) * (Rm + s * n) ≤ t * (B - s) * ((1 + s + B) * (cw + cs)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0 hBs)
      have hco : 0 ≤ 1 + s + B - t * (1 + 2 * B) := by linarith
      have h4 : (1 - t) * Pm * (1 + s + B) ≤ (1 - t) * Rm * (1 + s + B) := by
        have : 0 ≤ 1 - t := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRm this) hD.le
      have h5 : Rm * (1 + s + B - t * (1 + 2 * B)) ≤ m * (1 + s + B - t * (1 + 2 * B)) :=
        mul_le_mul_of_nonneg_right h hco
      nlinarith
  · subst heq
    have h4 : (1 - t) * Pm * (1 + s + s) ≤ (1 - t) * m * (1 + s + s) := by
      have : 0 ≤ 1 - t := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPm this) hD.le
    have h2 : t * Pt * (1 + s + s) ≤ t * (-s * n) * (1 + s + s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPt ht0) hD.le
    nlinarith

/-- The gain of a size `s` over checking is at most `Γ` per unit of the strong hand, for any `Γ ≥ max 0 (Γ(s))`. -/
theorem rs_gain {s B t xw xs cw cs Pm Pt Γ : ℝ} (hs : 0 ≤ s) (hsB : s ≤ B) (ht0 : 0 ≤ t)
    (htD : t * (1 + 2 * B) < 1 + s + B) (hxw : 0 ≤ xw) (hxs : 0 ≤ xs) (hcw : 0 ≤ cw) (hcs : 0 ≤ cs)
    (hΓ0 : 0 ≤ Γ) (hΓ : rsGamma B t s ≤ Γ)
    (hF : Pm ≤ xw + xs) (hC : Pm ≤ (1 + s) * xs - s * xw) (hPt : Pt ≤ -s * (xw + xs))
    (hR : s < B → Pm ≤ -s * (xw + xs) + (1 + s + B) * cs - (B - s) * cw ∧
      Pt ≤ -s * (xw + xs) - (B - s) * (cw + cs)) :
    (1 - t) * Pm + t * Pt - (1 - t) * xs ≤ Γ * xs := by
  have hD : 0 < 1 + s + B := by linarith
  have h1 := rs_hand (xs := xs) hs hsB ht0 htD.le hcw hF hPt hR
  have h2 := rs_hand (xs := xs) hs hsB ht0 htD.le hcw hC hPt hR
  set g := (1 - t) * Pm + t * Pt - (1 - t) * xs
  set D := 1 + s + B
  set a1 := (1 - t) * D - t * (s * D + (B - s) * (1 + s))
  set a2 := -s * D
  set b1 := -t * (s * D + (B - s) * (1 + s))
  set b2 := (1 - t) * s * D - t * (s * D + (B - s) * (1 + 2 * s))
  have e1 : (1 - t) * (xw + xs - xs) * D - t * (s * (xw + xs) * D + (B - s) * (xw + xs + s * (xw + xs))) =
      a1 * xw + b1 * xs := by simp only [a1, b1]; ring
  have e2 : (1 - t) * ((1 + s) * xs - s * xw - xs) * D -
      t * (s * (xw + xs) * D + (B - s) * ((1 + s) * xs - s * xw + s * (xw + xs))) = a2 * xw + b2 * xs := by
    simp only [a2, b2]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hb1 : b1 ≤ 0 := by
    simp only [b1]
    have : 0 ≤ s * D + (B - s) * (1 + s) := by
      apply add_nonneg (mul_nonneg hs hD.le) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hdiff : a1 - a2 = (1 + s) * (D - t * (1 + 2 * B)) := by simp only [a1, a2, D]; ring
  have hdpos : 0 < a1 - a2 := by rw [hdiff]; exact mul_pos (by linarith) (by linarith)
  have hgam : -a2 * b1 + a1 * b2 = rsGamma B t s * D * (a1 - a2) := by
    have hD' : 1 + s + B ≠ 0 := hD.ne'
    have h1s : 1 + s ≠ 0 := by linarith
    have hmul : rsGamma B t s * ((1 + s) * (1 + s + B)) =
        s * (1 + s + B) - t * (1 + s) * (s + B * (1 + 4 * s)) := by
      have : 1 + B + s ≠ 0 := by linarith
      unfold rsGamma; field_simp; ring
    rw [hdiff]; simp only [a1, a2, b1, b2, D]
    linear_combination (-(1 + s + B - t * (1 + 2 * B))) * hmul
  rcases le_or_gt a1 0 with ha1 | ha1
  · have : g * D ≤ 0 := by nlinarith
    have hg : g ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    nlinarith
  · have ha2 : 0 ≤ -a2 := by simp only [a2]; nlinarith
    have k1 := mul_le_mul_of_nonneg_left h1 ha2
    have k2 := mul_le_mul_of_nonneg_left h2 ha1.le
    have k3 : g * D * (a1 - a2) ≤ rsGamma B t s * D * (a1 - a2) * xs := by
      have : g * D * (a1 - a2) = -a2 * (g * D) + a1 * (g * D) := by ring
      rw [this, ← hgam]
      nlinarith
    have k4 : rsGamma B t s * D * (a1 - a2) * xs ≤ Γ * D * (a1 - a2) * xs := by
      apply mul_le_mul_of_nonneg_right _ hxs
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓ hD.le) hdpos.le
    have k5 : g * (D * (a1 - a2)) ≤ (Γ * xs) * (D * (a1 - a2)) := by nlinarith
    exact le_of_mul_le_mul_right k5 (mul_pos hD hdpos)

/-- Against a size `s` of the menu, OOP raising all-in when it can. -/
theorem rs_betR {b t : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1) {A : Set ℝ} {B s Γ : ℝ}
    (hA : A ⊆ Set.Ioc 0 B) (hBA : B ∈ A) (hs : 0 < s) (hsB : s ≤ B) (htD : t * (1 + 2 * B) < 1 + s + B)
    (hΓ0 : 0 ≤ Γ) (hΓ : rsGamma B t s ≤ Γ) (y : Fin 2 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    (rsGame b t hb ht0 ht1).betR (common A s) s y ≤ (1 - t + Γ) * y 1 := by
  set G := rsGame b t hb ht0 ht1
  have hBR : BoundedRaises (common A s) s :=
    ⟨hs.le, fun r hr => hr.2.le, ⟨B, fun r hr => (hA hr.1).2⟩⟩
  apply G.betR_le_of_forall hy
  intro c hc
  rw [Fin.sum_univ_two, rsGame_q0, rsGame_q1]
  have hb0 := G.responses_bdd hBR hy hc 0
  have hb1 := G.responses_bdd hBR hy hc 1
  have hF := G.raisePay_le_fold hb0
  have hC := G.raisePay_le_call hb0
  have hT := G.raisePay_le_call hb1
  rw [rsGame_n] at hF hC hT
  rw [rsGame_e0] at hC
  rw [rsGame_e1] at hT
  have key := rs_gain (Pm := G.raisePay (common A s) s y c 0) (Pt := G.raisePay (common A s) s y c 1)
    (cw := c B 0) (cs := c B 1) hs.le hsB ht0.le htD (hy 0) (hy 1) (hc B 0).1 (hc B 1).1 hΓ0 hΓ hF
    (by linarith) (by linarith) (fun hlt => by
      have hBc : B ∈ common A s := ⟨hBA, hlt⟩
      have h0 := G.raisePay_le_raise hb0 hBc
      have h1 := G.raisePay_le_raise hb1 hBc
      rw [rsGame_n, rsGame_n, rsGame_e0] at h0
      rw [rsGame_n, rsGame_n, rsGame_e1] at h1
      constructor <;> linarith)
  linarith

/-- The balanced bet `b` gains `Γ(b)`, whatever raises up to `B` OOP may make. -/
theorem rs_lower {b t B : ℝ} (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1) (hbB : b < B) {R : Set ℝ}
    (hR : ∀ r ∈ R, b < r ∧ r ≤ B) (hRb : BoundedRaises R b) :
    1 - t + t * (-b - (B - b) * (1 + b) / (1 + B + b)) ≤
      (rsGame b t hb ht0 ht1).betR R b (rsGame b t hb ht0 ht1).p := by
  classical
  set G := rsGame b t hb ht0 ht1
  have hp : ∀ i, 0 ≤ G.p i := fun i => (G.p_pos i).le
  set g : ℝ → ℝ := fun r => (1 + b) / (1 + b + r) with hg
  let c : ℝ → Fin 2 → ℝ := fun r i => if b ≤ r ∧ i = 1 then g r else 0
  have hc : c ∈ callers G.p := by
    intro r i
    by_cases h : b ≤ r ∧ i = 1
    · obtain ⟨hr, rfl⟩ := h
      simp only [c, hr, and_self, ite_true]
      refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
      rw [rsGame_p1]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · simp only [c, h, ite_false]; exact ⟨le_rfl, hp i⟩
  have hpay := G.le_betR hRb hp hc
  have hp01 : G.p 0 + G.p 1 = 1 := by
    rw [rsGame_p0, rsGame_p1]; field_simp; ring
  set T := -b - (B - b) * (1 + b) / (1 + B + b) with hT
  have hT0 : 0 ≤ (B - b) * (1 + b) / (1 + B + b) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hcn : ∀ r, b < r → ∀ j, G.n (c r) j = g r := by
    intro r hr j; rw [rsGame_n]; simp [c, hr.le]
  have hce0 : ∀ r, G.e (c r) 0 = 0 := by intro r; rw [rsGame_e0]; simp [c]
  have hce1 : ∀ r, b < r → G.e (c r) 1 = g r := by
    intro r hr; rw [rsGame_e1]; simp [c, hr.le]
  have hj0 : 1 ≤ G.raisePay R b G.p c 0 := by
    apply G.le_raisePay
    · rw [rsGame_n, hp01]
    · rw [rsGame_n, hp01, rsGame_e0, rsGame_p0]; field_simp; ring_nf; rfl
    · intro r hr
      have hbr := (hR r hr).1
      rw [rsGame_n, hp01, hcn r hbr, hce0]
      simp only [hg]
      rw [mul_div_cancel₀ _ (by linarith : (1 + b + r) ≠ 0)]
      linarith
  have hj1 : T ≤ G.raisePay R b G.p c 1 := by
    apply G.le_raisePay
    · rw [rsGame_n, hp01]; linarith [hT, hT0]
    · rw [rsGame_n, hp01, rsGame_e1, hp01]; linarith [hT, hT0]
    · intro r hr
      have hbr := (hR r hr).1
      have hrB := (hR r hr).2
      rw [rsGame_n, hp01, hcn r hbr, hce1 r hbr, hg, hT]
      have key : (r - b) * ((1 + b) / (1 + b + r)) ≤ (B - b) * (1 + b) / (1 + B + b) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hrB (by positivity : (0 : ℝ) ≤ (1 + b) * (1 + 2 * b))]
      nlinarith
  rw [Fin.sum_univ_two, rsGame_q0, rsGame_q1] at hpay
  have hlow := add_le_add (mul_le_mul_of_nonneg_left hj0 (by linarith : (0 : ℝ) ≤ 1 - t))
    (mul_le_mul_of_nonneg_left hj1 ht0.le)
  linarith

/-- Part 1 of Proposition 10. -/
theorem raiseSharp_game {B : ℝ} {S : Finset ℝ} {A : Set ℝ} (hS : Menu B S) (hA : A ⊆ Set.Ioc 0 B)
    (hBA : B ∈ A) {l u : ℝ} (hg : IsGap S l u)
    (hcond : (B + (1 + 4 * B) * l) * (1 + B + u) ≤ (1 + 2 * B) ^ 2 * l * (1 + u)) :
    ∃ G : River (Fin 2) (Fin 2), G.IndepNoTies ∧ raiseBound B l u ≤ G.lossR (common A) B S := by
  classical
  obtain ⟨hl, hu, hlu, hgap⟩ := hg
  have hB : 0 < B := (hS.2 B hS.1).1
  have hS0 : (0 : ℝ) ∉ S := fun h => lt_irrefl 0 (hS.2 0 h).1
  have hl0 : 0 ≤ l := by
    rcases Finset.mem_insert.mp hl with h | h
    · exact h.symm.le
    · exact (hS.2 l h).1.le
  have huS : u ∈ S := (Finset.mem_insert.mp hu).resolve_left (by linarith)
  have huB : u ≤ B := (hS.2 u huS).2
  obtain ⟨b, ⟨hlb, hbu⟩, hrho⟩ := exists_raiseRho_eq hB hl0 hlu
  have hb : 0 < b := lt_of_le_of_lt hl0 hlb
  have hbB : b < B := lt_of_lt_of_le hbu huB
  set t := (1 + B + l) * (1 + B + u) / ((1 + 2 * B) ^ 2 * (1 + l) * (1 + u)) with htdef
  have hden : 0 < (1 + 2 * B) ^ 2 * (1 + l) * (1 + u) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have ht0 : 0 < t := div_pos (mul_pos (by linarith) (by linarith)) hden
  have htB : t * (1 + 2 * B) < 1 + B := by
    rw [htdef, div_mul_eq_mul_div, div_lt_iff₀ hden]
    have h1 : 1 + B + l ≤ (1 + B) * (1 + l) := by nlinarith
    have h2 : 1 + B + u ≤ (1 + B) * (1 + u) := by nlinarith
    have h3 : (1 + B + l) * (1 + B + u) ≤ (1 + B) * (1 + l) * ((1 + B) * (1 + u)) :=
      mul_le_mul h1 h2 (by linarith) (by positivity)
    have h4 : 0 < B * (1 + B) * (1 + l) * (1 + u) :=
      mul_pos (mul_pos (mul_pos hB (by linarith)) (by linarith)) (by linarith)
    nlinarith
  have ht1 : t < 1 := by nlinarith
  set Γ := rsGamma B t l with hΓdef
  have hΓl : Γ = B * (4 * B * l * u - B - l - u - 1) / ((1 + 2 * B) ^ 2 * (1 + l) * (1 + u)) := by
    rw [hΓdef, rsGamma, htdef]
    have : 1 + B + l ≠ 0 := by linarith
    have : 1 + l ≠ 0 := by linarith
    have : 1 + u ≠ 0 := by linarith
    have : 1 + 2 * B ≠ 0 := by linarith
    field_simp
    ring
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓl]
    apply div_nonneg _ hden.le
    have : (1 + 2 * B) ^ 2 * l * (1 + u) - (B + (1 + 4 * B) * l) * (1 + B + u) =
      B * (4 * B * l * u - B - l - u - 1) := by ring
    linarith
  have hΓs : ∀ s ∈ S, rsGamma B t s ≤ Γ := by
    intro s hs
    have hs0 := (hS.2 s hs).1
    have hdiff : Γ - rsGamma B t s = B * ((s - l) * (s - u)) / ((1 + l) * (1 + s) * (1 + u) * (1 + B + s)) := by
      rw [hΓdef, rsGamma, rsGamma, htdef]
      have : 1 + B + l ≠ 0 := by linarith
      have : 1 + B + s ≠ 0 := by linarith
      have : 1 + l ≠ 0 := by linarith
      have : 1 + s ≠ 0 := by linarith
      have : 1 + u ≠ 0 := by linarith
      have : 1 + 2 * B ≠ 0 := by linarith
      field_simp
      ring
    have hnum : 0 ≤ (s - l) * (s - u) := by
      rcases hgap s (Finset.mem_insert_of_mem hs) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ B * ((s - l) * (s - u)) / ((1 + l) * (1 + s) * (1 + u) * (1 + B + s)) :=
      div_nonneg (mul_nonneg hB.le hnum)
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
    linarith
  set G := rsGame b t hb ht0 ht1 with hGdef
  have hm : G.mass = 1 := rsGame_mass hb ht0 ht1
  have hRall : ∀ s, 0 < s → s ≤ B → BoundedRaises (common A s) s := fun s hs _ =>
    ⟨hs.le, fun r hr => hr.2.le, ⟨B, fun r hr => (hA hr.1).2⟩⟩
  refine ⟨G, rsGame_indep hb ht0 ht1, ?_⟩
  -- the menu `S`
  have hup : G.valueR (common A) S ≤ (1 - t + Γ) * ((1 + b) / (1 + 2 * b)) := by
    apply G.valueR_le_of_forall
    intro x hx
    rw [hm, mul_one, rsGame_check hb ht0 ht1 _ (hx.1 0)]
    have hsum := hx.2 1
    rw [Finset.sum_insert hS0] at hsum
    have h1 : ∑ s ∈ S, G.betR (common A s) s (x s) ≤ ∑ s ∈ S, (1 - t + Γ) * x s 1 :=
      Finset.sum_le_sum fun s hs => rs_betR hb ht0 ht1 hA hBA (hS.2 s hs).1 (hS.2 s hs).2
        (by linarith [(hS.2 s hs).1]) hΓ0 (hΓs s hs) (x s) (hx.1 s)
    rw [← Finset.mul_sum] at h1
    have h2 : (1 - t) * x 0 1 ≤ (1 - t + Γ) * x 0 1 := by nlinarith [hx.1 0 1]
    rw [show (1 + b) / (1 + 2 * b) = G.p 1 from rfl, ← hsum]
    linarith
  -- the bet `b`
  have hlow : 1 - t + t * (-b - (B - b) * (1 + b) / (1 + B + b)) ≤ G.valueAllR (common A) B := by
    have hb0 : b ≠ 0 := hb.ne'
    have hx : (fun s : ℝ => if s = b then G.p else 0) ∈ G.plans {b} := by
      refine ⟨fun s i => by dsimp only; split_ifs <;> simp [(G.p_pos i).le], fun i => ?_⟩
      rw [Finset.sum_insert (by simpa using hb0.symm), Finset.sum_singleton]
      simp [hb0.symm]
    have hv := G.le_valueR (R := common A) (by simpa using hb0.symm) (by
      intro s hs; rw [Finset.mem_singleton.mp hs]; exact hRall b hb hbB.le) hx
    simp only [Finset.sum_singleton, ite_true, hm, div_one] at hv
    have hz : G.bet 0 0 = 0 := by
      rw [show (0 : Fin 2 → ℝ) = fun _ => 0 from rfl, rsGame_check hb ht0 ht1 _ (fun _ => le_rfl)]; ring
    rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hb0), hz, zero_add] at hv
    have hl1 := rs_lower hb ht0 ht1 hbB (R := common A b) (fun r hr => ⟨hr.2, (hA hr.1).2⟩)
      (hRall b hb hbB.le)
    have hl2 := G.valueR_le_valueAllR hRall (S := {b}) (by simp [hb, hbB.le])
    linarith
  -- the loss
  have hid : 1 - t + t * (-b - (B - b) * (1 + b) / (1 + B + b)) - (1 - t + Γ) * ((1 + b) / (1 + 2 * b)) =
      raiseRho B l b u := by
    rw [hΓdef, rsGamma, htdef, raiseRho]
    have : 1 + B + l ≠ 0 := by linarith
    have : 1 + B + b ≠ 0 := by linarith
    have : 1 + l ≠ 0 := by linarith
    have : 1 + u ≠ 0 := by linarith
    have : 1 + 2 * B ≠ 0 := by linarith
    have : 1 + 2 * b ≠ 0 := by linarith
    field_simp
    ring
  rw [River.lossR, ← hrho, ← hid]
  linarith

/-- Proposition 10. -/
theorem raiseSharp : Statements.RaiseSharp :=
  ⟨fun _B _S _A hS hA hBA _ _l _u hg hcond => raiseSharp_game hS hA hBA hg hcond,
    fun _B _l _u hB hl hlu _ => raiseSharp_condition hB hl hlu⟩

end

end BetSizing
