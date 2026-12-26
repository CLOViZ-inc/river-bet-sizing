import BetSizing.RaiseMain
import BetSizing.SmallBets
import BetSizing.SmallBetsGame

/-! # Theorem 11 (2): a size below `s*` adds nothing to a menu that contains `s*`

For `b ≤ 1/(2B-1)` this is `smallBets_replace`. For `1/(2B-1) < b < s*` the bet `b` is replaced through `Bridge` by
the sizes `T = {s*, B}`, with `β = 0` and the explicit weights `w0`, `wS`, `wB`. The strongest value hands go to `B`,
the next ones to `s*`, and the rest is checked. The inequality of `Bridge` is checked in three zones of `y`:
`zone1_eq` with `line_mono`, `zone2` (a rational function, nonnegative by `qt_nonneg`), and `line_le_one`.

`smallBets_of` puts the four conjuncts of `Statements.SmallBets` together.
-/

namespace BetSizing

open scoped BigOperators
open Set River Split

noncomputable section
set_option maxHeartbeats 4000000

namespace SmallStar

/-- `Φ = (1+B)³ - (4B²+B-1) b (1+b) ≥ 0` for `2Bb < 1+B`. -/
theorem phi_nonneg {B b : ℝ} (hB : 1 < B) (hb : 0 < b) (ht : 2 * B * b < 1 + B) :
    0 ≤ (1 + B) ^ 3 - (4 * B ^ 2 + B - 1) * b * (1 + b) := by
  have hk : 2 * B * b * (2 * B + 2 * B * b) ≤ (1 + B) * (1 + 3 * B) := by
    have h0 : 0 ≤ 2 * B * b := by positivity
    nlinarith
  have e : 4 * B ^ 2 * ((1 + B) ^ 3 - (4 * B ^ 2 + B - 1) * b * (1 + b)) =
      4 * B ^ 2 * (1 + B) ^ 3 - (4 * B ^ 2 + B - 1) * (2 * B * b * (2 * B + 2 * B * b)) := by ring
  have e2 : 4 * B ^ 2 * (1 + B) ^ 3 - (4 * B ^ 2 + B - 1) * ((1 + B) * (1 + 3 * B)) =
      (1 + B) * (B - 1) ^ 2 * (2 * B + 1) ^ 2 := by ring
  have h4 : 0 < 4 * B ^ 2 + B - 1 := by nlinarith
  have : 0 ≤ 4 * B ^ 2 * ((1 + B) ^ 3 - (4 * B ^ 2 + B - 1) * b * (1 + b)) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hk h4.le
    have : 0 ≤ (1 + B) * (B - 1) ^ 2 * (2 * B + 1) ^ 2 := by positivity
    linarith
  have hB2 : 0 < 4 * B ^ 2 := by positivity
  exact (mul_nonneg_iff_of_pos_left hB2).mp this

theorem qt_nonneg {B b c : ℝ} (hB : 1 < B) (hb : 0 < b) (hbB : b < B) (ht : 2 * B * b < 1 + B)
    (hc : (1 + 2 * B) / B ≤ c) :
    0 ≤ B * (B + 1) * (1 + B - 2 * B * b) * c ^ 2 +
      (6*B^3*b + B^3 - 10*B^2*b^2 - 5*B^2*b + B*b + 2*B + 2*b^2 + 2*b + 1) * c +
      (-(B - b) * (B - 1) * (2 * B + 1) * (2 * b + 1)) := by
  set D := (1 + 2 * B) / B with hD
  set a2 := B * (B + 1) * (1 + B - 2 * B * b)
  set a1 := 6*B^3*b + B^3 - 10*B^2*b^2 - 5*B^2*b + B*b + 2*B + 2*b^2 + 2*b + 1
  set a0 := -(B - b) * (B - 1) * (2 * B + 1) * (2 * b + 1)
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by positivity
  have hΦ := phi_nonneg hB hb ht
  have hqD : B * (a2 * D ^ 2 + a1 * D + a0) =
      2 * (2 * B + 1) * ((1 + B) ^ 3 - (4 * B ^ 2 + B - 1) * b * (1 + b)) := by
    rw [hD]; field_simp; ring
  have hqD0 : 0 ≤ a2 * D ^ 2 + a1 * D + a0 := by
    have : 0 ≤ B * (a2 * D ^ 2 + a1 * D + a0) := by rw [hqD]; positivity
    exact (mul_nonneg_iff_of_pos_left hB0).mp this
  have ha0 : a0 < 0 := by
    have : 0 < (B - b) * (B - 1) * (2 * B + 1) * (2 * b + 1) := by
      apply mul_pos; apply mul_pos; apply mul_pos <;> linarith
      all_goals linarith
    linarith
  have ha2 : 0 < a2 := by
    have : 0 < 1 + B - 2 * B * b := by linarith
    positivity
  have hlin : 0 ≤ a2 * D + a1 := by
    have e : D * (a2 * D + a1) = (a2 * D ^ 2 + a1 * D + a0) - a0 := by ring
    have : 0 ≤ D * (a2 * D + a1) := by rw [e]; linarith
    nlinarith
  have e : a2 * c ^ 2 + a1 * c + a0 =
      (a2 * D ^ 2 + a1 * D + a0) + (c - D) * ((a2 * D + a1) + a2 * c) := by ring
  rw [e]
  have hcD : 0 ≤ c - D := by linarith
  have : 0 ≤ a2 * c := mul_nonneg ha2.le (by linarith)
  nlinarith

def w0 (B b : ℝ) : ℝ := (B - b) * (1 + B - 2 * B * b) / ((B - 1) * (1 + b) * (1 + B + b))
def wS (B b : ℝ) : ℝ :=
  (B - b) * (1 + B) * (1 + 3 * B) * ((2 * B - 1) * b - 1) / ((B - 1) ^ 2 * (1 + 2 * B) * (1 + b) * (1 + B + b))
def wB (B b : ℝ) : ℝ :=
  (1 + B) * (1 + B - 2 * B * b) ^ 2 / ((B - 1) ^ 2 * (1 + 2 * B) * (1 + b) * (1 + B + b))

section
variable {B b : ℝ} (hB : 1 < B) (hb : 0 < b)
include hB hb

theorem w_sum : w0 B b + wS B b + wB B b = 1 := by
  unfold w0 wS wB
  have : B - 1 ≠ 0 := by linarith
  have : 1 + 2 * B ≠ 0 := by linarith
  have : 1 + b ≠ 0 := by linarith
  have : 1 + B + b ≠ 0 := by linarith
  field_simp
  ring

theorem w_mean : wS B b * ((1 + B) / (2 * B) / (1 + (1 + B) / (2 * B))) + wB B b * (B / (1 + B)) = b / (1 + b) := by
  unfold wS wB
  have : B - 1 ≠ 0 := by linarith
  have : B ≠ 0 := by linarith
  have : 1 + 3 * B ≠ 0 := by linarith
  have : 1 + 2 * B ≠ 0 := by linarith
  have : 1 + B ≠ 0 := by linarith
  have : 1 + b ≠ 0 := by linarith
  have : 1 + B + b ≠ 0 := by linarith
  field_simp
  ring

theorem zone1_eq : w0 B b + wS B b * ((1 + 2 * B) * ((1 + 2 * ((1 + B) / (2 * B))) / (1 + (1 + B) / (2 * B) + B)))
    + wB B b * (1 + 2 * B) = (1 + 2 * B) * ((1 + 2 * b) / (1 + b + B)) := by
  unfold w0 wS wB
  have : B - 1 ≠ 0 := by linarith
  have : B ≠ 0 := by linarith
  have : 1 + 3 * B ≠ 0 := by linarith
  have : 1 + 2 * B ≠ 0 := by linarith
  have : 1 + b ≠ 0 := by linarith
  have : 1 + B + b ≠ 0 := by linarith
  have : 1 + b + B ≠ 0 := by linarith
  have : 1 + 4 * B + 2 * B ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

theorem zone2 (hbB : b < B) (ht : 2 * B * b < 1 + B) (hbc : 1 < (2 * B - 1) * b) {r : ℝ}
    (hr1 : (1 + B) / (2 * B) ≤ r) (hr2 : r ≤ B) :
    w0 B b + wS B b * ((1 + 2 * r) * ((1 + 2 * ((1 + B) / (2 * B))) / (1 + (1 + B) / (2 * B) + r)))
      + wB B b * (1 + 2 * r) ≤ (1 + 2 * r) * ((1 + 2 * b) / (1 + b + r)) := by
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  have hc : (1 + 2 * B) / B ≤ 1 + 2 * r := by
    rw [div_le_iff₀ hB0]
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * B)).mp hr1
    nlinarith
  have hq := qt_nonneg hB hb hbB ht hc
  have key : (1 + 2 * r) * ((1 + 2 * b) / (1 + b + r)) - (w0 B b +
      wS B b * ((1 + 2 * r) * ((1 + 2 * ((1 + B) / (2 * B))) / (1 + (1 + B) / (2 * B) + r)))
      + wB B b * (1 + 2 * r)) =
      (2 * (B - r)) * (1 + B - 2 * B * b) * (B * (B + 1) * (1 + B - 2 * B * b) * (1 + 2 * r) ^ 2 +
      (6*B^3*b + B^3 - 10*B^2*b^2 - 5*B^2*b + B*b + 2*B + 2*b^2 + 2*b + 1) * (1 + 2 * r) +
      (-(B - b) * (B - 1) * (2 * B + 1) * (2 * b + 1))) /
      ((B * (B - 1) ^ 2 * (2 * B + 1) * (b + 1) * (B + b + 1)) * ((1 + 2 * r) + (1 + 2 * b)) *
        ((1 + 2 * r) + (1 + 2 * B) / B)) := by
    unfold w0 wS wB
    have : B - 1 ≠ 0 := by linarith
    have : B ≠ 0 := by linarith
    have : 1 + 2 * B ≠ 0 := by linarith
    have : 2 * B + 1 ≠ 0 := by linarith
    have : 1 + b ≠ 0 := by linarith
    have : b + 1 ≠ 0 := by linarith
    have : 1 + B + b ≠ 0 := by linarith
    have : B + b + 1 ≠ 0 := by linarith
    have : 1 + b + r ≠ 0 := by linarith
    have : 1 + 2 * r + (1 + 2 * b) ≠ 0 := by linarith
    have : 2 * B * (1 + 2 * r) + 2 * (1 + 2 * B) ≠ 0 := by nlinarith
    have : B * (1 + 2 * r) + (1 + 2 * B) ≠ 0 := by nlinarith
    have : 2 * B + (1 + B) + 2 * B * r ≠ 0 := by nlinarith
    field_simp
    ring
  have : 0 ≤ (2 * (B - r)) * (1 + B - 2 * B * b) * (B * (B + 1) * (1 + B - 2 * B * b) * (1 + 2 * r) ^ 2 +
      (6*B^3*b + B^3 - 10*B^2*b^2 - 5*B^2*b + B*b + 2*B + 2*b^2 + 2*b + 1) * (1 + 2 * r) +
      (-(B - b) * (B - 1) * (2 * B + 1) * (2 * b + 1))) /
      ((B * (B - 1) ^ 2 * (2 * B + 1) * (b + 1) * (B + b + 1)) * ((1 + 2 * r) + (1 + 2 * b)) *
        ((1 + 2 * r) + (1 + 2 * B) / B)) := by
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) hq
    · have : 0 < B - 1 := by linarith
      positivity
  linarith
end

/-- `L(r) = (1+2r)(1+2s)/(1+s+r)` increases in `r`. -/
theorem line_mono {s r B : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hrB : r ≤ B) :
    (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r)) ≤ (1 + 2 * B) * ((1 + 2 * s) / (1 + s + B)) := by
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
  have : 0 ≤ (B - r) * (1 + 2 * s) * (1 + 2 * s) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith

/-- `L(r) ≤ 1 + 2r` for `r ≥ s`. -/
theorem line_le_one {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - 1) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  rw [sub_nonpos, div_le_one (by linarith)]
  linarith

end SmallStar

open SmallStar

/-- Theorem 11 (2), the third conjunct of `Statements.SmallBets`, for the given `B` and `R`. -/
theorem smallBets_star (h2 : Bridge) {B : ℝ} {R : ℝ → Set ℝ} (hR : RaiseRule R)
    (hRB : ∀ s, 0 < s → s < B → B ∈ R s) (hRle : ∀ s, 0 < s → ∀ r ∈ R s, r ≤ B) :
    ∀ b, 0 < b → 1 < B → b < sStar B → sStar B ∈ R b → R (sStar B) ⊆ R b →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ), G.IndepNoTies →
        ∀ S, Menu B S → sStar B ∈ S → G.valueR R (insert b S) = G.valueR R S := by
  classical
  intro b hb hB1 hbs hsR hRsub ι κ _ _ G hG S hS hsS
  have hB0 : 0 < B := by linarith
  have hsB : sStar B < B := by
    unfold sStar
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hbB : b < B := hbs.trans hsB
  rcases le_or_gt b (1 / (2 * B - 1)) with hcb | hcb
  · exact smallBets_replace hR hRB hRle hb hbB (Or.inr hcb) G hG S hS
  set s := sStar B with hsdef
  have hs : s = (1 + B) / (2 * B) := rfl
  have hs0 : 0 < s := by rw [hs]; positivity
  have hbc : 1 < (2 * B - 1) * b := by
    rwa [div_lt_iff₀ (by linarith), mul_comm] at hcb
  have ht : 2 * B * b < 1 + B := by
    have := hbs; rw [hs, lt_div_iff₀ (by linarith)] at this; linarith
  have hS0 : (0 : ℝ) ∉ S := fun h => (lt_irrefl 0 (hS.2 0 h).1)
  have hRS : ∀ t ∈ S, BoundedRaises (R t) t := fun t ht => boundedRaises_of_rule hR (hS.2 t ht).1
  have hRF : ∀ t ∈ insert b S, BoundedRaises (R t) t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact boundedRaises_of_rule hR hb
    · exact hRS t ht
  have hF0 : (0 : ℝ) ∉ insert b S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hb.ne, hS0⟩
  have hRBe : R B = ∅ := by
    ext r; simp only [Set.mem_empty_iff_false, iff_false]
    intro hr; exact absurd (hRle B hB0 r hr) (not_le.mpr ((hR B hB0).1 r hr))
  -- the weights
  have hw0 : 0 ≤ w0 B b := by
    unfold w0
    apply div_nonneg (mul_nonneg (by linarith) (by linarith))
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hwS : 0 < wS B b := by
    unfold wS
    apply div_pos
    · apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    · have : 0 < B - 1 := by linarith
      positivity
  have hwB : 0 < wB B b := by
    unfold wB
    apply div_pos
    · have : 0 < 1 + B - 2 * B * b := by linarith
      positivity
    · have : 0 < B - 1 := by linarith
      positivity
  have hsum := w_sum hB1 hb
  have hsB' : s ≠ B := hsB.ne
  have hnot1 : (0 : ℝ) ∉ ({s, B} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs0.ne, hB0.ne⟩
  have hnot2 : s ∉ ({B} : Finset ℝ) := by simpa using hsB'
  let W : ℝ → ℝ := fun t => if t = 0 then w0 B b else if t = s then wS B b else wB B b
  let Y : ℝ → ℝ → ℝ := fun t y => if t = 0 then max (y - wB B b - wS B b) 0 else
    if t = s then min (max (y - wB B b) 0) (wS B b) else min y (wB B b)
  have hW0 : W 0 = w0 B b := by simp [W]
  have hWs : W s = wS B b := by simp [W, hs0.ne']
  have hWB : W B = wB B b := by simp [W, hB0.ne', hsB'.symm]
  have hY0 : Y 0 = fun y => max (y - wB B b - wS B b) 0 := by funext y; simp [Y]
  have hYs : Y s = fun y => min (max (y - wB B b) 0) (wS B b) := by funext y; simp [Y, hs0.ne']
  have hYB : Y B = fun y => min y (wB B b) := by funext y; simp [Y, hB0.ne', hsB'.symm]
  apply le_antisymm
  · have := G.valueR_le_of_replace_callers (δ := 0) hF0 hS0 hRF hRS le_rfl ?_
    · simpa using this
    intro b' hb' hb'S x hx c hc
    have hbb : b' = b := (Finset.mem_insert.mp hb').resolve_right hb'S
    subst hbb
    have hTS : ({s, B} : Finset ℝ) ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hsS
      · exact hS.1
    refine Assemble.bridge_step h2 G hG (T := {s, B}) hTS hS0 hRS (W := W) (Y := Y) (β := 0) hb
      (hR b' hb).1 (hR b' hb).2 ?_ le_rfl (by rw [hW0]; exact hw0) ?_ ?_ ?_ ?_ ?_ (by simp) hx hc
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ⟨hs0, (hR s hs0).1, (hR s hs0).2⟩
      · exact ⟨hB0, (hR _ hB0).1, (hR _ hB0).2⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rw [hWs]; exact hwS
      · rw [hWB]; exact hwB
    · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, hW0, hWs, hWB]
      linarith
    · rw [Finset.sum_insert hnot2, Finset.sum_singleton, hWs, hWB, add_zero, hs]
      exact w_mean hB1 hb
    · refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht y hy => ?_, fun y hy => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · rw [hY0]; exact fun y1 _ y2 _ h => max_le_max (by linarith) le_rfl
        · rw [hYs]; exact fun y1 _ y2 _ h => min_le_min (max_le_max (by linarith) le_rfl) le_rfl
        · rw [hYB]; exact fun y1 _ y2 _ h => min_le_min h le_rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · rw [hY0]; exact max_eq_right (by linarith)
        · rw [hYs]; simp only
          rw [max_eq_right (by linarith), min_eq_left hwS.le]
        · rw [hYB]; exact min_eq_left hwB.le
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · rw [hY0, hW0]; exact max_le (by linarith [hy.2]) hw0
        · rw [hYs, hWs]; exact min_le_right _ _
        · rw [hYB, hWB]; exact min_le_right _ _
      · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, hY0, hYs, hYB]
        simp only [max_def, min_def]
        split_ifs <;> linarith
    · intro y hy
      rw [Finset.sum_insert hnot2, Finset.sum_singleton, hW0, hY0, hWs, hYs, hWB, hYB, hRBe,
        Assemble.take_empty hB0.le]
      -- bounds on the raises
      have hRb : ∀ r ∈ R b', b' ≤ r ∧ r ≤ B := fun r hr => ⟨((hR b' hb).1 r hr).le, hRle b' hb r hr⟩
      have hRs : ∀ r ∈ insert s (R s), s ≤ r ∧ r ≤ B ∧ r ∈ insert b' (R b') := by
        intro r hr
        rcases hr with rfl | hr
        · exact ⟨le_rfl, hsB.le, Or.inr hsR⟩
        · exact ⟨((hR s hs0).1 r hr).le, hRle s hs0 r hr, Or.inr (hRsub hr)⟩
      set V := take (R b') b' y with hV
      set y0 := max (y - wB B b' - wS B b') 0
      set ys := min (max (y - wB B b') 0) (wS B b')
      set yB := min y (wB B b')
      have hline : ∀ r ∈ insert s (R s),
          wS B b' * ((1 + 2 * r) * ((1 + 2 * s) / (1 + s + r))) - (1 + 2 * r) * ys + (w0 B b' - y0) +
            (1 + 2 * B) * (wB B b' - yB) ≤ V := by
        intro r hr
        obtain ⟨hsr, hrB, hrb⟩ := hRs r hr
        have hr0 : 0 ≤ r := hs0.le.trans hsr
        have hVr := Assemble.le_take (v := y) hb.le hRb hrb
        rcases le_or_gt y (wB B b') with h1 | h1
        · have e0 : y0 = 0 := max_eq_right (by linarith)
          have es : ys = 0 := by
            show min (max (y - wB B b') 0) (wS B b') = 0
            rw [max_eq_right (by linarith), min_eq_left hwS.le]
          have eB : yB = y := min_eq_left h1
          rw [e0, es, eB]
          have hVB := Assemble.le_take (v := y) (r := B) hb.le hRb (Or.inr (hRB b' hb hbB))
          have hm := line_mono hs0.le hr0 hrB
          have hz := zone1_eq hB1 hb
          rw [← hs] at hz
          have e1 : (1 + 2 * B) * ((1 + 2 * b') / (1 + b' + B) - y) =
              (1 + 2 * B) * ((1 + 2 * b') / (1 + b' + B)) - (1 + 2 * B) * y := by ring
          rw [e1] at hVB
          nlinarith [mul_le_mul_of_nonneg_left hm hwS.le]
        rcases le_or_gt y (wB B b' + wS B b') with h2' | h2'
        · have e0 : y0 = 0 := max_eq_right (by linarith)
          have es : ys = y - wB B b' := by
            show min (max (y - wB B b') 0) (wS B b') = _
            rw [max_eq_left (by linarith), min_eq_left (by linarith)]
          have eB : yB = wB B b' := min_eq_right h1.le
          rw [e0, es, eB]
          have hz := zone2 hB1 hb hbB ht hbc (r := r) (by rw [← hs]; exact hsr) hrB
          rw [← hs] at hz
          have e1 : (1 + 2 * r) * ((1 + 2 * b') / (1 + b' + r) - y) =
              (1 + 2 * r) * ((1 + 2 * b') / (1 + b' + r)) - (1 + 2 * r) * y := by ring
          rw [e1] at hVr
          nlinarith
        · have e0 : y0 = y - wB B b' - wS B b' := max_eq_left (by linarith)
          have es : ys = wS B b' := by
            show min (max (y - wB B b') 0) (wS B b') = _
            rw [max_eq_left (by linarith), min_eq_right (by linarith)]
          have eB : yB = wB B b' := min_eq_right h1.le
          rw [e0, es, eB]
          have hVb := Assemble.le_take (v := y) (r := b') hb.le hRb (mem_insert b' _)
          have e1 : (1 + 2 * b') * ((1 + 2 * b') / (1 + b' + b') - y) = (1 + 2 * b') * (1 - y) := by
            have : (1 + 2 * b') / (1 + b' + b') = 1 := by
              rw [div_eq_one_iff_eq (by linarith)]; ring
            rw [this]
          rw [e1] at hVb
          have hl := line_le_one hs0.le hsr
          have hy1 := hy.2
          have : (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - 1) =
              (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r)) - (1 + 2 * r) := by ring
          rw [this] at hl
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hwS.le hl]
      have hT : take (R s) s (ys / wS B b') ≤
          (V - (w0 B b' - y0) - (1 + 2 * B) * (wB B b' - yB)) / wS B b' := by
        apply Assemble.take_le
        intro r hr
        rw [le_div_iff₀ hwS]
        have e : (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - ys / wS B b') * wS B b' =
            wS B b' * ((1 + 2 * r) * ((1 + 2 * s) / (1 + s + r))) - (1 + 2 * r) * ys := by
          field_simp
        rw [e]
        linarith [hline r hr]
      have := (le_div_iff₀ hwS).mp hT
      have e : wB B b' * ((1 + 2 * B) * (1 - yB / wB B b')) = (1 + 2 * B) * (wB B b' - yB) := by
        field_simp
      rw [e]
      linarith
  · exact G.valueR_mono_menu hS0 hF0 hRF (Finset.subset_insert b S)

/-- Theorem 11, from `Bridge`. -/
theorem smallBets_of (h2 : Bridge) : Statements.SmallBets := by
  intro B R hB hR hRB hRle
  refine ⟨?_, ?_, smallBets_star h2 hR hRB hRle, ?_⟩
  · intro b hb hbB hc ι κ _ _ G hG S hS
    exact smallBets_replace hR hRB hRle hb hbB hc G hG S hS
  · intro hB1 ι κ _ _ G hG
    exact smallBets_pot hB hB1 hR hRB hRle G hG
  · intro b hB2 hbc hbB
    exact smallBets_game hR hRle hB2 hbc hbB

end

end BetSizing
