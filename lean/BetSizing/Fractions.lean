import BetSizing.RaiserMenu
import BetSizing.RaiseCore

/-!
# Proposition 13: raises as fixed fractions of the pot

A raise of the bet `s` by the fraction `t` of the pot after the call costs balanced play `1 + 2 s` times something that
does not depend on `s`. So the value hands and their callers can be moved linearly in the size, exactly as in Theorem 3,
and only the superfluous bluffs are lost.
-/

namespace BetSizing

open scoped BigOperators
noncomputable section

namespace FractionsProof

open River RaiserMenuProof

set_option maxHeartbeats 1000000

variable {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ)

/-- Balanced play at the size `s`: value hands `v`, bluffs in ratio `τ(s)`, and the strongest `1/(1+t)` of the value hands
call the raise by `t`. An OOP hand costs IP at most `(1+2s) m j`, where `m` is the same for all sizes. -/
theorem balanced_worth {a : ι → ℝ} {d : κ → ℝ}
    (hG : ∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0)
    {X : Set ℝ} (hX0 : ∀ t ∈ X, 0 < t) {s ρ : ℝ} (hs : 0 ≤ s) (hR : s ≠ 0 → BoundedRaises (fractions X s) s)
    {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hρ : 0 ≤ ρ)
    (hbal : ρ * ∑ i, w i = bluffRatio s * ∑ i, v i) {m : κ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hc : ∀ j, G.e v j = 0 ∨ (G.e w j = ∑ i, w i ∧ G.e v j ≤ m j ∧
      ∀ t ∈ X, (1 + 2 * t) * max 0 (G.e v j - ∑ i, v i + (∑ i, v i) / (1 + t)) ≤ m j)) :
    ∑ j, G.q j * ((1 + bluffRatio s) * ∑ i, v i - (1 + 2 * s) * m j) ≤
      G.sizeWorthR (fractions X) s (v + ρ • w) := by
  classical
  have hN : ∀ i j, G.N i j = 1 := fun i j => (hG i j).2.1
  have hE : ∀ i j, G.E i j = if a i < d j then 1 else 0 := fun i j => (hG i j).2.2
  have hn (z : ι → ℝ) (j : κ) : G.n z j = ∑ i, z i := by simp [River.n, hN]
  set V := ∑ i, v i with hVdef
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => hv i
  have hz : ∀ i, 0 ≤ (v + ρ • w) i := fun i => add_nonneg (hv i) (mul_nonneg hρ (hw i))
  have hsum : ∑ i, (v + ρ • w) i = (1 + bluffRatio s) * V := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hbal]
    ring
  have hτ : (1 + s) * ((1 + bluffRatio s) * V) = (1 + 2 * s) * V := by
    unfold bluffRatio
    field_simp
    ring
  have hτ' : (1 + 2 * s) * (V - bluffRatio s * V) = (1 + bluffRatio s) * V := by
    unfold bluffRatio
    field_simp
    ring
  have hs2 : 0 ≤ 1 + 2 * s := by linarith
  have hew (j : κ) : 0 ≤ G.e w j ∧ G.e w j ≤ ∑ i, w i :=
    ⟨by simpa [G.e_z] using G.e_mono (x := 0) hw j, Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (G.E_le i j) (hw i)
      rwa [hN, one_mul] at this⟩
  by_cases h0 : s = 0
  · -- a true check
    subst h0
    simp only [sizeWorthR, ite_true]
    rw [G.bet_zero hz]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (G.q_pos j).le
    rw [hn, hsum, G.e_plus, G.e_scale]
    have h1 : ρ * G.e w j ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (hew j).2 hρ
      rw [hbal] at this
      simpa [bluffRatio] using this
    have h2 : G.e v j ≤ m j := by
      rcases hc j with h | h
      · rw [h]; exact hm j
      · exact h.2.1
    linarith
  · have hs0 : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    simp only [sizeWorthR, ite_eq_right h0]
    -- the callers: the strongest value hands
    have hcut : ∀ t ∈ X, ∃ k : ι → ℝ, (∀ i, 0 ≤ k i ∧ k i ≤ v i) ∧ ∑ i, k i = V / (1 + t) ∧
        ∀ j, G.e k j = max 0 (G.e v j - V + V / (1 + t)) := by
      intro t ht
      have ht0 := hX0 t ht
      obtain ⟨k, h1, h2, -, h3⟩ := exists_strongCut G a d hE v hv (t := V / (1 + t)) (by positivity)
        (div_le_self hV (by linarith))
      exact ⟨k, h1, h2, h3⟩
    choose! k hk hksum hke using hcut
    let c (r : ℝ) : ι → ℝ := if (r - s) / (1 + 2 * s) ∈ X then k ((r - s) / (1 + 2 * s)) else 0
    have hcmem : c ∈ callers (v + ρ • w) := by
      intro r i
      by_cases h : (r - s) / (1 + 2 * s) ∈ X
      · simp only [c, ite_eq_left h]
        exact ⟨(hk _ h i).1, (hk _ h i).2.trans (le_add_of_nonneg_right (mul_nonneg hρ (hw i)))⟩
      · simp only [c, ite_eq_right h]
        exact ⟨le_rfl, hz i⟩
    refine le_trans ?_ (G.le_betR (hR h0) hz hcmem)
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (G.q_pos j).le
    have hmj := mul_nonneg hs2 (hm j)
    apply G.le_raisePay
    · rw [hn, hsum]
      linarith
    · rw [hn, hsum, hτ, G.e_plus, G.e_scale]
      rcases hc j with h | ⟨h, h', -⟩
      · have h1 := mul_le_mul_of_nonneg_left (hew j).2 hρ
        rw [hbal] at h1
        have := mul_le_mul_of_nonneg_left h1 hs2
        rw [h]
        linarith
      · rw [h, hbal]
        have := mul_le_mul_of_nonneg_left h' hs2
        linarith
    · rintro _ ⟨t, ht, rfl⟩
      have ht0 := hX0 t ht
      have harg : (s + t * (1 + 2 * s) - s) / (1 + 2 * s) = t := by field_simp; ring
      have hck : c (s + t * (1 + 2 * s)) = k t := by simp only [c, harg, ite_eq_left ht]
      dsimp only
      rw [hck, hn, hn, hsum, hksum t ht]
      have h1 : (1 + s + (s + t * (1 + 2 * s))) * (V / (1 + t)) = (1 + 2 * s) * V := by
        field_simp
        ring
      rw [h1]
      have h2 : (1 + 2 * t) * G.e (k t) j ≤ m j := by
        rcases hc j with h | ⟨-, -, h⟩
        · have h3 : G.e (k t) j ≤ 0 := h ▸ G.e_mono (fun i => (hk t ht i).2) j
          exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h3).trans (hm j)
        · rw [hke t ht]
          exact h t ht
      have h3 := mul_le_mul_of_nonneg_left h2 hs2
      linarith

theorem sizeWorthR_smul {R : ℝ → Set ℝ} {s t : ℝ} {x : ι → ℝ} (hR : s ≠ 0 → BoundedRaises (R s) s)
    (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) : G.sizeWorthR R s (t • x) = t * G.sizeWorthR R s x := by
  unfold sizeWorthR
  split
  · exact G.bet_smul 0 ht x
  · exact G.betR_smul (hR ‹_›) ht hx

/-- Weights placed at one size are worth what they are worth there. -/
theorem sum_worth_single {R : ℝ → Set ℝ} {T : Finset ℝ} (hR : ∀ s ∈ T, s ≠ 0 → BoundedRaises (R s) s) {t : ℝ}
    (ht : t ∈ T) (z : ι → ℝ) : ∑ s ∈ T, G.sizeWorthR R s (single t z s) = G.sizeWorthR R t z := by
  rw [Finset.sum_eq_single t]
  · simp [single]
  · intro s hs hne
    rw [show single t z s = 0 by simp [single, hne], G.sizeWorthR_zero R s (hR s hs)]
  · exact fun h => (h ht).elim

end FractionsProof

open River RaiserMenuProof FractionsProof in
/-- Proposition 13 of the paper. -/
theorem fractionsBound : Statements.Fractions := by
  classical
  rintro B S X hS hXfin hX0 _ ⟨mm, nn, G, ⟨a, d, hG⟩, rfl⟩
  have hN : ∀ i j, G.N i j = 1 := fun i j => (hG i j).2.1
  have hE : ∀ i j, G.E i j = if a i < d j then 1 else 0 := fun i j => (hG i j).2.2
  have hn (z : Fin mm → ℝ) (j : Fin nn) : G.n z j = ∑ i, z i := by simp [River.n, hN]
  obtain ⟨top, htop⟩ := hXfin.bddAbove
  have hbdd (s : ℝ) (hs : 0 ≤ s) : BoundedRaises (fractions X s) s :=
    fractions_bounded hs (top := top) fun t ht => ⟨hX0 t ht, htop ht⟩
  have hδ : 0 ≤ maxGap S indepBound := by
    obtain ⟨l, u, -, he⟩ := exists_maxGap hS indepBound
    rw [he]
    exact sq_nonneg _
  apply G.lossR_le_of_replace_callers hS (fun s hs _ => hbdd s hs.le) hδ
  intro b hb hbB hbS x hx c hc
  obtain ⟨l, u, hg, hl, hlb, hbu, -, -⟩ := exists_gap hS hb hbB hbS
  have hu : 0 < u := hb.trans hbu
  have hb2 : 0 < 1 + 2 * b := by linarith
  -- Lemma 8: start from balanced play
  obtain ⟨f, c', hf, -, hc', hcm, -, hpay⟩ := balanced G a d hG b (fractions X b) hb
    (by
      rintro _ ⟨t, ht, rfl⟩
      have := mul_pos (hX0 t ht) hb2
      dsimp only
      linarith)
    ((hXfin.image _).insert b).isCompact x c hx hc
  set y : Fin mm → ℝ := x - f with hydef
  have hy : ∀ i, 0 ≤ y i := fun i => sub_nonneg.2 (hf i).2
  have hY : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
  -- bluffs `w` and value hands `v`
  obtain ⟨w, hw, hsw, hord⟩ := exists_weak_part a y hy
    (show 0 ≤ b / (1 + 2 * b) * ∑ i, y i by positivity)
    (mul_le_of_le_one_left hY ((div_le_one hb2).2 (by linarith)))
  let v : Fin mm → ℝ := y - w
  have hv : ∀ i, 0 ≤ v i := fun i => sub_nonneg.2 (hw i).2
  have hvw : v + w = y := sub_add_cancel y w
  set V := ∑ i, v i with hVdef
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => hv i
  have hτ := bluffRatio_pos hb
  have hysplit : ∑ i, y i = V + ∑ i, w i := by
    rw [← hvw]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ← hVdef]
  have hbal : ∑ i, w i = bluffRatio b * V := by
    have h3 : V = (1 + b) / (1 + 2 * b) * ∑ i, y i := by
      have : (1 + b) / (1 + 2 * b) = 1 - b / (1 + 2 * b) := by field_simp; ring
      rw [this]
      linarith
    rw [hsw, h3]
    unfold bluffRatio
    field_simp
  have hyV : ∑ i, y i = (1 + bluffRatio b) * V := by rw [hysplit, hbal]; ring
  have hc2 (j : Fin nn) : G.e v j = 0 ∨ G.e w j = ∑ i, w i := by
    by_cases ha : ∃ i, a i < d j ∧ 0 < v i
    · obtain ⟨i, hi, hvi⟩ := ha
      right
      apply Finset.sum_congr rfl
      intro k _
      rw [hE]
      by_cases hk : a k < d j
      · rw [ite_eq_left hk, one_mul]
      · have hwk : w k = 0 := by
          by_contra hne
          have h := hord i k (hi.trans_le (le_of_not_gt hk)) (lt_of_le_of_ne (hw k).1 (Ne.symm hne))
          have hvi' : 0 < y i - w i := hvi
          linarith
        rw [hwk, mul_zero]
    · left
      apply Finset.sum_eq_zero
      intro i _
      rw [hE]
      by_cases hi : a i < d j
      · have : v i = 0 := le_antisymm (le_of_not_gt fun h => ha ⟨i, hi, h⟩) (hv i)
        rw [this, mul_zero]
      · rw [ite_eq_right hi, zero_mul]
  -- what each OOP hand takes, in units of `1 + 2 b`
  let P (j : Fin nn) := G.raisePay (fractions X b) b y c' j
  let m (j : Fin nn) := ((1 + bluffRatio b) * V - P j) / (1 + 2 * b)
  have hmP (j : Fin nn) : (1 + 2 * b) * m j = (1 + bluffRatio b) * V - P j := mul_div_cancel₀ _ hb2.ne'
  have hbd (j : Fin nn) := G.responses_bdd (hbdd b hb.le) hy hc' j
  have hτ1 : (1 + b) * ((1 + bluffRatio b) * V) = (1 + 2 * b) * V := by
    unfold bluffRatio
    field_simp
    ring
  have hτ2 : (1 + 2 * b) * (V - bluffRatio b * V) = (1 + bluffRatio b) * V := by
    unfold bluffRatio
    field_simp
    ring
  have hm (j : Fin nn) : 0 ≤ m j := by
    apply div_nonneg _ hb2.le
    have := G.raisePay_le_fold (hbd j)
    rw [hn, hyV] at this
    exact sub_nonneg.2 this
  have hcase (j : Fin nn) : G.e v j = 0 ∨ (G.e w j = ∑ i, w i ∧ G.e v j ≤ m j ∧
      ∀ t ∈ X, (1 + 2 * t) * max 0 (G.e v j - V + V / (1 + t)) ≤ m j) := by
    refine (hc2 j).imp id fun h => ⟨h, ?_, fun t ht => ?_⟩
    · have h1 := G.raisePay_le_call (hbd j)
      rw [hn, hyV, hτ1, ← hvw, G.e_plus, h, hbal] at h1
      have h2 : P j ≤ (1 + 2 * b) * V - (1 + 2 * b) * (G.e v j + bluffRatio b * V) := by
        simpa only [P, ← hvw] using h1
      apply le_of_mul_le_mul_left _ hb2
      rw [hmP]
      linarith
    · have ht0 := hX0 t ht
      have hr : b + t * (1 + 2 * b) ∈ fractions X b := ⟨t, ht, rfl⟩
      have hmass : ∑ i, c' (b + t * (1 + 2 * b)) i = V / (1 + t) := by
        rw [hcm _ hr, hyV]
        unfold bluffRatio
        rw [show 1 + b + (b + t * (1 + 2 * b)) = (1 + 2 * b) * (1 + t) by ring]
        field_simp
        ring
      have h1 := G.raisePay_le_raise (hbd j) hr
      rw [hn, hn, hmass, hyV] at h1
      have h2 : (1 + b + (b + t * (1 + 2 * b))) * (V / (1 + t)) = (1 + 2 * b) * V := by
        field_simp
        ring
      rw [h2] at h1
      have h3 := caller_equity_lower G a d hE (hc' (b + t * (1 + 2 * b))) j
      have h4 : G.e y j - ∑ i, y i = G.e v j - V := by
        rw [← hvw, G.e_plus, h, hvw, hysplit]
        ring
      rw [h4, hmass] at h3
      apply le_of_mul_le_mul_left _ hb2
      rw [hmP]
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + 2 * b) * (1 + 2 * t) by positivity)
      have h6 : P j ≤ -b * ((1 + bluffRatio b) * V) + (1 + 2 * b) * V -
          (1 + 2 * (b + t * (1 + 2 * b))) * G.e (c' (b + t * (1 + 2 * b))) j := h1
      linarith
  -- the move of Theorem 3
  let L := (u - b) / (u - l)
  let U := (b - l) / (u - l)
  have hd : 0 < u - l := by linarith
  have hL : 0 ≤ L := div_nonneg (by linarith) hd.le
  have hU : 0 ≤ U := div_nonneg (by linarith) hd.le
  have hLU : L + U = 1 := by dsimp only [L, U]; field_simp; ring
  have hsize : L * l + U * u = b := by dsimp only [L, U]; field_simp; ring
  let ρ (t : ℝ) := bluffRatio t / bluffRatio b
  have hρ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ρ t := div_nonneg (bluffRatio_nonneg ht) hτ.le
  have hρτ (t : ℝ) : ρ t * bluffRatio b = bluffRatio t := div_mul_cancel₀ _ hτ.ne'
  have hρw (t : ℝ) : ρ t * ∑ i, w i = bluffRatio t * V := by rw [hbal, ← mul_assoc, hρτ]
  obtain ⟨hβ0, hβ⟩ := waste hl hlb hbu
  set β := bluffRatio b - (u - b) / (u - l) * bluffRatio l - (b - l) / (u - l) * bluffRatio u with hβdef
  have hβ' : β = bluffRatio b - L * bluffRatio l - U * bluffRatio u := rfl
  let γ := 1 - L * ρ l - U * ρ u
  have hγ : γ * bluffRatio b = β := by
    rw [hβ']
    linear_combination (-L) * hρτ l - U * hρτ u
  have hγ0 : 0 ≤ γ := nonneg_of_mul_nonneg_left (hγ ▸ hβ0) hτ
  let yl := L • (v + ρ l • w)
  let yu := U • (v + ρ u • w)
  let y0 := f + γ • w
  have hmix (t : ℝ) (ht : 0 ≤ t) : ∀ i, 0 ≤ (v + ρ t • w) i := fun i =>
    add_nonneg (hv i) (mul_nonneg (hρ t ht) (hw i).1)
  have hyl : ∀ i, 0 ≤ yl i := fun i => mul_nonneg hL (hmix l hl i)
  have hyu : ∀ i, 0 ≤ yu i := fun i => mul_nonneg hU (hmix u hu.le i)
  have hy0 : ∀ i, 0 ≤ y0 i := fun i => add_nonneg (hf i).1 (mul_nonneg hγ0 (hw i).1)
  have hRT : ∀ s ∈ insert 0 S, s ≠ 0 → BoundedRaises (fractions X s) s := fun s hs h0 =>
    hbdd s (hS.2 s ((Finset.mem_insert.1 hs).resolve_left h0)).1.le
  have h0T : (0 : ℝ) ∈ insert 0 S := Finset.mem_insert_self _ _
  refine ⟨fun s => single l yl s + single u yu s + single 0 y0 s, fun s i =>
    add_nonneg (add_nonneg (single_nonneg l hyl s i) (single_nonneg u hyu s i)) (single_nonneg 0 hy0 s i),
    fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_single hg.1, sum_single hg.2.1, sum_single h0T]
    have h1 : v i + w i = x i - f i := congrFun hvw i
    change L * (v i + ρ l * w i) + U * (v i + ρ u * w i) + (f i + (1 - L * ρ l - U * ρ u) * w i) = x i
    linear_combination v i * hLU + h1
  · have hworth (t : ℝ) (ht : 0 ≤ t) := balanced_worth G hG hX0 ht (fun _ => hbdd t ht) hv (fun i => (hw i).1)
      (hρ t ht) (hρw t) hm hcase
    have hmerge : G.sizeWorthR (fractions X) l yl + G.sizeWorthR (fractions X) u yu +
        G.sizeWorthR (fractions X) 0 y0 ≤
        ∑ s ∈ insert 0 S, G.sizeWorthR (fractions X) s (single l yl s + single u yu s + single 0 y0 s) := by
      rw [← sum_worth_single G hRT hg.1 yl, ← sum_worth_single G hRT hg.2.1 yu,
        ← sum_worth_single G hRT h0T y0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      exact (add_le_add_left (G.sizeWorthR_add_le (hRT s hs) (single_nonneg l hyl s) (single_nonneg u hyu s)) _).trans
        (G.sizeWorthR_add_le (hRT s hs)
          (fun i => add_nonneg (single_nonneg l hyl s i) (single_nonneg u hyu s i)) (single_nonneg 0 hy0 s))
    have h1 := mul_le_mul_of_nonneg_left (hworth l hl) hL
    have h2 := mul_le_mul_of_nonneg_left (hworth u hu.le) hU
    rw [← sizeWorthR_smul G (fun _ => hbdd l hl) hL (hmix l hl)] at h1
    rw [← sizeWorthR_smul G (fun _ => hbdd u hu.le) hU (hmix u hu.le)] at h2
    have h3 : ∑ j, G.q j * (G.n f j - G.e f j) ≤ G.sizeWorthR (fractions X) 0 y0 := by
      simp only [sizeWorthR, ite_true]
      rw [G.bet_zero hy0]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (G.q_pos j).le
      rw [G.n_plus, G.e_plus, G.n_scale, G.e_scale]
      have := mul_nonneg hγ0 (sub_nonneg.2 (G.e_le_n (fun i => (hw i).1) j))
      linarith
    refine le_trans ?_ (add_le_add_left hmerge _)
    have hxy : ∑ i, y i ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => sub_le_self _ (hf i).1
    have hcost (j : Fin nn) : β * V ≤ maxGap S indepBound * G.n x j := by
      rw [hn]
      calc β * V ≤ indepBound l u * (1 + bluffRatio b) * V := mul_le_mul_of_nonneg_right hβ hV
        _ = indepBound l u * ∑ i, y i := by rw [hyV, mul_assoc]
        _ ≤ maxGap S indepBound * ∑ i, x i := mul_le_mul (le_maxGap indepBound hg) hxy hY hδ
    calc ∑ j, G.q j * G.raisePay (fractions X b) b x c j
        ≤ ∑ j, (L * (G.q j * ((1 + bluffRatio l) * V - (1 + 2 * l) * m j)) +
            U * (G.q j * ((1 + bluffRatio u) * V - (1 + 2 * u) * m j)) +
            G.q j * (G.n f j - G.e f j) + maxGap S indepBound * (G.q j * G.n x j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hid : L * ((1 + bluffRatio l) * V - (1 + 2 * l) * m j) +
              U * ((1 + bluffRatio u) * V - (1 + 2 * u) * m j) = P j - β * V := by
            rw [hβ']
            linear_combination (V - m j) * hLU - 2 * m j * hsize - hmP j
          have h4 : G.raisePay (fractions X b) b x c j ≤ (G.n f j - G.e f j) + P j := hpay j
          have h5 := mul_le_mul_of_nonneg_left
            (show G.raisePay (fractions X b) b x c j ≤
              (L * ((1 + bluffRatio l) * V - (1 + 2 * l) * m j) +
              U * ((1 + bluffRatio u) * V - (1 + 2 * u) * m j)) + (G.n f j - G.e f j) +
              maxGap S indepBound * G.n x j by rw [hid]; linarith [hcost j]) (G.q_pos j).le
          linarith
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1 h2 h3 ⊢
          linarith

end
end BetSizing
