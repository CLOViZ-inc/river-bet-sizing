import BetSizing.Ties
import BetSizing.Value

/-! # Theorem 5, upper bound

The proof of the paper reduces a bet to extreme rays of a cone on which `G(b,·)` is linear. Here the cone is split
explicitly: the two constraints are replaced by one constraint between them (`exists_mid`), and a vector on a
hyperplane `g · z = 0` is a sum of single hands with `g = 0` and pairs of one hand with `g > 0` and one with `g < 0`
(`exists_pieces`). Each pair is then bounded by the dual argument of the paper (`TiesProof.pair_gap`), with the prices
taken from the value theorem applied to the game restricted to the two hands. -/

namespace BetSizing

open scoped BigOperators

noncomputable section

namespace TiesProof

/-! ### Reduction to pairs (first part of the proof of Theorem 5) -/

/-- Two constraints `g0 · z ≤ 0 ≤ g1 · z` with `g0 ≤ g1` follow from one constraint `g · z = 0` that `x` satisfies. -/
theorem exists_mid {ι : Type*} [Fintype ι] (g0 g1 x : ι → ℝ) (hg : ∀ i, g0 i ≤ g1 i)
    (h0 : ∑ i, g0 i * x i ≤ 0) (h1 : 0 ≤ ∑ i, g1 i * x i) :
    ∃ g : ι → ℝ, ∑ i, g i * x i = 0 ∧ ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → ∑ i, g i * z i = 0 →
      ∑ i, g0 i * z i ≤ 0 ∧ 0 ≤ ∑ i, g1 i * z i := by
  have hle (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) : ∑ i, g0 i * z i ≤ ∑ i, g1 i * z i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hg i) (hz i)
  by_cases hAC : ∑ i, g0 i * x i = ∑ i, g1 i * x i
  · refine ⟨g0, by linarith, fun z hz hz0 => ⟨hz0.le, hz0 ▸ hle z hz⟩⟩
  · have hlt : ∑ i, g0 i * x i < ∑ i, g1 i * x i := lt_of_le_of_ne (h0.trans h1) hAC
    refine ⟨fun i => (∑ i, g1 i * x i) * g0 i - (∑ i, g0 i * x i) * g1 i, ?_, ?_⟩
    · simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    · intro z hz hz0
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hz0
      have hPR := hle z hz
      set A := ∑ i, g0 i * x i
      set C := ∑ i, g1 i * x i
      set P := ∑ i, g0 i * z i
      set R := ∑ i, g1 i * z i
      have e1 : (C - A) * P = A * (R - P) := by linear_combination hz0
      have e2 : (C - A) * R = C * (R - P) := by linear_combination hz0
      have hCA : 0 < C - A := by linarith
      constructor
      · by_contra hP
        have : 0 < (C - A) * P := mul_pos hCA (lt_of_not_ge hP)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 (sub_nonneg.mpr hPR)]
      · by_contra hR
        have : (C - A) * R < 0 := mul_neg_of_pos_of_neg hCA (lt_of_not_ge hR)
        nlinarith [mul_nonneg h1 (sub_nonneg.mpr hPR)]

/-- A vector on the hyperplane `g · x = 0` is a sum of pieces with at most two hands on the same hyperplane: single
hands with `g = 0`, and pairs of a hand with `g > 0` and a hand with `g < 0` in proportion to their weights. -/
theorem exists_pieces {ι : Type*} [Fintype ι] [DecidableEq ι] (g x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, g i * x i = 0) :
    ∃ z : ι × ι → ι → ℝ, (∀ k i, 0 ≤ z k i) ∧ (∀ k i, i ≠ k.1 → i ≠ k.2 → z k i = 0) ∧
      (∀ i, ∑ k, z k i = x i) ∧ ∀ k, ∑ i, g i * z k i = 0 := by
  let W := ∑ i, if 0 < g i then g i * x i else 0
  let W' := ∑ i, if g i < 0 then -(g i) * x i else 0
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => by
    split_ifs with hi
    · exact mul_nonneg hi.le (hx i)
    · exact le_rfl
  have hWW : W' = W := by
    have hsplit : ∀ i, g i * x i = (if 0 < g i then g i * x i else 0) -
        (if g i < 0 then -(g i) * x i else 0) := by
      intro i
      rcases lt_trichotomy (g i) 0 with hi | hi | hi
      · simp [hi, not_lt.mpr hi.le]
      · simp [hi]
      · simp [hi, not_lt.mpr hi.le]
    have := h
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib] at this
    linarith
  -- the three kinds of pieces
  let D (k : ι × ι) (m : ι) : ℝ := if k.1 = k.2 ∧ m = k.1 ∧ g k.1 = 0 then x m else 0
  let Pp (k : ι × ι) (m : ι) : ℝ :=
    if m = k.1 ∧ 0 < g k.1 ∧ g k.2 < 0 then x k.1 * (-(g k.2) * x k.2) / W else 0
  let Nn (k : ι × ι) (m : ι) : ℝ :=
    if m = k.2 ∧ 0 < g k.1 ∧ g k.2 < 0 then x k.2 * (g k.1 * x k.1) / W else 0
  refine ⟨fun k m => D k m + Pp k m + Nn k m, ?_, ?_, ?_, ?_⟩
  · intro k m
    have h1 : 0 ≤ D k m := by dsimp [D]; split_ifs <;> simp [hx]
    have h2 : 0 ≤ Pp k m := by
      dsimp [Pp]; split_ifs with hc
      · exact div_nonneg (mul_nonneg (hx _) (mul_nonneg (by linarith [hc.2.2]) (hx _))) hW
      · exact le_rfl
    have h3 : 0 ≤ Nn k m := by
      dsimp [Nn]; split_ifs with hc
      · exact div_nonneg (mul_nonneg (hx _) (mul_nonneg hc.2.1.le (hx _))) hW
      · exact le_rfl
    linarith
  · intro k m h1 h2
    simp [D, Pp, Nn, h1, h2]
  · intro m
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hD : ∑ k, D k m = if g m = 0 then x m else 0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single m]
        · simp [D]
        · intro k _ hk
          simp [D, Ne.symm hk]
        · simp
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro k _
        simp [D, Ne.symm hi]
      · simp
    have hP : ∑ k, Pp k m = if 0 < g m then x m * W' / W else 0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single m]
      · by_cases hm : 0 < g m
        · simp only [Pp, true_and, hm, ite_true]
          rw [show x m * W' / W = ∑ k, (if g k < 0 then x m * (-(g k) * x k) / W else 0) by
            simp only [W', Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro k _
            split_ifs <;> simp]
        · simp [Pp, hm]
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro k _
        simp [Pp, Ne.symm hi]
      · simp
    have hN : ∑ k, Nn k m = if g m < 0 then x m * W / W else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single m]
      · by_cases hm : g m < 0
        · simp only [Nn, true_and, hm, and_true, ite_true]
          rw [show x m * W / W = ∑ k, (if 0 < g k then x m * (g k * x k) / W else 0) by
            simp only [W, Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro k _
            split_ifs <;> simp]
        · simp [Nn, hm]
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro k _
        simp [Nn, Ne.symm hi]
      · simp
    rw [hD, hP, hN, hWW]
    rcases lt_trichotomy (g m) 0 with hm | hm | hm
    · have hm' : ¬ 0 < g m := not_lt.mpr hm.le
      simp only [hm, hm', hm.ne, ite_true, ite_false, zero_add]
      by_cases hW0 : W = 0
      · -- then `x m = 0`
        have : -(g m) * x m ≤ W' := by
          have := Finset.single_le_sum (f := fun i => if g i < 0 then -(g i) * x i else 0)
            (fun i _ => by split_ifs with hi
                           · exact mul_nonneg (by linarith) (hx i)
                           · exact le_rfl) (Finset.mem_univ m)
          simp only [hm, ite_true] at this
          exact this
        have hxm : x m = 0 := by
          rw [hWW, hW0] at this
          nlinarith [hx m]
        simp [hxm]
      · field_simp
    · simp [hm]
    · have hm' : ¬ g m < 0 := not_lt.mpr hm.le
      simp only [hm, hm', hm.ne', ite_true, ite_false, zero_add, add_zero]
      by_cases hW0 : W = 0
      · have : g m * x m ≤ W := by
          have := Finset.single_le_sum (f := fun i => if 0 < g i then g i * x i else 0)
            (fun i _ => by split_ifs with hi
                           · exact mul_nonneg hi.le (hx i)
                           · exact le_rfl) (Finset.mem_univ m)
          simp only [hm, ite_true] at this
          exact this
        have hxm : x m = 0 := by
          rw [hW0] at this
          nlinarith [hx m]
        simp [hxm]
      · field_simp
  · intro k
    simp only [mul_add, Finset.sum_add_distrib]
    have hD : ∑ i, g i * D k i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      dsimp [D]
      split_ifs with hc
      · rw [hc.2.1, hc.2.2, zero_mul]
      · rw [mul_zero]
    have hPN : ∑ i, g i * Pp k i + ∑ i, g i * Nn k i = 0 := by
      by_cases hc : 0 < g k.1 ∧ g k.2 < 0
      · have hne : k.2 ≠ k.1 := fun e => by rw [e] at hc; linarith [hc.1, hc.2]
        rw [Finset.sum_eq_single k.1, Finset.sum_eq_single k.2]
        · simp only [Pp, Nn, hc, and_self, true_and, ite_true]
          ring
        · intro i _ hi; simp [Nn, hi]
        · simp
        · intro i _ hi; simp [Pp, hi]
        · simp
      · have h1 : ∀ i, Pp k i = 0 := fun i => by simp [Pp, hc]
        have h2 : ∀ i, Nn k i = 0 := fun i => by simp [Nn, hc]
        simp [h1, h2]
    linarith

/-- The showdown share of OOP in an independent deal is monotone in OOP's strength. -/
theorem share_mono {a d d' : ℝ} (h : d ≤ d') :
    (if a < d then (1 : ℝ) else if a = d then 1 / 2 else 0) ≤
      (if a < d' then (1 : ℝ) else if a = d' then 1 / 2 else 0) := by
  by_cases h1 : a < d
  · simp [h1, lt_of_lt_of_le h1 h]
  by_cases h2 : a = d
  · subst h2
    by_cases h3 : a < d'
    · simp [h3]; norm_num
    · have h4 : a = d' := le_antisymm h (not_lt.mp h3)
      simp [h4]
  · simp only [h1, h2, ite_false]
    split_ifs <;> norm_num

theorem share_cases (a d : ℝ) :
    (if a < d then (1 : ℝ) else if a = d then 1 / 2 else 0) = 0 ∨
    (if a < d then (1 : ℝ) else if a = d then 1 / 2 else 0) = 1 / 2 ∨
    (if a < d then (1 : ℝ) else if a = d then 1 / 2 else 0) = 1 := by
  split_ifs <;> simp

end TiesProof

namespace River

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

theorem n_sum {α : Type*} [Fintype α] (z : α → ι → ℝ) (j : κ) :
    G.n (fun i => ∑ k, z k i) j = ∑ k, G.n (z k) j := by
  simp only [n, Finset.mul_sum]
  exact Finset.sum_comm

theorem e_sum {α : Type*} [Fintype α] (z : α → ι → ℝ) (j : κ) :
    G.e (fun i => ∑ k, z k i) j = ∑ k, G.e (z k) j := by
  simp only [e, Finset.mul_sum]
  exact Finset.sum_comm

/-- `G(b,·)` is additive on pieces on which every OOP hand makes the decision it makes on their sum. -/
theorem bet_le_pieces (b : ℝ) {α : Type*} [Fintype α] (x : ι → ℝ) (z : α → ι → ℝ)
    (hsum : ∀ i, ∑ k, z k i = x i)
    (hcons : ∀ j, (∀ k, (1 + 2 * b) * G.e (z k) j - b * G.n (z k) j ≤ 0) ∨
      (∀ k, 0 ≤ (1 + 2 * b) * G.e (z k) j - b * G.n (z k) j)) :
    G.bet b x ≤ ∑ k, G.bet b (z k) := by
  have hx : x = fun i => ∑ k, z k i := funext fun i => (hsum i).symm
  have hn (j : κ) : G.n x j = ∑ k, G.n (z k) j := by rw [hx, n_sum]
  have he (j : κ) : G.e x j = ∑ k, G.e (z k) j := by rw [hx, e_sum]
  unfold bet
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (G.q_pos j).le
  rcases hcons j with hk | hk
  · calc
      _ ≤ G.n x j := min_le_left _ _
      _ = ∑ k, G.n (z k) j := hn j
      _ = _ := Finset.sum_congr rfl fun k _ => (min_eq_left (by linarith [hk k])).symm
  · calc
      _ ≤ (1 + b) * G.n x j - (1 + 2 * b) * G.e x j := min_le_right _ _
      _ = ∑ k, ((1 + b) * G.n (z k) j - (1 + 2 * b) * G.e (z k) j) := by
        rw [hn, he, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun k _ => (min_eq_right (by linarith [hk k])).symm

end River

namespace TiesProof

/-- Reduction to pairs for independent deals: the bet `x` at `b` is a sum of pieces with at most two hands on which
`G(b,·)` is additive. -/
theorem indep_pieces {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (G : River ι κ)
    (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else if a i = d j then 1 / 2 else 0)
    {b : ℝ} (hb : 0 ≤ b) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ z : ι × ι → ι → ℝ, (∀ k i, 0 ≤ z k i) ∧ (∀ k i, i ≠ k.1 → i ≠ k.2 → z k i = 0) ∧
      (∀ i, ∑ k, z k i = x i) ∧ G.bet b x ≤ ∑ k, G.bet b (z k) := by
  classical
  let c (i : ι) (j : κ) : ℝ := (1 + 2 * b) * G.E i j - b
  have hm (y : ι → ℝ) (j : κ) : (1 + 2 * b) * G.e y j - b * G.n y j = ∑ i, c i j * y i := by
    simp only [River.e, River.n, (hG _ j).1, c, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc0 (i : ι) (j : κ) : -b ≤ c i j := by
    have := G.E_nonneg i j
    dsimp [c]; nlinarith
  have hc1 (i : ι) (j : κ) : c i j ≤ 1 + b := by
    have := G.E_le i j
    rw [(hG i j).1] at this
    dsimp [c]; nlinarith
  have hcmono {j j' : κ} (h : d j ≤ d j') (i : ι) : c i j ≤ c i j' := by
    have := share_mono (a := a i) h
    rw [← (hG i j).2, ← (hG i j').2] at this
    dsimp [c]; nlinarith
  have hsum_le {f f' : ι → ℝ} (h : ∀ i, f i ≤ f' i) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
      ∑ i, f i * y i ≤ ∑ i, f' i * y i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hy i)
  let F := Finset.univ.filter fun j => ∑ i, c i j * x i ≤ 0
  let Cl := Finset.univ.filter fun j => 0 < ∑ i, c i j * x i
  -- a folder is weaker than a caller
  have hFC {j j' : κ} (hj : j ∈ F) (hj' : j' ∈ Cl) (i : ι) : c i j ≤ c i j' := by
    apply hcmono
    by_contra hlt
    have := hsum_le (hcmono (le_of_lt (lt_of_not_ge hlt))) x hx
    simp only [F, Cl, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    linarith
  -- the constraint of the strongest folder
  obtain ⟨g0, hg0x, hg0F, hg0C, hg0⟩ : ∃ g0 : ι → ℝ, ∑ i, g0 i * x i ≤ 0 ∧
      (∀ j ∈ F, ∀ i, c i j ≤ g0 i) ∧ (∀ j ∈ Cl, ∀ i, g0 i ≤ c i j) ∧ ∀ i, g0 i ≤ 1 + b := by
    by_cases hF : F.Nonempty
    · obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image F d hF
      refine ⟨fun i => c i j0, ?_, fun j hj i => hcmono (hmax j hj) i,
        fun j hj i => hFC hj0 hj i, fun i => hc1 i j0⟩
      have := hj0
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    · refine ⟨fun _ => -b, ?_, fun j hj => (hF ⟨j, hj⟩).elim, fun j _ i => hc0 i j,
        fun _ => by linarith⟩
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by linarith) (hx i)
  -- the constraint of the weakest caller
  obtain ⟨g1, hg1x, hg1C, hg1F⟩ : ∃ g1 : ι → ℝ, 0 ≤ ∑ i, g1 i * x i ∧
      (∀ j ∈ Cl, ∀ i, g1 i ≤ c i j) ∧ ∀ i, g0 i ≤ g1 i := by
    by_cases hC : Cl.Nonempty
    · obtain ⟨j1, hj1, hmin⟩ := Finset.exists_min_image Cl d hC
      refine ⟨fun i => c i j1, ?_, fun j hj i => hcmono (hmin j hj) i, fun i => hg0C j1 hj1 i⟩
      have := hj1
      simp only [Cl, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.le
    · refine ⟨fun _ => 1 + b, ?_, fun j hj => (hC ⟨j, hj⟩).elim, hg0⟩
      exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith) (hx i)
  obtain ⟨g, hgx, hgz⟩ := exists_mid g0 g1 x hg1F hg0x hg1x
  obtain ⟨z, hz0, hzs, hzsum, hzg⟩ := exists_pieces g x hx hgx
  refine ⟨z, hz0, hzs, hzsum, G.bet_le_pieces b x z hzsum fun j => ?_⟩
  by_cases hjF : j ∈ F
  · left
    intro k
    rw [hm]
    exact (hsum_le (hg0F j hjF) (z k) (hz0 k)).trans (hgz (z k) (hz0 k) (hzg k)).1
  · right
    intro k
    have hjC : j ∈ Cl := by
      simp only [F, Cl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjF ⊢
      exact hjF
    rw [hm]
    exact (hgz (z k) (hz0 k) (hzg k)).2.trans (hsum_le (hg1C j hjC) (z k) (hz0 k))

/-! ### One pair of hands (second part of the proof of Theorem 5) -/

/-- OOP's showdown share against a hand of strength `a` when OOP has strength `d`. -/
def share (a d : ℝ) : ℝ := if a < d then 1 else if a = d then 1 / 2 else 0

/-- Gain of betting `s` over checking against one OOP hand of strength `d`, for one unit of the strong hand (strength
`a`) and `r` units of the weak hand (strength `a'`). -/
theorem pair_term {a a' d s r : ℝ} (ha : a' < a) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    min (1 + r) ((1 + s) * (1 + r) - (1 + 2 * s) * (share a d + share a' d * r)) -
        ((1 + r) - (share a d + share a' d * r)) =
      (if d = a' then min (r / 2) s else 0) + (if a' < d ∧ d < a then min r (s * (1 - r)) else 0) -
        (if d = a then s * r else 0) - (if a < d then s * (1 + r) else 0) := by
  rcases lt_trichotomy d a' with h | rfl | h
  · have h1 : ¬ a < d := by linarith
    have h2 : a ≠ d := by intro e; linarith
    have h3 : ¬ a' < d := by linarith
    have h4 : a' ≠ d := by intro e; linarith
    simp only [share, h1, h2, h3, h4, ite_false, Ne.symm h2, Ne.symm h4, false_and]
    rw [min_eq_left (by nlinarith)]
    ring
  · have h1 : ¬ a < d := by linarith
    have h2 : a ≠ d := by intro e; linarith
    simp only [share, h1, h2, ite_false, lt_irrefl, ite_true, Ne.symm h2, false_and]
    rw [min_def, min_def]
    split_ifs <;> linarith
  · have h3 : a' ≠ d := by intro e; linarith
    rcases lt_trichotomy d a with h' | rfl | h'
    · have h1 : ¬ a < d := by linarith
      have h2 : a ≠ d := by intro e; linarith
      simp only [share, h1, h2, h, h3, h', ite_false, ite_true, Ne.symm h2, Ne.symm h3, and_self]
      rw [min_def, min_def]
      split_ifs <;> nlinarith
    · simp only [share, h, lt_irrefl, ite_true, ite_false, Ne.symm h3, and_false]
      rw [min_eq_right (by nlinarith)]
      ring
    · have h2 : a ≠ d := by intro e; linarith
      have h4 : ¬ d < a := by linarith
      have h5 : d ≠ a := fun e => h2 e.symm
      simp only [share, h, h', h3, h4, h5, ite_true, ite_false, Ne.symm h3, and_false]
      rw [min_eq_right (by nlinarith)]
      ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The game restricted to the two IP hands `i` and `i'`, with weights `w0` and `w1`. -/
def restrict2 (G : River ι κ) (i i' : ι) (w0 w1 : ℝ) (h0 : 0 < w0) (h1 : 0 < w1)
    (hN : ∀ i j, G.N i j = 1) (hQ : 0 < ∑ j, G.q j) : River (Fin 2) κ where
  p := ![w0, w1]
  q := G.q
  N := fun k j => G.N (![i, i'] k) j
  E := fun k j => G.E (![i, i'] k) j
  p_pos := by intro k; fin_cases k <;> simp [h0, h1]
  q_pos := G.q_pos
  E_nonneg := fun _ _ => G.E_nonneg _ _
  E_le := fun _ _ => G.E_le _ _
  mass_pos := by
    simp only [Fin.sum_univ_two, hN, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, ← Finset.mul_sum]
    positivity

/-- The two hands as a vector of weights for `G`. -/
def emb (i i' : ι) [DecidableEq ι] (y : Fin 2 → ℝ) : ι → ℝ :=
  fun m => (if m = i then y 0 else 0) + (if m = i' then y 1 else 0)

theorem emb_n [DecidableEq ι] (G : River ι κ) {i i' : ι} {w0 w1 : ℝ} {h0 : 0 < w0} {h1 : 0 < w1}
    {hN : ∀ i j, G.N i j = 1} {hQ : 0 < ∑ j, G.q j} (y : Fin 2 → ℝ) (j : κ) :
    G.n (emb i i' y) j = (restrict2 G i i' w0 w1 h0 h1 hN hQ).n y j := by
  simp only [River.n, emb, restrict2, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem emb_e [DecidableEq ι] (G : River ι κ) {i i' : ι} {w0 w1 : ℝ} {h0 : 0 < w0} {h1 : 0 < w1}
    {hN : ∀ i j, G.N i j = 1} {hQ : 0 < ∑ j, G.q j} (y : Fin 2 → ℝ) (j : κ) :
    G.e (emb i i' y) j = (restrict2 G i i' w0 w1 h0 h1 hN hQ).e y j := by
  simp only [River.e, emb, restrict2, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem emb_bet [DecidableEq ι] (G : River ι κ) {i i' : ι} {w0 w1 : ℝ} {h0 : 0 < w0} {h1 : 0 < w1}
    {hN : ∀ i j, G.N i j = 1} {hQ : 0 < ∑ j, G.q j} (s : ℝ) (y : Fin 2 → ℝ) :
    G.bet s (emb i i' y) = (restrict2 G i i' w0 w1 h0 h1 hN hQ).bet s y := by
  simp only [River.bet, emb_n G (h0 := h0) (h1 := h1) (hN := hN) (hQ := hQ),
    emb_e G (h0 := h0) (h1 := h1) (hN := hN) (hQ := hQ)]
  rfl

/-- Prices from the value theorem: what each hand can get against OOP's optimal strategy for the menu `S`. -/
theorem exists_prices (G : River ι κ) {S : Finset ℝ} (hS : ∀ s ∈ S, 0 < s) :
    ∃ U : ι → ℝ, (∀ i, G.checkPay i ≤ U i) ∧
      (∀ s ∈ S, ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → G.bet s y ≤ ∑ i, y i * U i) ∧
      ∑ i, G.p i * U i ≤ G.mass * G.value S := by
  classical
  obtain ⟨_, _, c, hc, _, _, hbr⟩ := value_theorem G S hS
  let pay (i : ι) (s : ℝ) : ℝ := if s = 0 then G.checkPay i else G.handPay i s (c s)
  have hne : (insert 0 S).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  choose t ht htmax using fun i => Finset.exists_max_image (insert 0 S) (pay i) hne
  refine ⟨fun i => pay i (t i), fun i => ?_, fun s hs y hy => ?_, ?_⟩
  · have := htmax i 0 (Finset.mem_insert_self _ _)
    simpa [pay] using this
  · have hs0 : s ≠ 0 := (hS s hs).ne'
    refine (G.bet_le_call s y (hc s)).trans (Finset.sum_le_sum fun i _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (hy i)
    have := htmax i s (Finset.mem_insert_of_mem hs)
    simpa [pay, hs0] using this
  · let x' : ℝ → ι → ℝ := fun s i => if s = t i then G.p i else 0
    have hx' : x' ∈ G.plans S := by
      refine ⟨fun s i => ?_, fun i => ?_⟩
      · dsimp [x']; split_ifs
        · exact (G.p_pos i).le
        · exact le_rfl
      · simp [x', Finset.sum_ite_eq, ht i]
    have h := hbr x' hx'
    have h0S : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS 0 h)
    have hnum : ∑ i, x' 0 i * G.checkPay i + ∑ s ∈ S, ∑ i, x' s i * G.handPay i s (c s) =
        ∑ i, G.p i * pay i (t i) := by
      have e1 : ∑ i, x' 0 i * G.checkPay i + ∑ s ∈ S, ∑ i, x' s i * G.handPay i s (c s) =
          ∑ s ∈ insert 0 S, ∑ i, x' s i * pay i s := by
        rw [Finset.sum_insert h0S]
        congr 1
        · simp [pay]
        · apply Finset.sum_congr rfl
          intro s hs
          have hs0 : s ≠ 0 := (hS s hs).ne'
          simp [pay, hs0]
      rw [e1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [x', ite_mul, zero_mul, Finset.sum_ite_eq', ht i, ite_true]
    unfold River.payoff at h
    rw [hnum, div_le_iff₀ (show 0 < G.mass from G.mass_pos)] at h
    linarith [mul_comm (G.value S) G.mass]

/-- The weights of the OOP hands that tie the weak hand, lie between, tie the strong hand, and beat both. -/
def typeWeights (G : River ι κ) (d : κ → ℝ) (a a' : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (∑ j, if d j = a' then G.q j else 0, ∑ j, if a' < d j ∧ d j < a then G.q j else 0,
    ∑ j, if d j = a then G.q j else 0, ∑ j, if a < d j then G.q j else 0)

/-- In the game of two hands, the gain of betting over checking is `pairGain` with the weights of the four types. -/
theorem restrict_gain [DecidableEq ι] (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = share (a i) (d j)) {i i' : ι} (ha : a i' < a i)
    {w0 w1 : ℝ} {h0 : 0 < w0} {h1 : 0 < w1} {hN : ∀ i j, G.N i j = 1} {hQ : 0 < ∑ j, G.q j}
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (restrict2 G i i' w0 w1 h0 h1 hN hQ).bet s ![1, r] - (restrict2 G i i' w0 w1 h0 h1 hN hQ).bet 0 ![1, r] =
      pairGain (typeWeights G d (a i) (a i')).1 (typeWeights G d (a i) (a i')).2.1
        (typeWeights G d (a i) (a i')).2.2.1 (typeWeights G d (a i) (a i')).2.2.2 s r := by
  have hy : ∀ k, 0 ≤ (![1, r] : Fin 2 → ℝ) k := by intro k; fin_cases k <;> simp [hr]
  rw [River.bet_zero _ hy]
  unfold River.bet
  rw [← Finset.sum_sub_distrib]
  simp only [pairGain, typeWeights, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hn : (restrict2 G i i' w0 w1 h0 h1 hN hQ).n ![1, r] j = 1 + r := by
    simp [River.n, restrict2, Fin.sum_univ_two, hN]
  have he : (restrict2 G i i' w0 w1 h0 h1 hN hQ).e ![1, r] j = share (a i) (d j) + share (a i') (d j) * r := by
    simp [River.e, restrict2, Fin.sum_univ_two, (hG _ _).2]
  have hq : (restrict2 G i i' w0 w1 h0 h1 hN hQ).q j = G.q j := rfl
  rw [hn, he, hq, ← mul_sub, pair_term ha hs hr]
  split_ifs <;> ring

theorem pairGain_smul (c q₁ q₂ q₃ q₄ s r : ℝ) :
    pairGain (c * q₁) (c * q₂) (c * q₃) (c * q₄) s r = c * pairGain q₁ q₂ q₃ q₄ s r := by
  unfold pairGain; ring

theorem typeWeights_nonneg (G : River ι κ) (d : κ → ℝ) (a a' : ℝ) :
    0 ≤ (typeWeights G d a a').1 ∧ 0 ≤ (typeWeights G d a a').2.1 ∧
      0 ≤ (typeWeights G d a a').2.2.1 ∧ 0 ≤ (typeWeights G d a a').2.2.2 := by
  have h (P : κ → Prop) [DecidablePred P] : 0 ≤ ∑ j, if P j then G.q j else 0 :=
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [(G.q_pos j).le, le_rfl]
  exact ⟨h _, h _, h _, h _⟩

theorem typeWeights_sum_le (G : River ι κ) (d : κ → ℝ) {a a' : ℝ} (ha : a' < a) :
    (typeWeights G d a a').1 + (typeWeights G d a a').2.1 + (typeWeights G d a a').2.2.1 +
      (typeWeights G d a a').2.2.2 ≤ ∑ j, G.q j := by
  simp only [typeWeights, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hq := (G.q_pos j).le
  rcases lt_trichotomy (d j) a' with h | h | h
  · have h1 : d j ≠ a := by intro e; linarith
    simp [h.ne, h1, not_lt.mpr h.le, not_lt.mpr (h.trans ha).le, hq]
  · have h1 : d j ≠ a := by intro e; linarith
    simp [h, ha.ne, not_lt.mpr ha.le]
  · rcases lt_trichotomy (d j) a with h' | h' | h'
    · simp [h.ne', h'.ne, h, h', not_lt.mpr h'.le]
    · simp [h', ha.ne', ha]
    · simp [h.ne', h'.ne', h', not_lt.mpr h'.le, (ha.trans h').ne']

/-- The bound for one pair of hands: a strong hand `i` and a weak hand `i'`, bet together at `b`, can be moved to the
menu at a cost of at most `tiesBound S l u` per unit of dealt mass. -/
theorem pair_bound [DecidableEq ι] (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = share (a i) (d j))
    {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l b u : ℝ} (gap : IsGap S l u) (hlb : l < b) (hbu : b < u)
    {i i' : ι} (hii : i ≠ i') (ha : a i' < a i) {w0 w1 : ℝ} (h0 : 0 < w0) (h1 : 0 < w1) :
    ∃ y : ℝ → ι → ℝ, (∀ s m, 0 ≤ y s m) ∧ (∀ m, ∑ s ∈ insert 0 S, y s m = emb i i' ![w0, w1] m) ∧
      G.bet b (emb i i' ![w0, w1]) ≤
        ∑ s ∈ insert 0 S, G.bet s (y s) + tiesBound S l u * ∑ j, G.q j * G.n (emb i i' ![w0, w1]) j := by
  have hN : ∀ i j, G.N i j = 1 := fun i j => (hG i j).1
  have hQ : 0 < ∑ j, G.q j := by
    have hne : (Finset.univ : Finset κ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := G.mass_pos
      simp [h] at this
    exact Finset.sum_pos (fun j _ => G.q_pos j) hne
  have hl : 0 ≤ l := gap.nonneg hS
  have hu : u ∈ S := gap.mem_right hS
  have hb : 0 < b := hl.trans_lt hlb
  have hSpos : ∀ s ∈ S, 0 < s := fun s hs => (hS.2 s hs).1
  set G2 := restrict2 G i i' w0 w1 h0 h1 hN hQ with hG2
  obtain ⟨U, hUc, hUs, hUsum⟩ := exists_prices G2 hSpos
  obtain ⟨x, hx, hxv⟩ := G2.exists_value S
  have hemb_nonneg (y : Fin 2 → ℝ) (hy : ∀ k, 0 ≤ y k) (m : ι) : 0 ≤ emb i i' y m := by
    unfold emb
    apply add_nonneg <;> split_ifs <;> simp [hy]
  refine ⟨fun s => emb i i' (x s), fun s m => hemb_nonneg _ (hx.1 s) m, fun m => ?_, ?_⟩
  · have hp (k : Fin 2) : ∑ s ∈ insert 0 S, x s k = (![w0, w1] : Fin 2 → ℝ) k := hx.2 k
    simp only [emb, Finset.sum_add_distrib]
    congr 1
    · by_cases hm : m = i
      · simp [hm, hp 0]
      · simp [hm]
    · by_cases hm : m = i'
      · simp [hm, hp 1]
      · simp [hm]
  -- the bound
  have hbet (s : ℝ) (y : Fin 2 → ℝ) : G.bet s (emb i i' y) = G2.bet s y := emb_bet G s y
  simp only [hbet]
  have hmass : ∑ s ∈ insert 0 S, G2.bet s (x s) = G2.mass * G2.value S := by
    rw [← hxv, mul_div_cancel₀ _ (show G2.mass ≠ 0 from G2.mass_pos.ne')]
  have hn : ∑ j, G.q j * G.n (emb i i' ![w0, w1]) j = (w0 + w1) * ∑ j, G.q j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [emb_n G (h0 := h0) (h1 := h1) (hN := hN) (hQ := hQ)]
    simp [River.n, restrict2, Fin.sum_univ_two, hN]
    ring
  have hpU : ∑ k, G2.p k * U k = w0 * U 0 + w1 * U 1 := by
    simp [Fin.sum_univ_two, G2, restrict2]
  rw [hmass, hn]
  set r := w1 / w0 with hr_def
  have hr : 0 ≤ r := div_nonneg h1.le h0.le
  have hsplit : (![w0, w1] : Fin 2 → ℝ) = w0 • ![1, r] := by
    ext k; fin_cases k
    · simp
    · simp [r]; field_simp
  have hvec (r' : ℝ) (hr' : 0 ≤ r') : ∀ k, 0 ≤ (![1, r'] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> simp [hr']
  have hcheck (r' : ℝ) (hr' : 0 ≤ r') :
      G2.bet 0 ![1, r'] = G2.checkPay 0 + r' * G2.checkPay 1 := by
    rw [← G2.sum_checkPay _ (hvec r' hr')]
    simp [Fin.sum_univ_two]
  have hmenu' (s : ℝ) (hs : s ∈ S) (r' : ℝ) (hr' : 0 ≤ r') :
      pairGain (typeWeights G d (a i) (a i')).1 (typeWeights G d (a i) (a i')).2.1
        (typeWeights G d (a i) (a i')).2.2.1 (typeWeights G d (a i) (a i')).2.2.2 s r' ≤
        (U 0 - G2.checkPay 0) + r' * (U 1 - G2.checkPay 1) := by
    rw [← restrict_gain G a d hG ha (w0 := w0) (w1 := w1) (h0 := h0) (h1 := h1) (hN := hN)
      (hQ := hQ) (hSpos s hs).le hr', hcheck r' hr']
    have := hUs s hs ![1, r'] (hvec r' hr')
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      one_mul] at this
    linarith
  obtain ⟨hq1, hq2, hq3, hq4⟩ := typeWeights_nonneg G d (a i) (a i')
  set T := typeWeights G d (a i) (a i') with hT
  set Qs := T.1 + T.2.1 + T.2.2.1 + T.2.2.2 with hQs
  have hQsle : Qs ≤ ∑ j, G.q j := typeWeights_sum_le G d ha
  have hD : 0 ≤ tiesBound S l u := by
    unfold tiesBound
    have := le_HS_right (l := l) hu (hl.trans_lt (hlb.trans hbu))
    apply div_nonneg (sq_nonneg _)
    linarith
  have hkey : G2.bet b ![1, r] ≤ U 0 + r * U 1 + tiesBound S l u * Qs * (1 + r) := by
    have hg := restrict_gain G a d hG ha (w0 := w0) (w1 := w1) (h0 := h0) (h1 := h1) (hN := hN)
      (hQ := hQ) hb.le hr
    rw [hcheck r hr] at hg
    have hc0 := hUc 0
    have hc1 := hUc 1
    rcases (show 0 ≤ Qs by linarith).eq_or_lt with hQ0 | hQ0
    · have e1 : T.1 = 0 := by linarith
      have e2 : T.2.1 = 0 := by linarith
      have e3 : T.2.2.1 = 0 := by linarith
      have e4 : T.2.2.2 = 0 := by linarith
      rw [e1, e2, e3, e4] at hg
      simp only [pairGain, zero_mul, sub_zero, add_zero] at hg
      rw [← hQ0]
      nlinarith
    · have hn1 : 0 ≤ T.1 / Qs := div_nonneg hq1 hQ0.le
      have hn2 : 0 ≤ T.2.1 / Qs := div_nonneg hq2 hQ0.le
      have hn3 : 0 ≤ T.2.2.1 / Qs := div_nonneg hq3 hQ0.le
      have hn4 : 0 ≤ T.2.2.2 / Qs := div_nonneg hq4 hQ0.le
      have hsum1 : T.1 / Qs + T.2.1 / Qs + T.2.2.1 / Qs + T.2.2.2 / Qs = 1 := by
        rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hQ0.ne']
      have hscale (s r' : ℝ) : pairGain T.1 T.2.1 T.2.2.1 T.2.2.2 s r' =
          Qs * pairGain (T.1 / Qs) (T.2.1 / Qs) (T.2.2.1 / Qs) (T.2.2.2 / Qs) s r' := by
        rw [← pairGain_smul]
        congr 1 <;> field_simp
      have hp : 0 ≤ (U 0 - G2.checkPay 0) / Qs := div_nonneg (by linarith) hQ0.le
      have hμ : 0 ≤ (U 1 - G2.checkPay 1) / Qs := div_nonneg (by linarith) hQ0.le
      have hmenu : ∀ s ∈ S, ∀ r', 0 ≤ r' →
          pairGain (T.1 / Qs) (T.2.1 / Qs) (T.2.2.1 / Qs) (T.2.2.2 / Qs) s r' ≤
            (U 0 - G2.checkPay 0) / Qs + (U 1 - G2.checkPay 1) / Qs * r' := by
        intro s hs r' hr'
        have := hmenu' s hs r' hr'
        rw [hscale] at this
        rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hQ0]
        linarith
      have hpg := pair_gap gap hl hlb hbu hu hn1 hn2 hn3 hn4 hsum1 hp hμ hmenu hSpos hr
      rw [hscale] at hg
      have hm := mul_le_mul_of_nonneg_left hpg hQ0.le
      have e : Qs * ((U 0 - G2.checkPay 0) / Qs + ((U 1 - G2.checkPay 1) / Qs + tiesBound S l u) * r +
          tiesBound S l u) = (U 0 - G2.checkPay 0) + (U 1 - G2.checkPay 1) * r +
            tiesBound S l u * Qs * (1 + r) := by
        field_simp
        ring
      rw [e] at hm
      linarith
  rw [hsplit, G2.bet_smul _ h0.le]
  have hm := mul_le_mul_of_nonneg_left hkey h0.le
  have e : w0 * (U 0 + r * U 1 + tiesBound S l u * Qs * (1 + r)) =
      w0 * U 0 + w1 * U 1 + tiesBound S l u * Qs * (w0 + w1) := by
    simp only [r]; field_simp
  rw [e] at hm
  have hQs' := mul_le_mul_of_nonneg_left hQsle (mul_nonneg hD (add_pos h0 h1).le)
  rw [← hpU] at hm
  nlinarith

/-- Hands of one strength gain nothing by betting. -/
theorem check_bound (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = share (a i) (d j)) {b : ℝ} (hb : 0 ≤ b)
    (z : ι → ℝ) (hz : ∀ m, 0 ≤ z m) (α : ℝ) (hα : ∀ m, z m ≠ 0 → a m = α) :
    G.bet b z ≤ G.bet 0 z := by
  rw [G.bet_zero hz]
  unfold River.bet
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (G.q_pos j).le
  have hn : G.n z j = ∑ m, z m := by simp [River.n, (hG _ j).1]
  have he : G.e z j = share α (d j) * ∑ m, z m := by
    simp only [River.e, (hG _ j).2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : z m = 0
    · simp [h]
    · rw [hα m h]
  rw [hn, he]
  have hZ : 0 ≤ ∑ m, z m := Finset.sum_nonneg fun m _ => hz m
  unfold share
  split_ifs
  · rw [min_le_iff]; right; nlinarith
  · rw [min_le_iff]; right; nlinarith
  · rw [min_le_iff]; left; linarith

/-- Any piece with at most two hands can be moved to the menu at a cost of at most `tiesBound S l u` per unit of dealt
mass. -/
theorem piece_bound [DecidableEq ι] (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = share (a i) (d j))
    {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l b u : ℝ} (gap : IsGap S l u) (hlb : l < b) (hbu : b < u)
    (k1 k2 : ι) (z : ι → ℝ) (hz : ∀ m, 0 ≤ z m) (hsupp : ∀ m, m ≠ k1 → m ≠ k2 → z m = 0) :
    ∃ y : ℝ → ι → ℝ, (∀ s m, 0 ≤ y s m) ∧ (∀ m, ∑ s ∈ insert 0 S, y s m = z m) ∧
      G.bet b z ≤ ∑ s ∈ insert 0 S, G.bet s (y s) + tiesBound S l u * ∑ j, G.q j * G.n z j := by
  have hl : 0 ≤ l := gap.nonneg hS
  have hb : 0 < b := hl.trans_lt hlb
  have hD : 0 ≤ tiesBound S l u := by
    unfold tiesBound
    have := le_HS_right (l := l) (gap.mem_right hS) (hl.trans_lt (hlb.trans hbu))
    apply div_nonneg (sq_nonneg _)
    linarith
  have hmass : 0 ≤ ∑ j, G.q j * G.n z j := Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.q_pos j).le (Finset.sum_nonneg fun m _ => mul_nonneg (by rw [(hG m j).1]; norm_num) (hz m))
  -- checking everything
  have hcheck (α : ℝ) (hα : ∀ m, z m ≠ 0 → a m = α) :
      ∃ y : ℝ → ι → ℝ, (∀ s m, 0 ≤ y s m) ∧ (∀ m, ∑ s ∈ insert 0 S, y s m = z m) ∧
        G.bet b z ≤ ∑ s ∈ insert 0 S, G.bet s (y s) + tiesBound S l u * ∑ j, G.q j * G.n z j := by
    classical
    refine ⟨fun s => if s = 0 then z else 0, fun s m => ?_, fun m => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact hz m
      · exact le_rfl
    · have (s : ℝ) : (if s = 0 then z else 0) m = if s = 0 then z m else 0 := by split_ifs <;> rfl
      simp [this]
    · have : ∑ s ∈ insert 0 S, G.bet s (if s = 0 then z else 0) = G.bet 0 z := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs; simp [hs]
        · simp
      rw [this]
      have := check_bound G a d hG hb.le z hz α hα
      nlinarith [mul_nonneg hD hmass]
  by_cases h1 : z k1 = 0
  · exact hcheck (a k2) fun m hm => by
      by_cases e : m = k2
      · rw [e]
      · exact absurd (hsupp m (fun e' => hm (e' ▸ h1)) e) hm
  by_cases h2 : z k2 = 0
  · exact hcheck (a k1) fun m hm => by
      by_cases e : m = k1
      · rw [e]
      · exact absurd (hsupp m e (fun e' => hm (e' ▸ h2))) hm
  by_cases hk : a k1 = a k2
  · exact hcheck (a k1) fun m hm => by
      by_cases e : m = k1
      · rw [e]
      · by_cases e' : m = k2
        · rw [e', hk]
        · exact absurd (hsupp m e e') hm
  have hne : k1 ≠ k2 := fun e => hk (e ▸ rfl)
  have hz1 : 0 < z k1 := lt_of_le_of_ne (hz k1) (Ne.symm h1)
  have hz2 : 0 < z k2 := lt_of_le_of_ne (hz k2) (Ne.symm h2)
  have hrepr (i i' : ι) (hii : i ≠ i') (hs : ∀ m, m ≠ i → m ≠ i' → z m = 0) :
      z = emb i i' ![z i, z i'] := by
    funext m
    unfold emb
    by_cases e : m = i
    · subst e; simp [hii]
    · by_cases e' : m = i'
      · subst e'; simp [e]
      · simp [e, e', hs m e e']
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · rw [hrepr k2 k1 (Ne.symm hne) fun m h h' => hsupp m h' h]
    exact pair_bound G a d hG hS gap hlb hbu (Ne.symm hne) hlt hz2 hz1
  · rw [hrepr k1 k2 hne hsupp]
    exact pair_bound G a d hG hS gap hlb hbu hne hlt hz1 hz2

end TiesProof

/-- Theorem 5, upper bound. -/
theorem ties_upper {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (hG : G.Indep)
    {B : ℝ} {S : Finset ℝ} (hS : Menu B S) : G.loss B S ≤ maxGap S (tiesBound S) := by
  classical
  obtain ⟨a, d, hG⟩ := hG
  have hG' : ∀ i j, G.N i j = 1 ∧ G.E i j = TiesProof.share (a i) (d j) := hG
  have hδ : 0 ≤ maxGap S (tiesBound S) := by
    obtain ⟨l, u, hg, he⟩ := exists_maxGap hS (tiesBound S)
    rw [he]
    unfold tiesBound
    have hl := hg.nonneg hS
    have := TiesProof.le_HS_right (l := l) (hg.mem_right hS) (hl.trans_lt hg.2.2.1)
    apply div_nonneg (sq_nonneg _)
    linarith [hg.2.2.1]
  apply G.loss_le_of_replace hS hδ
  intro b hb hbB hbS x hx
  obtain ⟨l, u, hg, _, hlb, hbu, _, _⟩ := exists_gap hS hb hbB hbS
  obtain ⟨z, hz0, hzs, hzsum, hzbet⟩ := TiesProof.indep_pieces G a d hG hb.le x hx
  choose y hy hysum hybet using fun k : ι × ι =>
    TiesProof.piece_bound G a d hG' hS hg hlb hbu k.1 k.2 (z k) (hz0 k) (hzs k)
  refine ⟨fun s => ∑ k, y k s, fun s i => ?_, fun i => ?_, ?_⟩
  · show 0 ≤ (∑ k, y k s) i
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun k _ => hy k s i
  · simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [hysum, hzsum]
  · have hD : tiesBound S l u ≤ maxGap S (tiesBound S) := le_maxGap _ hg
    have hn : ∑ k, ∑ j, G.q j * G.n (z k) j = ∑ j, G.q j * G.n x j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← River.n_sum]
      congr 2
      funext i
      exact hzsum i
    have hmass : 0 ≤ ∑ j, G.q j * G.n x j := Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.q_pos j).le (Finset.sum_nonneg fun m _ =>
        mul_nonneg (by rw [(hG m j).1]; norm_num) (hx m))
    calc
      G.bet b x ≤ ∑ k, G.bet b (z k) := hzbet
      _ ≤ ∑ k, (∑ s ∈ insert 0 S, G.bet s (y k s) + tiesBound S l u * ∑ j, G.q j * G.n (z k) j) :=
        Finset.sum_le_sum fun k _ => hybet k
      _ = ∑ s ∈ insert 0 S, ∑ k, G.bet s (y k s) + tiesBound S l u * ∑ j, G.q j * G.n x j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn, Finset.sum_comm]
      _ ≤ ∑ s ∈ insert 0 S, G.bet s (∑ k, y k s) + maxGap S (tiesBound S) * ∑ j, G.q j * G.n x j :=
        add_le_add (Finset.sum_le_sum fun s _ => G.bet_sum_le Finset.univ s fun k => y k s)
          (mul_le_mul_of_nonneg_right hD hmass)

namespace TiesProof

end TiesProof

end

end BetSizing
