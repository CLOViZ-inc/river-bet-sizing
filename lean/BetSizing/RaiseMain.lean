import BetSizing.RaisePlan
import BetSizing.RaiseCore
import BetSizing.RaiseBound

/-! # Theorem 9 from `Split.RaiseSplit` and `Split.Bridge`

* `Assemble.le_take`, `Assemble.take_le`, `Assemble.take_empty`: `take` is the largest of its lines.
* `Assemble.replace_bridge`: the plan that `Bridge` gives (weights on `insert 0 T` and callers) is a replacement on
  the menu.
* `Assemble.bridge_step`: `Bridge` and `replace_bridge` together, in the form that `lossR_le_of_replace_callers` and
  `valueR_le_of_replace_callers` use.
* `raise_of`: Theorem 9. A missing size `b` lies in a gap `(l,u)`. Its value hands are split between `l` and `u` with
  the weights `lowWeight` and `highWeight` (`RaiseSplit`). The bluffs left over have mass `β`, and their cost
  `(1+b)/(1+2b) β = raiseRho B l b u` is at most `raiseBound B l u`.
-/

namespace BetSizing

open scoped BigOperators
open Set River Split

noncomputable section
set_option maxHeartbeats 4000000

namespace Assemble

/-! ## The lines of `take` -/

theorem take_bdd {R : Set ℝ} {s v M : ℝ} (hs : 0 ≤ s) (hR : ∀ r ∈ R, s ≤ r ∧ r ≤ M) :
    BddAbove ((fun r => (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - v)) '' insert s R) := by
  refine ⟨(1 + 2 * max s M) * (2 + |v|), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hr' : s ≤ r ∧ r ≤ max s M := by
    rcases hr with rfl | hr
    · exact ⟨le_rfl, le_max_left _ _⟩
    · exact ⟨(hR r hr).1, (hR r hr).2.trans (le_max_right _ _)⟩
  have h0 : 0 ≤ r := hs.trans hr'.1
  have h1 : (1 + 2 * s) / (1 + s + r) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (1 + 2 * s) / (1 + s + r) - v ≤ 2 + |v| := by linarith [neg_abs_le v]
  calc (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - v) ≤ (1 + 2 * r) * (2 + |v|) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hr'.2]) (by positivity)

theorem le_take {R : Set ℝ} {s v M : ℝ} (hs : 0 ≤ s) (hR : ∀ r ∈ R, s ≤ r ∧ r ≤ M) {r : ℝ}
    (hr : r ∈ insert s R) : (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - v) ≤ take R s v :=
  le_csSup (take_bdd hs hR) ⟨r, hr, rfl⟩

theorem take_le {R : Set ℝ} {s v a : ℝ}
    (h : ∀ r ∈ insert s R, (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - v) ≤ a) : take R s v ≤ a :=
  csSup_le ⟨_, s, mem_insert _ _, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

/-- Without raises, `E_s(y) = (1+2s)(1-y)`. -/
theorem take_empty {s v : ℝ} (hs : 0 ≤ s) : take ∅ s v = (1 + 2 * s) * (1 - v) := by
  have e : insert s (∅ : Set ℝ) = {s} := by ext; simp
  unfold take
  rw [e, Set.image_singleton, csSup_singleton]
  have : (1 + 2 * s) / (1 + s + s) = 1 := by
    rw [div_eq_one_iff_eq (by linarith)]
    ring
  rw [this]

/-- Raises to the amounts of `A`, closed in `(0,B]`, meet the standing assumption. -/
theorem raiseRule_common' {A : Set ℝ} {B : ℝ} (hK : ∃ K, IsClosed K ∧ A = K ∩ Ioc 0 B) :
    RaiseRule (common A) := by
  intro s hs
  obtain ⟨K, hKc, rfl⟩ := hK
  refine ⟨fun r hr => hr.2, ?_⟩
  have e : insert s (common (K ∩ Ioc 0 B) s) = insert s (K ∩ Icc s B) := by
    ext r
    simp only [mem_insert_iff, common, mem_ofPred_eq, mem_inter_iff, mem_Ioc, mem_Icc]
    constructor
    · rintro (h | ⟨⟨hK, _, hB⟩, hsr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hK, hsr.le, hB⟩
    · rintro (h | ⟨hK, hsr, hB⟩)
      · exact Or.inl h
      · rcases hsr.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨⟨hK, hs.trans h, hB⟩, h⟩
  rw [e]
  exact (isCompact_Icc.inter_left hKc).insert s

/-! ## From the plan of `Bridge` to a replacement on the menu -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem replace_bridge (G : River ι κ) {R : ℝ → Set ℝ} {S T : Finset ℝ} (hTS : T ⊆ S)
    (h0S : (0 : ℝ) ∉ S) (hRS : ∀ s ∈ S, BoundedRaises (R s) s) {x : ι → ℝ} {x' : ℝ → ι → ℝ}
    {c' : ℝ → ℝ → ι → ℝ} (hx' : ∀ s i, 0 ≤ x' s i) (hsum : ∀ i, ∑ s ∈ insert 0 T, x' s i = x i)
    (hc' : ∀ s ∈ T, c' s ∈ callers (x' s)) {Q : κ → ℝ}
    (hQ : ∀ j, Q j ≤ G.chk (x' 0) j + ∑ s ∈ T, G.raisePay (R s) s (x' s) (c' s) j) :
    ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
      ∑ j, G.q j * Q j ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) := by
  classical
  have h0T : (0 : ℝ) ∉ T := fun h => h0S (hTS h)
  have hsub : insert 0 T ⊆ insert 0 S := Finset.insert_subset_insert 0 hTS
  let y : ℝ → ι → ℝ := fun s => if s ∈ insert 0 T then x' s else 0
  have hy_in : ∀ s ∈ insert 0 T, y s = x' s := fun s hs => by
    show (if s ∈ insert 0 T then x' s else 0) = x' s
    simp only [hs, ite_true]
  have hy_out : ∀ s ∉ insert 0 T, y s = 0 := fun s hs => by
    show (if s ∈ insert 0 T then x' s else 0) = 0
    simp only [hs, ite_false]
  have hsumS (F : ℝ → (ι → ℝ) → ℝ) (hF : ∀ s ∈ insert 0 S, F s 0 = 0) :
      ∑ s ∈ insert 0 S, F s (y s) = ∑ s ∈ insert 0 T, F s (x' s) := by
    rw [← Finset.sum_subset hsub (fun s hs hsT => by rw [hy_out s hsT, hF s hs])]
    exact Finset.sum_congr rfl fun s hs => by rw [hy_in s hs]
  refine ⟨y, fun s i => ?_, fun i => ?_, ?_⟩
  · by_cases hs : s ∈ insert 0 T
    · rw [hy_in s hs]; exact hx' s i
    · rw [hy_out s hs]; exact le_rfl
  · rw [hsumS (fun _ z => z i) (fun _ _ => rfl)]
    exact hsum i
  · rw [hsumS (G.sizeWorthR R) (fun s hs => G.sizeWorthR_zero R s fun h0 =>
      hRS s ((Finset.mem_insert.mp hs).resolve_left h0)), G.sum_sizeWorthR h0T, G.bet_zero_eq_chk (hx' 0)]
    have hb : ∀ s ∈ T, ∑ j, G.q j * G.raisePay (R s) s (x' s) (c' s) j ≤ G.betR (R s) s (x' s) :=
      fun s hs => G.le_betR (hRS s (hTS hs)) (hx' s) (hc' s hs)
    calc ∑ j, G.q j * Q j
        ≤ ∑ j, G.q j * (G.chk (x' 0) j + ∑ s ∈ T, G.raisePay (R s) s (x' s) (c' s) j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ j) (G.q_pos j).le
      _ = ∑ j, G.q j * G.chk (x' 0) j + ∑ s ∈ T, ∑ j, G.q j * G.raisePay (R s) s (x' s) (c' s) j := by
          simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_comm
      _ ≤ _ := by linarith [Finset.sum_le_sum hb]

/-- `Bridge` and `replace_bridge` together: the bet `b` is replaced on the menu at the cost `δ`. -/
theorem bridge_step (h2 : Bridge) (G : River ι κ) (hG : G.IndepNoTies)
    {R : ℝ → Set ℝ} {S T : Finset ℝ} (hTS : T ⊆ S) (h0S : (0 : ℝ) ∉ S)
    (hRS : ∀ s ∈ S, BoundedRaises (R s) s) {b β δ : ℝ} {W : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hb : 0 < b) (hRb : ∀ r ∈ R b, b < r) (hRbc : IsCompact (insert b (R b)))
    (hT : ∀ s ∈ T, 0 < s ∧ (∀ r ∈ R s, s < r) ∧ IsCompact (insert s (R s)))
    (hβ : 0 ≤ β) (hW0 : 0 ≤ W 0) (hWT : ∀ s ∈ T, 0 < W s) (hWsum : ∑ s ∈ insert 0 T, W s = 1)
    (hmean : ∑ s ∈ T, W s * (s / (1 + s)) + β = b / (1 + b)) (hsplit : IsSplit (insert 0 T) W Y)
    (hineq : ∀ y ∈ Icc (0 : ℝ) 1,
      W 0 - Y 0 y + ∑ s ∈ T, W s * take (R s) s (Y s y / W s) ≤ take (R b) b y)
    (hβδ : (1 + b) / (1 + 2 * b) * β ≤ δ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {c : ℝ → ι → ℝ}
    (hc : c ∈ callers x) :
    ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
      ∑ j, G.q j * G.raisePay (R b) b x c j ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) +
        δ * ∑ j, G.q j * G.n x j := by
  obtain ⟨x', c', hx', hsum, hc', hpay⟩ :=
    h2 G hG R b β T W Y hb hRb hRbc hT hβ hW0 hWT hWsum hmean hsplit hineq x c hx hc
  set K := (1 + b) / (1 + 2 * b) * β * ∑ i, x i with hKdef
  obtain ⟨y, hy, hys, hle⟩ := replace_bridge G hTS h0S hRS hx' hsum hc'
    (Q := fun j => G.raisePay (R b) b x c j - K) (fun j => by unfold River.chk; linarith [hpay j])
  refine ⟨y, hy, hys, ?_⟩
  have hn : ∀ j, G.n x j = ∑ i, x i := by
    obtain ⟨a, d, h⟩ := hG
    intro j
    simp [River.n, (h _ j).2.1]
  have hx0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hK : K ≤ δ * ∑ i, x i := mul_le_mul_of_nonneg_right hβδ hx0
  have hq : 0 ≤ ∑ j, G.q j := Finset.sum_nonneg fun j _ => (G.q_pos j).le
  have e1 : ∑ j, G.q j * G.raisePay (R b) b x c j =
      ∑ j, G.q j * (G.raisePay (R b) b x c j - K) + K * ∑ j, G.q j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, G.q j * G.n x j = (∑ i, x i) * ∑ j, G.q j := by
    simp only [hn]
    rw [← Finset.sum_mul, mul_comm]
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_right hK hq
  nlinarith

/-! ## Part 1 of Theorem 9 -/

theorem raise_part1 (h1 : RaiseSplit) (h2 : Bridge) (B : ℝ) (S : Finset ℝ) (A : Set ℝ) (hS : Menu B S)
    (hA : A ⊆ Ioc 0 B) (hBA : B ∈ A) (hK : ∃ K, IsClosed K ∧ A = K ∩ Ioc 0 B)
    (hgap : ∀ l u, IsGap S l u → Ioo l u ⊆ A ∨ Ioo l u ∩ A = ∅) :
    ∀ r ∈ lossesR (common A) B S, r ≤ maxGap S (raiseBound B) := by
  classical
  rintro _ ⟨m, n, G, hG, rfl⟩
  have hB : 0 < B := (hS.2 B hS.1).1
  have hRule := raiseRule_common' hK
  have h0S : (0 : ℝ) ∉ S := fun h => lt_irrefl 0 (hS.2 0 h).1
  have hRS : ∀ s ∈ S, BoundedRaises (common A s) s :=
    fun s hs => boundedRaises_of_rule hRule (hS.2 s hs).1
  have hδ : 0 ≤ maxGap S (raiseBound B) := by
    obtain ⟨l, u, _, he⟩ := exists_maxGap hS (raiseBound B)
    rw [he, raiseBound]
    exact sq_nonneg _
  apply G.lossR_le_of_replace_callers hS (fun s hs _ => boundedRaises_of_rule hRule hs) hδ
  intro b hb0 hbB hbS x hx c hc
  obtain ⟨l, u, hg, hl0, hlb, hbu, huS, huB⟩ := exists_gap hS hb0 hbB hbS
  obtain ⟨Z, hZ0, hZm, hZm', hZ⟩ := h1 B l b u A hl0 hlb hbu huB hA hBA hK (hgap l u hg)
  have hu0 : 0 < u := by linarith
  have hWl0 : 0 < lowWeight B l b u := by
    unfold lowWeight
    exact div_pos (mul_pos (sub_pos.mpr hbu) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hWu0 : 0 < highWeight B l b u := by
    unfold highWeight
    exact div_pos (mul_pos (sub_pos.mpr hlb) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hWsum : lowWeight B l b u + highWeight B l b u = 1 := by
    unfold lowWeight highWeight
    have h1 : u - l ≠ 0 := by linarith
    have h2 : 1 + B + b ≠ 0 := by linarith
    field_simp
    ring
  have hmean : lowWeight B l b u * (l / (1 + l)) + highWeight B l b u * (u / (1 + u)) +
      B * (b - l) * (u - b) / ((1 + b) * (1 + l) * (1 + u) * (1 + B + b)) = b / (1 + b) := by
    unfold lowWeight highWeight
    have h1 : u - l ≠ 0 := by linarith
    have h2 : 1 + B + b ≠ 0 := by linarith
    have h3 : 1 + l ≠ 0 := by linarith
    have h4 : 1 + u ≠ 0 := by linarith
    have h5 : 1 + b ≠ 0 := by linarith
    field_simp
    ring
  have hβδ : (1 + b) / (1 + 2 * b) * (B * (b - l) * (u - b) / ((1 + b) * (1 + l) * (1 + u) * (1 + B + b)))
      ≤ maxGap S (raiseBound B) := by
    have e : (1 + b) / (1 + 2 * b) * (B * (b - l) * (u - b) / ((1 + b) * (1 + l) * (1 + u) * (1 + B + b)))
        = raiseRho B l b u := by
      unfold raiseRho
      have h2 : 1 + B + b ≠ 0 := by linarith
      have h3 : 1 + l ≠ 0 := by linarith
      have h4 : 1 + u ≠ 0 := by linarith
      have h5 : 1 + b ≠ 0 := by linarith
      have h6 : 1 + 2 * b ≠ 0 := by linarith
      field_simp
    rw [e]
    exact (raiseRho_le hB hl0 hlb.le hbu.le).trans (le_maxGap _ hg)
  set Wl := lowWeight B l b u with hWl
  set Wu := highWeight B l b u with hWu
  set β := B * (b - l) * (u - b) / ((1 + b) * (1 + l) * (1 + u) * (1 + B + b)) with hβdef
  have hβ0 : 0 ≤ β :=
    div_nonneg (mul_nonneg (mul_nonneg hB.le (by linarith)) (by linarith)) (by positivity)
  have hbR := hRule b hb0
  have huR := hRule u hu0
  rcases hl0.eq_or_lt with hl | hl
  · -- `l = 0`: the part `Z` of the value hands is checked.
    subst hl
    have hnot : (0 : ℝ) ∉ ({u} : Finset ℝ) := by simpa using hu0.ne
    let W : ℝ → ℝ := fun s => if s = 0 then Wl else Wu
    let Y : ℝ → ℝ → ℝ := fun s y => if s = 0 then Z y else y - Z y
    have hW0 : W 0 = Wl := by simp [W]
    have hWu' : W u = Wu := by simp [W, hu0.ne']
    have hY0 : Y 0 = Z := funext fun y => by simp [Y]
    have hYu : Y u = fun y => y - Z y := funext fun y => by simp [Y, hu0.ne']
    refine bridge_step h2 G hG (T := {u}) (by simpa using huS) h0S hRS (W := W) (Y := Y) hb0
      hbR.1 hbR.2 (by simpa using ⟨hu0, huR.1, huR.2⟩) hβ0 (by rw [hW0]; exact hWl0.le)
      (by simpa [hWu'] using hWu0) ?_ ?_ ?_ ?_ hβδ hx hc
    · rw [Finset.sum_insert hnot, Finset.sum_singleton, hW0, hWu']
      exact hWsum
    · rw [Finset.sum_singleton, hWu']
      simpa using hmean
    · refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs y hy => ?_, fun y hy => ?_⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · rw [hY0]; exact hZm
        · rw [Finset.mem_singleton.mp hs, hYu]; exact hZm'
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · rw [hY0]; exact hZ0
        · rw [Finset.mem_singleton.mp hs, hYu]; simp [hZ0]
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · rw [hY0, hW0]; exact (hZ y hy).1
        · rw [Finset.mem_singleton.mp hs, hYu, hWu']; exact (hZ y hy).2.1
      · rw [Finset.sum_insert hnot, Finset.sum_singleton, hY0, hYu]
        ring
    · intro y hy
      rw [Finset.sum_singleton, hW0, hY0, hWu', hYu]
      have hmain := (hZ y hy).2.2
      have hc0 : Wl - Z y ≤ Wl * take (common A 0) 0 (Z y / Wl) := by
        have hle := le_take (R := common A 0) (v := Z y / Wl) (M := B) le_rfl
          (fun r hr => ⟨(hA hr.1).1.le, (hA hr.1).2⟩) (mem_insert 0 _)
        have e : (1 + 2 * (0 : ℝ)) * ((1 + 2 * 0) / (1 + 0 + 0) - Z y / Wl) = 1 - Z y / Wl := by ring
        rw [e] at hle
        have := mul_le_mul_of_nonneg_left hle hWl0.le
        rwa [mul_sub, mul_one, mul_div_cancel₀ _ hWl0.ne'] at this
      linarith
  · -- `l > 0`: the part `Z` of the value hands bets `l`.
    have hlu : l < u := hlb.trans hbu
    have hnot1 : (0 : ℝ) ∉ ({l, u} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hl.ne, hu0.ne⟩
    have hnot2 : l ∉ ({u} : Finset ℝ) := by simpa using hlu.ne
    let W : ℝ → ℝ := fun s => if s = l then Wl else if s = u then Wu else 0
    let Y : ℝ → ℝ → ℝ := fun s y => if s = l then Z y else if s = u then y - Z y else 0
    have hW0 : W 0 = 0 := by simp [W, hl.ne, hu0.ne]
    have hWl' : W l = Wl := by simp [W]
    have hWu' : W u = Wu := by simp [W, hlu.ne']
    have hY0 : Y 0 = fun _ => 0 := funext fun y => by simp [Y, hl.ne, hu0.ne]
    have hYl : Y l = Z := funext fun y => by simp [Y]
    have hYu : Y u = fun y => y - Z y := funext fun y => by simp [Y, hlu.ne']
    have hTS : ({l, u} : Finset ℝ) ⊆ S := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact (Finset.mem_insert.mp hg.1).resolve_left hl.ne'
      · exact huS
    have hlR := hRule l hl
    refine bridge_step h2 G hG (T := {l, u}) hTS h0S hRS (W := W) (Y := Y) hb0 hbR.1 hbR.2
      ?_ hβ0 (by rw [hW0]) ?_ ?_ ?_ ?_ ?_ hβδ hx hc
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨hl, hlR.1, hlR.2⟩
      · exact ⟨hu0, huR.1, huR.2⟩
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [hWl']; exact hWl0
      · rw [hWu']; exact hWu0
    · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, hW0, hWl', hWu']
      linarith
    · rw [Finset.sum_insert hnot2, Finset.sum_singleton, hWl', hWu']
      linarith
    · refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs y hy => ?_, fun y hy => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rw [hY0]; exact monotoneOn_const
        · rw [hYl]; exact hZm
        · rw [hYu]; exact hZm'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rw [hY0]
        · rw [hYl]; exact hZ0
        · rw [hYu]; simp [hZ0]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rw [hY0, hW0]
        · rw [hYl, hWl']; exact (hZ y hy).1
        · rw [hYu, hWu']; exact (hZ y hy).2.1
      · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton, hY0, hYl, hYu]
        ring
    · intro y hy
      rw [Finset.sum_insert hnot2, Finset.sum_singleton, hW0, hY0, hWl', hYl, hWu', hYu]
      have := (hZ y hy).2.2
      linarith

end Assemble

/-- Theorem 9, from the two halves of its proof. -/
theorem raise_of (h1 : RaiseSplit) (h2 : Bridge) : Statements.Raise :=
  ⟨fun B S A hS hA hBA hK hgap => Assemble.raise_part1 h1 h2 B S A hS hA hBA hK hgap,
    fun _ _ _ hl hlu huB => raiseBound_lt_indepBound hl hlu huB,
    fun _ _ hl hlu => raiseBound_tendsto hl hlu⟩

end

end BetSizing
