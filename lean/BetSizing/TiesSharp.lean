import BetSizing.TiesUpper

/-! # Theorem 5, sharpness, and the theorem

The game of the paper: IP holds a strong and a weak hand in the ratio `1 : 2b` with `1 + 2b = √((1+2l)(1+2u))`; OOP
ties the weak hand, lies between, or beats both, with the weights `1 - d/2`, `(a+d-1)/2`, `(1-a)/2`, where
`d = 1/H_S(l,u)` and `a = d(l+u)`. OOP hands of weight zero are left out, so OOP has two or three hands. -/

namespace BetSizing

open scoped BigOperators

noncomputable section

namespace TiesProof

/-- An independent deal given by weights and strengths. -/
def indepGame {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) (a : Fin m → ℝ) (d : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hm : 0 < m) (hn : 0 < n) : River (Fin m) (Fin n) where
  p := p
  q := q
  N := fun _ _ => 1
  E := fun i j => share (a i) (d j)
  p_pos := hp
  q_pos := hq
  E_nonneg := fun i j => by unfold share; split_ifs <;> norm_num
  E_le := fun i j => by unfold share; split_ifs <;> norm_num
  mass_pos := by
    have hm' : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => by simp [hp i, hq j]) hn') hm'

theorem indepGame_indep {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) (a : Fin m → ℝ) (d : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hm : 0 < m) (hn : 0 < n) :
    (indepGame p q a d hp hq hm hn).Indep :=
  ⟨a, d, fun _ _ => ⟨rfl, rfl⟩⟩

variable {κ : Type} [Fintype κ]

/-- The gain of betting over checking with two hands of an independent deal. -/
theorem gain_two (G : River (Fin 2) κ) (a : Fin 2 → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = share (a i) (d j)) (ha : a 1 < a 0)
    {s : ℝ} (hs : 0 ≤ s) (y : Fin 2 → ℝ) (hy0 : 0 < y 0) (hy1 : 0 ≤ y 1) :
    G.bet s y - G.bet 0 y = y 0 * pairGain (typeWeights G d (a 0) (a 1)).1 (typeWeights G d (a 0) (a 1)).2.1
      (typeWeights G d (a 0) (a 1)).2.2.1 (typeWeights G d (a 0) (a 1)).2.2.2 s (y 1 / y 0) := by
  have hN : ∀ i j, G.N i j = 1 := fun i j => (hG i j).1
  have hQ : 0 < ∑ j, G.q j := by
    have hne : (Finset.univ : Finset κ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := G.mass_pos
      simp [h] at this
    exact Finset.sum_pos (fun j _ => G.q_pos j) hne
  have hemb : ∀ z : Fin 2 → ℝ, emb 0 1 z = z := by
    intro z; funext m; fin_cases m <;> simp [emb]
  have hb (t : ℝ) (z : Fin 2 → ℝ) :
      G.bet t z = (restrict2 G 0 1 1 1 one_pos one_pos hN hQ).bet t z := by
    rw [← emb_bet G t z, hemb]
  have hsplit : y = y 0 • ![1, y 1 / y 0] := by
    ext k; fin_cases k
    · simp
    · simp; field_simp
  have hsm (t : ℝ) : (restrict2 G 0 1 1 1 one_pos one_pos hN hQ).bet t y =
      y 0 * (restrict2 G 0 1 1 1 one_pos one_pos hN hQ).bet t ![1, y 1 / y 0] := by
    conv_lhs => rw [hsplit]
    exact River.bet_smul _ _ hy0.le _
  have h := restrict_gain G a d hG ha (w0 := 1) (w1 := 1) (h0 := one_pos) (h1 := one_pos) (hN := hN)
    (hQ := hQ) hs (div_nonneg hy1 hy0.le)
  rw [hb, hb, hsm, hsm, ← mul_sub, h]

/-- Checking is linear. -/
theorem bet_zero_sum {ι : Type} [Fintype ι] (G : River ι κ) (A : Finset ℝ) (x : ℝ → ι → ℝ)
    (hx : ∀ s i, 0 ≤ x s i) :
    ∑ s ∈ A, G.bet 0 (x s) = ∑ i, (∑ s ∈ A, x s i) * G.checkPay i := by
  simp only [← G.sum_checkPay _ (hx _), Finset.sum_mul]
  exact Finset.sum_comm

/-- The game of the paper attains the bound of a gap with the largest bound. -/
theorem sharp_loss {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (gap : IsGap S l u)
    (hmax : maxGap S (tiesBound S) = tiesBound S l u) (G : River (Fin 2) κ) (d : κ → ℝ)
    (hG : ∀ i j, G.N i j = 1 ∧ G.E i j = share (![2, 0] i) (d j))
    (hp : G.p = ![1, √((1 + 2 * l) * (1 + 2 * u)) - 1])
    (hq : ∑ j, G.q j = 1)
    (hT : typeWeights G d 2 0 = (1 - 1 / HS S l u / 2, (1 / HS S l u * (l + u) + 1 / HS S l u - 1) / 2, 0,
      (1 - 1 / HS S l u * (l + u)) / 2)) :
    G.loss B S = maxGap S (tiesBound S) := by
  have hl : 0 ≤ l := gap.nonneg hS
  have hlu : l < u := gap.2.2.1
  have hu : u ∈ S := gap.mem_right hS
  have huB : u ≤ B := (hS.2 u hu).2
  have hu0 : 0 < u := hl.trans_lt hlu
  set H := HS S l u with hH
  have hHu : u + 1 / 2 ≤ H := le_HS_right hu hu0
  have hHs : l + u ≤ H := le_HS_sum S l u
  have hH0 : 0 < H := by linarith
  set dd := 1 / H with hdd
  set aa := dd * (l + u) with haa
  set lam := dd * (l * u) with hlam
  have hdd0 : 0 < dd := by positivity
  have hddu : dd * (u + 1 / 2) ≤ 1 := by
    rw [hdd, div_mul_eq_mul_div, one_mul, div_le_one hH0]; exact hHu
  have haa1 : aa ≤ 1 := by
    rw [haa, hdd, div_mul_eq_mul_div, one_mul, div_le_one hH0]; exact hHs
  have hlam0 : 0 ≤ lam := by positivity
  -- the size `b`
  set A := √(1 + 2 * l)
  set C := √(1 + 2 * u)
  have hA2 : A ^ 2 = 1 + 2 * l := Real.sq_sqrt (by positivity)
  have hC2 : C ^ 2 = 1 + 2 * u := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hAC : A < C := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hA1 : 1 ≤ A := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  set b := (√((1 + 2 * l) * (1 + 2 * u)) - 1) / 2 with hbdef
  have hbAC : 1 + 2 * b = A * C := by
    rw [hbdef, Real.sqrt_mul (by positivity)]; ring
  have hlb : l < b := by nlinarith
  have hbu : b < u := by nlinarith
  have hb0 : 0 < b := hl.trans_lt hlb
  -- the two hands, the strong one first
  have ha : (![2, 0] : Fin 2 → ℝ) 1 < (![2, 0] : Fin 2 → ℝ) 0 := by simp
  have hT' : typeWeights G d ((![2, 0] : Fin 2 → ℝ) 0) ((![2, 0] : Fin 2 → ℝ) 1) =
      (1 - dd / 2, (aa + dd - 1) / 2, 0, (1 - aa) / 2) := by
    simpa using hT
  have hq1 : 1 - dd / 2 + (aa + dd - 1) / 2 + 0 + (1 - aa) / 2 = 1 := by ring
  have hq2 : 0 ≤ (aa + dd - 1) / 2 := by
    have := HS_le_sum (S := S) hl hlu
    rw [haa, hdd]
    have : 1 ≤ 1 / H * (1 + l + u) := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hH0]; linarith
    linarith
  have hq4 : 0 ≤ (1 - aa) / 2 := by linarith
  -- prices: every size of the menu gains at most `lam` per unit of the strong hand
  have hprice (s : ℝ) (hs : s ∈ S) (r : ℝ) (hr : 0 ≤ r) :
      pairGain (1 - dd / 2) ((aa + dd - 1) / 2) 0 ((1 - aa) / 2) s r ≤ lam := by
    have hs0 : 0 < s := (hS.2 s hs).1
    have hk := pair_at_kinks hq1 hs0.le
    have hside : s ≤ l ∨ u ≤ s := gap.2.2.2 s (Finset.mem_insert_of_mem hs)
    have hsimp1 : 1 - dd / 2 + (aa + dd - 1) / 2 - (1 - aa) / 2 = aa := by ring
    have hsimp2 : 2 * (1 - (1 - dd / 2)) = dd := by ring
    rw [hsimp1, hsimp2] at hk
    have h := pair_le_price (q₁ := 1 - dd / 2) (μ := 0) (price := lam) hs0.le hr hq2 le_rfl hq4 hlam0 le_rfl ?_ ?_
    · simpa using h
    · rw [hk.2, zero_mul, add_zero]
      rcases hside with hsl | hus
      · have := Algebra.ties_extremal_low l u s dd hs0 hsl hlu.le hdd0.le hddu
        rw [hlam]; linarith
      · have hHs' : Hs s l u ≤ H := le_HS_size hs hus
        rw [Hs, ← Algebra.ties_closed_form l u s hs0] at hHs'
        have hden := tau_denom_pos hs0
        rw [div_le_iff₀ hden] at hHs'
        have := mul_le_mul_of_nonneg_left hHs' hdd0.le
        rw [← mul_assoc, show dd * H = 1 by rw [hdd]; field_simp, one_mul] at this
        rw [hlam, haa]
        nlinarith
    · rw [hk.1, zero_mul, add_zero, hlam, haa]
      have : 0 ≤ (s - l) * (s - u) := by
        rcases hside with hsl | hus
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hdd0.le this]
  -- the menu is worth at most checking plus `lam`
  have hG' : ∀ i j, G.N i j = 1 ∧ G.E i j = share ((![2, 0] : Fin 2 → ℝ) i) (d j) := hG
  have hmenu (s : ℝ) (hs : s ∈ S) (y : Fin 2 → ℝ) (hy : ∀ k, 0 ≤ y k) :
      G.bet s y ≤ G.bet 0 y + lam * y 0 := by
    rcases (hy 0).eq_or_lt with h0 | h0
    · have := check_bound G ![2, 0] d hG' (hS.2 s hs).1.le y hy 0 (fun m hm => by
        fin_cases m
        · exact absurd h0.symm hm
        · simp)
      rw [← h0]; linarith
    · have h := gain_two G ![2, 0] d hG' ha (hS.2 s hs).1.le y h0 (hy 1)
      rw [hT'] at h
      have := mul_le_mul_of_nonneg_left (hprice s hs (y 1 / y 0) (div_nonneg (hy 1) h0.le)) h0.le
      simp only at h
      linarith
  have hmass : G.mass = 1 + 2 * b := by
    rw [River.mass_eq]
    simp only [Fin.sum_univ_two, (hG _ _).1, mul_one, ← Finset.mul_sum, hq, hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one]
    rw [hbdef]; ring
  have hmass0 : 0 < G.mass := G.mass_pos
  have hpk : ∀ k, 0 ≤ G.p k := fun k => (G.p_pos k).le
  have hval : G.value S ≤ (∑ i, G.p i * G.checkPay i + lam) / G.mass := by
    apply G.value_le
    intro x hx
    rw [div_mul_cancel₀ _ hmass0.ne']
    calc
      ∑ s ∈ insert 0 S, G.bet s (x s) ≤ ∑ s ∈ insert 0 S, (G.bet 0 (x s) + lam * x s 0) := by
        apply Finset.sum_le_sum
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · linarith [mul_nonneg hlam0 (hx.1 0 0)]
        · exact hmenu s hs (x s) (hx.1 s)
      _ = ∑ i, G.p i * G.checkPay i + lam * G.p 0 := by
        rw [Finset.sum_add_distrib, bet_zero_sum G _ x hx.1, ← Finset.mul_sum, hx.2 0]
        simp only [hx.2]
      _ = _ := by rw [hp]; simp
  -- betting both hands at `b`
  have hb_mem : b ∈ Set.Ioc 0 B := ⟨hb0, (hbu.trans_le huB).le⟩
  have hvb : G.bet b G.p / G.mass ≤ G.valueAll B := by
    classical
    let x : ℝ → Fin 2 → ℝ := fun s => if s = b then G.p else 0
    have hx : x ∈ G.plans {b} := by
      refine ⟨fun s i => ?_, fun i => ?_⟩
      · dsimp [x]; split_ifs
        · exact hpk i
        · exact le_rfl
      · have hb0' : (0 : ℝ) ∉ ({b} : Finset ℝ) := by
          rw [Finset.mem_singleton]; exact hb0.ne
        rw [Finset.sum_insert hb0']
        simp [x, hb0.ne', hb0.ne]
    have h := G.le_value hx
    have hs : ∑ s ∈ insert 0 {b}, G.bet s (x s) = G.bet b G.p := by
      have hb0' : (0 : ℝ) ∉ ({b} : Finset ℝ) := by
          rw [Finset.mem_singleton]; exact hb0.ne
      rw [Finset.sum_insert hb0']
      simp [x, hb0.ne', hb0.ne]
    rw [hs] at h
    exact h.trans (G.value_le_valueAll (by simpa using hb_mem))
  have hgain : G.bet b G.p - G.bet 0 G.p = aa * b - dd * b ^ 2 := by
    have h := gain_two G ![2, 0] d hG' ha hb0.le G.p (by rw [hp]; simp) (hpk 1)
    rw [hT'] at h
    have hp0 : G.p 0 = 1 := by rw [hp]; simp
    have hp1 : G.p 1 = 2 * b := by rw [hp, hbdef]; simp; ring
    rw [hp0, hp1, div_one, one_mul] at h
    rw [h]
    have hk := (pair_at_kinks hq1 hb0.le).1
    have hsimp1 : 1 - dd / 2 + (aa + dd - 1) / 2 - (1 - aa) / 2 = aa := by ring
    have hsimp2 : 2 * (1 - (1 - dd / 2)) = dd := by ring
    rw [hsimp1, hsimp2] at hk
    rw [hbdef] at hk
    exact hk
  have hcheck : G.bet 0 G.p = ∑ i, G.p i * G.checkPay i := (G.sum_checkPay _ hpk).symm
  -- the loss
  have hlow : tiesBound S l u ≤ G.loss B S := by
    unfold River.loss
    have h1 : G.bet b G.p / G.mass - (∑ i, G.p i * G.checkPay i + lam) / G.mass ≤ G.loss B S := by
      unfold River.loss; linarith
    have e : G.bet b G.p / G.mass - (∑ i, G.p i * G.checkPay i + lam) / G.mass =
        dd * ((b - l) * (u - b)) / (1 + 2 * b) := by
      rw [← sub_div, hmass]
      congr 1
      rw [hlam, haa] at *
      linear_combination hgain + hcheck
    rw [e] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold tiesBound
    rw [← hH, hdd]
    have h4 : 4 * ((b - l) * (u - b)) = (C - A) ^ 2 * (1 + 2 * b) := by
      rw [hbAC]
      have el : l = (A ^ 2 - 1) / 2 := by linarith
      have eu : u = (C ^ 2 - 1) / 2 := by linarith
      have eb : b = (A * C - 1) / 2 := by linarith
      rw [el, eu, eb]; ring
    have hb1 : 0 < 1 + 2 * b := by linarith
    field_simp
    linarith [h4]
  exact le_antisymm (ties_upper G ⟨![2, 0], d, hG⟩ hS) (hmax ▸ hlow)

/-- For every menu some game with two IP hands and two or three OOP hands attains the bound. -/
theorem exists_sharp {B : ℝ} {S : Finset ℝ} (hS : Menu B S) :
    ∃ n ≤ 3, ∃ G : River (Fin 2) (Fin n), G.Indep ∧ G.loss B S = maxGap S (tiesBound S) := by
  obtain ⟨l, u, gap, hmax⟩ := exists_maxGap hS (tiesBound S)
  have hl : 0 ≤ l := gap.nonneg hS
  have hlu : l < u := gap.2.2.1
  have hu0 : 0 < u := hl.trans_lt hlu
  set H := HS S l u with hH
  have hHu : u + 1 / 2 ≤ H := le_HS_right (gap.mem_right hS) hu0
  have hHs : l + u ≤ H := le_HS_sum S l u
  have hH1 : H ≤ 1 + l + u := HS_le_sum hl hlu
  have hH0 : 0 < H := by linarith
  set q1 := 1 - 1 / H / 2 with hq1
  set q2 := (1 / H * (l + u) + 1 / H - 1) / 2 with hq2
  set q4 := (1 - 1 / H * (l + u)) / 2 with hq4
  have hq1p : 0 < q1 := by
    have : 1 / H < 2 := by rw [div_lt_iff₀ hH0]; linarith
    rw [hq1]; linarith
  have hq2n : 0 ≤ q2 := by
    have : 1 ≤ 1 / H * (1 + l + u) := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hH0]; linarith
    rw [hq2]; linarith
  have hq4n : 0 ≤ q4 := by
    have : 1 / H * (l + u) ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hH0]; linarith
    rw [hq4]; linarith
  have hq24 : 0 < q2 + q4 := by
    have : 0 < 1 / H := by positivity
    rw [hq2, hq4]; linarith
  set w := √((1 + 2 * l) * (1 + 2 * u)) - 1 with hw
  have hw0 : 0 < w := by
    have : 1 < √((1 + 2 * l) * (1 + 2 * u)) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    linarith
  have hp : ∀ i, 0 < (![1, w] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp [hw0]
  have hsum : q1 + q2 + q4 = 1 := by rw [hq1, hq2, hq4]; ring
  rcases hq2n.eq_or_lt with h2 | h2
  · -- no OOP hand between the two IP hands
    have h4 : 0 < q4 := by linarith
    have hq : ∀ j, 0 < (![q1, q4] : Fin 2 → ℝ) j := by intro j; fin_cases j <;> simp [hq1p, h4]
    let G := indepGame ![1, w] ![q1, q4] ![2, 0] ![0, 3] hp hq (by norm_num) (by norm_num)
    refine ⟨2, by norm_num, G, indepGame_indep _ _ _ _ _ _ _ _, ?_⟩
    apply sharp_loss hS gap hmax G ![0, 3] (fun _ _ => ⟨rfl, rfl⟩) rfl
    · simp [G, indepGame, Fin.sum_univ_two]; linarith
    · simp only [typeWeights, G, indepGame, Fin.sum_univ_two]
      norm_num
      simp only [hq1, hq2, hq4, one_div] at h2 h4 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  rcases hq4n.eq_or_lt with h4 | h4
  · -- no OOP hand beats both
    have hq : ∀ j, 0 < (![q1, q2] : Fin 2 → ℝ) j := by intro j; fin_cases j <;> simp [hq1p, h2]
    let G := indepGame ![1, w] ![q1, q2] ![2, 0] ![0, 1] hp hq (by norm_num) (by norm_num)
    refine ⟨2, by norm_num, G, indepGame_indep _ _ _ _ _ _ _ _, ?_⟩
    apply sharp_loss hS gap hmax G ![0, 1] (fun _ _ => ⟨rfl, rfl⟩) rfl
    · simp [G, indepGame, Fin.sum_univ_two]; linarith
    · simp only [typeWeights, G, indepGame, Fin.sum_univ_two]
      norm_num
      simp only [hq1, hq2, hq4, one_div] at h2 h4 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have hq : ∀ j, 0 < (![q1, q2, q4] : Fin 3 → ℝ) j := by
      intro j; fin_cases j <;> simp [hq1p, h2, h4]
    let G := indepGame ![1, w] ![q1, q2, q4] ![2, 0] ![0, 1, 3] hp hq (by norm_num) (by norm_num)
    refine ⟨3, le_rfl, G, indepGame_indep _ _ _ _ _ _ _ _, ?_⟩
    apply sharp_loss hS gap hmax G ![0, 1, 3] (fun _ _ => ⟨rfl, rfl⟩) rfl
    · simp [G, indepGame, Fin.sum_univ_three]; linarith
    · simp only [typeWeights, G, indepGame, Fin.sum_univ_three]
      norm_num
      simp only [hq1, hq2, hq4, one_div] at h2 h4 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith

end TiesProof

/-- Theorem 5. -/
theorem ties : Statements.Ties := by
  intro B S hS
  obtain ⟨n, hn, G, hG, hloss⟩ := TiesProof.exists_sharp hS
  refine ⟨⟨⟨2, n, G, hG, hloss.symm⟩, ?_⟩, n, hn, G, hG, hloss⟩
  rintro _ ⟨m, n, G, hG, rfl⟩
  exact ties_upper G hG hS

namespace TiesProof

end TiesProof

end

end BetSizing
