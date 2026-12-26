import BetSizing.Balanced

/-! # Common frame of the upper bounds with a raise

* `lossR_le_of_replace_callers`: as `lossR_le_of_replace`, but the replacement may depend on how IP calls raises at the
  missing size (the supremum in `betR` need not be attained).
* Payoffs in independent deals without ties: `n` is the mass, and the equity of weak and strong parts.
-/

namespace BetSizing.River

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

noncomputable section

set_option maxHeartbeats 1600000

theorem n_nonneg' {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : κ) : 0 ≤ G.n x j := by
  simpa [G.n_z] using G.n_mono (x := 0) hx j

theorem e_nonneg' {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : κ) : 0 ≤ G.e x j := by
  simpa [G.e_z] using G.e_mono (x := 0) hx j

theorem e_le_n {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : κ) : G.e x j ≤ G.n x j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (G.E_le i j) (hx i)

theorem bet_zero_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ G.bet 0 x := by
  rw [G.bet_zero hx]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (G.q_pos j).le (sub_nonneg.mpr (G.e_le_n hx j))

/-- Replacement against each way of calling raises at the missing size. -/
theorem lossR_le_of_replace_callers {R : ℝ → Set ℝ} {B δ : ℝ} {S : Finset ℝ}
    (hS : Menu B S) (hR : ∀ s, 0 < s → s ≤ B → BoundedRaises (R s) s) (hδ : 0 ≤ δ)
    (h : ∀ b, 0 < b → b ≤ B → b ∉ S → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ c ∈ callers x,
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        ∑ j, G.q j * G.raisePay (R b) b x c j ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) +
          δ * ∑ j, G.q j * G.n x j) :
    G.lossR R B S ≤ δ := by
  have hRS : ∀ s ∈ S, BoundedRaises (R s) s := fun s hs => hR s (hS.2 s hs).1 (hS.2 s hs).2
  apply le_of_forall_pos_le_add
  intro ε hε
  apply G.lossR_le_of_replace hS hRS (by linarith)
  intro b hb0 hbB hbS x hx
  set M := ∑ j, G.q j * G.n x j with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (G.q_pos j).le (G.n_nonneg' hx j)
  rcases hM0.eq_or_lt with hMz | hMp
  · -- nothing is dealt against `x`: check it
    obtain ⟨y, hy, hys, hle⟩ := G.replace_here (R := R) (δ := δ + ε) hRS (Finset.mem_insert_self 0 S)
      (by linarith) x hx
    refine ⟨y, hy, hys, le_trans ?_ hle⟩
    have h1 : G.betR (R b) b x ≤ 0 :=
      ((G.betR_le (hR b hb0 hbB) hx).trans (G.bet_le x)).trans hMz.symm.le
    have h2 : 0 ≤ G.sizeWorthR R 0 x := by
      simp only [sizeWorthR, if_true]
      exact G.bet_zero_nonneg hx
    linarith
  · have hlt : G.betR (R b) b x - ε * M < G.betR (R b) b x := by nlinarith
    obtain ⟨_, ⟨c, hc, rfl⟩, hcv⟩ := exists_lt_of_lt_csSup
      ((Set.image_nonempty).mpr ⟨0, callers_zero_mem hx⟩) hlt
    obtain ⟨y, hy, hys, hle⟩ := h b hb0 hbB hbS x hx c hc
    exact ⟨y, hy, hys, by linarith⟩

/-- `valueR F ≤ valueR S + δ` from replacements against each way of calling raises. -/
theorem valueR_le_of_replace_callers {R : ℝ → Set ℝ} {F S : Finset ℝ} {δ : ℝ}
    (hF : 0 ∉ F) (hS : 0 ∉ S) (hRF : ∀ s ∈ F, BoundedRaises (R s) s)
    (hRS : ∀ s ∈ S, BoundedRaises (R s) s) (hδ : 0 ≤ δ)
    (h : ∀ b ∈ F, b ∉ S → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ c ∈ callers x,
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        ∑ j, G.q j * G.raisePay (R b) b x c j ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) +
          δ * ∑ j, G.q j * G.n x j) :
    G.valueR R F ≤ G.valueR R S + δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [add_assoc]
  apply G.valueR_le_of_replacements (δ := δ + ε) hF hS hRS
  intro b hb x hx
  by_cases hbS : b ∈ insert 0 S
  · exact G.replace_here hRS hbS (by linarith) x hx
  have hb0 : b ≠ 0 := fun e => hbS (e ▸ Finset.mem_insert_self 0 S)
  have hbF : b ∈ F := (Finset.mem_insert.mp hb).resolve_left hb0
  have hbS' : b ∉ S := fun h' => hbS (Finset.mem_insert_of_mem h')
  have hRb := hRF b hbF
  set M := ∑ j, G.q j * G.n x j with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (G.q_pos j).le (G.n_nonneg' hx j)
  rw [show G.sizeWorthR R b x = G.betR (R b) b x from if_neg hb0]
  rcases hM0.eq_or_lt with hMz | hMp
  · obtain ⟨y, hy, hys, hle⟩ := G.replace_here (R := R) (δ := δ + ε) hRS (Finset.mem_insert_self 0 S)
      (by linarith) x hx
    refine ⟨y, hy, hys, le_trans ?_ hle⟩
    have h1 : G.betR (R b) b x ≤ 0 :=
      ((G.betR_le hRb hx).trans (G.bet_le x)).trans hMz.symm.le
    have h2 : 0 ≤ G.sizeWorthR R 0 x := by
      simp only [sizeWorthR, if_true]
      exact G.bet_zero_nonneg hx
    linarith
  · have hlt : G.betR (R b) b x - ε * M < G.betR (R b) b x := by nlinarith
    obtain ⟨_, ⟨c, hc, rfl⟩, hcv⟩ := exists_lt_of_lt_csSup
      ((Set.image_nonempty).mpr ⟨0, callers_zero_mem hx⟩) hlt
    obtain ⟨y, hy, hys, hle⟩ := h b hbF hbS' x hx c hc
    beta_reduce at hcv
    exact ⟨y, hy, hys, by linarith [add_mul δ ε M]⟩

/-- A lower bound for a sum of two infima. -/
theorem le_sInf_add_sInf {A : ℝ} {S₁ S₂ : Set ℝ} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (h : ∀ v₁ ∈ S₁, ∀ v₂ ∈ S₂, A ≤ v₁ + v₂) : A ≤ sInf S₁ + sInf S₂ := by
  have : A - sInf S₂ ≤ sInf S₁ := by
    apply le_csInf h₁
    intro v₁ hv₁
    have : A - v₁ ≤ sInf S₂ := le_csInf h₂ fun v₂ hv₂ => by linarith [h v₁ hv₁ v₂ hv₂]
    linarith
  linarith

theorem raisePay_eq_sInf (R : Set ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) :
    G.raisePay R s x c j = sInf (G.responses R s x c j) := rfl

theorem mem_responses_fold (R : Set ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) :
    G.n x j ∈ G.responses R s x c j := Or.inl (by simp)

theorem mem_responses_call (R : Set ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) :
    (1 + s) * G.n x j - (1 + 2 * s) * G.e x j ∈ G.responses R s x c j := Or.inl (by simp)

theorem mem_responses_raise {R : Set ℝ} (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) {r : ℝ}
    (hr : r ∈ R) :
    -s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j ∈ G.responses R s x c j :=
  Or.inr ⟨r, hr, rfl⟩

/-- The three kinds of responses. -/
theorem responses_cases {R : Set ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ} {v : ℝ}
    (hv : v ∈ G.responses R s x c j) :
    v = G.n x j ∨ v = (1 + s) * G.n x j - (1 + 2 * s) * G.e x j ∨
      ∃ r ∈ R, v = -s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j := by
  rcases hv with hv | ⟨r, hr, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨r, hr, rfl⟩)

/-- What checking `y` is worth against `j`. -/
def chk (y : ι → ℝ) (j : κ) : ℝ := G.n y j - G.e y j

theorem bet_zero_eq_chk {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) : G.bet 0 y = ∑ j, G.q j * G.chk y j :=
  G.bet_zero hy

/-- Two target sizes `l < u` of the menu plus checking: `x` is replaced by `y0` (checked), `yl` at `l` (checked as
well if `l = 0`) and `yu` at `u`, with callers `cl` and `cu`. -/
theorem replace_two {R : ℝ → Set ℝ} {S : Finset ℝ} {l u : ℝ} (hl : l ∈ insert 0 S) (hu : u ∈ S)
    (hl0 : 0 ≤ l) (hlu : l < u)
    (hRS : ∀ s ∈ S, BoundedRaises (R s) s)
    {x y0 yl yu : ι → ℝ} (h0 : ∀ i, 0 ≤ y0 i) (hyl : ∀ i, 0 ≤ yl i) (hyu : ∀ i, 0 ≤ yu i)
    (hx : ∀ i, y0 i + yl i + yu i = x i) {cl cu : ℝ → ι → ℝ} (hcl : cl ∈ callers yl) (hcu : cu ∈ callers yu)
    {Q : κ → ℝ}
    (hQ : ∀ j, Q j ≤ G.chk y0 j + (if l = 0 then G.chk yl j else G.raisePay (R l) l yl cl j) +
      G.raisePay (R u) u yu cu j) :
    ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
      ∑ j, G.q j * Q j ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) := by
  classical
  have hu0 : 0 < u := hl0.trans_lt hlu
  have hul : u ≠ l := hlu.ne'
  have hu0' : u ≠ 0 := hu0.ne'
  let y : ℝ → ι → ℝ := fun s => (if s = 0 then y0 else 0) + (if s = l then yl else 0) +
    (if s = u then yu else 0)
  have hyapp (s : ℝ) (i : ι) : y s i = (if s = 0 then y0 i else 0) + (if s = l then yl i else 0) +
      (if s = u then yu i else 0) := by
    simp only [y, Pi.add_apply]
    split_ifs <;> simp
  have hT : (insert 0 (insert l {u}) : Finset ℝ) ⊆ insert 0 S := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact hl
    · exact Finset.mem_insert_of_mem hu
  have hzero (s : ℝ) (hs : s ∉ (insert 0 (insert l {u}) : Finset ℝ)) : y s = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    ext i
    rw [hyapp]
    simp [hs.1, hs.2.1, hs.2.2]
  have hRu : BoundedRaises (R u) u := hRS u hu
  have hsumT (F : ℝ → (ι → ℝ) → ℝ) (hF : ∀ s ∈ insert 0 S, F s 0 = 0) :
      ∑ s ∈ insert 0 S, F s (y s) = ∑ s ∈ (insert 0 (insert l {u}) : Finset ℝ), F s (y s) := by
    symm
    apply Finset.sum_subset hT
    intro s hs hsT
    rw [hzero s hsT, hF s hs]
  refine ⟨y, fun s i => ?_, fun i => ?_, ?_⟩
  · rw [hyapp]
    have := h0 i; have := hyl i; have := hyu i
    split_ifs <;> linarith
  · rw [hsumT (fun _ z => z i) (fun _ _ => rfl)]
    by_cases hl' : l = 0
    · subst hl'
      rw [Finset.insert_eq_of_mem (by simp), Finset.sum_insert (by simpa using hu0'.symm),
        Finset.sum_singleton, hyapp, hyapp]
      simp [hu0', Ne.symm hu0']
      linarith [hx i]
    · rw [Finset.sum_insert (by simp [Ne.symm hl', Ne.symm hu0']), Finset.sum_insert (by simpa using hul.symm),
        Finset.sum_singleton, hyapp, hyapp, hyapp]
      simp [hl', hu0', hul, Ne.symm hl', Ne.symm hul, Ne.symm hu0']
      linarith [hx i]
  · rw [hsumT (G.sizeWorthR R) (fun s hs => G.sizeWorthR_zero R s fun h0 =>
      hRS s ((Finset.mem_insert.mp hs).resolve_left h0))]
    have hpu : ∑ j, G.q j * G.raisePay (R u) u yu cu j ≤ G.sizeWorthR R u yu := by
      simp only [sizeWorthR, hu0', if_false]
      exact G.le_betR hRu hyu hcu
    by_cases hl' : l = 0
    · subst hl'
      rw [Finset.insert_eq_of_mem (by simp), Finset.sum_insert (by simpa using hu0'.symm),
        Finset.sum_singleton]
      have hy0 : y 0 = y0 + yl := by ext i; rw [hyapp]; simp [Ne.symm hu0']
      have hyu' : y u = yu := by ext i; rw [hyapp]; simp [hu0']
      rw [hy0, hyu']
      have hc : G.sizeWorthR R 0 (y0 + yl) = ∑ j, G.q j * (G.chk y0 j + G.chk yl j) := by
        simp only [sizeWorthR, if_true]
        rw [G.bet_zero_eq_chk (y := y0 + yl) (fun i => add_nonneg (h0 i) (hyl i))]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [chk, G.n_plus, G.e_plus]
        ring
      rw [hc]
      have hQ' : ∀ j, Q j ≤ G.chk y0 j + G.chk yl j + G.raisePay (R u) u yu cu j := by
        intro j; simpa using hQ j
      calc ∑ j, G.q j * Q j ≤ ∑ j, G.q j * (G.chk y0 j + G.chk yl j + G.raisePay (R u) u yu cu j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ' j) (G.q_pos j).le
        _ = ∑ j, G.q j * (G.chk y0 j + G.chk yl j) + ∑ j, G.q j * G.raisePay (R u) u yu cu j := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := by linarith
    · rw [Finset.sum_insert (by simp [Ne.symm hl', Ne.symm hu0']), Finset.sum_insert (by simpa using hul.symm),
        Finset.sum_singleton]
      have hy0 : y 0 = y0 := by ext i; rw [hyapp]; simp [Ne.symm hl', Ne.symm hu0']
      have hyl' : y l = yl := by ext i; rw [hyapp]; simp [hl', hul.symm]
      have hyu' : y u = yu := by ext i; rw [hyapp]; simp [hu0', hul]
      rw [hy0, hyl', hyu']
      have hRl : BoundedRaises (R l) l := hRS l ((Finset.mem_insert.mp hl).resolve_left hl')
      have hpl : ∑ j, G.q j * G.raisePay (R l) l yl cl j ≤ G.sizeWorthR R l yl := by
        simp only [sizeWorthR, hl', if_false]
        exact G.le_betR hRl hyl hcl
      have hc : G.sizeWorthR R 0 y0 = ∑ j, G.q j * G.chk y0 j := by
        simp only [sizeWorthR, if_true]
        exact G.bet_zero_eq_chk h0
      rw [hc]
      have hQ' : ∀ j, Q j ≤ G.chk y0 j + G.raisePay (R l) l yl cl j + G.raisePay (R u) u yu cu j := by
        intro j; simpa [hl'] using hQ j
      calc ∑ j, G.q j * Q j ≤ ∑ j, G.q j * (G.chk y0 j + G.raisePay (R l) l yl cl j +
            G.raisePay (R u) u yu cu j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ' j) (G.q_pos j).le
        _ = ∑ j, G.q j * G.chk y0 j + ∑ j, G.q j * G.raisePay (R l) l yl cl j +
            ∑ j, G.q j * G.raisePay (R u) u yu cu j := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := by linarith

end

end BetSizing.River

namespace BetSizing

open scoped BigOperators
open River

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Independent deals without ties, with strengths `a` and `d`. -/
def NoTies (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ) : Prop :=
  ∀ i j, a i ≠ d j ∧ G.N i j = 1 ∧ G.E i j = if a i < d j then 1 else 0

theorem NoTies.n_eq {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (h : NoTies G a d) (x : ι → ℝ) (j : κ) :
    G.n x j = ∑ i, x i := by
  simp [River.n, (h · j |>.2.1)]

theorem NoTies.hE {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (h : NoTies G a d) :
    ∀ i j, G.E i j = if a i < d j then 1 else 0 := fun i j => (h i j).2.2

/-- The equity of a strong part: what it holds of the beaten hands is the excess of its mass over the unbeaten ones. -/
theorem strongPart_equity (G : River ι κ) (a : ι → ℝ) (d : κ → ℝ)
    (hG : ∀ i j, G.E i j = if a i < d j then 1 else 0)
    {z c : ι → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ z i)
    (hstrong : ∀ i i', a i < a i' → 0 < c i → c i' = z i') (j : κ) :
    G.e c j = max 0 (G.e z j - (∑ i, z i) + ∑ i, c i) := by
  have hw : ∀ i, 0 ≤ (z - c) i ∧ (z - c) i ≤ z i := fun i =>
    ⟨sub_nonneg.mpr (hc i).2, sub_le_self _ (hc i).1⟩
  have hweak : ∀ i i', a i < a i' → 0 < (z - c) i' → (z - c) i = z i := by
    intro i i' hii hpos
    have hci : c i = 0 := by
      by_contra hne
      have := hstrong i i' hii (lt_of_le_of_ne (hc i).1 (Ne.symm hne))
      simp [this] at hpos
    simp [hci]
  have he := weakCut_equity G a d hG hw hweak j
  have hsplit := G.e_plus c (z - c) j
  rw [show c + (z - c) = z by ext; simp] at hsplit
  have hs : (∑ i, (z - c) i) = (∑ i, z i) - ∑ i, c i := by simp [Finset.sum_sub_distrib]
  rw [hs] at he
  rcases le_total (G.e z j) ((∑ i, z i) - ∑ i, c i) with h | h
  · rw [min_eq_right h] at he
    rw [max_eq_left (by linarith)]
    linarith
  · rw [min_eq_left h] at he
    rw [max_eq_right (by linarith)]
    linarith

end

end BetSizing
