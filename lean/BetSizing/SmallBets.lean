import BetSizing.RaiseCore

/-! # Theorem 11: small bets

Part (1): a bet `b` with `B ≤ 1/2` or `b ≤ 1/(2B-1)` is replaced by checking and betting `B`. After `Lemma 8` (balanced
play at `b`), the strongest share `W_B = τ(b)/τ(B)` of the value hands goes to `B` together with all bluffs, the other
value hands check. -/

namespace BetSizing

open scoped BigOperators
open River

noncomputable section

set_option maxHeartbeats 1600000

/-- Part (1), the payoff against one OOP hand. `P` is the old payoff, bounded by fold, call and the raise to `B`;
`U = W_B V` and `K` is the mass of the callers of the raise to `B`. The two conclusions are the fold and the call of
the bet `B`. -/
theorem small1_real {b B Xm V Bl U K ez P : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hXm : Xm = V + Bl) (hUV : U ≤ V)
    (F1 : B * U = (1 + B) * Bl) (F2 : b * Xm = (1 + 2 * b) * Bl) (F3 : (1 + b + B) * K = (1 + 2 * b) * V)
    (F4 : V + 2 * B * U ≤ (1 + 2 * B) * K)
    (hPf : P ≤ Xm) (hPc : P ≤ (1 + b) * Xm - (1 + 2 * b) * ez)
    (hPr : P ≤ -b * Xm + (1 + b + B) * K - (1 + 2 * B) * max 0 (ez - Xm + K)) :
    P ≤ (V - U - ((ez - min Bl ez) - max 0 (ez - min Bl ez - V + U))) + (U + Bl) ∧
    P ≤ (V - U - ((ez - min Bl ez) - max 0 (ez - min Bl ez - V + U))) +
      ((1 + B) * (U + Bl) - (1 + 2 * B) * (max 0 (ez - min Bl ez - V + U) + min Bl ez)) := by
  have hr := le_trans hPr (by
    have := le_max_right 0 (ez - Xm + K)
    nlinarith : -b * Xm + (1 + b + B) * K - (1 + 2 * B) * max 0 (ez - Xm + K) ≤
      -b * Xm + (1 + b + B) * K - (1 + 2 * B) * (ez - Xm + K))
  rcases le_total ez Bl with h1 | h1
  · rw [min_eq_right h1, sub_self, show (0 : ℝ) - V + U = -(V - U) by ring,
      max_eq_left (by linarith)]
    constructor
    · linarith
    · nlinarith
  · rw [min_eq_left h1]
    rcases le_total (ez - Bl - V + U) 0 with h2 | h2
    · rw [max_eq_left h2]
      constructor <;> nlinarith
    · rw [max_eq_right h2]
      constructor <;> nlinarith

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Part (1) against one way of calling raises at `b`: `y0` is the part `f` that `Lemma 8` checks, `yl` the weaker
value hands (checked), `yu` the strongest share `W_B` of the value hands and all bluffs (bet `B`). -/
theorem small1_replace {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hG : NoTies G a d) {R : ℝ → Set ℝ}
    {b B : ℝ} (hb : 0 < b) (hbB : b < B) (hRb : ∀ r ∈ R b, b < r) (hRbc : IsCompact (insert b (R b)))
    (hBR : B ∈ R b) (hcond : 0 ≤ (B - b) * (1 - (2 * B - 1) * b))
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {c : ℝ → ι → ℝ} (hc : c ∈ callers x) :
    ∃ y0 yl yu : ι → ℝ, (∀ i, 0 ≤ y0 i) ∧ (∀ i, 0 ≤ yl i) ∧ (∀ i, 0 ≤ yu i) ∧
      (∀ i, y0 i + yl i + yu i = x i) ∧
      ∀ j, G.raisePay (R b) b x c j ≤ G.chk y0 j + G.chk yl j + G.raisePay ∅ B yu 0 j := by
  classical
  have hE := hG.hE
  have hB0 : 0 < B := hb.trans hbB
  obtain ⟨f, c', hf, -, hc', hsum, hstrong, hineq⟩ :=
    balanced (ι := ι) (κ := κ) G a d (fun i j => hG i j) b (R b) hb hRb hRbc x c hx hc
  set z : ι → ℝ := x - f with hzdef
  have hz : ∀ i, 0 ≤ z i := fun i => sub_nonneg.mpr (hf i).2
  set Xm := ∑ i, z i with hXmdef
  have hXm0 : 0 ≤ Xm := Finset.sum_nonneg fun i _ => hz i
  set Bl := b / (1 + 2 * b) * Xm with hBldef
  set V := Xm - Bl with hVdef
  have hBl0 : 0 ≤ Bl := by positivity
  have hBlX : Bl ≤ Xm := by
    rw [hBldef]
    exact mul_le_of_le_one_left hXm0 ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨w, hw, hwsum, hwweak⟩ := exists_weakCut a z hz hBl0 hBlX
  set v := z - w with hvdef
  have hv : ∀ i, 0 ≤ v i := fun i => sub_nonneg.mpr (hw i).2
  have hvsum : ∑ i, v i = V := by simp [v, Finset.sum_sub_distrib, hwsum, hVdef, hXmdef]
  set WB := b * (1 + B) / ((1 + b) * B) with hWBdef
  have hWB0 : 0 ≤ WB := by positivity
  have hWB1 : WB ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  set U := WB * V with hUdef
  have hV0 : 0 ≤ V := by linarith
  have hU0 : 0 ≤ U := mul_nonneg hWB0 hV0
  have hUV : U ≤ V := mul_le_of_le_one_left hV0 hWB1
  obtain ⟨vB, hvB, hvBsum, -, hvBe⟩ := exists_strongCut G a d hE v hv hU0 (hvsum ▸ hUV)
  refine ⟨f, v - vB, vB + w, fun i => (hf i).1, fun i => sub_nonneg.mpr (hvB i).2,
    fun i => add_nonneg (hvB i).1 (hw i).1, fun i => ?_, fun j => ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply, v, z]
    ring
  have hn := hG.n_eq
  have hbd : BoundedRaises (R b) b :=
    ⟨hb.le, fun r hr => (hRb r hr).le, hRbc.bddAbove.mono (Set.subset_insert b (R b))⟩
  have hOld := G.responses_bdd hbd hz hc' j
  set P := G.raisePay (R b) b z c' j with hPdef
  set ez := G.e z j with hezdef
  set K := ∑ i, c' B i with hKdef
  have hPf : P ≤ Xm := by simpa [hn] using G.raisePay_le_fold hOld
  have hPc : P ≤ (1 + b) * Xm - (1 + 2 * b) * ez := by simpa [hn] using G.raisePay_le_call hOld
  have heK : G.e (c' B) j = max 0 (ez - Xm + K) :=
    strongPart_equity G a d hE (fun i => hc' B i) (hstrong B hBR) j
  have hPr : P ≤ -b * Xm + (1 + b + B) * K - (1 + 2 * B) * max 0 (ez - Xm + K) := by
    have := G.raisePay_le_raise hOld hBR
    rw [hn, hn, heK] at this
    exact this
  have hez : 0 ≤ ez := G.e_nonneg' hz j
  have hK : K = (1 + b) / (1 + b + B) * Xm := hsum B hBR
  have F1 : B * U = (1 + B) * Bl := by
    rw [hUdef, hWBdef, hVdef, hBldef]; field_simp; ring
  have F2 : b * Xm = (1 + 2 * b) * Bl := by rw [hBldef]; field_simp
  have F3 : (1 + b + B) * K = (1 + 2 * b) * V := by
    rw [hK, hVdef, hBldef]; field_simp; ring
  have F4 : V + 2 * B * U ≤ (1 + 2 * B) * K := by
    rw [hUdef, hWBdef, hK, hVdef, hBldef]
    have key : (1 + 2 * B) * ((1 + b) / (1 + b + B) * Xm) -
        (Xm - b / (1 + 2 * b) * Xm + 2 * B * (b * (1 + B) / ((1 + b) * B) * (Xm - b / (1 + 2 * b) * Xm))) =
        Xm * ((B - b) * (1 - (2 * B - 1) * b)) / ((1 + 2 * b) * (1 + b + B)) := by
      field_simp; ring
    have : 0 ≤ Xm * ((B - b) * (1 - (2 * B - 1) * b)) / ((1 + 2 * b) * (1 + b + B)) := by positivity
    linarith
  obtain ⟨h1, h2⟩ := small1_real hb hB0 (by rw [hVdef]; ring) hUV F1 F2 F3 F4 hPf hPc hPr
  -- the new payoffs
  have hew : G.e w j = min Bl ez := by
    rw [weakCut_equity G a d hE hw hwweak j, hwsum]
  have hev : G.e v j = ez - min Bl ez := by
    have := G.e_plus w v j
    rw [show w + v = z by ext i; simp [v]] at this
    linarith
  have hevB : G.e vB j = max 0 (ez - min Bl ez - V + U) := by rw [hvBe, hev, hvsum]
  have hchk : G.chk (v - vB) j = V - U - ((ez - min Bl ez) - max 0 (ez - min Bl ez - V + U)) := by
    have he := G.e_plus (v - vB) vB j
    rw [show v - vB + vB = v by ext; simp] at he
    have hnn : G.n (v - vB) j = V - U := by rw [hn]; simp [Finset.sum_sub_distrib, hvsum, hvBsum]
    simp only [chk]
    rw [hnn]
    rw [hev, hevB] at he
    linarith
  have hnu : G.n (vB + w) j = U + Bl := by rw [hn]; simp [Finset.sum_add_distrib, hvBsum, hwsum]
  have heu : G.e (vB + w) j = max 0 (ez - min Bl ez - V + U) + min Bl ez := by
    rw [G.e_plus, hevB, hew]
  have hmain : P ≤ G.chk (v - vB) j + G.raisePay ∅ B (vB + w) 0 j := by
    rw [raisePay_eq_sInf]
    have hne := G.responses_nonempty ∅ B (vB + w) 0 j
    have : P - G.chk (v - vB) j ≤ sInf (G.responses ∅ B (vB + w) 0 j) := by
      apply le_csInf hne
      intro v2 hv2
      rcases G.responses_cases hv2 with rfl | rfl | ⟨r, hr, -⟩
      · rw [hnu, hchk]; linarith
      · rw [hnu, heu, hchk]; linarith
      · exact absurd hr (by simp)
    linarith
  have := hineq j
  simp only [chk] at hmain ⊢
  linarith

theorem small_cond {b B : ℝ} (hb : 0 < b) (hbB : b < B) (h : B ≤ 1 / 2 ∨ b ≤ 1 / (2 * B - 1)) :
    0 ≤ (B - b) * (1 - (2 * B - 1) * b) := by
  apply mul_nonneg (by linarith)
  rcases le_or_gt (2 * B - 1) 0 with h2 | h2
  · nlinarith
  rcases h with h | h
  · linarith
  rw [le_div_iff₀ h2] at h
  linarith

/-- Theorem 11 (1), the first conjunct of `Statements.SmallBets`. -/
theorem smallBets_replace {B : ℝ} {R : ℝ → Set ℝ} (hR : RaiseRule R) (hRB : ∀ s, 0 < s → s < B → B ∈ R s)
    (hRle : ∀ s, 0 < s → ∀ r ∈ R s, r ≤ B) {b : ℝ} (hb : 0 < b) (hbB : b < B)
    (hcond : B ≤ 1 / 2 ∨ b ≤ 1 / (2 * B - 1)) (G : River ι κ) (hG : G.IndepNoTies)
    (S : Finset ℝ) (hS : Menu B S) : G.valueR R (insert b S) = G.valueR R S := by
  classical
  obtain ⟨a, d, hNT⟩ := hG
  have hB0 : 0 < B := hb.trans hbB
  have hS0 : (0 : ℝ) ∉ S := fun h => (lt_irrefl 0 (hS.2 0 h).1)
  have hRS : ∀ s ∈ S, BoundedRaises (R s) s := fun s hs => boundedRaises_of_rule hR (hS.2 s hs).1
  have hRF : ∀ s ∈ insert b S, BoundedRaises (R s) s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact boundedRaises_of_rule hR hb
    · exact hRS s hs
  have hF0 : (0 : ℝ) ∉ insert b S := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hb.ne, hS0⟩
  have hRBe : R B = ∅ := by
    ext r; simp only [Set.mem_empty_iff_false, iff_false]
    intro hr; exact absurd (hRle B hB0 r hr) (not_le.mpr ((hR B hB0).1 r hr))
  apply le_antisymm
  · have := G.valueR_le_of_replace_callers (δ := 0) hF0 hS0 hRF hRS le_rfl ?_
    · simpa using this
    intro b' hb' hb'S x hx c hc
    have hbb : b' = b := (Finset.mem_insert.mp hb').resolve_right hb'S
    subst hbb
    obtain ⟨y0, yl, yu, h0, hl, hu, hsum, hQ⟩ := small1_replace (G := G) hNT hb hbB (hR b' hb).1
      (hR b' hb).2 (hRB b' hb hbB) (small_cond hb hbB hcond) hx hc
    obtain ⟨y, hy, hys, hle⟩ := G.replace_two (R := R) (Finset.mem_insert_self 0 S) hS.1 le_rfl hB0 hRS
      h0 hl hu hsum (callers_zero_mem hl) (callers_zero_mem hu)
      (Q := G.raisePay (R b') b' x c) (fun j => by rw [hRBe]; simpa using hQ j)
    exact ⟨y, hy, hys, by simpa using hle⟩
  · exact G.valueR_mono_menu hS0 hF0 hRF (Finset.subset_insert b S)

/-- Theorem 11 (1) for `B ≤ 1`, the second conjunct of `Statements.SmallBets`. -/
theorem smallBets_pot {B : ℝ} {R : ℝ → Set ℝ} (hB : 0 < B) (hB1 : B ≤ 1) (hR : RaiseRule R)
    (hRB : ∀ s, 0 < s → s < B → B ∈ R s) (hRle : ∀ s, 0 < s → ∀ r ∈ R s, r ≤ B)
    (G : River ι κ) (hG : G.IndepNoTies) : G.valueAllR R B = G.valueR R {B} := by
  classical
  have hRall : ∀ s, 0 < s → s ≤ B → BoundedRaises (R s) s := fun s hs _ => boundedRaises_of_rule hR hs
  apply le_antisymm
  · apply G.valueAllR_le
    intro F hF
    have key : ∀ F : Finset ℝ, (∀ s ∈ F, 0 < s ∧ s ≤ B) → G.valueR R (insert B F) = G.valueR R {B} := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; rfl
      | insert a F ha ih =>
        intro hF
        have hF' : ∀ s ∈ F, 0 < s ∧ s ≤ B := fun s hs => hF s (Finset.mem_insert_of_mem hs)
        rw [Finset.insert_comm]
        rcases (hF a (Finset.mem_insert_self a F)).2.lt_or_eq with hab | hab
        · have hMenu : Menu B (insert B F) := ⟨Finset.mem_insert_self B F, by
            intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs
            · exact ⟨hB, le_rfl⟩
            · exact hF' s hs⟩
          have hc : B ≤ 1 / 2 ∨ a ≤ 1 / (2 * B - 1) := by
            rcases le_or_gt B (1 / 2) with h | h
            · exact Or.inl h
            · right; rw [le_div_iff₀ (by linarith)]; nlinarith
          rw [smallBets_replace hR hRB hRle (hF a (Finset.mem_insert_self a F)).1 hab hc G hG _ hMenu]
          exact ih hF'
        · subst hab
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ F)]
          exact ih hF'
    have hF0 : (0 : ℝ) ∉ F := fun h => lt_irrefl 0 (hF 0 h).1
    have hI0 : (0 : ℝ) ∉ insert B F := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hB.ne, hF0⟩
    calc G.valueR R F ≤ G.valueR R (insert B F) :=
          G.valueR_mono_menu hF0 hI0 (fun s hs => by
            rcases Finset.mem_insert.mp hs with rfl | hs
            · exact boundedRaises_of_rule hR hB
            · exact boundedRaises_of_rule hR (hF s hs).1) (Finset.subset_insert B F)
      _ = _ := key F hF
  · exact G.valueR_le_valueAllR hRall (by simp [hB])

end

end BetSizing
