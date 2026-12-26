import BetSizing.Basic
import BetSizing.Independent
import BetSizing.RaiseBasic

/-!
# Corollary 12: menus that contain `s*`, with every raise up to the stack

From Theorem 9 (`Raise`), Proposition 10 (`RaiseSharp`) and Theorem 11 (`SmallBets`). Theorem 9 alone also charges the gaps
below `s*`. By Theorem 11 a fine grid of sizes below `s*` can be added to the menu without changing its value; in the
larger menu the gaps below `s*` are so small that their bound does not count.
-/

namespace BetSizing

open scoped BigOperators
noncomputable section

namespace RaiseMenusProof

/-! ### The angle `ω` -/

/-- `sin² ω(s)`. -/
def ratio (B s : ℝ) : ℝ := B * (1 + 2 * s) / ((1 + 2 * B) * (1 + s))

theorem omega_eq (B s : ℝ) : omega B s = Real.arcsin √(ratio B s) := rfl

theorem ratio_pos {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) : 0 < ratio B s := by unfold ratio; positivity

theorem ratio_compl {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    1 - ratio B s = (1 + B + s) / ((1 + 2 * B) * (1 + s)) := by
  unfold ratio
  field_simp
  ring

theorem ratio_lt_one {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) : ratio B s < 1 := by
  have h : 0 < 1 - ratio B s := by rw [ratio_compl hB hs]; positivity
  linarith

theorem ratio_lt {B s t : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hst : s < t) : ratio B s < ratio B t := by
  have ht := hs.trans_lt hst
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < B * (1 + 2 * B) * (t - s) := by
    have := sub_pos.2 hst
    positivity
  nlinarith

theorem omega_nonneg (B s : ℝ) : 0 ≤ omega B s := Real.arcsin_nonneg.2 (Real.sqrt_nonneg _)

theorem omega_le (B s : ℝ) : omega B s ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _

theorem omega_lt {B s t : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hst : s < t) : omega B s < omega B t := by
  rw [omega_eq, omega_eq]
  apply Real.arcsin_lt_arcsin
  · linarith [Real.sqrt_nonneg (ratio B s)]
  · exact Real.sqrt_lt_sqrt (ratio_pos hB hs).le (ratio_lt hB hs hst)
  · simpa using Real.sqrt_le_sqrt (ratio_lt_one hB (hs.trans hst.le)).le

theorem omega_le_omega {B s t : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hst : s ≤ t) : omega B s ≤ omega B t := by
  rcases hst.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (omega_lt hB hs h).le

theorem omega_continuousOn {B a b : ℝ} (hB : 0 < B) (ha : 0 ≤ a) : ContinuousOn (omega B) (Set.Icc a b) := by
  have h : ContinuousOn (ratio B) (Set.Icc a b) := by
    have h1 : Continuous fun s : ℝ => B * (1 + 2 * s) := by fun_prop
    have h2 : Continuous fun s : ℝ => (1 + 2 * B) * (1 + s) := by fun_prop
    refine h1.continuousOn.div h2.continuousOn fun s hs => ?_
    have := ha.trans hs.1
    positivity
  exact Real.continuous_arcsin.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn h)

/-- `tan² ω(s) = B(1+2s)/(1+B+s)`. -/
theorem omega_arctan {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    omega B s = Real.arctan √(B * (1 + 2 * s) / (1 + B + s)) := by
  have h0 := ratio_pos hB hs
  have h1 := ratio_lt_one hB hs
  have hlt : √(ratio B s) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h0.le h1
  rw [omega_eq, Real.arcsin_eq_arctan ⟨by linarith [Real.sqrt_nonneg (ratio B s)], hlt⟩, Real.sq_sqrt h0.le,
    ← Real.sqrt_div h0.le, ratio_compl hB hs]
  congr 2
  unfold ratio
  field_simp

theorem sStar_pos {B : ℝ} (hB : 0 < B) : 0 < sStar B := by unfold sStar; positivity

theorem sStar_lt {B : ℝ} (hB : 1 < B) : sStar B < B := by
  unfold sStar
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem omega_stack {B : ℝ} (hB : 0 < B) : omega B B = Real.arctan √B := by
  rw [omega_arctan hB hB.le]
  congr 2
  field_simp
  ring

theorem omega_sStar {B : ℝ} (hB : 0 < B) : omega B (sStar B) = Real.arctan √(2 * B / (1 + B)) := by
  rw [omega_arctan hB (sStar_pos hB).le]
  congr 2
  unfold sStar
  field_simp
  ring

/-- `sin²` is increasing on the angles that occur. -/
theorem sin_sq_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi / 2) :
    Real.sin x ^ 2 ≤ Real.sin y ^ 2 :=
  pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos]))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy hxy) 2

theorem raiseBound_pos {B l u : ℝ} (hB : 0 < B) (hl : 0 ≤ l) (hlu : l < u) : 0 < raiseBound B l u := by
  have h := omega_lt hB hl hlu
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h)
    (by linarith [omega_nonneg B l, omega_le B u, Real.pi_pos])) 2

theorem indepBound_le_sq {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) : indepBound l u ≤ (u - l) ^ 2 / 4 := by
  have hu : 0 < u := hl.trans_lt hlu
  have e1 := Real.sq_sqrt (show 0 ≤ 1 + 2 * l by linarith)
  have e2 := Real.sq_sqrt (show 0 ≤ 1 + 2 * u by linarith)
  have h1 : 1 ≤ √(1 + 2 * l) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 2 * l by linarith)
  have h12 : √(1 + 2 * l) ≤ √(1 + 2 * u) := Real.sqrt_le_sqrt (by linarith)
  have hd : √(1 + 2 * u) - √(1 + 2 * l) ≤ u - l := by nlinarith
  rw [indepBound_eq hl hlu, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2 := pow_le_pow_left₀ (sub_nonneg.2 h12) hd 2
  have h3 : 1 ≤ (1 + l) * (1 + u) := by nlinarith [mul_nonneg hl hu.le]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (u - l))
  linarith

/-! ### Menus -/

/-- Between two elements of a finite set some neighbours have at least the average step of `φ`. -/
theorem exists_wide_step {T : Finset ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : T.card = n + 1) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hT : ∀ s ∈ T, a ≤ s ∧ s ≤ b) (φ : ℝ → ℝ) :
    ∃ l ∈ T, ∃ u ∈ T, l < u ∧ (∀ s ∈ T, s ≤ l ∨ u ≤ s) ∧ (φ b - φ a) / n ≤ φ u - φ l := by
  let f := T.orderEmbOfFin hc
  let g (i : ℕ) : ℝ := if h : i < n + 1 then f ⟨i, h⟩ else 0
  have hg (i : ℕ) (h : i < n + 1) : g i = f ⟨i, h⟩ := dite_eq_left h
  have hmem (i : Fin (n + 1)) : f i ∈ T := Finset.orderEmbOfFin_mem _ hc i
  have hsurj {s : ℝ} (hs : s ∈ T) : ∃ i, f i = s := by
    have h := Finset.range_orderEmbOfFin T hc
    have : s ∈ Set.range f := by rw [h]; exact hs
    exact this
  have hf0 : f ⟨0, by omega⟩ = a := by
    apply le_antisymm _ (hT _ (hmem _)).1
    obtain ⟨i, hi⟩ := hsurj ha
    rw [← hi]
    exact f.monotone (Nat.zero_le _)
  have hfn : f ⟨n, by omega⟩ = b := by
    apply le_antisymm (hT _ (hmem _)).2
    obtain ⟨i, hi⟩ := hsurj hb
    rw [← hi]
    exact f.monotone (Nat.lt_succ_iff.1 i.isLt)
  have hsum : ∑ i ∈ Finset.range n, (φ (g (i + 1)) - φ (g i)) = φ b - φ a := by
    rw [Finset.sum_range_sub (fun i => φ (g i)), hg 0 (by omega), hg n (by omega), hf0, hfn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range n)
    (f := fun _ => (φ b - φ a) / n) (g := fun i => φ (g (i + 1)) - φ (g i))
    (Finset.nonempty_range_iff.2 (by omega)) (by
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn'])
  have hin := Finset.mem_range.1 hi
  refine ⟨g i, by rw [hg i (by omega)]; exact hmem _, g (i + 1), by rw [hg (i + 1) (by omega)]; exact hmem _,
    ?_, ?_, hle⟩
  · rw [hg i (by omega), hg (i + 1) (by omega)]
    exact f.strictMono (Nat.lt_succ_self i)
  · intro s hs
    obtain ⟨j, rfl⟩ := hsurj hs
    rw [hg i (by omega), hg (i + 1) (by omega)]
    rcases Nat.lt_or_ge i j.val with h | h
    · exact Or.inr (f.monotone (show i + 1 ≤ j.val from h))
    · exact Or.inl (f.monotone (show j.val ≤ i from h))

/-- A menu of at most `n + 1` sizes that contains `s*` has a gap above `s*` with at least the `n`-th part of the angle. -/
theorem exists_wide_gap {B : ℝ} (hB : 1 < B) {S : Finset ℝ} (hS : Menu B S) (hs : sStar B ∈ S) {n : ℕ}
    (hc : S.card ≤ n + 1) :
    ∃ l u, IsGap S l u ∧ sStar B ≤ l ∧ (omega B B - omega B (sStar B)) / n ≤ omega B u - omega B l := by
  classical
  have hB0 : 0 < B := by linarith
  have hs0 := sStar_pos hB0
  have hsB := sStar_lt hB
  let T := S.filter (sStar B ≤ ·)
  have hsT : sStar B ∈ T := Finset.mem_filter.2 ⟨hs, le_rfl⟩
  have hBT : B ∈ T := Finset.mem_filter.2 ⟨hS.1, hsB.le⟩
  have h2 : 1 < T.card := Finset.one_lt_card.2 ⟨_, hsT, _, hBT, hsB.ne⟩
  have hTn : T.card ≤ n + 1 := (Finset.card_filter_le _ _).trans hc
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 1 := ⟨T.card - 1, by omega⟩
  obtain ⟨l, hl, u, hu, hlu, hgap, hle⟩ := exists_wide_step (n := m) (by omega) hm hsT hBT
    (fun s h => ⟨(Finset.mem_filter.1 h).2, (hS.2 s (Finset.mem_filter.1 h).1).2⟩) (omega B)
  have hl' := Finset.mem_filter.1 hl
  refine ⟨l, u, ⟨Finset.mem_insert_of_mem hl'.1, Finset.mem_insert_of_mem (Finset.mem_filter.1 hu).1, hlu, ?_⟩,
    hl'.2, le_trans ?_ hle⟩
  · intro s h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Or.inl (hs0.le.trans hl'.2)
    · rcases le_total (sStar B) s with h' | h'
      · exact hgap s (Finset.mem_filter.2 ⟨h, h'⟩)
      · exact Or.inl (h'.trans hl'.2)
  · have hm1 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    exact div_le_div_of_nonneg_left (sub_nonneg.2 (omega_lt hB0 hs0.le hsB).le) hm1 hmn

/-- The bounds of the gaps above `s*`. -/
def upperGaps (B : ℝ) (S : Finset ℝ) : Set ℝ := {r | ∃ l u, IsGap S l u ∧ sStar B ≤ l ∧ r = raiseBound B l u}

theorem upperGaps_finite (B : ℝ) (S : Finset ℝ) : (upperGaps B S).Finite := by
  apply (finite_gaps S (raiseBound B)).subset
  rintro _ ⟨l, u, hg, -, rfl⟩
  exact ⟨l, u, hg, rfl⟩

theorem upperGaps_nonempty {B : ℝ} (hB : 1 < B) {S : Finset ℝ} (hS : Menu B S) (hs : sStar B ∈ S) :
    (upperGaps B S).Nonempty := by
  obtain ⟨l, u, hg, hl, -⟩ := exists_wide_gap hB hS hs (Nat.le_succ S.card)
  exact ⟨_, l, u, hg, hl, rfl⟩

/-- A raise rule: all amounts up to the stack. -/
theorem raiseRule_common (B : ℝ) : RaiseRule (common (Set.Ioc 0 B)) := by
  intro s hs
  refine ⟨fun r hr => hr.2, ?_⟩
  by_cases h : s ≤ B
  · have : insert s (common (Set.Ioc 0 B) s) = Set.Icc s B := by
      ext r
      simp only [common, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨-, h1⟩, h2⟩)
        · exact ⟨le_rfl, h⟩
        · exact ⟨h2.le, h1⟩
      · rintro ⟨h1, h2⟩
        rcases h1.eq_or_lt with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr ⟨⟨hs.trans h1, h2⟩, h1⟩
    rw [this]
    exact isCompact_Icc
  · have : common (Set.Ioc 0 B) s = ∅ := by
      ext r
      simp only [common, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h1⟩, h2⟩
      exact h (h2.le.trans h1)
    rw [this]
    simp

/-- The first half of Corollary 12, upper bound. -/
theorem loss_le (h9 : Statements.Raise) (h11 : Statements.SmallBets) {B : ℝ} (hB : 1 < B) {S : Finset ℝ}
    (hS : Menu B S) (hs : sStar B ∈ S) {m n : ℕ} (G : River (Fin m) (Fin n)) (hG : G.IndepNoTies) :
    G.lossR (common (Set.Ioc 0 B)) B S ≤ sSup (upperGaps B S) := by
  classical
  have hB0 : 0 < B := by linarith
  have hs0 := sStar_pos hB0
  have hsB := sStar_lt hB
  set R := common (Set.Ioc 0 B) with hR
  set M := sSup (upperGaps B S) with hM
  have hM0 : 0 < M := by
    obtain ⟨l, u, hg, hl, he⟩ := (upperGaps_nonempty hB hS hs).csSup_mem (upperGaps_finite B S)
    rw [hM, he]
    exact raiseBound_pos hB0 (hs0.le.trans hl) hg.2.2.1
  -- Theorem 11, part 2: sizes below `s*` are worth nothing
  have hsmall := (h11 B R hB0 (raiseRule_common B) (fun s h0 h1 => ⟨⟨hB0, le_rfl⟩, h1⟩)
    (fun s _ r hr => hr.1.2)).2.2.1
  have hadd (g : Finset ℝ) : (∀ b ∈ g, 0 < b ∧ b < sStar B) →
      Menu B (S ∪ g) ∧ G.valueR R (S ∪ g) = G.valueR R S := by
    induction g using Finset.induction_on with
    | empty => exact fun _ => by simpa using hS
    | insert b g _ ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
      obtain ⟨hb0, hbs⟩ := h b (Finset.mem_insert_self _ _)
      rw [Finset.union_insert]
      refine ⟨⟨Finset.mem_insert_of_mem h1.1, fun s hs' => ?_⟩, ?_⟩
      · rcases Finset.mem_insert.1 hs' with rfl | hs'
        · exact ⟨hb0, (hbs.trans hsB).le⟩
        · exact h1.2 s hs'
      · rw [hsmall b hb0 hB hbs ⟨⟨hs0, hsB.le⟩, hbs⟩ (fun r hr => ⟨hr.1, hbs.trans hr.2⟩) G hG _ h1
          (Finset.mem_union_left _ hs), h2]
  -- a grid below `s*` with steps at most `2 √M`
  have hδ : 0 < 2 * √M := by have := Real.sqrt_pos.2 hM0; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (sStar B / (2 * √M))
  have hN0 : (0 : ℝ) < N := (div_pos hs0 hδ).trans hN
  set h := sStar B / N with hh
  have hh0 : 0 < h := div_pos hs0 hN0
  have hNh : N * h = sStar B := mul_div_cancel₀ _ hN0.ne'
  have hhδ : h ≤ 2 * √M := by
    rw [hh, div_le_iff₀ hN0]
    exact ((div_lt_iff₀' hδ).1 hN).le
  let g : Finset ℝ := (Finset.Ico 1 N).image fun i : ℕ => i * h
  obtain ⟨hT, hval⟩ := hadd g (by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    have h1' : (0 : ℝ) < i := by exact_mod_cast h1
    have h2' : (i : ℝ) < N := by exact_mod_cast h2
    exact ⟨mul_pos h1' hh0, (mul_lt_mul_of_pos_right h2' hh0).trans_eq hNh⟩)
  have hloss : G.lossR R B S = G.lossR R B (S ∪ g) := by unfold River.lossR; rw [hval]
  rw [hloss]
  refine (h9.1 B (S ∪ g) (Set.Ioc 0 B) hT subset_rfl ⟨hB0, le_rfl⟩ ⟨Set.univ, isClosed_univ, by simp⟩ ?_ _
    ⟨m, n, G, hG, rfl⟩).trans ?_
  · intro l u hg
    left
    intro b hb
    exact ⟨(hg.nonneg hT).trans_lt hb.1, hb.2.le.trans (hT.2 u (hg.mem_right hT)).2⟩
  apply maxGap_le hT
  intro l u hg
  have hl := hg.nonneg hT
  have hlu := hg.2.2.1
  have huB := (hT.2 u (hg.mem_right hT)).2
  rcases hg.2.2.2 (sStar B) (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs)) with hsl | hus
  · -- a gap above `s*` is a gap of the old menu
    have hold {s : ℝ} (hs' : s ∈ insert 0 (S ∪ g)) (hle : sStar B ≤ s) : s ∈ insert 0 S := by
      rcases Finset.mem_insert.1 hs' with rfl | hs'
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.1 hs' with h' | h'
        · exact Finset.mem_insert_of_mem h'
        · exfalso
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h'
          have h2' : (i : ℝ) < N := by exact_mod_cast (Finset.mem_Ico.1 hi).2
          have := mul_lt_mul_of_pos_right h2' hh0
          linarith
    refine le_csSup (upperGaps_finite B S).bddAbove ⟨l, u, ⟨hold hg.1 hsl, hold hg.2.1 (hsl.trans hlu.le), hlu,
      fun s hs' => hg.2.2.2 s (Finset.insert_subset_insert 0 Finset.subset_union_left hs')⟩, hsl, rfl⟩
  · -- a gap below `s*` is short
    have hshort : u - l ≤ h := by
      by_contra! hlong
      let i := ⌊l / h⌋₊ + 1
      have hi1 : l < i * h := by
        have := Nat.lt_floor_add_one (l / h)
        rw [div_lt_iff₀ hh0] at this
        simpa [i] using this
      have hi2 : i * h ≤ l + h := by
        have := Nat.floor_le (div_nonneg hl hh0.le)
        rw [le_div_iff₀ hh0] at this
        simp only [i]
        push_cast
        linarith
      have hiN : i < N := by
        have : (i : ℝ) * h < N * h := by rw [hNh]; linarith
        exact_mod_cast lt_of_mul_lt_mul_right this hh0.le
      rcases hg.2.2.2 (i * h) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨by omega, hiN⟩, rfl⟩))) with h' | h'
      · linarith
      · linarith
    refine (h9.2.1 B l u hl hlu huB).le.trans ((indepBound_le_sq hl hlu).trans ?_)
    have h1 := pow_le_pow_left₀ (sub_nonneg.2 hlu.le) (hshort.trans hhδ) 2
    have h2 := Real.sq_sqrt hM0.le
    nlinarith

/-- The first half of Corollary 12. -/
theorem isGreatest (h9 : Statements.Raise) (h10 : Statements.RaiseSharp) (h11 : Statements.SmallBets) {B : ℝ}
    (hB : 1 < B) {S : Finset ℝ} (hS : Menu B S) (hs : sStar B ∈ S) :
    IsGreatest (lossesR (common (Set.Ioc 0 B)) B S) (sSup (upperGaps B S)) := by
  have hB0 : 0 < B := by linarith
  constructor
  · obtain ⟨l, u, hg, hl, he⟩ := (upperGaps_nonempty hB hS hs).csSup_mem (upperGaps_finite B S)
    obtain ⟨G, hG, hle⟩ := h10.1 B S (Set.Ioc 0 B) hS subset_rfl ⟨hB0, le_rfl⟩ ⟨Set.univ, isClosed_univ, by simp⟩
      l u hg (h10.2 B l u hB hl hg.2.2.1 (hS.2 u (hg.mem_right hS)).2)
    exact ⟨2, 2, G, hG, le_antisymm (he.trans_le hle) (loss_le h9 h11 hB hS hs G hG)⟩
  · rintro _ ⟨m, n, G, hG, rfl⟩
    exact loss_le h9 h11 hB hS hs G hG

/-- The menu with equal steps in `ω` from `s*` to `B`. -/
theorem exists_equal_menu {B : ℝ} (hB : 1 < B) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S, Menu B S ∧ sStar B ∈ S ∧ S.card = n + 1 ∧ (∀ s ∈ S, sStar B ≤ s) ∧
      ∀ l u, IsGap S l u → sStar B ≤ l → omega B u - omega B l = (omega B B - omega B (sStar B)) / n := by
  classical
  have hB0 : 0 < B := by linarith
  have hs0 := sStar_pos hB0
  have hsB := sStar_lt hB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Ω := omega B B - omega B (sStar B) with hΩ
  have hΩ0 : 0 < Ω := sub_pos.2 (omega_lt hB0 hs0.le hsB)
  have hex : ∀ i : ℕ, i ≤ n → ∃ s ∈ Set.Icc (sStar B) B, omega B s = omega B (sStar B) + i * Ω / n := by
    intro i hi
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    have h1 : i * Ω / n ≤ Ω := by
      rw [div_le_iff₀ hn']
      nlinarith
    obtain ⟨s, h, h'⟩ := intermediate_value_Icc hsB.le (omega_continuousOn hB0 hs0.le)
      (show omega B (sStar B) + i * Ω / n ∈ Set.Icc (omega B (sStar B)) (omega B B) from
        ⟨le_add_of_nonneg_right (by positivity), by linarith⟩)
    exact ⟨s, h, h'⟩
  choose! f hf hfω using hex
  have hinj {s t : ℝ} (h1 : sStar B ≤ s) (h2 : sStar B ≤ t) (h : omega B s = omega B t) : s = t := by
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd h (omega_lt hB0 (hs0.le.trans h1) h').ne
    · exact h'
    · exact absurd h (omega_lt hB0 (hs0.le.trans h2) h').ne'
  have hmono {i j : ℕ} (hij : i < j) (hj : j ≤ n) : f i < f j := by
    by_contra! hle
    have h1 := omega_le_omega hB0 (hs0.le.trans (hf j hj).1) hle
    rw [hfω i (by omega), hfω j hj] at h1
    have h2 : (i : ℝ) < j := by exact_mod_cast hij
    have h3 : i * Ω / n < j * Ω / n := (div_lt_div_iff_of_pos_right hn').2 (mul_lt_mul_of_pos_right h2 hΩ0)
    linarith
  have hf0 : f 0 = sStar B := hinj (hf 0 (Nat.zero_le _)).1 le_rfl (by rw [hfω 0 (Nat.zero_le _)]; simp)
  have hfn : f n = B := hinj (hf n le_rfl).1 hsB.le (by
    rw [hfω n le_rfl, mul_div_cancel_left₀ _ hn'.ne']
    simp only [hΩ]
    ring)
  let S := (Finset.range (n + 1)).image f
  have hmem {s : ℝ} : s ∈ S ↔ ∃ i, i ≤ n ∧ f i = s := by simp [S]
  have hge : ∀ s ∈ S, sStar B ≤ s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := hmem.1 hs
    exact (hf i hi).1
  refine ⟨S, ⟨hmem.2 ⟨n, le_rfl, hfn⟩, fun s hs => ⟨hs0.trans_le (hge s hs), ?_⟩⟩, hmem.2 ⟨0, Nat.zero_le _, hf0⟩,
    ?_, hge, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hmem.1 hs
    exact (hf i hi).2
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hmono h (by omega)).ne hij
    · exact (hmono h (by omega)).ne' hij
  · intro l u hg hl
    have hmem0 {s : ℝ} (hs : s ∈ insert 0 S) (h : sStar B ≤ s) : ∃ i, i ≤ n ∧ f i = s := by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact absurd hs0 (not_lt.2 h)
      · exact hmem.1 hs
    have hlu := hg.2.2.1
    obtain ⟨i, hi, rfl⟩ := hmem0 hg.1 hl
    obtain ⟨j, hj, rfl⟩ := hmem0 hg.2.1 (hl.trans hlu.le)
    have hij : i < j := by
      by_contra! h
      rcases h.eq_or_lt with rfl | h
      · exact lt_irrefl _ hlu
      · exact lt_asymm hlu (hmono h hi)
    have hj1 : j = i + 1 := by
      by_contra hne
      rcases hg.2.2.2 (f (i + 1)) (Finset.mem_insert_of_mem (hmem.2 ⟨i + 1, by omega, rfl⟩)) with h | h
      · exact h.not_gt (hmono (Nat.lt_succ_self i) (by omega))
      · exact h.not_gt (hmono (by omega) hj)
    rw [hfω i hi, hfω j hj, hj1]
    push_cast
    ring

end RaiseMenusProof

open RaiseMenusProof in
/-- Corollary 12 of the paper, from Theorem 9, Proposition 10 and Theorem 11. -/
theorem raiseMenus_of (h9 : Statements.Raise) (h10 : Statements.RaiseSharp) (h11 : Statements.SmallBets) :
    Statements.RaiseMenus := by
  intro B hB
  have hB0 : 0 < B := by linarith
  have hs0 := sStar_pos hB0
  have hsB := sStar_lt hB
  refine ⟨fun S hS hs => isGreatest h9 h10 h11 hB hS hs, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΩ0 : 0 < omega B B - omega B (sStar B) := sub_pos.2 (omega_lt hB0 hs0.le hsB)
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  have hbest : Real.sin ((Real.arctan √B - Real.arctan √(2 * B / (1 + B))) / (((n + 1 : ℕ) : ℝ) - 1)) ^ 2 =
      Real.sin ((omega B B - omega B (sStar B)) / n) ^ 2 := by
    rw [omega_stack hB0, omega_sStar hB0, hcast]
  intro best
  have hbest' : best = Real.sin ((omega B B - omega B (sStar B)) / n) ^ 2 := hbest
  refine ⟨fun S w hS hs hc hw => ?_, ?_⟩
  · obtain ⟨l, u, hg, hl, hle⟩ := exists_wide_gap hB hS hs hc.le
    rw [hbest']
    refine (sin_sq_le (by positivity) hle ?_).trans ?_
    · linarith [omega_nonneg B l, omega_le B u]
    · exact (le_csSup (upperGaps_finite B S).bddAbove ⟨l, u, hg, hl, rfl⟩).trans
        (hw.1 (isGreatest h9 h10 h11 hB hS hs).1)
  · obtain ⟨S, hS, hs, hc, hge, hgap⟩ := exists_equal_menu hB hn
    refine ⟨S, hS, hs, hc, hge, fun l u hg hl => by rw [hcast]; exact hgap l u hg hl, ?_⟩
    have hsup : sSup (upperGaps B S) = best := by
      obtain ⟨l, u, hg, hl, he⟩ := (upperGaps_nonempty hB hS hs).csSup_mem (upperGaps_finite B S)
      rw [he, hbest', raiseBound, hgap l u hg hl]
    exact hsup ▸ isGreatest h9 h10 h11 hB hS hs

end
end BetSizing
