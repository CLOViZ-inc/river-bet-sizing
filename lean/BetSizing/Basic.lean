import BetSizing.Model

/-! # Basic facts about `bet`, `value`, `valueAll` and `loss` (games without raises) -/

namespace BetSizing.River

open scoped BigOperators

set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

theorem mass_eq : G.mass = ∑ i, ∑ j, G.p i * G.q j * G.N i j := rfl

private theorem n_add (x y : ι → ℝ) (j : κ) : G.n (x + y) j = G.n x j + G.n y j := by
  simp [n, mul_add, Finset.sum_add_distrib]

private theorem e_add (x y : ι → ℝ) (j : κ) : G.e (x + y) j = G.e x j + G.e y j := by
  simp [e, mul_add, Finset.sum_add_distrib]

@[simp] theorem bet_zero_vector (s : ℝ) : G.bet s 0 = 0 := by
  simp [bet, n, e]

/-- Merging two bets of the same size costs IP nothing. -/
theorem bet_add_le (s : ℝ) (x y : ι → ℝ) : G.bet s x + G.bet s y ≤ G.bet s (x + y) := by
  unfold bet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add, n_add, e_add]
  apply mul_le_mul_of_nonneg_left _ (G.q_pos j).le
  apply le_min
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · have h := add_le_add (min_le_right (G.n x j) ((1+s)*G.n x j-(1+2*s)*G.e x j))
      (min_le_right (G.n y j) ((1+s)*G.n y j-(1+2*s)*G.e y j))
    linarith

theorem bet_smul (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ι → ℝ) : G.bet s (t • x) = t * G.bet s x := by
  have hn (j : κ) : G.n (t • x) j = t * G.n x j := by
    simp only [n, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he (j : κ) : G.e (t • x) j = t * G.e x j := by
    simp only [e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [bet, hn, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (1+s)*(t*G.n x j)-(1+2*s)*(t*G.e x j) =
    t*((1+s)*G.n x j-(1+2*s)*G.e x j) by ring, ← mul_min_of_nonneg _ _ ht]
  ring

theorem bet_sum_le {α : Type*} (A : Finset α) (s : ℝ) (x : α → ι → ℝ) :
    ∑ a ∈ A, G.bet s (x a) ≤ G.bet s (∑ a ∈ A, x a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih (G.bet s (x a))).trans (G.bet_add_le s _ _)

/-- Checking is the bet of size zero. -/
theorem bet_zero {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : G.bet 0 x = ∑ j, G.q j * (G.n x j - G.e x j) := by
  unfold bet
  apply Finset.sum_congr rfl
  intro j _
  simp only [add_zero, mul_zero, one_mul]
  rw [min_eq_right]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (G.E_nonneg i j) (hx i))

theorem bet_le {s : ℝ} (x : ι → ℝ) : G.bet s x ≤ ∑ j, G.q j * G.n x j := by
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (G.q_pos j).le

theorem plans_nonempty (S : Finset ℝ) : (G.plans S).Nonempty := by
  classical
  refine ⟨fun s i => if s = 0 then G.p i else 0, ?_, ?_⟩
  · intro s i
    dsimp only
    split <;> first | exact (G.p_pos i).le | rfl
  · intro i
    simp

theorem deal_sum {S : Finset ℝ} {x : ℝ → ι → ℝ} (hx : x ∈ G.plans S) :
    ∑ s ∈ insert 0 S, ∑ j, G.q j * G.n (x s) j = G.mass := by
  calc
    _ = ∑ j, G.q j * ∑ i, G.N i j * ∑ s ∈ insert 0 S, x s i := by
      rw [Finset.sum_comm]
      simp only [n, Finset.mul_sum]
      congr 1
      ext j
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hx.2, mass, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem plan_bound {S : Finset ℝ} {x : ℝ → ι → ℝ} (hx : x ∈ G.plans S) :
    ∑ s ∈ insert 0 S, G.bet s (x s) ≤ G.mass :=
  (Finset.sum_le_sum fun _ _ => G.bet_le _).trans (G.deal_sum hx).le

/-- Finite coordinates suffice to maximise the payoff. -/
def finitePlans (S : Finset ℝ) : Set ((↑(insert 0 S) : Type) → ι → ℝ) :=
  {x | (∀ s i, 0 ≤ x s i) ∧ ∀ i, ∑ s, x s i = G.p i}

theorem finitePlans_compact (S : Finset ℝ) : IsCompact (G.finitePlans S) := by
  classical
  refine (isCompact_Icc (a := 0) (b := fun _ : (↑(insert 0 S) : Type) => G.p)).of_isClosed_subset ?_ ?_
  · have he : ∀ i, IsClosed {x : (↑(insert 0 S) : Type) → ι → ℝ | ∑ s, x s i = G.p i} := by
      intro i
      apply isClosed_eq _ continuous_const
      fun_prop
    have hn : ∀ (s : (↑(insert 0 S) : Type)) i,
        IsClosed {x : (↑(insert 0 S) : Type) → ι → ℝ | 0 ≤ x s i} := by
      intro s i
      apply isClosed_le continuous_const
      fun_prop
    convert (isClosed_iInter fun s => isClosed_iInter (hn s)).inter (isClosed_iInter he) using 1
    ext x
    simp [finitePlans]
  · intro x hx
    refine ⟨hx.1, fun s i => ?_⟩
    change x s i ≤ G.p i
    rw [← hx.2 i]
    exact Finset.single_le_sum (f := fun a => x a i) (fun a _ => hx.1 a i) (Finset.mem_univ s)

noncomputable def extendPlan {S : Finset ℝ}
    (x : (↑(insert 0 S) : Type) → ι → ℝ) (s : ℝ) : ι → ℝ :=
  if hs : s ∈ insert 0 S then x ⟨s, hs⟩ else 0

omit [Fintype ι] in
theorem extendPlan_apply {S : Finset ℝ} (x : (↑(insert 0 S) : Type) → ι → ℝ)
    {s : ℝ} (hs : s ∈ insert 0 S) : extendPlan x s = x ⟨s, hs⟩ := dite_eq_left hs

theorem restrict_plan {S : Finset ℝ} {x : ℝ → ι → ℝ} (hx : x ∈ G.plans S) :
    (fun s : (↑(insert 0 S) : Type) => x s) ∈ G.finitePlans S := by
  refine ⟨fun s i => hx.1 s i, fun i => ?_⟩
  exact (Finset.sum_coe_sort (insert 0 S) (fun s => x s i)).trans (hx.2 i)

theorem extend_plan {S : Finset ℝ} {x : (↑(insert 0 S) : Type) → ι → ℝ}
    (hx : x ∈ G.finitePlans S) : extendPlan x ∈ G.plans S := by
  refine ⟨?_, ?_⟩
  · intro s i
    unfold extendPlan
    split
    · exact hx.1 _ _
    · rfl
  · intro i
    rw [← Finset.sum_coe_sort]
    simpa only [extendPlan_apply x (Subtype.property _)] using hx.2 i

/-- An upper bound for all plans bounds the value. -/
theorem value_le {S : Finset ℝ} {v : ℝ}
    (h : ∀ x ∈ G.plans S, ∑ s ∈ insert 0 S, G.bet s (x s) ≤ v * G.mass) : G.value S ≤ v := by
  apply (div_le_iff₀ G.mass_pos).2
  apply csSup_le ((G.plans_nonempty S).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Every plan is worth at most the value. -/
theorem le_value {S : Finset ℝ} {x : ℝ → ι → ℝ} (hx : x ∈ G.plans S) :
    (∑ s ∈ insert 0 S, G.bet s (x s)) / G.mass ≤ G.value S := by
  apply div_le_div_of_nonneg_right _ G.mass_pos.le
  refine le_csSup ⟨G.mass, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact G.plan_bound hy

/-- The supremum in `value` is attained. -/
theorem exists_value (S : Finset ℝ) :
    ∃ x ∈ G.plans S, (∑ s ∈ insert 0 S, G.bet s (x s)) / G.mass = G.value S := by
  let f := fun x : (↑(insert 0 S) : Type) → ι → ℝ => ∑ s : (↑(insert 0 S) : Type), G.bet s (x s)
  have hc : Continuous f := by
    unfold f bet n e
    fun_prop
  obtain ⟨x₀, hx₀⟩ := G.plans_nonempty S
  obtain ⟨x, hx, hm⟩ := (G.finitePlans_compact S).exists_isMaxOn ⟨_, G.restrict_plan hx₀⟩ hc.continuousOn
  have hs (y : (↑(insert 0 S) : Type) → ι → ℝ) :
      (∑ s ∈ insert 0 S, G.bet s (extendPlan y s)) = f y := by
    rw [← Finset.sum_coe_sort]
    simp only [extendPlan_apply y (Subtype.property _), f]
  refine ⟨extendPlan x, G.extend_plan hx, le_antisymm (G.le_value (G.extend_plan hx)) ?_⟩
  apply G.value_le
  intro y hy
  rw [hs, div_mul_cancel₀ _ (show G.mass ≠ 0 from G.mass_pos.ne')]
  have he := hm (G.restrict_plan hy)
  change f (fun s => y s) ≤ f x at he
  rw [← Finset.sum_coe_sort]
  exact he

theorem value_mono {S T : Finset ℝ} (h : S ⊆ T) : G.value S ≤ G.value T := by
  classical
  have hST : insert 0 S ⊆ insert 0 T := Finset.insert_subset_insert 0 h
  obtain ⟨x, hx, hv⟩ := G.exists_value S
  let y := fun s => if s ∈ insert 0 S then x s else 0
  have hsum (f : ℝ → (ι → ℝ) → ℝ) (hf : ∀ s, f s 0 = 0) :
      (∑ s ∈ insert 0 T, f s (y s)) = ∑ s ∈ insert 0 S, f s (x s) := by
    rw [← Finset.sum_subset hST (fun s _ hs => by simp only [y, ite_eq_right hs, hf])]
    exact Finset.sum_congr rfl fun s hs => by simp only [y, ite_eq_left hs]
  have hy : y ∈ G.plans T := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · change 0 ≤ (if s ∈ insert 0 S then x s else 0) i
      split
      · exact hx.1 s i
      · rfl
    · exact (hsum (fun _ z => z i) (fun _ => rfl)).trans (hx.2 i)
  rw [← hv, ← hsum G.bet G.bet_zero_vector]
  exact G.le_value hy

theorem value_le_valueAll {B : ℝ} {S : Finset ℝ} (hS : ∀ s ∈ S, 0 < s ∧ s ≤ B) : G.value S ≤ G.valueAll B := by
  unfold valueAll
  refine le_csSup ?_ ⟨S, hS, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨F, _, rfl⟩
  exact G.value_le fun x hx => by simpa using G.plan_bound hx

theorem valueAll_le {B v : ℝ} (h : ∀ F : Finset ℝ, (∀ s ∈ F, 0 < s ∧ s ≤ B) → G.value F ≤ v) :
    G.valueAll B ≤ v := by
  exact csSup_le ⟨G.value ∅, ∅, by simp, rfl⟩ (by rintro _ ⟨F, hF, rfl⟩; exact h F hF)

theorem loss_nonneg {B : ℝ} {S : Finset ℝ} (hS : Menu B S) : 0 ≤ G.loss B S := by
  exact sub_nonneg.mpr (G.value_le_valueAll hS.2)

/-- The common frame of the upper bounds: if every bet at a missing size can be moved to the menu at a cost of at most `δ`
per unit of dealt mass, the menu loses at most `δ`. -/
theorem loss_le_of_replace {B δ : ℝ} {S : Finset ℝ} (hS : Menu B S) (hδ : 0 ≤ δ)
    (h : ∀ b, 0 < b → b ≤ B → b ∉ S → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        G.bet b x ≤ ∑ s ∈ insert 0 S, G.bet s (y s) + δ * ∑ j, G.q j * G.n x j) :
    G.loss B S ≤ δ := by
  classical
  apply sub_le_iff_le_add.mpr
  apply G.valueAll_le
  intro F hF
  apply G.value_le
  intro x hx
  have replace (b : (↑(insert 0 F) : Type)) :
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧
        (∀ i, ∑ s ∈ insert 0 S, y s i = x b i) ∧
        G.bet b (x b) ≤ ∑ s ∈ insert 0 S, G.bet s (y s) + δ * ∑ j, G.q j * G.n (x b) j := by
    by_cases hb : b.val ∈ insert 0 S
    · refine ⟨fun s => if s = b.val then x b else 0, ?_, ?_, ?_⟩
      · intro s i
        dsimp only
        split
        · exact hx.1 _ _
        · rfl
      · intro i
        have he (s : ℝ) : (if s = b.val then x b else 0) i = if s = b.val then x b i else 0 := by
          split <;> rfl
        simp only [he, Finset.sum_ite_eq', ite_eq_left hb]
      · have he : (∑ s ∈ insert 0 S, G.bet s (if s = b.val then x b else 0)) = G.bet b (x b) := by
          rw [Finset.sum_eq_single b.val]
          · simp
          · intro s _ hs
            simp [hs]
          · exact fun hn => (hn hb).elim
        rw [he]
        apply le_add_of_nonneg_right
        exact mul_nonneg hδ (Finset.sum_nonneg fun j _ => mul_nonneg (G.q_pos j).le
          (Finset.sum_nonneg fun i _ => mul_nonneg ((G.E_nonneg i j).trans (G.E_le i j)) (hx.1 _ _)))
    · have hbF : b.val ∈ F := (Finset.mem_insert.mp b.property).resolve_left
          (fun e => hb (Finset.mem_insert.mpr (Or.inl e)))
      exact h b (hF b hbF).1 (hF b hbF).2 (fun hb' => hb (Finset.mem_insert_of_mem hb')) _ (hx.1 b)
  choose y hy hySum hyBet using replace
  let z := fun s => ∑ b, y b s
  have hz : z ∈ G.plans S := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · simpa [z] using Finset.sum_nonneg (s := Finset.univ) (fun b _ => hy b s i)
    · simp only [z, Finset.sum_apply]
      rw [Finset.sum_comm]
      simp only [hySum]
      exact (Finset.sum_coe_sort (insert 0 F) (fun b => x b i)).trans (hx.2 i)
  have hv := G.le_value hz
  have hmass : ∑ b : (↑(insert 0 F) : Type), ∑ j, G.q j * G.n (x b) j = G.mass := by
    exact (Finset.sum_coe_sort (insert 0 F) (fun b => ∑ j, G.q j * G.n (x b) j)).trans (G.deal_sum hx)
  rw [← Finset.sum_coe_sort]
  calc
    _ ≤ ∑ b, (∑ s ∈ insert 0 S, G.bet s (y b s) + δ * ∑ j, G.q j * G.n (x b) j) :=
      Finset.sum_le_sum fun b _ => hyBet b
    _ = (∑ s ∈ insert 0 S, ∑ b, G.bet s (y b s)) + δ * G.mass := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, Finset.sum_comm]
    _ ≤ (∑ s ∈ insert 0 S, G.bet s (z s)) + δ * G.mass :=
      add_le_add_left (Finset.sum_le_sum fun s _ => G.bet_sum_le Finset.univ s (fun b => y b s)) _
    _ ≤ _ := by
      have hh := add_le_add_left ((div_le_iff₀ (show 0 < G.mass from G.mass_pos)).mp hv) (δ * G.mass)
      simpa only [add_mul, add_comm] using hh

end BetSizing.River

namespace BetSizing

/-- A size that is not in the menu lies in a gap. -/
theorem exists_gap {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {b : ℝ} (h0 : 0 < b) (hB : b ≤ B) (hb : b ∉ S) :
    ∃ l u, IsGap S l u ∧ 0 ≤ l ∧ l < b ∧ b < u ∧ u ∈ S ∧ u ≤ B := by
  classical
  let A := (insert 0 S).filter (· < b)
  let C := (insert 0 S).filter (b < ·)
  have hA : A.Nonempty := ⟨0, by simp [A, h0]⟩
  have hlt : b < B := lt_of_le_of_ne hB (fun e => hb (e ▸ hS.1))
  have hC : C.Nonempty := ⟨B, by simp [C, hS.1, hlt]⟩
  let l := A.max' hA
  let u := C.min' hC
  have hl := Finset.mem_filter.mp (A.max'_mem hA)
  have hu := Finset.mem_filter.mp (C.min'_mem hC)
  have hl0 : 0 ≤ l := Finset.le_max' _ _ (by simp [A, h0])
  have huS : u ∈ S := (Finset.mem_insert.mp hu.1).resolve_left (by linarith [hu.2])
  refine ⟨l, u, ⟨hl.1, hu.1, hl.2.trans hu.2, ?_⟩, hl0, hl.2, hu.2, huS, (hS.2 u huS).2⟩
  intro s hs
  rcases lt_trichotomy s b with h | rfl | h
  · exact Or.inl (A.le_max' _ (Finset.mem_filter.mpr ⟨hs, h⟩))
  · exact ((Finset.mem_insert.mp hs).elim h0.ne' hb).elim
  · exact Or.inr (C.min'_le _ (Finset.mem_filter.mpr ⟨hs, h⟩))

theorem IsGap.nonneg {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (h : IsGap S l u) : 0 ≤ l := by
  rcases Finset.mem_insert.mp h.1 with rfl | hl
  · exact le_rfl
  · exact (hS.2 l hl).1.le

theorem IsGap.mem_right {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {l u : ℝ} (h : IsGap S l u) : u ∈ S := by
  exact (Finset.mem_insert.mp h.2.1).resolve_left ((h.nonneg hS).trans_lt h.2.2.1).ne' 

theorem finite_gaps (S : Finset ℝ) (f : ℝ → ℝ → ℝ) : {r | ∃ l u, IsGap S l u ∧ r = f l u}.Finite := by
  refine (((insert 0 S).finite_toSet.prod (insert 0 S).finite_toSet).image
    (fun p : ℝ × ℝ => f p.1 p.2)).subset ?_
  rintro _ ⟨l, u, h, rfl⟩
  exact ⟨(l, u), ⟨h.1, h.2.1⟩, rfl⟩

theorem le_maxGap {S : Finset ℝ} (f : ℝ → ℝ → ℝ) {l u : ℝ} (h : IsGap S l u) : f l u ≤ maxGap S f := by
  exact le_csSup (finite_gaps S f).bddAbove ⟨l, u, h, rfl⟩

/-- The maximum over the gaps is attained. -/
theorem exists_maxGap {B : ℝ} {S : Finset ℝ} (hS : Menu B S) (f : ℝ → ℝ → ℝ) :
    ∃ l u, IsGap S l u ∧ maxGap S f = f l u := by
  classical
  let A := S
  have hA : A.Nonempty := ⟨B, hS.1⟩
  let u := A.min' hA
  have hu : u ∈ S := A.min'_mem hA
  have hg : IsGap S 0 u := by
    refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, (hS.2 u hu).1, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Or.inl le_rfl
    · exact Or.inr (A.min'_le _ hs)
  let R := {r | ∃ l u, IsGap S l u ∧ r = f l u}
  have hR : R.Nonempty := ⟨f 0 u, 0, u, hg, rfl⟩
  obtain ⟨r, ⟨l, u, h, rfl⟩, hr⟩ := (finite_gaps S f).exists_maximal hR
  exact ⟨l, u, h, le_antisymm (csSup_le hR fun z hz => le_of_not_gt fun hgt => hgt.not_ge (hr hz hgt.le))
    (le_maxGap f h)⟩

theorem maxGap_le {B : ℝ} {S : Finset ℝ} (hS : Menu B S) {f : ℝ → ℝ → ℝ} {v : ℝ}
    (h : ∀ l u, IsGap S l u → f l u ≤ v) : maxGap S f ≤ v := by
  obtain ⟨l, u, hg, he⟩ := exists_maxGap hS f
  rw [he]
  exact h l u hg

end BetSizing
