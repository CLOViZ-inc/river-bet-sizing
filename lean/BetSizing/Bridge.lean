import BetSizing.RaisePlan
import BetSizing.RaiseCore

/-! # The game half of Theorems 9 and 11

`Split.Bridge`: a split of the value hands of a bet `b` between checking and the sizes of `T` gives a replacement of the
bet in every game with independent deals and no ties, at the cost `β` per unit of value hands.

After `Lemma 8` (balanced play at `b`), the strongest share `(1+b)/(1+2b)` of the bet are the value hands `v`, the rest
the bluffs `w`. The value hands are split among the sizes by strength, so that of the value hands above any OOP hand
the share `Y s` goes to `s`; the bluffs are split in proportion. Callers of raises are the strongest hands. -/

namespace BetSizing.Split

open scoped BigOperators
open River

noncomputable section

set_option maxHeartbeats 4000000

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Splitting hands by strength: for monotone `T s` with sum the identity, the hands `z` split into parts `z' s` such
that the mass of `z' s` above any strength `e` is `T s` of the mass of `z` above `e`. -/
theorem exists_split_hands [DecidableEq ι] (a z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (F : Finset ℝ) (T : ℝ → ℝ → ℝ)
    (hT0 : ∀ s ∈ F, T s 0 = 0) (hmono : ∀ s ∈ F, MonotoneOn (T s) (Set.Icc 0 (∑ i, z i)))
    (hsum : ∀ m ∈ Set.Icc (0 : ℝ) (∑ i, z i), ∑ s ∈ F, T s m = m) :
    ∃ z' : ℝ → ι → ℝ, (∀ s ∈ F, ∀ i, 0 ≤ z' s i) ∧ (∀ i, ∑ s ∈ F, z' s i = z i) ∧
      ∀ s ∈ F, ∀ e : ℝ, ∑ i ∈ Finset.univ.filter (fun i => e < a i), z' s i =
        T s (∑ i ∈ Finset.univ.filter (fun i => e < a i), z i) := by
  have hz0 : ∀ S : Finset ι, 0 ≤ ∑ i ∈ S, z i := fun S => Finset.sum_nonneg fun i _ => hz i
  have hzle : ∀ S : Finset ι, ∑ i ∈ S, z i ≤ ∑ i, z i := fun S =>
    Finset.sum_le_univ_sum_of_nonneg hz
  have key : ∀ S : Finset ι, ∃ z' : ℝ → ι → ℝ, (∀ s ∈ F, ∀ i, 0 ≤ z' s i) ∧
      (∀ i ∈ S, ∑ s ∈ F, z' s i = z i) ∧
      ∀ s ∈ F, ∀ e : ℝ, ∑ i ∈ S.filter (fun i => e < a i), z' s i =
        T s (∑ i ∈ S.filter (fun i => e < a i), z i) := by
    intro S
    induction S using Finset.induction_on_max_value (fun i => -a i) with
    | empty => exact ⟨fun _ _ => 0, fun _ _ _ => le_rfl, fun i hi => by simp at hi,
        fun s hs e => by simp [hT0 s hs]⟩
    | insert i S hiS hmin ih =>
      obtain ⟨z', hnn, hs, hprop⟩ := ih
      set M := ∑ k ∈ S, z k with hM
      have hMi : M + z i = ∑ k ∈ insert i S, z k := by rw [Finset.sum_insert hiS]; ring
      refine ⟨fun s k => if k = i then T s (M + z i) - T s M else z' s k, ?_, ?_, ?_⟩
      · intro s hsF k
        by_cases hk : k = i
        · simp only [hk, ite_true, sub_nonneg]
          apply hmono s hsF ⟨hz0 S, hzle S⟩ ⟨by linarith [hz0 S, hz i], hMi ▸ hzle _⟩
          linarith [hz i]
        · simp only [hk, ite_false]; exact hnn s hsF k
      · intro k hk
        by_cases hki : k = i
        · simp only [hki, ite_true]
          rw [Finset.sum_sub_distrib, hsum _ ⟨by linarith [hz0 S, hz i], hMi ▸ hzle _⟩,
            hsum _ ⟨hz0 S, hzle S⟩]
          ring
        · simp only [hki, ite_false]
          exact hs k ((Finset.mem_insert.mp hk).resolve_left hki)
      · intro s hsF e
        have hSi : ∀ k ∈ S, k ≠ i := fun k hk h => hiS (h ▸ hk)
        have hrest : ∑ k ∈ S.filter (fun k => e < a k), (if k = i then T s (M + z i) - T s M else z' s k) =
            ∑ k ∈ S.filter (fun k => e < a k), z' s k :=
          Finset.sum_congr rfl fun k hk => by
            simp only [hSi k (Finset.mem_filter.mp hk).1, ite_false]
        rw [Finset.filter_insert]
        by_cases he : e < a i
        · have hall : S.filter (fun k => e < a k) = S := by
            apply Finset.filter_true_of_mem
            intro k hk
            have := hmin k hk
            linarith
          have hp := hprop s hsF e
          rw [hall] at hrest hp
          simp only [he, ite_true, hall]
          rw [Finset.sum_insert hiS, Finset.sum_insert hiS, hrest, hp]
          simp only [ite_true]
          rw [← hM]
          ring_nf
        · simp only [he, ite_false]
          rw [hrest, hprop s hsF e]
  obtain ⟨z', hnn, hs, hprop⟩ := key Finset.univ
  exact ⟨z', hnn, fun i => hs i (Finset.mem_univ i), hprop⟩

/-- The mass of `y` above the OOP hand `j`. -/
theorem chk_eq_filter {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hNT : NoTies G a d) (y : ι → ℝ) (j : κ) :
    G.chk y j = ∑ i ∈ Finset.univ.filter (fun i => d j < a i), y i := by
  classical
  rw [Finset.sum_filter, River.chk, River.n, River.e, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hne, hN, hE⟩ := hNT i j
  rw [hN, hE]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

theorem e_eq_chk {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hNT : NoTies G a d) (y : ι → ℝ) (j : κ) :
    G.e y j = ∑ i, y i - G.chk y j := by
  rw [River.chk, hNT.n_eq]; ring

/-! ### `take` -/

/-- A line of `take`. -/
def line (s y r : ℝ) : ℝ := (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y)

theorem take_bdd {R : Set ℝ} {s y : ℝ} (hs : 0 < s) (hR : ∀ r ∈ R, s < r) (hRb : BddAbove R) :
    BddAbove ((fun r => (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y)) '' insert s R) := by
  obtain ⟨M, hM⟩ := hRb
  refine ⟨(1 + 2 * max s M) * (1 + |y|), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  show (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y) ≤ (1 + 2 * max s M) * (1 + |y|)
  have hsr : s ≤ r := by
    rcases hr with rfl | hr
    · exact le_rfl
    · exact (hR r hr).le
  have hrM : r ≤ max s M := by
    rcases hr with rfl | hr
    · exact le_max_left _ _
    · exact (hM hr).trans (le_max_right _ _)
  have h1 : (1 + 2 * s) / (1 + s + r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 : 0 ≤ (1 + 2 * s) / (1 + s + r) := div_nonneg (by linarith) (by linarith)
  have hy := neg_abs_le y
  have h3 : (1 + 2 * s) / (1 + s + r) - y ≤ 1 + |y| := by linarith
  rcases le_total 0 ((1 + 2 * s) / (1 + s + r) - y) with h | h
  · exact mul_le_mul (by linarith) h3 h (by linarith [le_max_left s M])
  · have : (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    have : 0 ≤ (1 + 2 * max s M) * (1 + |y|) :=
      mul_nonneg (by linarith [le_max_left s M]) (by linarith [abs_nonneg y])
    linarith

theorem le_take {R : Set ℝ} {s y r : ℝ} (hs : 0 < s) (hR : ∀ r ∈ R, s < r) (hRb : BddAbove R)
    (hr : r ∈ insert s R) : (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y) ≤ take R s y :=
  le_csSup (take_bdd hs hR hRb) ⟨r, hr, rfl⟩

theorem take_nonneg {R : Set ℝ} {s y : ℝ} (hs : 0 < s) (hR : ∀ r ∈ R, s < r) (hRb : BddAbove R)
    (hy : y ≤ 1) : 0 ≤ take R s y := by
  have := le_take (y := y) hs hR hRb (Set.mem_insert s R)
  have h : (1 + 2 * s) / (1 + s + s) = 1 := by
    rw [div_eq_one_iff_eq (by linarith)]; ring
  rw [h] at this
  nlinarith

theorem take_le {R : Set ℝ} {s y M : ℝ}
    (h : ∀ r ∈ insert s R, (1 + 2 * r) * ((1 + 2 * s) / (1 + s + r) - y) ≤ M) : take R s y ≤ M :=
  csSup_le ⟨_, s, Set.mem_insert s R, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

/-! ### One size -/

/-- A size `s` with value hands of mass `U` and bluffs in the ratio `s/(1+s)`, of which the share `ys` of the value hands
is above the OOP hand and all bluffs below it, pays at least `|y| - U E_s(ys)`. -/
theorem new_lower1 {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hNT : NoTies G a d) {R : Set ℝ} {s U ys : ℝ}
    (hs : 0 < s) (hR : ∀ r ∈ R, s < r) (hRb : BddAbove R) (hU : 0 ≤ U) (hys1 : ys ≤ 1)
    {y : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ} (hn : ∑ i, y i = U * (1 + s / (1 + s)))
    (hchk : G.chk y j = U * ys)
    (hc : ∀ r ∈ R, ∑ i, c r i = (1 + s) / (1 + s + r) * ∑ i, y i ∧
      G.e (c r) j = max 0 (G.e y j - ∑ i, y i + ∑ i, c r i)) :
    ∑ i, y i - U * take R s ys ≤ G.raisePay R s y c j := by
  have ht0 := take_nonneg (y := ys) hs hR hRb hys1
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have hs1' : (1 : ℝ) + s ≠ 0 := hs1.ne'
  have hn' : ∑ i, y i = U * (1 + 2 * s) / (1 + s) := by
    rw [hn]; field_simp; ring
  have he : G.e y j = ∑ i, y i - U * ys := by rw [e_eq_chk hNT, hchk]
  apply G.le_raisePay
  · rw [hNT.n_eq]; nlinarith
  · rw [hNT.n_eq, he]
    have hl := le_take (y := ys) hs hR hRb (Set.mem_insert s R)
    have h : (1 + 2 * s) / (1 + s + s) = 1 := by
      rw [div_eq_one_iff_eq (by linarith)]; ring
    rw [h] at hl
    have hUl := mul_le_mul_of_nonneg_left hl hU
    have : (1 + s) * ∑ i, y i - (1 + 2 * s) * (∑ i, y i - U * ys) =
        ∑ i, y i - U * ((1 + 2 * s) * (1 - ys)) := by
      rw [hn']; field_simp; ring
    linarith
  · intro r hr
    have hsr := hR r hr
    have hsr' : (1 : ℝ) + s + r ≠ 0 := by linarith
    obtain ⟨hcs, hce⟩ := hc r hr
    rw [hNT.n_eq, hNT.n_eq, hce, he, hcs]
    have hK : (1 + s) / (1 + s + r) * ∑ i, y i = U * ((1 + 2 * s) / (1 + s + r)) := by
      rw [hn']; field_simp
    have hl := le_take (y := ys) hs hR hRb (Set.mem_insert_of_mem s hr)
    have hmax : (1 + 2 * r) * max 0 ((1 + 2 * s) / (1 + s + r) - ys) ≤ take R s ys := by
      rcases le_total 0 ((1 + 2 * s) / (1 + s + r) - ys) with h | h
      · rw [max_eq_right h]; exact hl
      · rw [max_eq_left h]; simpa using ht0
    have hm2 : max 0 (∑ i, y i - U * ys - ∑ i, y i + U * ((1 + 2 * s) / (1 + s + r))) =
        U * max 0 ((1 + 2 * s) / (1 + s + r) - ys) := by
      rw [show ∑ i, y i - U * ys - ∑ i, y i + U * ((1 + 2 * s) / (1 + s + r)) =
        U * ((1 + 2 * s) / (1 + s + r) - ys) by ring, mul_max_of_nonneg _ _ hU, mul_zero]
    rw [hK, hm2]
    have hUm := mul_le_mul_of_nonneg_left hmax hU
    have : -s * ∑ i, y i + (1 + s + r) * (U * ((1 + 2 * s) / (1 + s + r))) = ∑ i, y i := by
      rw [hn']; field_simp; ring
    nlinarith

/-- The same size when the OOP hand is below all its value hands: it pays at least `|y|`. -/
theorem new_lower2 {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hNT : NoTies G a d) {R : Set ℝ} {s U : ℝ}
    (hs : 0 < s) (hR : ∀ r ∈ R, s < r) (hU : 0 ≤ U)
    {y : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ} (hn : ∑ i, y i = U * (1 + s / (1 + s)))
    (hchk : U ≤ G.chk y j)
    (hc : ∀ r ∈ R, ∑ i, c r i = (1 + s) / (1 + s + r) * ∑ i, y i ∧
      G.e (c r) j = max 0 (G.e y j - ∑ i, y i + ∑ i, c r i)) :
    ∑ i, y i ≤ G.raisePay R s y c j := by
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have hs1' : (1 : ℝ) + s ≠ 0 := hs1.ne'
  have hn' : ∑ i, y i = U * (1 + 2 * s) / (1 + s) := by
    rw [hn]; field_simp; ring
  have he : G.e y j ≤ ∑ i, y i - U := by rw [e_eq_chk hNT]; linarith
  apply G.le_raisePay
  · rw [hNT.n_eq]
  · rw [hNT.n_eq]
    have : s * ∑ i, y i = (1 + 2 * s) * (∑ i, y i - U) := by rw [hn']; field_simp; ring
    nlinarith
  · intro r hr
    have hsr := hR r hr
    obtain ⟨hcs, hce⟩ := hc r hr
    have hsr' : (1 : ℝ) + s + r ≠ 0 := by linarith
    have hK : (1 + s) / (1 + s + r) * ∑ i, y i ≤ U := by
      have e1 : (1 + s) / (1 + s + r) * ∑ i, y i = U * ((1 + 2 * s) / (1 + s + r)) := by
        rw [hn']; field_simp
      rw [e1]
      exact mul_le_of_le_one_right hU ((div_le_one (by linarith)).mpr (by linarith))
    have h0 : max 0 (G.e y j - ∑ i, y i + ∑ i, c r i) = 0 := by
      apply max_eq_left; rw [hcs]; linarith
    rw [hNT.n_eq, hNT.n_eq, hce, h0, hcs]
    have : (1 + s + r) * ((1 + s) / (1 + s + r) * ∑ i, y i) = (1 + s) * ∑ i, y i := by
      field_simp
    nlinarith

/-- The old bet `b` in balanced play, against an OOP hand above all bluffs and below the share `y` of the value hands
`V`: it pays at most `|z| - V E_b(y)`. -/
theorem old_upper {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hNT : NoTies G a d) {R : Set ℝ} {b V y : ℝ}
    (hb : 0 < b) (hR : ∀ r ∈ R, b < r) (hRb : BddAbove R) (hV : 0 < V)
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) {c : ℝ → ι → ℝ} (hc : c ∈ callers z) {j : κ}
    (hVz : (1 + b) * ∑ i, z i = (1 + 2 * b) * V) (hchk : G.chk z j = V * y)
    (hcs : ∀ r ∈ R, ∑ i, c r i = (1 + b) / (1 + b + r) * ∑ i, z i ∧
      G.e (c r) j = max 0 (G.e z j - ∑ i, z i + ∑ i, c r i)) :
    G.raisePay R b z c j ≤ ∑ i, z i - V * take R b y := by
  have hbd : BddBelow (G.responses R b z c j) :=
    G.responses_bdd ⟨hb.le, fun r hr => (hR r hr).le, hRb⟩ hz hc j
  set P := G.raisePay R b z c j
  have he : G.e z j = ∑ i, z i - V * y := by rw [e_eq_chk hNT, hchk]
  suffices h : take R b y ≤ (∑ i, z i - P) / V by
    rw [le_div_iff₀ hV] at h; linarith
  apply take_le
  intro r hr
  rw [le_div_iff₀ hV]
  rcases hr with rfl | hr
  · have := G.raisePay_le_call hbd
    rw [hNT.n_eq, he] at this
    have h : (1 + 2 * r) / (1 + r + r) = 1 := by
      rw [div_eq_one_iff_eq (by linarith)]; ring
    rw [h]
    nlinarith
  · have := G.raisePay_le_raise hbd hr
    have hbr := hR r hr
    have hbr' : (1 : ℝ) + b + r ≠ 0 := by linarith
    obtain ⟨hcs1, hce⟩ := hcs r hr
    rw [hNT.n_eq, hNT.n_eq, hce, hcs1, he] at this
    have hK : (1 + b) / (1 + b + r) * ∑ i, z i = V * ((1 + 2 * b) / (1 + b + r)) := by
      field_simp; linarith
    rw [hK] at this
    have hm := le_max_right 0 (∑ i, z i - V * y - ∑ i, z i + V * ((1 + 2 * b) / (1 + b + r)))
    have hm' := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 1 + 2 * r)
    have : (1 + b + r) * (V * ((1 + 2 * b) / (1 + b + r))) = (1 + 2 * b) * V := by
      field_simp
    nlinarith

/-! ### The bridge -/

theorem chk_add' (G : River ι κ) (x y : ι → ℝ) (j : κ) : G.chk (x + y) j = G.chk x j + G.chk y j := by
  simp only [River.chk, G.n_plus, G.e_plus]; ring

theorem chk_smul' (G : River ι κ) (t : ℝ) (x : ι → ℝ) (j : κ) : G.chk (t • x) j = t * G.chk x j := by
  simp only [River.chk, G.n_scale, G.e_scale]; ring

theorem chk_nonneg' {G : River ι κ} {a : ι → ℝ} {d : κ → ℝ} (hNT : NoTies G a d) {y : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i) (j : κ) : 0 ≤ G.chk y j := by
  rw [chk_eq_filter hNT]; exact Finset.sum_nonneg fun i _ => hy i

theorem bridge : Bridge := by
  intro ι κ _ _ G hG R b β T W Y hb hRb hRbc hT hβ hW0 hW hWsum hbl hY htake x c hx hc
  classical
  obtain ⟨a, d, hNT0⟩ := hG
  have hNT : NoTies G a d := hNT0
  have hE := hNT.hE
  obtain ⟨f, c0, hf, -, hc0, hsum0, hstrong0, hineq⟩ :=
    balanced (ι := ι) (κ := κ) G a d (fun i j => hNT i j) b (R b) hb hRb hRbc x c hx hc
  set z : ι → ℝ := x - f with hzdef
  have hz : ∀ i, 0 ≤ z i := fun i => sub_nonneg.mpr (hf i).2
  set Mz := ∑ i, z i with hMzdef
  have hMz0 : 0 ≤ Mz := Finset.sum_nonneg fun i _ => hz i
  have hb1 : (0 : ℝ) < 1 + b := by linarith
  have hb2 : (0 : ℝ) < 1 + 2 * b := by linarith
  set V := (1 + b) / (1 + 2 * b) * Mz with hVdef
  have hV0 : 0 ≤ V := by positivity
  have hVM : V ≤ Mz := mul_le_of_le_one_left hMz0 ((div_le_one hb2).mpr (by linarith))
  have hVz : (1 + b) * Mz = (1 + 2 * b) * V := by rw [hVdef]; field_simp
  set τb := b / (1 + b) with hτb
  have hτb0 : 0 < τb := by positivity
  have hMzV : Mz = V + τb * V := by rw [hVdef, hτb]; field_simp; ring
  have hMzx : Mz ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => sub_le_self _ (hf i).1
  -- value hands and bluffs
  obtain ⟨v, hv, hvsum, -, hve⟩ := exists_strongCut G a d hE z hz hV0 hVM
  set w := z - v with hwdef
  have hw : ∀ i, 0 ≤ w i := fun i => sub_nonneg.mpr (hv i).2
  have hzvw : z = v + w := by ext i; simp [w]
  have hchkv : ∀ j, G.chk v j = min V (G.chk z j) := by
    intro j
    rw [River.chk, River.chk, hNT.n_eq, hNT.n_eq, hve j, hvsum, ← hMzdef]
    rcases le_total 0 (G.e z j - Mz + V) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
  -- the split of the value hands
  have hv0 : ∀ i, 0 ≤ v i := fun i => (hv i).1
  have hT0 : (0 : ℝ) ∉ T := fun h => lt_irrefl 0 (hT 0 h).1
  have hY1 : ∀ s ∈ insert 0 T, Y s 1 = W s := by
    have h1 : ∑ s ∈ insert 0 T, (W s - Y s 1) = 0 := by
      rw [Finset.sum_sub_distrib, hWsum, hY.sum 1 ⟨zero_le_one, le_rfl⟩, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun s hs => sub_nonneg.mpr
      (hY.le s hs 1 ⟨zero_le_one, le_rfl⟩))).mp h1
    intro s hs; linarith [this s hs]
  set TT : ℝ → ℝ → ℝ := fun s m => V * Y s (m / V) with hTT
  obtain ⟨v', hv'nn, hv'sum, hv'prop⟩ := exists_split_hands a v hv0 (insert 0 T) TT
    (fun s hs => by simp [TT, hY.zero s hs])
    (by
      intro s hs m hm m' hm' hmm
      rw [hvsum] at hm hm'
      rcases hV0.eq_or_lt with h0 | hpos
      · have : m = m' := by
          have := hm.1; have := hm.2; have := hm'.1; have := hm'.2; linarith
        rw [this]
      · simp only [TT]
        apply mul_le_mul_of_nonneg_left _ hV0
        apply hY.mono s hs ⟨div_nonneg hm.1 hV0, (div_le_one hpos).mpr hm.2⟩
          ⟨div_nonneg hm'.1 hV0, (div_le_one hpos).mpr hm'.2⟩
        exact div_le_div_of_nonneg_right hmm hV0)
    (by
      intro m hm
      rw [hvsum] at hm
      simp only [TT]
      rw [← Finset.mul_sum]
      rcases hV0.eq_or_lt with h0 | hpos
      · rw [← h0]; linarith [hm.1, hm.2, h0]
      · rw [hY.sum _ ⟨div_nonneg hm.1 hV0, (div_le_one hpos).mpr hm.2⟩]; field_simp)
  have hTTV : ∀ s ∈ insert 0 T, TT s V = V * W s := by
    intro s hs
    simp only [TT]
    rcases hV0.eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · rw [div_self hpos.ne', hY1 s hs]
  have hchkv' : ∀ s ∈ insert 0 T, ∀ j, G.chk (v' s) j = TT s (G.chk v j) := by
    intro s hs j
    rw [chk_eq_filter hNT, chk_eq_filter hNT]
    exact hv'prop s hs (d j)
  have hv'mass : ∀ s ∈ insert 0 T, ∑ i, v' s i = V * W s := by
    intro s hs
    have hall : Finset.univ.filter (fun i => -(∑ k, |a k|) - 1 < a i) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _
      have h1 : |a i| ≤ ∑ k, |a k| :=
        Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_abs_le (a i)]
    have := hv'prop s hs (-(∑ k, |a k|) - 1)
    rw [hall, hvsum] at this
    rw [this, hTTV s hs]
  -- the new plan
  set ρ : ℝ → ℝ := fun s => W s * (s / (1 + s)) / τb with hρ
  let x' : ℝ → ι → ℝ := fun s => if s = 0 then f + v' 0 + (β / τb) • w
    else if s ∈ T then v' s + ρ s • w else 0
  have hx'0 : x' 0 = f + v' 0 + (β / τb) • w := by simp [x']
  have hx's : ∀ s ∈ T, x' s = v' s + ρ s • w := by
    intro s hs
    have : s ≠ 0 := (hT s hs).1.ne'
    simp [x', this, hs]
  have hρ0 : ∀ s ∈ T, 0 ≤ ρ s := by
    intro s hs
    have := (hT s hs).1
    have := hW s hs
    simp only [ρ]; positivity
  have hx'nn : ∀ s i, 0 ≤ x' s i := by
    intro s i
    by_cases h0 : s = 0
    · rw [h0, hx'0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hv'nn 0 (Finset.mem_insert_self 0 T) i
      have := mul_nonneg (div_nonneg hβ hτb0.le) (hw i)
      linarith [(hf i).1]
    · by_cases hs : s ∈ T
      · rw [hx's s hs]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hv'nn s (Finset.mem_insert_of_mem hs) i
        have := mul_nonneg (hρ0 s hs) (hw i)
        linarith
      · simp [x', h0, hs]
  have hρsum : β / τb + ∑ s ∈ T, ρ s = 1 := by
    simp only [ρ]
    rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq hτb0.ne', hτb]
    linarith
  have hx'sum : ∀ i, ∑ s ∈ insert 0 T, x' s i = x i := by
    intro i
    rw [Finset.sum_insert hT0, hx'0]
    have h1 : ∑ s ∈ T, x' s i = ∑ s ∈ T, v' s i + (∑ s ∈ T, ρ s) * w i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [hx's s hs]; simp
    have h2 := hv'sum i
    rw [Finset.sum_insert hT0] at h2
    rw [h1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : β / τb * w i + (∑ s ∈ T, ρ s) * w i = w i := by rw [← add_mul, hρsum, one_mul]
    have h4 : z i = v i + w i := by rw [hzvw]; rfl
    have h5 : x i = f i + z i := by simp [z]
    linarith
  have hwsum : ∑ i, w i = τb * V := by
    have : ∑ i, w i = Mz - V := by
      rw [show ∑ i, w i = ∑ i, z i - ∑ i, v i by simp [w, Finset.sum_sub_distrib], hvsum]
    linarith
  have hx'mass : ∀ s ∈ T, ∑ i, x' s i = V * W s * (1 + s / (1 + s)) := by
    intro s hs
    rw [hx's s hs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hv'mass s (Finset.mem_insert_of_mem hs), hwsum, ρ]
    field_simp
  -- callers
  have hcut : ∀ s r : ℝ, ∃ cc : ι → ℝ, (∀ i, 0 ≤ cc i ∧ cc i ≤ x' s i) ∧
      (s ∈ T → s < r → ∑ i, cc i = (1 + s) / (1 + s + r) * ∑ i, x' s i ∧
        ∀ j, G.e cc j = max 0 (G.e (x' s) j - ∑ i, x' s i + ∑ i, cc i)) := by
    intro s r
    by_cases h : s ∈ T ∧ s < r
    · have hs0 := (hT s h.1).1
      have hn0 : 0 ≤ ∑ i, x' s i := Finset.sum_nonneg fun i _ => hx'nn s i
      obtain ⟨cc, hcc, hccs, -, hcce⟩ := exists_strongCut G a d hE (x' s) (hx'nn s)
        (t := (1 + s) / (1 + s + r) * ∑ i, x' s i) (mul_nonneg (div_nonneg (by linarith) (by linarith [h.2])) hn0)
        (mul_le_of_le_one_left hn0 ((div_le_one (by linarith)).mpr (by linarith [h.2])))
      exact ⟨cc, hcc, fun _ _ => ⟨hccs, fun j => by rw [hcce j, hccs]⟩⟩
    · exact ⟨0, fun i => ⟨le_rfl, hx'nn s i⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose cc hcc using hcut
  refine ⟨x', cc, hx'nn, hx'sum, fun s _ r i => hcc s r |>.1 i, ?_⟩
  intro j
  -- the hand `j`
  have hold := hineq j
  have hchkzvw : G.chk z j = G.chk v j + G.chk w j := by rw [hzvw, chk_add']
  have hchkw0 := chk_nonneg' hNT hw j
  have hchkf : G.n f j - G.e f j = G.chk f j := rfl
  have hchk0 : G.n (x' 0) j - G.e (x' 0) j =
      G.chk f j + TT 0 (G.chk v j) + β / τb * G.chk w j := by
    show G.chk (x' 0) j = _
    rw [hx'0, chk_add', chk_add', chk_smul', hchkv' 0 (Finset.mem_insert_self 0 T)]
  have hchks : ∀ s ∈ T, G.chk (x' s) j = TT s (G.chk v j) + ρ s * G.chk w j := by
    intro s hs
    rw [hx's s hs, chk_add', chk_smul', hchkv' s (Finset.mem_insert_of_mem hs)]
  have hccT : ∀ s ∈ T, ∀ r ∈ R s, ∑ i, cc s r i = (1 + s) / (1 + s + r) * ∑ i, x' s i ∧
      G.e (cc s r) j = max 0 (G.e (x' s) j - ∑ i, x' s i + ∑ i, cc s r i) := fun s hs r hr =>
    ⟨((hcc s r).2 hs ((hT s hs).2.1 r hr)).1, ((hcc s r).2 hs ((hT s hs).2.1 r hr)).2 j⟩
  have hRbB : BddAbove (R b) := hRbc.bddAbove.mono (Set.subset_insert b (R b))
  have hRsB : ∀ s ∈ T, BddAbove (R s) := fun s hs =>
    (hT s hs).2.2.bddAbove.mono (Set.subset_insert s (R s))
  have hκ : V ≤ (1 + b) / (1 + 2 * b) * ∑ i, x i :=
    mul_le_mul_of_nonneg_left hMzx (by positivity)
  have hκβ : β * V ≤ (1 + b) / (1 + 2 * b) * β * ∑ i, x i := by nlinarith
  have hWT : ∑ s ∈ T, W s = 1 - W 0 := by
    rw [Finset.sum_insert hT0] at hWsum; linarith
  have hWτ : ∑ s ∈ T, W s * (s / (1 + s)) = τb - β := by rw [hτb]; linarith
  rcases lt_or_ge (G.chk z j) V with hlt | hge
  · -- the OOP hand beats some value hand
    have hVpos : 0 < V := lt_of_le_of_lt (chk_nonneg' hNT hz j) hlt
    have hcv : G.chk v j = G.chk z j := by rw [hchkv j, min_eq_right hlt.le]
    have hcw : G.chk w j = 0 := by linarith
    set y := G.chk v j / V with hy
    have hy0 : 0 ≤ y := div_nonneg (chk_nonneg' hNT hv0 j) hV0
    have hy1 : y ≤ 1 := (div_le_one hVpos).mpr (by rw [hcv]; exact hlt.le)
    have hTTy : ∀ s, TT s (G.chk v j) = V * Y s y := fun s => rfl
    have hP := old_upper hNT (R := R b) (V := V) (y := y) hb hRb hRbB hVpos hz hc0 hVz
      (by rw [← hcv, hy]; field_simp)
      (fun r hr => ⟨hsum0 r hr, strongPart_equity G a d hE (fun i => hc0 r i) (hstrong0 r hr) j⟩)
    have hnew : ∀ s ∈ T, V * W s * (1 + s / (1 + s)) - V * W s * take (R s) s (Y s y / W s) ≤
        G.raisePay (R s) s (x' s) (cc s) j := by
      intro s hs
      have hWs := hW s hs
      have h := new_lower1 hNT (R := R s) (U := V * W s) (ys := Y s y / W s) (hT s hs).1 (hT s hs).2.1
        (hRsB s hs) (by positivity) ((div_le_one hWs).mpr (hY.le s (Finset.mem_insert_of_mem hs) y ⟨hy0, hy1⟩))
        (hx'mass s hs) (by rw [hchks s hs, hcw, hTTy]; field_simp; ring) (hccT s hs)
      rwa [hx'mass s hs] at h
    have hsumnew := Finset.sum_le_sum hnew
    have hsplit : ∑ s ∈ T, (V * W s * (1 + s / (1 + s)) - V * W s * take (R s) s (Y s y / W s)) =
        V * ∑ s ∈ T, W s + V * ∑ s ∈ T, W s * (s / (1 + s)) -
          V * ∑ s ∈ T, W s * take (R s) s (Y s y / W s) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hh := mul_le_mul_of_nonneg_left (htake y ⟨hy0, hy1⟩) hV0
    rw [hchk0, hTTy, hcw]
    rw [hsplit, hWT, hWτ] at hsumnew
    nlinarith
  · -- the OOP hand beats no value hand
    have hcv : G.chk v j = V := by rw [hchkv j, min_eq_left hge]
    have hnew : ∀ s ∈ T, V * W s * (1 + s / (1 + s)) ≤ G.raisePay (R s) s (x' s) (cc s) j := by
      intro s hs
      have h := new_lower2 hNT (R := R s) (U := V * W s) (hT s hs).1 (hT s hs).2.1
        (mul_nonneg hV0 (hW s hs).le) (hx'mass s hs)
        (by rw [hchks s hs, hcv, hTTV s (Finset.mem_insert_of_mem hs)]
            nlinarith [hρ0 s hs]) (hccT s hs)
      rwa [hx'mass s hs] at h
    have hsumnew := Finset.sum_le_sum hnew
    have hsplit : ∑ s ∈ T, V * W s * (1 + s / (1 + s)) =
        V * ∑ s ∈ T, W s + V * ∑ s ∈ T, W s * (s / (1 + s)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hWT, hWτ] at hsumnew
    have hP : G.raisePay (R b) b z c0 j ≤ Mz := by
      have := G.raisePay_le_fold (G.responses_bdd ⟨hb.le, fun r hr => (hRb r hr).le, hRbB⟩ hz hc0 j)
      rwa [hNT.n_eq] at this
    rw [hchk0, hcv, hTTV 0 (Finset.mem_insert_self 0 T)]
    have := mul_nonneg (div_nonneg hβ hτb0.le) hchkw0
    nlinarith

end

end BetSizing.Split
