import BetSizing.Basic

namespace BetSizing.River

open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

noncomputable section

set_option maxHeartbeats 1600000

/-- The fold, call and raise payoffs against a particular OOP hand. -/
def responses (R : Set ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) : Set ℝ :=
  {G.n x j, (1 + s) * G.n x j - (1 + 2 * s) * G.e x j} ∪
    (fun r => -s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j) '' R

theorem responses_nonempty (R : Set ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) :
    (G.responses R s x c j).Nonempty := ⟨G.n x j, Or.inl (by simp)⟩

theorem le_raisePay {R : Set ℝ} {s v : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ}
    (hf : v ≤ G.n x j)
    (hc : v ≤ (1 + s) * G.n x j - (1 + 2 * s) * G.e x j)
    (hr : ∀ r ∈ R, v ≤ -s * G.n x j + (1 + s + r) * G.n (c r) j -
      (1 + 2 * r) * G.e (c r) j) : v ≤ G.raisePay R s x c j := by
  apply le_csInf (G.responses_nonempty R s x c j)
  rintro z (hz | ⟨r, hr', rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hf
    · exact hc
  · exact hr r hr'

theorem n_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) (j : κ) : G.n x j ≤ G.n y j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) ((G.E_nonneg i j).trans (G.E_le i j))

theorem e_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) (j : κ) : G.e x j ≤ G.e y j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (G.E_nonneg i j)

theorem n_z (j : κ) : G.n 0 j = 0 := by simp [n]
theorem e_z (j : κ) : G.e 0 j = 0 := by simp [e]

theorem n_plus (x y : ι → ℝ) (j : κ) : G.n (x + y) j = G.n x j + G.n y j := by
  simp [n, mul_add, Finset.sum_add_distrib]

theorem e_plus (x y : ι → ℝ) (j : κ) : G.e (x + y) j = G.e x j + G.e y j := by
  simp [e, mul_add, Finset.sum_add_distrib]

theorem n_scale (t : ℝ) (x : ι → ℝ) (j : κ) : G.n (t • x) j = t * G.n x j := by
  simp [n, Finset.mul_sum, mul_left_comm]

theorem e_scale (t : ℝ) (x : ι → ℝ) (j : κ) : G.e (t • x) j = t * G.e x j := by
  simp [e, Finset.mul_sum, mul_left_comm]

theorem responses_bddBelow {R : Set ℝ} {s U : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ}
    (hs : 0 ≤ s) (hR : ∀ r ∈ R, s ≤ r ∧ r ≤ U) (hU : s ≤ U)
    (hx : ∀ i, 0 ≤ x i) (hc : c ∈ callers x) (j : κ) :
    BddBelow (G.responses R s x c j) := by
  use -(s * G.n x j) - (1 + 2 * U) * G.e x j
  have hU0 := hs.trans hU
  have hn : 0 ≤ G.n x j := by simpa [G.n_z] using G.n_mono (x := 0) hx j
  have he : 0 ≤ G.e x j := by simpa [G.e_z] using G.e_mono (x := 0) hx j
  have hbase := mul_nonneg hs hn
  have heU := mul_nonneg (by positivity : 0 ≤ 1 + 2 * U) he
  rintro z (hz | ⟨r, hr, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · linarith
    · have := mul_le_mul_of_nonneg_right (show 1 + 2 * s ≤ 1 + 2 * U by linarith) he
      linarith
  · have hr0 := hs.trans (hR r hr).1
    have hnc : 0 ≤ G.n (c r) j := by simpa [G.n_z] using G.n_mono (x := 0) (fun i => (hc r i).1) j
    have hec : 0 ≤ G.e (c r) j := by simpa [G.e_z] using G.e_mono (x := 0) (fun i => (hc r i).1) j
    have hce := G.e_mono (fun i => (hc r i).2) j
    have hm := mul_le_mul (show 1 + 2 * r ≤ 1 + 2 * U by linarith [(hR r hr).2])
      hce hec (by positivity)
    have := mul_nonneg (show 0 ≤ 1 + s + r by positivity) hnc
    linarith

theorem raisePay_le_fold {R : Set ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ}
    (h : BddBelow (G.responses R s x c j)) : G.raisePay R s x c j ≤ G.n x j :=
  csInf_le h (Or.inl (by simp))

theorem raisePay_le_call {R : Set ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ}
    (h : BddBelow (G.responses R s x c j)) :
    G.raisePay R s x c j ≤ (1 + s) * G.n x j - (1 + 2 * s) * G.e x j :=
  csInf_le h (Or.inl (by simp))

theorem raisePay_le_raise {R : Set ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ} {j : κ}
    (h : BddBelow (G.responses R s x c j)) {r : ℝ} (hr : r ∈ R) :
    G.raisePay R s x c j ≤ -s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j :=
  csInf_le h (Or.inr ⟨r, hr, rfl⟩)

/-- Conditions under which all payoffs for a fixed size are bounded. -/
def BoundedRaises (R : Set ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ (∀ r ∈ R, s ≤ r) ∧ BddAbove R

theorem responses_bdd {R : Set ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ}
    (hR : BoundedRaises R s) (hx : ∀ i, 0 ≤ x i) (hc : c ∈ callers x) (j : κ) :
    BddBelow (G.responses R s x c j) := by
  obtain ⟨hs, hsr, U, hU⟩ := hR
  exact G.responses_bddBelow hs (fun r hr => ⟨hsr r hr, (hU hr).trans (le_max_right s U)⟩)
    (le_max_left s U) hx hc j

theorem boundedRaises_of_rule {R : ℝ → Set ℝ} (hR : RaiseRule R) {s : ℝ} (hs : 0 < s) :
    BoundedRaises (R s) s :=
  ⟨hs.le, fun r hr => ((hR s hs).1 r hr).le,
    (hR s hs).2.bddAbove.mono (Set.subset_insert s (R s))⟩

theorem callers_zero_mem {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : (0 : ℝ → ι → ℝ) ∈ callers x :=
  fun _ i => ⟨le_rfl, hx i⟩

theorem betR_payoffs_bdd {R : Set ℝ} {s : ℝ} {x : ι → ℝ}
    (hR : BoundedRaises R s) (hx : ∀ i, 0 ≤ x i) :
    BddAbove ((fun c => ∑ j, G.q j * G.raisePay R s x c j) '' callers x) := by
  refine ⟨∑ j, G.q j * G.n x j, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (G.raisePay_le_fold (G.responses_bdd hR hx hc j)) (G.q_pos j).le

theorem le_betR {R : Set ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ}
    (hR : BoundedRaises R s) (hx : ∀ i, 0 ≤ x i) (hc : c ∈ callers x) :
    ∑ j, G.q j * G.raisePay R s x c j ≤ G.betR R s x :=
  le_csSup (G.betR_payoffs_bdd hR hx) ⟨c, hc, rfl⟩

theorem betR_le_of_forall {R : Set ℝ} {s v : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ c ∈ callers x, ∑ j, G.q j * G.raisePay R s x c j ≤ v) :
    G.betR R s x ≤ v := by
  unfold betR
  apply csSup_le
  · exact ⟨_, 0, callers_zero_mem hx, rfl⟩
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

theorem betR_le {R : Set ℝ} {s : ℝ} {x : ι → ℝ}
    (hR : BoundedRaises R s) (hx : ∀ i, 0 ≤ x i) : G.betR R s x ≤ G.bet s x := by
  apply G.betR_le_of_forall hx
  intro c hc
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (le_min (G.raisePay_le_fold (G.responses_bdd hR hx hc j))
      (G.raisePay_le_call (G.responses_bdd hR hx hc j))) (G.q_pos j).le

theorem betR_mono_raises {R R' : Set ℝ} {s : ℝ} {x : ι → ℝ}
    (hR : BoundedRaises R s) (hR' : BoundedRaises R' s) (h : R ⊆ R') (hx : ∀ i, 0 ≤ x i) :
    G.betR R' s x ≤ G.betR R s x := by
  apply G.betR_le_of_forall hx
  intro c hc
  refine le_trans (Finset.sum_le_sum ?_) (G.le_betR hR hx hc)
  intro j _
  apply mul_le_mul_of_nonneg_left _ (G.q_pos j).le
  have hb := G.responses_bdd hR' hx hc j
  exact G.le_raisePay (G.raisePay_le_fold hb) (G.raisePay_le_call hb)
    (fun r hr => G.raisePay_le_raise hb (h hr))

theorem raisePay_add_le {R : Set ℝ} {s : ℝ} {x y : ι → ℝ} {c d : ℝ → ι → ℝ}
    (hR : BoundedRaises R s) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hc : c ∈ callers x) (hd : d ∈ callers y) (j : κ) :
    G.raisePay R s x c j + G.raisePay R s y d j ≤ G.raisePay R s (x + y) (c + d) j := by
  have hxc := G.responses_bdd hR hx hc j
  have hyd := G.responses_bdd hR hy hd j
  apply G.le_raisePay
  · rw [G.n_plus]
    exact add_le_add (G.raisePay_le_fold hxc) (G.raisePay_le_fold hyd)
  · rw [G.n_plus, G.e_plus]
    linarith [G.raisePay_le_call hxc, G.raisePay_le_call hyd]
  · intro r hr
    change _ ≤ -s * G.n (x + y) j + (1 + s + r) * G.n (c r + d r) j -
      (1 + 2 * r) * G.e (c r + d r) j
    rw [G.n_plus, G.n_plus, G.e_plus]
    linarith [G.raisePay_le_raise hxc hr, G.raisePay_le_raise hyd hr]

theorem betR_add_le {R : Set ℝ} {s : ℝ} {x y : ι → ℝ}
    (hR : BoundedRaises R s) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    G.betR R s x + G.betR R s y ≤ G.betR R s (x + y) := by
  have h : G.betR R s y ≤ G.betR R s (x + y) - G.betR R s x := by
    apply G.betR_le_of_forall hy
    intro d hd
    rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
    apply G.betR_le_of_forall hx
    intro c hc
    apply le_sub_iff_add_le.mpr
    have hxy : ∀ i, 0 ≤ (x + y) i := fun i => add_nonneg (hx i) (hy i)
    have hcd : c + d ∈ callers (x + y) := fun r i =>
      ⟨add_nonneg (hc r i).1 (hd r i).1, add_le_add (hc r i).2 (hd r i).2⟩
    refine le_trans ?_ (G.le_betR hR hxy hcd)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (G.raisePay_add_le hR hx hy hc hd j) (G.q_pos j).le
  linarith

theorem betR_z {R : Set ℝ} {s : ℝ} (hR : BoundedRaises R s) : G.betR R s 0 = 0 := by
  have h0 : ∀ i : ι, 0 ≤ (0 : ι → ℝ) i := fun _ => le_rfl
  have hf : ∀ j, G.raisePay R s 0 0 j = 0 := fun j => le_antisymm
    (by simpa [G.n_z] using G.raisePay_le_fold (G.responses_bdd hR h0 (callers_zero_mem h0) j))
    (G.le_raisePay (by simp [G.n_z]) (by simp [G.n_z, G.e_z]) (by simp [G.n_z, G.e_z]))
  refine le_antisymm ((G.betR_le hR h0).trans ?_) ?_
  · simp [River.bet, G.n_z, G.e_z]
  · simpa [hf] using G.le_betR hR h0 (callers_zero_mem h0)

theorem scale_callers {t : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ}
    (ht : 0 ≤ t) (hc : c ∈ callers x) : t • c ∈ callers (t • x) :=
  fun r i => ⟨mul_nonneg ht (hc r i).1, mul_le_mul_of_nonneg_left (hc r i).2 ht⟩

theorem raisePay_smul {R : Set ℝ} {s t : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ}
    (hR : BoundedRaises R s) (ht : 0 < t) (hx : ∀ i, 0 ≤ x i) (hc : c ∈ callers x)
    (j : κ) : G.raisePay R s (t • x) (t • c) j = t * G.raisePay R s x c j := by
  have hsc : ∀ i, 0 ≤ (t • x) i := fun i => mul_nonneg ht.le (hx i)
  have hA := G.responses_bdd hR hsc (scale_callers ht.le hc) j
  have hB := G.responses_bdd hR hx hc j
  apply le_antisymm
  · rw [mul_comm t, ← div_le_iff₀ ht]
    apply G.le_raisePay
    · apply (div_le_iff₀ ht).mpr
      simpa only [G.n_scale, mul_comm t] using G.raisePay_le_fold hA
    · apply (div_le_iff₀ ht).mpr
      have h := G.raisePay_le_call hA
      rw [G.n_scale, G.e_scale] at h
      linarith
    · intro r hr
      apply (div_le_iff₀ ht).mpr
      have h := G.raisePay_le_raise hA hr
      change _ ≤ -s * G.n (t • x) j + (1 + s + r) * G.n (t • c r) j -
        (1 + 2 * r) * G.e (t • c r) j at h
      rw [G.n_scale, G.n_scale, G.e_scale] at h
      linarith
  · apply G.le_raisePay
    · rw [G.n_scale]
      exact mul_le_mul_of_nonneg_left (G.raisePay_le_fold hB) ht.le
    · rw [G.n_scale, G.e_scale]
      linarith [mul_le_mul_of_nonneg_left (G.raisePay_le_call hB) ht.le]
    · intro r hr
      change _ ≤ -s * G.n (t • x) j + (1 + s + r) * G.n (t • c r) j -
        (1 + 2 * r) * G.e (t • c r) j
      rw [G.n_scale, G.n_scale, G.e_scale]
      linarith [mul_le_mul_of_nonneg_left (G.raisePay_le_raise hB hr) ht.le]

theorem betR_smul {R : Set ℝ} {s t : ℝ} {x : ι → ℝ}
    (hR : BoundedRaises R s) (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x i) :
    G.betR R s (t • x) = t * G.betR R s x := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    simp [G.betR_z hR]
  have htx : ∀ i, 0 ≤ (t • x) i := fun i => mul_nonneg ht (hx i)
  have hpay (c : ℝ → ι → ℝ) (hc : c ∈ callers x) :
      (∑ j, G.q j * G.raisePay R s (t • x) (t • c) j) =
        t * ∑ j, G.q j * G.raisePay R s x c j := by
    simp only [G.raisePay_smul hR h hx hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  apply le_antisymm
  · apply G.betR_le_of_forall htx
    intro d hd
    let c := t⁻¹ • d
    have hxt : t⁻¹ • (t • x) = x := by rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    have hc : c ∈ callers x := hxt ▸ scale_callers (inv_nonneg.mpr ht) hd
    have hdc : t • c = d := by dsimp [c]; rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    rw [← hdc, hpay c hc]
    exact mul_le_mul_of_nonneg_left (G.le_betR hR hx hc) ht
  · rw [mul_comm, ← le_div_iff₀ h]
    apply G.betR_le_of_forall hx
    intro c hc
    rw [le_div_iff₀ h, mul_comm, ← hpay c hc]
    exact G.le_betR hR htx (scale_callers ht hc)

/-- Checking has no response node. Positive sizes use their respective raise sets. -/
def sizeWorthR (R : ℝ → Set ℝ) (s : ℝ) (x : ι → ℝ) : ℝ :=
  if s = 0 then G.bet 0 x else G.betR (R s) s x

theorem sizeWorthR_zero (R : ℝ → Set ℝ) (s : ℝ)
    (hR : s ≠ 0 → BoundedRaises (R s) s) : G.sizeWorthR R s 0 = 0 := by
  by_cases hs : s = 0
  · simp [sizeWorthR, hs, River.bet, G.n_z, G.e_z]
  · simp [sizeWorthR, hs, G.betR_z (hR hs)]

theorem sizeWorthR_add_le {R : ℝ → Set ℝ} {s : ℝ} {x y : ι → ℝ}
    (hR : s ≠ 0 → BoundedRaises (R s) s) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    G.sizeWorthR R s x + G.sizeWorthR R s y ≤ G.sizeWorthR R s (x + y) := by
  by_cases hs : s = 0
  · simpa [sizeWorthR, hs] using G.bet_add_le 0 x y
  · simpa [sizeWorthR, hs] using G.betR_add_le (hR hs) hx hy

theorem sizeWorthR_sum_le {α : Type*} (A : Finset α) {R : ℝ → Set ℝ} {s : ℝ}
    (z : α → ι → ℝ) (hR : s ≠ 0 → BoundedRaises (R s) s)
    (hz : ∀ a ∈ A, ∀ i, 0 ≤ z a i) :
    ∑ a ∈ A, G.sizeWorthR R s (z a) ≤ G.sizeWorthR R s (∑ a ∈ A, z a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [G.sizeWorthR_zero R s hR]
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add (le_refl (G.sizeWorthR R s (z a)))
      (ih fun b hb => hz b (Finset.mem_insert_of_mem hb))).trans
      (G.sizeWorthR_add_le hR (hz a (Finset.mem_insert_self _ _)) (fun i => by
        simpa only [Finset.sum_apply] using
          Finset.sum_nonneg fun b hb => hz b (Finset.mem_insert_of_mem hb) i))

theorem sum_sizeWorthR {R : ℝ → Set ℝ} {S : Finset ℝ} (hS : 0 ∉ S) (x : ℝ → ι → ℝ) :
    ∑ s ∈ insert 0 S, G.sizeWorthR R s (x s) =
      G.bet 0 (x 0) + ∑ s ∈ S, G.betR (R s) s (x s) := by
  rw [Finset.sum_insert hS]
  unfold sizeWorthR
  simp only [ite_true]
  refine congrArg (fun z : ℝ => G.bet 0 (x 0) + z) ?_
  exact Finset.sum_congr rfl fun s hs => if_neg (show s ≠ 0 from fun e => hS (e ▸ hs))

theorem plansR_nonempty (S : Finset ℝ) : (G.plans S).Nonempty := by
  classical
  refine ⟨fun s i => if s = 0 then G.p i else 0, ⟨?_, ?_⟩⟩
  · intro s i
    by_cases hs : s = 0 <;> simp [hs, (G.p_pos i).le]
  · intro i
    simp

/-- The total compatible mass of the parts in a plan is the mass of the deal. -/
theorem plan_mass {S : Finset ℝ} {x : ℝ → ι → ℝ} (hx : x ∈ G.plans S) :
    ∑ s ∈ insert 0 S, ∑ j, G.q j * G.n (x s) j = G.mass := by
  calc
    _ = ∑ j, G.q j * (∑ i, G.N i j * ∑ s ∈ insert 0 S, x s i) := by
      rw [Finset.sum_comm]
      simp only [River.n, Finset.mul_sum]
      congr 1
      ext j
      rw [Finset.sum_comm]
    _ = _ := by
      unfold River.mass
      simp only [hx.2, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem valueR_le_of_forall {R : ℝ → Set ℝ} {S : Finset ℝ} {v : ℝ}
    (h : ∀ x ∈ G.plans S, G.bet 0 (x 0) + ∑ s ∈ S, G.betR (R s) s (x s) ≤ v * G.mass) :
    G.valueR R S ≤ v := by
  unfold valueR
  apply (div_le_iff₀ G.mass_pos).mpr
  apply csSup_le ((G.plansR_nonempty S).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem valueR_payoffs_bdd {R : ℝ → Set ℝ} {S : Finset ℝ}
    (hS : 0 ∉ S) (hR : ∀ s ∈ S, BoundedRaises (R s) s) :
    BddAbove ((fun x : ℝ → ι → ℝ => G.bet 0 (x 0) + ∑ s ∈ S, G.betR (R s) s (x s)) '' G.plans S) := by
  refine ⟨G.mass, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← G.plan_mass hx, Finset.sum_insert hS]
  exact add_le_add (G.bet_le (x 0)) (Finset.sum_le_sum fun s hs =>
    (G.betR_le (hR s hs) (hx.1 s)).trans (G.bet_le (x s)))

theorem le_valueR {R : ℝ → Set ℝ} {S : Finset ℝ} {x : ℝ → ι → ℝ}
    (hS : 0 ∉ S) (hR : ∀ s ∈ S, BoundedRaises (R s) s) (hx : x ∈ G.plans S) :
    (G.bet 0 (x 0) + ∑ s ∈ S, G.betR (R s) s (x s)) / G.mass ≤ G.valueR R S :=
  div_le_div_of_nonneg_right (le_csSup (G.valueR_payoffs_bdd hS hR) ⟨x, hx, rfl⟩) G.mass_pos.le

theorem valueR_le_one {R : ℝ → Set ℝ} {S : Finset ℝ}
    (hS : 0 ∉ S) (hR : ∀ s ∈ S, BoundedRaises (R s) s) : G.valueR R S ≤ 1 := by
  apply G.valueR_le_of_forall
  intro x hx
  rw [one_mul, ← G.plan_mass hx, Finset.sum_insert hS]
  exact add_le_add (G.bet_le (x 0)) (Finset.sum_le_sum fun s hs =>
    (G.betR_le (hR s hs) (hx.1 s)).trans (G.bet_le (x s)))

theorem valueAllR_le {R : ℝ → Set ℝ} {B v : ℝ}
    (h : ∀ F : Finset ℝ, (∀ s ∈ F, 0 < s ∧ s ≤ B) → G.valueR R F ≤ v) :
    G.valueAllR R B ≤ v := by
  unfold valueAllR
  apply csSup_le
  · exact ⟨_, ∅, by simp, rfl⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact h F hF

theorem valueR_le_valueAllR {R : ℝ → Set ℝ} {B : ℝ} {S : Finset ℝ}
    (hR : ∀ s, 0 < s → s ≤ B → BoundedRaises (R s) s)
    (hS : ∀ s ∈ S, 0 < s ∧ s ≤ B) : G.valueR R S ≤ G.valueAllR R B := by
  unfold valueAllR
  apply le_csSup (s := {v : ℝ | ∃ F : Finset ℝ,
    (∀ s ∈ F, 0 < s ∧ s ≤ B) ∧ v = G.valueR R F}) _ ⟨S, hS, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  exact G.valueR_le_one (fun h => (hF 0 h).1.false) (fun s hs => hR s (hF s hs).1 (hF s hs).2)

/-- Combine independent replacements and merge the bets assigned to each target size. -/
theorem valueR_le_of_replacements {R : ℝ → Set ℝ} {F S : Finset ℝ} {δ : ℝ}
    (hF : 0 ∉ F) (hS : 0 ∉ S) (hRS : ∀ s ∈ S, BoundedRaises (R s) s)
    (h : ∀ b ∈ insert 0 F, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        G.sizeWorthR R b x ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) +
          δ * ∑ j, G.q j * G.n x j) :
    G.valueR R F ≤ G.valueR R S + δ := by
  classical
  apply G.valueR_le_of_forall
  intro x hx
  have hparts (b : ↥(insert 0 F)) := h b b.property (x b) (hx.1 b)
  choose y hyn hyx hyp using hparts
  let z (s : ℝ) := ∑ b : ↥(insert 0 F), y b s
  have hz : z ∈ G.plans S := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · simpa only [z, Finset.sum_apply] using Finset.sum_nonneg fun b _ => hyn b s i
    · simp only [z, Finset.sum_apply]
      rw [Finset.sum_comm]
      simp only [hyx]
      change (∑ b ∈ (insert 0 F).attach, x b i) = G.p i
      rw [Finset.sum_attach (f := fun b => x b i)]
      exact hx.2 i
  have hv : (∑ s ∈ insert 0 S, G.sizeWorthR R s (z s)) ≤ G.valueR R S * G.mass := by
    rw [G.sum_sizeWorthR hS]
    exact (div_le_iff₀ G.mass_pos).mp (G.le_valueR hS hRS hz)
  have hm : (∑ b : ↥(insert 0 F), ∑ j, G.q j * G.n (x b) j) = G.mass := by
    change (∑ b ∈ (insert 0 F).attach, ∑ j, G.q j * G.n (x b) j) = G.mass
    rw [Finset.sum_attach (f := fun b => ∑ j, G.q j * G.n (x b) j)]
    exact G.plan_mass hx
  rw [← G.sum_sizeWorthR hF]
  rw [← Finset.sum_attach (f := fun b => G.sizeWorthR R b (x b)) (insert 0 F)]
  calc
    _ ≤ ∑ b : ↥(insert 0 F), ((∑ s ∈ insert 0 S, G.sizeWorthR R s (y b s)) +
          δ * ∑ j, G.q j * G.n (x b) j) := Finset.sum_le_sum fun b _ => hyp b
    _ = (∑ s ∈ insert 0 S, ∑ b : ↥(insert 0 F), G.sizeWorthR R s (y b s)) + δ * G.mass := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm, Finset.sum_comm]
    _ ≤ (∑ s ∈ insert 0 S, G.sizeWorthR R s (z s)) + δ * G.mass := by
      apply add_le_add_left
      refine Finset.sum_le_sum fun s hs => ?_
      exact G.sizeWorthR_sum_le _ _ (fun h0 => hRS s ((Finset.mem_insert.mp hs).resolve_left h0))
        (fun b _ => hyn b s)
    _ ≤ _ := by linarith

theorem replace_here {R : ℝ → Set ℝ} {S : Finset ℝ} {b δ : ℝ}
    (hRS : ∀ s ∈ S, BoundedRaises (R s) s) (hb : b ∈ insert 0 S) (hδ : 0 ≤ δ)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        G.sizeWorthR R b x ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) +
          δ * ∑ j, G.q j * G.n x j := by
  classical
  let y (s : ℝ) := if s = b then x else 0
  have hsum (f : ℝ → (ι → ℝ) → ℝ)
      (h0 : ∀ s ∈ insert 0 S, f s 0 = 0) : (∑ s ∈ insert 0 S, f s (y s)) = f b x := by
    rw [Finset.sum_eq_single b _ (fun h => (h hb).elim)]
    · simp [y]
    · intro s hs hne
      rw [show y s = 0 by simp [y, hne], h0 s hs]
  refine ⟨y, fun s i => ?_, fun i => hsum (fun _ z => z i) (by simp), ?_⟩
  · by_cases hs : s = b <;> simp [y, hs, hx]
  · rw [hsum _ (fun s hs => G.sizeWorthR_zero R s fun h0 =>
      hRS s ((Finset.mem_insert.mp hs).resolve_left h0))]
    have hm : 0 ≤ ∑ j, G.q j * G.n x j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (G.q_pos j).le (by
        simpa only [G.n_z] using G.n_mono (x := 0) hx j)
    exact le_add_of_nonneg_right (mul_nonneg hδ hm)

theorem valueR_mono_menu {R : ℝ → Set ℝ} {S T : Finset ℝ} (hS : 0 ∉ S) (hT : 0 ∉ T)
    (hR : ∀ s ∈ T, BoundedRaises (R s) s) (h : S ⊆ T) : G.valueR R S ≤ G.valueR R T := by
  rw [← add_zero (G.valueR R T)]
  apply G.valueR_le_of_replacements hS hT hR
  intro b hb
  exact G.replace_here hR (Finset.insert_subset_insert 0 h hb) le_rfl

theorem lossR_le_of_replace {R : ℝ → Set ℝ} {B δ : ℝ} {S : Finset ℝ}
    (hS : Menu B S) (hR : ∀ s ∈ S, BoundedRaises (R s) s) (hδ : 0 ≤ δ)
    (h : ∀ b, 0 < b → b ≤ B → b ∉ S → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) →
      ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
        G.betR (R b) b x ≤ ∑ s ∈ insert 0 S, G.sizeWorthR R s (y s) +
          δ * ∑ j, G.q j * G.n x j) :
    G.lossR R B S ≤ δ := by
  unfold lossR
  apply sub_le_iff_le_add'.mpr
  apply G.valueAllR_le
  intro F hF
  apply G.valueR_le_of_replacements (fun h => (hF 0 h).1.false) (fun h => (hS.2 0 h).1.false) hR
  intro b hb
  by_cases hs : b ∈ insert 0 S
  · exact G.replace_here hR hs hδ
  · have h0 : b ≠ 0 := fun e => hs (by simp [e])
    have hbF := (Finset.mem_insert.mp hb).resolve_left h0
    simpa [sizeWorthR, h0] using h b (hF b hbF).1 (hF b hbF).2
      (fun hmem => hs (Finset.mem_insert_of_mem hmem))

end

end BetSizing.River
