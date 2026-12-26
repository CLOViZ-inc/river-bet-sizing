import BetSizing.Value
import BetSizing.RaiseBasic

/-!
# `valueR` is the value of the game with finitely many raise amounts

Sion's theorem on IP's pairs (bets, calls of raises) and OOP's mixed replies. Both live in spaces of functions on all of `ℝ`;
the strategies are set to zero outside the menu and the raise amounts, which makes the two sets compact.
-/

namespace BetSizing

open scoped BigOperators

noncomputable section
set_option maxHeartbeats 2000000

namespace River

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

/-- What IP gets from the bet `s` against hand `j` that folds, calls and raises to `r` with the weights `f`, `k`, `ρ r`. -/
def replyPay (A : Finset ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (f k : ℝ) (ρ : ℝ → ℝ) (j : κ) : ℝ :=
  f * G.n x j + k * ((1 + s) * G.n x j - (1 + 2 * s) * G.e x j) +
    ∑ r ∈ A, ρ r * (-s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j)

theorem payoffR_eq (A : ℝ → Finset ℝ) (S : Finset ℝ) (x : ℝ → ι → ℝ) (c : ℝ → ℝ → ι → ℝ) (f k : ℝ → κ → ℝ)
    (ρ : ℝ → ℝ → κ → ℝ) : G.payoffR A S x c f k ρ = (∑ i, x 0 i * G.checkPay i +
      ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s (x s) (c s) (f s j) (k s j) (fun r => ρ s r j) j) / G.mass := rfl

theorem responses_finite (A : Finset ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) :
    (G.responses A s x c j).Finite := (Set.toFinite _).union (A.finite_toSet.image _)

/-- A mixed reply gives IP at least the best pure reply. -/
theorem raisePay_le_reply {A : Finset ℝ} {s : ℝ} {x : ι → ℝ} {c : ℝ → ι → ℝ} {f k : ℝ} {ρ : ℝ → ℝ} {j : κ}
    (hf : 0 ≤ f) (hk : 0 ≤ k) (hρ : ∀ r, 0 ≤ ρ r) (h1 : f + k + ∑ r ∈ A, ρ r = 1) :
    G.raisePay A s x c j ≤ G.replyPay A s x c f k ρ j := by
  have hb := (G.responses_finite A s x c j).bddBelow
  have e1 := mul_le_mul_of_nonneg_left (G.raisePay_le_fold hb) hf
  have e2 := mul_le_mul_of_nonneg_left (G.raisePay_le_call hb) hk
  have e3 := Finset.sum_le_sum fun r (hr : r ∈ A) => mul_le_mul_of_nonneg_left (G.raisePay_le_raise hb hr) (hρ r)
  rw [← Finset.sum_mul] at e3
  calc _ = (f + k + ∑ r ∈ A, ρ r) * G.raisePay A s x c j := by rw [h1, one_mul]
    _ = f * G.raisePay A s x c j + k * G.raisePay A s x c j + (∑ r ∈ A, ρ r) * G.raisePay A s x c j := by ring
    _ ≤ _ := add_le_add (add_le_add e1 e2) e3

/-- The best pure reply is a reply. -/
theorem exists_reply (A : Finset ℝ) (s : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (j : κ) :
    ∃ (f k : ℝ) (ρ : ℝ → ℝ), 0 ≤ f ∧ 0 ≤ k ∧ (∀ r, 0 ≤ ρ r) ∧ (∀ r, r ∉ A → ρ r = 0) ∧ f + k + ∑ r ∈ A, ρ r = 1 ∧
      G.replyPay A s x c f k ρ j = G.raisePay A s x c j := by
  classical
  have h : G.raisePay A s x c j ∈ G.responses A s x c j :=
    (G.responses_nonempty _ s x c j).csInf_mem (G.responses_finite A s x c j)
  rcases h with h | ⟨r, hr, h⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · exact ⟨1, 0, 0, zero_le_one, le_rfl, fun _ => le_rfl, fun _ _ => rfl, by simp, by rw [h]; simp [replyPay]⟩
    · exact ⟨0, 1, 0, le_rfl, zero_le_one, fun _ => le_rfl, fun _ _ => rfl, by simp, by rw [h]; simp [replyPay]⟩
  · have hr' : r ∈ A := hr
    refine ⟨0, 0, fun t => if t = r then 1 else 0, le_rfl, le_rfl, fun t => ?_, fun t ht => ?_, by simp [hr'], ?_⟩
    · dsimp only
      split <;> norm_num
    · exact ite_eq_right (by rintro rfl; exact ht hr')
    · rw [← h]
      simp [replyPay, hr']

theorem replyPay_ip (A : Finset ℝ) (s p q : ℝ) (x y : ι → ℝ) (c d : ℝ → ι → ℝ) (f k : ℝ) (ρ : ℝ → ℝ) (j : κ) :
    G.replyPay A s (p • x + q • y) (p • c + q • d) f k ρ j =
      p * G.replyPay A s x c f k ρ j + q * G.replyPay A s y d f k ρ j := by
  have h : ∑ r ∈ A, ρ r * (-s * G.n (p • x + q • y) j + (1 + s + r) * G.n ((p • c + q • d) r) j -
      (1 + 2 * r) * G.e ((p • c + q • d) r) j) =
      p * ∑ r ∈ A, ρ r * (-s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j) +
      q * ∑ r ∈ A, ρ r * (-s * G.n y j + (1 + s + r) * G.n (d r) j - (1 + 2 * r) * G.e (d r) j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, G.n_plus, G.n_scale, G.e_plus, G.e_scale]
    ring
  unfold replyPay
  rw [h]
  simp only [G.n_plus, G.n_scale, G.e_plus, G.e_scale]
  ring

theorem replyPay_oop (A : Finset ℝ) (s p q : ℝ) (x : ι → ℝ) (c : ℝ → ι → ℝ) (f k f' k' : ℝ) (ρ ρ' : ℝ → ℝ) (j : κ) :
    G.replyPay A s x c (p * f + q * f') (p * k + q * k') (fun r => p * ρ r + q * ρ' r) j =
      p * G.replyPay A s x c f k ρ j + q * G.replyPay A s x c f' k' ρ' j := by
  have h : ∑ r ∈ A, (p * ρ r + q * ρ' r) * (-s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j) =
      p * ∑ r ∈ A, ρ r * (-s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j) +
      q * ∑ r ∈ A, ρ' r * (-s * G.n x j + (1 + s + r) * G.n (c r) j - (1 + 2 * r) * G.e (c r) j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  unfold replyPay
  rw [h]
  ring

/-! ### The two strategy sets -/

/-- OOP's replies, zero at amounts that are not in `A s`. -/
def oopSet (κ : Type*) (A : ℝ → Finset ℝ) : Set ((ℝ → κ → ℝ) × (ℝ → κ → ℝ) × (ℝ → ℝ → κ → ℝ)) :=
  {z | IsReply A z.1 z.2.1 z.2.2 ∧ ∀ s r j, r ∉ A s → z.2.2 s r j = 0}

/-- IP's plans, zero outside the menu, with the calls of the raises. -/
def ipSet (S : Finset ℝ) : Set ((ℝ → ι → ℝ) × (ℝ → ℝ → ι → ℝ)) :=
  {z | z.1 ∈ G.plans S ∧ (∀ s i, s ∉ insert 0 S → z.1 s i = 0) ∧ ∀ s, z.2 s ∈ callers (z.1 s)}

omit [Fintype κ] in
theorem oopSet_convex (A : ℝ → Finset ℝ) : Convex ℝ (oopSet κ A) := by
  intro z hz w hw p q hp hq hpq
  refine ⟨fun s j => ?_, fun s r j hr => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hz.1 s j
    obtain ⟨b1, b2, b3, b4⟩ := hw.1 s j
    refine ⟨add_nonneg (mul_nonneg hp a1) (mul_nonneg hq b1), add_nonneg (mul_nonneg hp a2) (mul_nonneg hq b2),
      fun r => add_nonneg (mul_nonneg hp (a3 r)) (mul_nonneg hq (b3 r)), ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination p * a4 + q * b4 + hpq
  · simp [hz.2 s r j hr, hw.2 s r j hr]

theorem ipSet_convex (S : Finset ℝ) : Convex ℝ (G.ipSet S) := by
  intro z hz w hw p q hp hq hpq
  refine ⟨⟨fun s i => add_nonneg (mul_nonneg hp (hz.1.1 s i)) (mul_nonneg hq (hw.1.1 s i)), fun i => ?_⟩,
    fun s i hs => ?_, fun s r i => ⟨?_, ?_⟩⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz.1.2, hw.1.2, ← add_mul, hpq, one_mul]
  · simp [hz.2.1 s i hs, hw.2.1 s i hs]
  · exact add_nonneg (mul_nonneg hp (hz.2.2 s r i).1) (mul_nonneg hq (hw.2.2 s r i).1)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hz.2.2 s r i).2 hp) (mul_le_mul_of_nonneg_left (hw.2.2 s r i).2 hq)

omit [Fintype κ] in
theorem oopSet_compact (A : ℝ → Finset ℝ) : IsCompact (oopSet κ A) := by
  refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset ?_ ?_
  · unfold oopSet IsReply
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun s => isClosed_iInter fun j => ?_
      refine (isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_iInter fun r => isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_eq (by fun_prop) continuous_const)))
    · exact isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
  · intro z hz
    refine ⟨⟨fun s j => (hz.1 s j).1, fun s j => (hz.1 s j).2.1, fun s r j => (hz.1 s j).2.2.1 r⟩,
      fun s j => ?_, fun s j => ?_, fun s r j => ?_⟩
    all_goals
      obtain ⟨a1, a2, a3, a4⟩ := hz.1 s j
      have a5 := Finset.sum_nonneg fun r (_ : r ∈ A s) => a3 r
    · change z.1 s j ≤ 1
      linarith
    · change z.2.1 s j ≤ 1
      linarith
    · change z.2.2 s r j ≤ 1
      by_cases hr : r ∈ A s
      · have := Finset.single_le_sum (f := fun r => z.2.2 s r j) (fun r _ => a3 r) hr
        linarith
      · rw [hz.2 s r j hr]
        exact zero_le_one

theorem ipSet_compact (S : Finset ℝ) : IsCompact (G.ipSet S) := by
  refine (isCompact_Icc (a := 0) (b := (fun _ => G.p, fun _ _ => G.p))).of_isClosed_subset ?_ ?_
  · have he : G.ipSet S = {z | ((∀ s i, 0 ≤ z.1 s i) ∧ ∀ i, ∑ s ∈ insert 0 S, z.1 s i = G.p i) ∧
        (∀ s i, s ∉ insert 0 S → z.1 s i = 0) ∧ ∀ s r i, 0 ≤ z.2 s r i ∧ z.2 s r i ≤ z.1 s i} := rfl
    rw [he]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun s => isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun s => isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun i =>
        (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  · intro z hz
    have hle (s : ℝ) (i : ι) : z.1 s i ≤ G.p i := by
      by_cases hs : s ∈ insert 0 S
      · rw [← hz.1.2 i]
        exact Finset.single_le_sum (f := fun s => z.1 s i) (fun s _ => hz.1.1 s i) hs
      · rw [hz.2.1 s i hs]
        exact (G.p_pos i).le
    exact ⟨⟨fun s i => hz.1.1 s i, fun s r i => (hz.2.2 s r i).1⟩, fun s i => hle s i,
      fun s r i => (hz.2.2 s r i).2.trans (hle s i)⟩

/-- For a fixed reply some way to call the raises is best. -/
theorem exists_best_calls (A : Finset ℝ) (s : ℝ) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (f k : κ → ℝ) (ρ : ℝ → κ → ℝ) :
    ∃ c ∈ callers x, ∀ d ∈ callers x, ∑ j, G.q j * G.replyPay A s x d (f j) (k j) (fun r => ρ r j) j ≤
      ∑ j, G.q j * G.replyPay A s x c (f j) (k j) (fun r => ρ r j) j := by
  have he : callers x = Set.Icc 0 (fun _ => x) := by
    ext c
    exact ⟨fun h => ⟨fun r i => (h r i).1, fun r i => (h r i).2⟩, fun h r i => ⟨h.1 r i, h.2 r i⟩⟩
  have hc : Continuous fun c : ℝ → ι → ℝ => ∑ j, G.q j * G.replyPay A s x c (f j) (k j) (fun r => ρ r j) j := by
    unfold replyPay n e
    fun_prop
  have hcomp : IsCompact (callers x) := he ▸ isCompact_Icc
  exact hcomp.exists_isMaxOn ⟨0, callers_zero_mem hx⟩ hc.continuousOn

end River

/-- The minimax theorem for the river with finitely many raise amounts. -/
theorem valueR_theorem : Statements.ValueR := by
  classical
  intro ι κ _ _ G A S hS
  have h0 : (0 : ℝ) ∉ S := fun h => lt_irrefl _ (hS 0 h).1
  have hne0 {s : ℝ} (hs : s ∈ S) : s ∈ insert 0 S := Finset.mem_insert_of_mem hs
  have hM := G.mass_pos
  change 0 < G.mass at hM
  have hB : ∀ s ∈ S, River.BoundedRaises (A s : Set ℝ) s := fun s hs =>
    ⟨(hS s hs).1.le, fun r hr => ((hS s hs).2 r hr).le, (A s).finite_toSet.bddAbove⟩
  let F (z : (ℝ → κ → ℝ) × (ℝ → κ → ℝ) × (ℝ → ℝ → κ → ℝ)) (w : (ℝ → ι → ℝ) × (ℝ → ℝ → ι → ℝ)) : ℝ :=
    G.payoffR A S w.1 w.2 z.1 z.2.1 z.2.2
  have Fz (w) : Continuous (fun z => F z w) := by
    unfold F River.payoffR
    fun_prop
  have Fw (z) : Continuous (F z) := by
    unfold F River.payoffR River.n River.e
    fun_prop
  have linZ (w z z') (p q : ℝ) (hpq : p + q = 1) : F (p • z + q • z') w = p * F z w + q * F z' w := by
    have h : ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s (w.1 s) (w.2 s) ((p • z + q • z').1 s j)
        ((p • z + q • z').2.1 s j) (fun r => (p • z + q • z').2.2 s r j) j =
        p * ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s (w.1 s) (w.2 s) (z.1 s j) (z.2.1 s j) (fun r => z.2.2 s r j) j +
        q * ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s (w.1 s) (w.2 s) (z'.1 s j) (z'.2.1 s j)
          (fun r => z'.2.2 s r j) j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      have := G.replyPay_oop (A s) s p q (w.1 s) (w.2 s) (z.1 s j) (z.2.1 s j) (z'.1 s j) (z'.2.1 s j)
        (fun r => z.2.2 s r j) (fun r => z'.2.2 s r j) j
      refine (congrArg (G.q j * ·) this).trans ?_
      ring
    simp only [F, G.payoffR_eq]
    rw [h]
    linear_combination (-(∑ i, w.1 0 i * G.checkPay i) / G.mass) * hpq
  have linW (z w w') (p q : ℝ) : F z (p • w + q • w') = p * F z w + q * F z w' := by
    have h : ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s ((p • w + q • w').1 s) ((p • w + q • w').2 s) (z.1 s j)
        (z.2.1 s j) (fun r => z.2.2 s r j) j =
        p * ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s (w.1 s) (w.2 s) (z.1 s j) (z.2.1 s j) (fun r => z.2.2 s r j) j +
        q * ∑ s ∈ S, ∑ j, G.q j * G.replyPay (A s) s (w'.1 s) (w'.2 s) (z.1 s j) (z.2.1 s j)
          (fun r => z.2.2 s r j) j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      have := G.replyPay_ip (A s) s p q (w.1 s) (w'.1 s) (w.2 s) (w'.2 s) (z.1 s j) (z.2.1 s j)
        (fun r => z.2.2 s r j) j
      refine (congrArg (G.q j * ·) this).trans ?_
      ring
    have h' : ∑ i, (p • w + q • w').1 0 i * G.checkPay i =
        p * ∑ i, w.1 0 i * G.checkPay i + q * ∑ i, w'.1 0 i * G.checkPay i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [F, G.payoffR_eq]
    rw [h, h']
    ring
  have qZ (w) : QuasiconvexOn ℝ (River.oopSet κ A) (fun z => F z w) :=
    (show ConvexOn ℝ (River.oopSet κ A) (fun z => F z w) from
      ⟨River.oopSet_convex A, fun z _ z' _ p q _ _ hpq => (linZ w z z' p q hpq).le⟩).quasiconvexOn
  have qW (z) : QuasiconcaveOn ℝ (G.ipSet S) (F z) :=
    (show ConcaveOn ℝ (G.ipSet S) (F z) from
      ⟨G.ipSet_convex S, fun w _ w' _ p q _ _ _ => (linW z w w' p q).ge⟩).quasiconcaveOn
  -- cutting a pair of IP down to the menu does not change the payoff
  have cut (x : ℝ → ι → ℝ) (hx : x ∈ G.plans S) (c : ℝ → ℝ → ι → ℝ) (hc : ∀ s ∈ S, c s ∈ callers (x s)) :
      ∃ w ∈ G.ipSet S, ∀ z, F z w = G.payoffR A S x c z.1 z.2.1 z.2.2 := by
    refine ⟨(fun s => if s ∈ insert 0 S then x s else 0, fun s => if s ∈ S then c s else 0),
      ⟨⟨fun s i => ?_, fun i => ?_⟩, fun s i hs => ?_, fun s => ?_⟩, fun z => ?_⟩
    · dsimp only
      split
      · exact hx.1 s i
      · exact le_rfl
    · rw [← hx.2 i]
      exact Finset.sum_congr rfl fun s hs => by simp only [ite_eq_left hs]
    · simp only [ite_eq_right hs, Pi.zero_apply]
    · dsimp only
      by_cases hs : s ∈ S
      · rw [ite_eq_left hs, ite_eq_left (hne0 hs)]
        exact hc s hs
      · rw [ite_eq_right hs]
        apply River.callers_zero_mem
        intro i
        split
        · exact hx.1 s i
        · exact le_rfl
    · simp only [F, G.payoffR_eq]
      rw [ite_eq_left (Finset.mem_insert_self 0 S)]
      congr 2
      exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_left hs, ite_eq_left (hne0 hs)]
  obtain ⟨x₀, hx₀⟩ := G.plans_nonempty S
  obtain ⟨w₀, hw₀, -⟩ := cut x₀ hx₀ 0 fun s _ => River.callers_zero_mem (hx₀.1 s)
  have hZ : (River.oopSet κ A).Nonempty :=
    ⟨(fun _ _ => 1, 0, 0), fun s j => ⟨zero_le_one, le_rfl, fun _ => le_rfl, by simp⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨z, hz, w, hw, hs⟩ := Sion.exists_isSaddlePointOn hZ (River.oopSet_convex A) (River.oopSet_compact A)
    (fun w _ => (Fz w).lowerSemicontinuous.lowerSemicontinuousOn _) (fun w _ => qZ w)
    (G.ipSet_convex S) ⟨w₀, hw₀⟩ (G.ipSet_compact S)
    (fun z _ => (Fw z).upperSemicontinuous.upperSemicontinuousOn _) (fun z _ => qW z)
  -- the best pure replies to `w` show that the saddle value is at most `valueR`
  have h1 : F z w ≤ G.valueR (fun s => A s) S := by
    choose f k ρ hf hk hρ hρ0 hsum hpay using fun (s : ℝ) (j : κ) => G.exists_reply (A s) s (w.1 s) (w.2 s) j
    have hz' : ((f, k, fun s r j => ρ s j r) : (ℝ → κ → ℝ) × (ℝ → κ → ℝ) × (ℝ → ℝ → κ → ℝ)) ∈ River.oopSet κ A :=
      ⟨fun s j => ⟨hf s j, hk s j, hρ s j, hsum s j⟩, fun s r j hr => hρ0 s j r hr⟩
    refine (hs _ hz' w hw).trans (le_trans ?_ (G.le_valueR h0 hB hw.1))
    simp only [F, G.payoffR_eq]
    apply div_le_div_of_nonneg_right _ hM.le
    rw [G.sum_checkPay _ (hw.1.1 0)]
    apply add_le_add_right
    refine Finset.sum_le_sum fun s hs' => ?_
    refine le_trans (le_of_eq ?_) (G.le_betR (hB s hs') (hw.1.1 s) (hw.2.2 s))
    exact Finset.sum_congr rfl fun j _ => congrArg (G.q j * ·) (hpay s j)
  -- against `z` no plan gets more than the saddle value
  have upper (x : ℝ → ι → ℝ) (hx : x ∈ G.plans S) (c : ℝ → ℝ → ι → ℝ) (hc : ∀ s ∈ S, c s ∈ callers (x s)) :
      G.payoffR A S x c z.1 z.2.1 z.2.2 ≤ F z w := by
    obtain ⟨w', hw', he⟩ := cut x hx c hc
    rw [← he z]
    exact hs z hz w' hw'
  have h2 : G.valueR (fun s => A s) S ≤ F z w := by
    apply G.valueR_le_of_forall
    intro x hx
    choose c hc hbest using fun s => G.exists_best_calls (A s) s (hx.1 s) (z.1 s) (z.2.1 s) (z.2.2 s)
    have h := upper x hx c fun s _ => hc s
    rw [G.payoffR_eq, div_le_iff₀ hM, G.sum_checkPay _ (hx.1 0)] at h
    refine le_trans (add_le_add_right (Finset.sum_le_sum fun s _ => ?_) _) h
    apply G.betR_le_of_forall (hx.1 s)
    intro d hd
    refine le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (G.q_pos j).le) (hbest s d hd)
    obtain ⟨a1, a2, a3, a4⟩ := hz.1 s j
    exact G.raisePay_le_reply a1 a2 a3 a4
  have hv : F z w = G.valueR (fun s => A s) S := le_antisymm h1 h2
  refine ⟨w.1, hw.1, w.2, fun s _ => hw.2.2 s, z.1, z.2.1, z.2.2, hz.1, hv, ?_, ?_⟩
  · intro f' k' ρ' hr
    have hz' : ((f', k', fun s r j => if r ∈ A s then ρ' s r j else 0) :
        (ℝ → κ → ℝ) × (ℝ → κ → ℝ) × (ℝ → ℝ → κ → ℝ)) ∈ River.oopSet κ A := by
      refine ⟨fun s j => ⟨(hr s j).1, (hr s j).2.1, fun r => ?_, ?_⟩, fun s r j h => ite_eq_right h⟩
      · dsimp only
        split
        · exact (hr s j).2.2.1 r
        · exact le_rfl
      · rw [← (hr s j).2.2.2]
        congr 1
        exact Finset.sum_congr rfl fun r h => ite_eq_left h
    rw [← hv]
    refine (hs _ hz' w hw).trans (le_of_eq ?_)
    simp only [F, River.payoffR]
    congr 2
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    exact Finset.sum_congr rfl fun r h => by rw [ite_eq_left h]
  · intro x hx c hc
    exact (upper x hx c hc).trans hv.le

end
end BetSizing
