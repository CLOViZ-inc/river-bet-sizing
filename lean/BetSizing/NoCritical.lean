import BetSizing.Basic
import BetSizing.Statements

namespace BetSizing

open scoped BigOperators

noncomputable section

private def equity (a d : ℝ) : ℝ := if a < d then 1 else if a = d then 1 / 2 else 0

private def partialSum {k : ℕ} (x : Fin k → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t), x i

private theorem prefix_succ {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    partialSum x (i.val + 1) = partialSum x i.val + x i := by
  classical
  have hs : Finset.univ.filter (fun j : Fin k => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [← Fin.val_eq_val]
    omega
  unfold partialSum
  rw [hs, Finset.sum_insert (by simp)]
  ring

private theorem prefix_differences {k : ℕ} (f : ℕ → ℝ) {t : ℕ} (ht : t ≤ k) :
    partialSum (fun i : Fin k => f (i.val + 1) - f i.val) t = f t - f 0 := by
  induction t with
  | zero => simp [partialSum]
  | succ t ih =>
    rw [show t + 1 = (⟨t, by omega⟩ : Fin k).val + 1 from rfl, prefix_succ]
    change partialSum _ t + (f (t + 1) - f t) = _
    rw [ih (by omega)]
    ring

private theorem prefix_top {k : ℕ} (x : Fin k → ℝ) : partialSum x k = ∑ i, x i := by
  unfold partialSum
  rw [Finset.filter_true_of_mem]
  exact fun i _ => i.isLt

/-- Each equity row evaluates a partial sum, or the mean of the two prefixes at a tie. -/
private theorem equity_row {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (d : ℝ) :
    (∃ t ≤ k, ∀ x, ∑ i, equity (a i) d * x i = partialSum x t) ∨
    ∃ i : Fin k, ∀ x, ∑ j, equity (a j) d * x j =
      (partialSum x i.val + partialSum x (i.val + 1)) / 2 := by
  classical
  by_cases hw : ∀ i, a i < d
  · left
    exact ⟨k, le_rfl, fun x => by simp [equity, hw, prefix_top]⟩
  push Not at hw
  let w := Finset.univ.filter (fun i : Fin k => d ≤ a i)
  have hn : w.Nonempty := by
    obtain ⟨j, hj⟩ := hw
    exact ⟨j, by simp [w, hj]⟩
  let i := w.min' hn
  have hdi : d ≤ a i := (Finset.mem_filter.mp (w.min'_mem hn)).2
  have hcut (j : Fin k) : a j < d ↔ j.val < i.val := by
    constructor
    · intro hj
      by_contra! hji
      exact (not_lt_of_ge (hdi.trans (ha.monotone hji))) hj
    · intro hj
      by_contra! hdj
      exact (not_le_of_gt hj) (w.min'_le j (by simp [w, hdj]))
  by_cases ht : a i = d
  · right
    refine ⟨i, fun x => ?_⟩
    rw [prefix_succ]
    have hval (j : Fin k) : equity (a j) d * x j =
        (if j.val < i.val then x j else 0) + (if j = i then x i / 2 else 0) := by
      by_cases hj : j = i
      · subst j
        simp [equity, ht, div_eq_mul_inv, mul_comm]
      · have hj' : a j ≠ d := fun h => hj (ha.injective (h.trans ht.symm))
        by_cases hlt : j.val < i.val <;> simp [equity, hcut, hj, hj', hlt]
    simp_rw [hval]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_filter]
    change partialSum x i.val + x i / 2 = _
    ring
  · left
    refine ⟨i.val, i.isLt.le, fun x => ?_⟩
    have hne (j : Fin k) : a j ≠ d := by
      intro hj
      have hm : i ≤ j := w.min'_le j (by simp [w, hj])
      exact ht (le_antisymm ((ha.monotone hm).trans hj.le) hdi)
    simp only [equity, hcut, hne, ite_false, ite_mul, one_mul, zero_mul]
    exact (Finset.sum_filter _ _).symm

/-- An odd map of the centred prefixes preserves both kinds of row equation.
The two endpoint magnitudes are distinct, so their scaling can be chosen separately. -/
private theorem transport_sorted_kernel {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    {d : Fin k → ℝ} {α β : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    {x : Fin k → ℝ} (hx : x ≠ 0)
    (he : ∀ j, ∑ i, equity (a i) (d j) * x i = α * ∑ i, x i) :
    ∃ y : Fin k → ℝ, y ≠ 0 ∧ ∀ j, ∑ i, equity (a i) (d j) * y i = β * ∑ i, y i := by
  classical
  let σ := ∑ i, x i
  by_cases hσ : σ = 0
  · exact ⟨x, hx, fun j => by rw [he j]; change α * σ = β * σ; rw [hσ, mul_zero, mul_zero]⟩
  let f := fun t => partialSum x t - α * σ
  have h0 : f 0 = -α * σ := by simp [f, partialSum, neg_mul]
  have hk : f k = (1 - α) * σ := by rw [show f k = partialSum x k - α * σ from rfl, prefix_top]; dsimp [σ]; ring
  have hamp : |f k| ≠ |f 0| := by
    rw [h0, hk, abs_mul, abs_mul, abs_neg, abs_of_pos hα,
      abs_of_pos (by linarith : 0 < 1 - α)]
    exact ne_of_gt (mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr hσ))
  let T := fun v : ℝ => (if |v| = |f 0| then β / α else (1 - β) / (1 - α)) * v
  have Tzero : T 0 = 0 := by simp [T]
  have Tneg (v : ℝ) : T (-v) = -T v := by
    simp only [T, abs_neg, mul_neg]
  have T0 : T (f 0) = -(β * σ) := by
    simp only [T, ite_true]
    rw [h0]
    field_simp [hα.ne']
  have Tk : T (f k) = (1 - β) * σ := by
    simp only [T, ite_eq_right hamp]
    rw [hk]
    field_simp [show 1 - α ≠ 0 by linarith]
  let y : Fin k → ℝ := fun i => T (f (i.val + 1)) - T (f i.val)
  have hy (t : ℕ) (ht : t ≤ k) : partialSum y t = T (f t) + β * σ := by
    have hp := prefix_differences (k := k) (T ∘ f) ht
    change partialSum y t = T (f t) - T (f 0) at hp
    rw [hp, T0, sub_neg_eq_add]
  have hyσ : ∑ i, y i = σ := by
    rw [← prefix_top, hy k le_rfl, Tk]
    ring
  refine ⟨y, fun h => hσ (by rw [← hyσ, h]; simp), fun j => ?_⟩
  rw [hyσ]
  rcases equity_row ha (d j) with ⟨t, ht, hr⟩ | ⟨i, hr⟩
  · have hf : f t = 0 := sub_eq_zero.mpr ((hr x).symm.trans (he j))
    rw [hr, hy t ht, hf, Tzero, zero_add]
  · have hf : f (i.val + 1) = - f i.val := by
      have h := (hr x).symm.trans (he j)
      dsimp [f, σ]
      linarith
    rw [hr, hy i.val i.isLt.le, hy (i.val + 1) i.isLt, hf, Tneg]
    ring

private theorem transport_kernel {k : ℕ} {a : Fin k → ℝ} (ha : Function.Injective a)
    {d : Fin k → ℝ} {α β : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    {x : Fin k → ℝ} (hx : x ≠ 0)
    (he : ∀ j, ∑ i, equity (a i) (d j) * x i = α * ∑ i, x i) :
    ∃ y : Fin k → ℝ, y ≠ 0 ∧ ∀ j, ∑ i, equity (a i) (d j) * y i = β * ∑ i, y i := by
  classical
  let ea := Equiv.ofInjective a ha
  let : Fintype (Set.range a) := Fintype.ofEquiv (Fin k) ea
  let order := Fintype.orderIsoFinOfCardEq (Set.range a)
    ((Fintype.card_congr ea).symm.trans (Fintype.card_fin k))
  let e := order.toEquiv.trans ea.symm
  have hea (i : Fin k) : a (e i) = (order i : ℝ) := by
    exact congrArg Subtype.val (ea.apply_symm_apply (order i))
  have hm : StrictMono (a ∘ e) := by
    intro i j hij
    simpa only [Function.comp_apply, hea] using (show (order i : ℝ) < (order j : ℝ) from order.strictMono hij)
  have he' (j : Fin k) : ∑ i, equity (a (e i)) (d j) * x (e i) = α * ∑ i, x (e i) := by
    rw [e.sum_comp (fun i => equity (a i) (d j) * x i), e.sum_comp x]
    exact he j
  obtain ⟨y, hyn, hy⟩ := transport_sorted_kernel hm (d := d) (β := β) hα hα'
    (x := x ∘ e) (fun h => hx (funext fun i => by
      simpa using congrFun h (e.symm i))) he'
  refine ⟨y ∘ e.symm, fun h => hyn (funext fun i => by simpa using congrFun h (e i)), fun j => ?_⟩
  simpa [Function.comp_def, ← e.symm.sum_comp (fun i => equity (a (e i)) (d j) * y i),
    ← e.symm.sum_comp y] using hy j

theorem noCritical : Statements.NoCritical := by
  classical
  intro ι κ _ _ G B hG
  obtain ⟨a, d, hG⟩ := hG
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hb0, _, k, r, c, hdet, hbdet⟩ := hb
  let A := (pencil G.N G.E).submatrix r c
  let a' := a ∘ c
  let d' := d ∘ r
  have ha : Function.Injective a' := by
    intro i i' hij
    by_contra hne
    apply hdet (Matrix.det_zero_of_column_eq hne _)
    intro j
    change (1 + 2 * Polynomial.X) * Polynomial.C (G.E (c i) (r j)) -
        Polynomial.X * Polynomial.C (G.N (c i) (r j)) = _
    simp only [Matrix.submatrix_apply, pencil, (hG _ _).1, (hG _ _).2]
    change a (c i) = a (c i') at hij
    rw [hij]
  have hdetEval (t : ℝ) : A.det.eval t = ((Polynomial.evalRingHom t).mapMatrix A).det := by
    simpa only [Polynomial.coe_evalRingHom] using (RingHom.map_det (Polynomial.evalRingHom t) A)
  have hEq (t : ℝ) (v : Fin k → ℝ) (ht : 0 < t) :
      ((Polynomial.evalRingHom t).mapMatrix A).mulVec v = 0 ↔
        ∀ j, ∑ i, equity (a' i) (d' j) * v i = t / (1 + 2 * t) * ∑ i, v i := by
    rw [funext_iff]
    have hpos : 0 < 1 + 2 * t := by linarith
    apply forall_congr'
    intro j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      A, Matrix.submatrix_apply, pencil, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C, (hG _ _).1, (hG _ _).2, mul_one, a', d', Function.comp_apply]
    change (∑ i, ((1 + 2 * t) * equity (a (c i)) (d (r j)) - t) * v i) = 0 ↔ _
    simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
    constructor <;> intro h <;> linarith [mul_comm (1 + 2 * t) (∑ i, equity (a (c i)) (d (r j)) * v i)]
  obtain ⟨x, hx, hxb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((hdetEval b).symm.trans hbdet)
  have hα : 0 < b / (1 + 2 * b) := div_pos hb0 (by linarith)
  have hα' : b / (1 + 2 * b) < 1 / 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hall : Set.Ioi (0 : ℝ) ⊆ {t | Polynomial.IsRoot A.det t} := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := transport_kernel ha (β := t / (1 + 2 * t)) hα hα' hx ((hEq b x hb0).mp hxb)
    exact (hdetEval t).trans (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy, (hEq t y ht).mpr hyt⟩)
  exact (Set.Ioi_infinite (0 : ℝ)) ((Polynomial.finite_setOfPred_isRoot hdet).subset hall)

end
end BetSizing
