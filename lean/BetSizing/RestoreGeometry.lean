import BetSizing.Basic
import BetSizing.Statements

namespace BetSizing

open scoped BigOperators
open Matrix Polynomial
open Set

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Regular determinants have finitely many roots, and only finitely many row
and column choices can give a regular determinant. -/
theorem restore_critical_finite (N E : ι → κ → ℝ) (B : ℝ) : (critical N E B).Finite := by
  classical
  let Index := Σ k : Fin (Fintype.card κ + 1), (Fin k.val → κ) × (Fin k.val → ι)
  let d := fun a : Index => ((pencil N E).submatrix a.2.1 a.2.2).det
  let roots := fun a : Index => {b : ℝ | d a ≠ 0 ∧ (d a).eval b = 0}
  have hf (a : Index) : (roots a).Finite := by
    by_cases h : d a = 0
    · simp [roots, h]
    · exact (Polynomial.finite_setOfPred_isRoot h).subset fun _ hb => hb.2
  apply (Set.finite_iUnion hf).subset
  intro b hb
  obtain ⟨_, _, k, r, c, hdet, heval⟩ := hb
  have hr : Function.Injective r := by
    intro i i' hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne
      (congrArg (fun a => fun j => pencil N E a (c j)) hij))
  have hk : k ≤ Fintype.card κ := by simpa using Fintype.card_le_of_injective r hr
  exact mem_iUnion.mpr ⟨⟨⟨k, by omega⟩, r, c⟩, hdet, heval⟩

omit [Fintype ι] [Fintype κ] in
/-- Every square minor is either the zero polynomial or has no zeros inside
a gap between consecutive menu sizes. -/
theorem restore_clear_gap {N E : ι → κ → ℝ} {B : ℝ} {S : Finset ℝ}
    (hKS : critical N E B ⊆ S) {l u : ℝ} (hgap : IsGap S l u) :
    ∀ b ∈ Ioo l u, b ∉ critical N E B := by
  intro b hb hK
  exact ((hgap.2.2.2 b (Finset.mem_insert_of_mem (hKS hK))).elim
    (not_le_of_gt hb.1) (not_le_of_gt hb.2))

/-- Divide the vector of maximal minors by its common polynomial factor. -/
theorem restore_primitive {α : Type*} [Fintype α] (p : α → Polynomial ℝ)
    (hp : p ≠ 0) :
    ∃ (g : Polynomial ℝ) (v : α → Polynomial ℝ), g ≠ 0 ∧
      (∀ i, p i = g * v i) ∧ ∀ t : ℝ, ∃ i, (v i).eval t ≠ 0 := by
  classical
  let g := Finset.univ.gcd p
  have hg (i : α) : g ∣ p i := Finset.gcd_dvd (Finset.mem_univ i)
  choose v hv using hg
  have hgn : g ≠ 0 := by
    intro hz
    apply hp
    ext i
    simp [hv i, hz]
  refine ⟨g, v, hgn, hv, fun t => ?_⟩
  by_contra! ht
  have hdiv : g * (X - C t) ∣ g := Finset.dvd_gcd fun i _ =>
    hv i ▸ mul_dvd_mul_left g (Polynomial.dvd_iff_isRoot.mpr (ht i))
  obtain ⟨w, hw⟩ := hdiv
  have he : (1 : Polynomial ℝ) = (X - C t) * w := by
    apply mul_left_cancel₀ hgn
    rw [mul_one, ← mul_assoc]
    exact hw
  have := congrArg (Polynomial.eval t) he
  simp at this

/-- A polynomial with no interior zeros retains its sign up to the endpoints. -/
theorem restore_polynomial_nonneg {p : Polynomial ℝ} {l b u : ℝ}
    (hb : b ∈ Ioo l u) (hp : p = 0 ∨ ∀ t ∈ Ioo l u, p.eval t ≠ 0)
    (hs : 0 ≤ p.eval b) : ∀ t ∈ Icc l u, 0 ≤ p.eval t := by
  rcases hp with rfl | hp
  · simp
  have hbpos : 0 < p.eval b := lt_of_le_of_ne hs (Ne.symm (hp b hb))
  intro t ht
  by_contra! ht'
  rcases le_total t b with htb | hbt
  · have hzero : (0 : ℝ) ∈ Icc (p.eval t) (p.eval b) := ⟨ht'.le, hbpos.le⟩
    obtain ⟨z, hz, hval⟩ := intermediate_value_Icc htb p.continuous.continuousOn hzero
    have hzt : t < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
    exact hp z ⟨ht.1.trans_lt hzt, hz.2.trans_lt hb.2⟩ hval
  · have hzero : (0 : ℝ) ∈ Icc (p.eval t) (p.eval b) := ⟨ht'.le, hbpos.le⟩
    obtain ⟨z, hz, hval⟩ := intermediate_value_Icc' hbt p.continuous.continuousOn hzero
    have hzt : z < t := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
    exact hp z ⟨hb.1.trans_le hz.1, hzt.trans_le ht.2⟩ hval

/-- The payment branch is linear in the hand weights on each sign cone. -/
def restoreRow (N E : ι → κ → ℝ) (s : ℝ) (j : κ) (x : ι → ℝ) : ℝ :=
  ∑ i, ((1 + 2 * s) * E i j - s * N i j) * x i

def restoreCone (N E : ι → κ → ℝ) (s : ℝ) (σ : κ → Bool) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ j, 0 ≤ (if σ j then 1 else -1) * restoreRow N E s j x}

def restoreBranch (N E : ι → κ → ℝ) (s : ℝ) (σ : κ → Bool) (j : κ) (x : ι → ℝ) : ℝ :=
  ∑ i, (if σ j then (1 + s) * N i j - (1 + 2 * s) * E i j else N i j) * x i

theorem restore_bet_branch (G : River ι κ) {s : ℝ} {σ : κ → Bool} {x : ι → ℝ}
    (hx : x ∈ restoreCone G.N G.E s σ) :
    G.bet s x = ∑ j, G.q j * restoreBranch G.N G.E s σ j x := by
  unfold River.bet
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h := hx.2 j
  have heq : restoreRow G.N G.E s j x = (1 + 2 * s) * G.e x j - s * G.n x j := by
    simp only [restoreRow, River.e, River.n, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [heq] at h
  cases hj : σ j
  · simp only [hj, Bool.false_eq_true, ite_false, neg_one_mul] at h
    rw [min_eq_left (by linarith)]
    simp [restoreBranch, hj, River.n]
  · simp only [hj, ite_true, one_mul] at h
    rw [min_eq_right (by linarith)]
    simp only [restoreBranch, hj, ite_true, River.n, River.e, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]

end
end BetSizing
