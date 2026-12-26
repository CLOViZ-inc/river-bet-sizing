import BetSizing.RestoreDecomp
import BetSizing.RestoreGeometry
import BetSizing.RestoreRepair
import BetSizing.RestoreInterpolation

/-!
# Theorem 16 (`restore`)

The proof of the paper, with one simplification: the rays are not normalised. A ray is the primitive part `Q_ρ` of a
vector of signed maximal minors of the pencil `D`, a polynomial vector without real zeros, so every quantity that is
interpolated is a polynomial in the size and the error of linear interpolation is bounded by Taylor's formula. The
normalisation is replaced by the bound `|Q_ρ(s)|₁ ≥ m > 0` on `[0,B]`, which bounds the total coefficient of the rays
by `|x|₁ / m`.
-/

namespace BetSizing

open Matrix Polynomial Set
open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The pencil at a size -/

/-- `D(s)` as a real matrix. -/
def Dmat (N E : ι → κ → ℝ) (s : ℝ) : Matrix κ ι ℝ := fun j i => (1 + 2 * s) * E i j - s * N i j

omit [Fintype κ] in
theorem Dmat_mulVec (N E : ι → κ → ℝ) (s : ℝ) (x : ι → ℝ) (j : κ) :
    (Dmat N E s *ᵥ x) j = restoreRow N E s j x := rfl

omit [Fintype ι] [Fintype κ] in
theorem pencil_eval (N E : ι → κ → ℝ) (s : ℝ) (j : κ) (i : ι) :
    (pencil N E j i).eval s = Dmat N E s j i := by
  simp [pencil, Dmat]
  ring

/-- The signed maximal minors of the candidate `ρ`, as polynomials. -/
def polyMinor (N E : ι → κ → ℝ) (ρ : Rst.Idx ι κ) : Fin (ρ.1 + 1) → ℝ[X] :=
  Rst.cofVec ((pencil N E).submatrix ρ.2.1 ρ.2.2)

theorem polyMinor_eval (N E : ι → κ → ℝ) (ρ : Rst.Idx ι κ) (s : ℝ) (a : Fin (ρ.1 + 1)) :
    (polyMinor N E ρ a).eval s = Rst.minorVec (Dmat N E s) ρ a := by
  have h := Rst.cofVec_map (Polynomial.evalRingHom s) ((pencil N E).submatrix ρ.2.1 ρ.2.2) a
  rw [Polynomial.coe_evalRingHom] at h
  have hm : ((pencil N E).submatrix ρ.2.1 ρ.2.2).map (Polynomial.eval s) =
      (Dmat N E s).submatrix ρ.2.1 ρ.2.2 := by
    ext j i
    simp [pencil_eval]
  unfold polyMinor Rst.minorVec
  rw [← h, hm]

/-- Divide by the greatest common divisor; the zero vector stays zero. -/
theorem exists_primitive' {α : Type*} [Fintype α] (p : α → ℝ[X]) :
    ∃ (g : ℝ[X]) (v : α → ℝ[X]), g ≠ 0 ∧ (∀ i, p i = g * v i) ∧
      (p ≠ 0 → ∀ t : ℝ, ∃ i, (v i).eval t ≠ 0) := by
  by_cases hp : p = 0
  · exact ⟨1, 0, one_ne_zero, fun i => by simp [hp], fun h => (h hp).elim⟩
  · obtain ⟨g, v, hg, hv, ht⟩ := restore_primitive p hp
    exact ⟨g, v, hg, hv, fun _ => ht⟩

/-- A polynomial that is a minor of `D` up to a non-zero factor `g` and a constant has no zero inside a gap. -/
theorem noroot_of_mul_det {N E : ι → κ → ℝ} {B : ℝ} {S : Finset ℝ} (hKS : critical N E B ⊆ S) {l u : ℝ}
    (hgap : IsGap S l u) (hl : 0 ≤ l) (hu : u ≤ B) {g f : ℝ[X]} (hg : g ≠ 0) {k : ℕ} (r : Fin k → κ)
    (c : Fin k → ι) (ε : ℝ) (hε : ε ≠ 0) (h : g * f = Polynomial.C ε * ((pencil N E).submatrix r c).det) :
    f = 0 ∨ ∀ t ∈ Ioo l u, f.eval t ≠ 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  intro t ht hft
  have hdet : ((pencil N E).submatrix r c).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact hf ((mul_eq_zero.mp h).resolve_left hg)
  have hev : ((pencil N E).submatrix r c).det.eval t = 0 := by
    have := congrArg (Polynomial.eval t) h
    simp only [eval_mul, hft, mul_zero, eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hε
  exact restore_clear_gap hKS hgap t ht ⟨hl.trans_lt ht.1, ht.2.trans_le hu, k, r, c, hdet, hev⟩

/-- Signs that hold at one point of a gap hold on its closure. -/
theorem nonneg_extend {f : ℝ[X]} {l b u : ℝ} (hb : b ∈ Ioo l u) (hf : f = 0 ∨ ∀ t ∈ Ioo l u, f.eval t ≠ 0)
    (c : ℝ) (h : 0 ≤ c * f.eval b) : ∀ s ∈ Icc l u, 0 ≤ c * f.eval s := by
  by_cases hc : c = 0
  · intro s _
    simp [hc]
  have hp : Polynomial.C c * f = 0 ∨ ∀ t ∈ Ioo l u, (Polynomial.C c * f).eval t ≠ 0 := by
    rcases hf with rfl | hf
    · left; simp
    · right
      intro t ht
      simp only [eval_mul, eval_C]
      exact mul_ne_zero hc (hf t ht)
  have := restore_polynomial_nonneg hb hp (by simpa using h)
  intro s hs
  simpa using this s hs

theorem poly_contDiff (f : ℝ[X]) : ContDiff ℝ 2 fun s => f.eval s := by
  have := Polynomial.contDiff_aeval (𝕜 := ℝ) f 2
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem sgn_mul_eq_abs {e : Bool} {y : ℝ} (h : 0 ≤ Rst.sgn e * y) : Rst.sgn e * y = |y| := by
  cases e
  · simp only [Rst.sgn, Bool.false_eq_true, if_false] at h ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · simp only [Rst.sgn, if_true] at h ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

/-! ### Rays as functions of the size -/

/-- The ray `ρ` with sign `e` at the size `s`. -/
def pieceVec (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) (ρe : Rst.Idx ι κ × Bool) (s : ℝ) : ι → ℝ :=
  Rst.push ρe.1.2.2 (Rst.sgn ρe.2 • fun a => (Q ρe.1 a).eval s)

/-- The row `j` of `D` applied to the ray `ρ`, as a polynomial. -/
def rowPoly (N E : ι → κ → ℝ) (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) (ρ : Rst.Idx ι κ) (j : κ) : ℝ[X] :=
  ∑ a, pencil N E j (ρ.2.2 a) * Q ρ a

theorem Dmat_pieceVec (N E : ι → κ → ℝ) (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X])
    (ρe : Rst.Idx ι κ × Bool) (s : ℝ) (j : κ) :
    (Dmat N E s *ᵥ pieceVec Q ρe s) j = Rst.sgn ρe.2 * (rowPoly N E Q ρe.1 j).eval s := by
  rw [pieceVec, Rst.push_mulVec, rowPoly, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [eval_mul, pencil_eval, Pi.smul_apply, smul_eq_mul]
  ring

theorem rowPoly_mul (N E : ι → κ → ℝ) (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) (g : Rst.Idx ι κ → ℝ[X])
    (hgQ : ∀ ρ a, polyMinor N E ρ a = g ρ * Q ρ a) (ρ : Rst.Idx ι κ) (j : κ) :
    g ρ * rowPoly N E Q ρ j = ((pencil N E).submatrix (vecCons j ρ.2.1) ρ.2.2).det := by
  have hd := Rst.det_vecCons (fun a => pencil N E j (ρ.2.2 a)) ((pencil N E).submatrix ρ.2.1 ρ.2.2)
  have hM : Matrix.of (vecCons (fun a => pencil N E j (ρ.2.2 a)) ((pencil N E).submatrix ρ.2.1 ρ.2.2)) =
      (pencil N E).submatrix (vecCons j ρ.2.1) ρ.2.2 := by
    ext s t
    exact Fin.cases rfl (fun u => rfl) s
  rw [hM] at hd
  rw [hd, rowPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hgQ ρ a
  simp only [polyMinor] at this
  rw [this]
  ring

theorem cofVec_minor (N E : ι → κ → ℝ) (ρ : Rst.Idx ι κ) (a : Fin (ρ.1 + 1)) :
    polyMinor N E ρ a = Polynomial.C ((-1) ^ (a : ℕ)) * ((pencil N E).submatrix ρ.2.1 (ρ.2.2 ∘ a.succAbove)).det := by
  simp only [polyMinor, Rst.cofVec, map_pow, map_neg, map_one]
  rfl

/-- The family of functions whose linear interpolation is controlled: the coordinates of the rays and the branches of
the payoff on them. -/
def chordFam (N E : ι → κ → ℝ) (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) :
    (Rst.Idx ι κ × Bool) × (ι ⊕ ((κ → Bool) × κ)) → ℝ → ℝ :=
  fun a => Sum.elim (fun i s => pieceVec Q a.1 s i)
    (fun σj s => restoreBranch N E s σj.1 σj.2 (pieceVec Q a.1 s)) a.2

theorem pieceVec_contDiff (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) (ρe : Rst.Idx ι κ × Bool) (i : ι) :
    ContDiff ℝ 2 fun s => pieceVec Q ρe s i := by
  classical
  unfold pieceVec Rst.push
  apply ContDiff.sum
  intro a _
  by_cases h : ρe.1.2.2 a = i
  · simp only [h, if_true, Pi.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (poly_contDiff _)
  · simp only [h, if_false]
    exact contDiff_const

theorem chordFam_contDiff (N E : ι → κ → ℝ) (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) (a) :
    ContDiff ℝ 2 (chordFam N E Q a) := by
  obtain ⟨ρe, i | ⟨σ, j⟩⟩ := a
  · exact pieceVec_contDiff Q ρe i
  · show ContDiff ℝ 2 fun s => restoreBranch N E s σ j (pieceVec Q ρe s)
    unfold restoreBranch
    apply ContDiff.sum
    intro i _
    apply ContDiff.mul _ (pieceVec_contDiff Q ρe i)
    cases σ j
    · simpa using contDiff_const
    · simp only [if_true]
      fun_prop

theorem restoreBranch_sum {α : Type*} (A : Finset α) (N E : ι → κ → ℝ) (s : ℝ) (σ : κ → Bool) (j : κ)
    (c : α → ℝ) (V : α → ι → ℝ) :
    restoreBranch N E s σ j (∑ a ∈ A, c a • V a) = ∑ a ∈ A, c a * restoreBranch N E s σ j (V a) := by
  simp only [restoreBranch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- A lower bound for the `ℓ¹` norm of the primitive rays on `[0,B]`. -/
theorem exists_lower (P Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X])
    (hQ : ∀ ρ, P ρ ≠ 0 → ∀ t : ℝ, ∃ a, (Q ρ a).eval t ≠ 0) (B : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ ρ, P ρ ≠ 0 → ∀ s ∈ Icc 0 B, m ≤ ∑ a, |(Q ρ a).eval s| := by
  classical
  have hone (ρ : Rst.Idx ι κ) : ∃ m : ℝ, 0 < m ∧ (P ρ ≠ 0 → ∀ s ∈ Icc 0 B, m ≤ ∑ a, |(Q ρ a).eval s|) := by
    by_cases hP : P ρ = 0
    · exact ⟨1, one_pos, fun h => (h hP).elim⟩
    by_cases hB : (Icc (0 : ℝ) B).Nonempty
    · have hc : ContinuousOn (fun s => ∑ a, |(Q ρ a).eval s|) (Icc 0 B) := by
        apply Continuous.continuousOn
        exact continuous_finsetSum _ fun a _ => (Polynomial.continuous _).abs
      obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hB hc
      refine ⟨∑ a, |(Q ρ a).eval s₀|, ?_, fun _ s hs => hmin hs⟩
      obtain ⟨a, ha⟩ := hQ ρ hP s₀
      exact Finset.sum_pos' (fun b _ => abs_nonneg _) ⟨a, Finset.mem_univ _, abs_pos.mpr ha⟩
    · exact ⟨1, one_pos, fun _ s hs => (hB ⟨s, hs⟩).elim⟩
  choose mρ hmρ hmρle using hone
  have hpos : 0 < 1 + ∑ ρ, 1 / mρ ρ := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun ρ _ => (one_div_pos.mpr (hmρ ρ)).le)
    linarith
  refine ⟨1 / (1 + ∑ ρ, 1 / mρ ρ), one_div_pos.mpr hpos, fun ρ hρ s hs => le_trans ?_ (hmρle ρ hρ s hs)⟩
  have hsum : 1 / mρ ρ ≤ 1 + ∑ ρ', 1 / mρ ρ' := by
    have := Finset.single_le_sum (f := fun ρ' => 1 / mρ ρ') (fun ρ' _ => (one_div_pos.mpr (hmρ ρ')).le)
      (Finset.mem_univ ρ)
    linarith
  calc 1 / (1 + ∑ ρ', 1 / mρ ρ') ≤ 1 / (1 / mρ ρ) :=
        one_div_le_one_div_of_le (one_div_pos.mpr (hmρ ρ)) hsum
    _ = mρ ρ := one_div_one_div _

/-! ### One bet at a missing size -/

/-- Interpolation and repair of one bet `x` at a size `b` outside the menu. -/
theorem restore_step (G : River ι κ) {B : ℝ} {S : Finset ℝ} (hS : Menu B S)
    (hKS : critical G.N G.E B ⊆ S)
    (Q : ∀ ρ : Rst.Idx ι κ, Fin (ρ.1 + 1) → ℝ[X]) (g : Rst.Idx ι κ → ℝ[X])
    (hg : ∀ ρ, g ρ ≠ 0) (hgQ : ∀ ρ a, polyMinor G.N G.E ρ a = g ρ * Q ρ a)
    {m K : ℝ} (hm : 0 < m)
    (hmQ : ∀ ρ, polyMinor G.N G.E ρ ≠ 0 → ∀ s ∈ Icc 0 B, m ≤ ∑ a, |(Q ρ a).eval s|)
    (hK : 0 ≤ K) (hKf : ∀ a l b u, 0 ≤ l → b ∈ Ioo l u → u ≤ B →
      |restoreWeight l u b * chordFam G.N G.E Q a l + (1 - restoreWeight l u b) * chordFam G.N G.E Q a u -
        chordFam G.N G.E Q a b| ≤ K * (u - l) ^ 2)
    {b : ℝ} (hb0 : 0 < b) (hbB : b ≤ B) (hbS : b ∉ S) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ y : ℝ → ι → ℝ, (∀ s i, 0 ≤ y s i) ∧ (∀ i, ∑ s ∈ insert 0 S, y s i = x i) ∧
      G.bet b x ≤ ∑ s ∈ insert 0 S, G.bet s (y s) +
        (1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * K / m * G.Q *
          maxGap S (fun l u => u - l) ^ 2 * ∑ i, x i := by
  classical
  obtain ⟨l, u, hgap, hl, hlb, hbu, huS, huB⟩ := exists_gap hS hb0 hbB hbS
  have hbI : b ∈ Ioo l u := ⟨hlb, hbu⟩
  have hlu : l < u := hlb.trans hbu
  have hΔ : u - l ≤ maxGap S (fun l u => u - l) := le_maxGap (fun l u => u - l) hgap
  have hΔ2 : (u - l) ^ 2 ≤ maxGap S (fun l u => u - l) ^ 2 := pow_le_pow_left₀ (by linarith) hΔ 2
  let D := Dmat G.N G.E
  let σ : κ → Bool := fun j => decide (0 ≤ (D b *ᵥ x) j)
  have hxc : x ∈ Rst.cone (D b) σ := by
    refine ⟨hx, fun j => ?_⟩
    by_cases h : 0 ≤ (D b *ᵥ x) j
    · simp only [σ, h, decide_true, Rst.sgn, if_true, one_mul]
    · simp only [σ, h, decide_false, Rst.sgn, Bool.false_eq_true, if_false]
      linarith
  have hW : ∀ ρ, Rst.minorVec (D b) ρ ≠ 0 → ∃ γ : ℝ, γ ≠ 0 ∧
      Rst.minorVec (D b) ρ = γ • fun a => (Q ρ a).eval b := by
    intro ρ hρ
    refine ⟨(g ρ).eval b, fun h0 => hρ ?_, ?_⟩
    · ext a
      rw [← polyMinor_eval, hgQ, eval_mul, h0, zero_mul]
      rfl
    · ext a
      rw [← polyMinor_eval, hgQ, eval_mul]
      rfl
  obtain ⟨c, hc, hcu, hxe⟩ := Rst.inGen_of_mem_cone hW _ x hxc rfl
  let V := pieceVec Q
  have hxe' : x = ∑ ρe, c ρe • V ρe b := hxe
  -- Rays: a used ray keeps its signs on the closed gap
  have hused : ∀ ρe, c ρe ≠ 0 → polyMinor G.N G.E ρe.1 ≠ 0 ∧ (∀ t, 0 ≤ Rst.sgn ρe.2 * (Q ρe.1 t).eval b) ∧
      ∀ s ∈ Icc l u, V ρe s ∈ restoreCone G.N G.E s σ := by
    rintro ⟨ρ, e⟩ hce
    obtain ⟨hmin, hcoord, hrow⟩ := hcu ρ e hce
    have hP : polyMinor G.N G.E ρ ≠ 0 := by
      intro h0
      apply hmin
      ext a
      rw [← polyMinor_eval, h0]
      simp
    refine ⟨hP, hcoord, fun s hs => ⟨fun i => ?_, fun j => ?_⟩⟩
    · apply Rst.push_nonneg
      intro a
      have hr : Q ρ a = 0 ∨ ∀ t ∈ Ioo l u, (Q ρ a).eval t ≠ 0 :=
        noroot_of_mul_det hKS hgap hl huB (hg ρ) ρ.2.1 (ρ.2.2 ∘ a.succAbove) ((-1) ^ (a : ℕ))
          (pow_ne_zero _ (by norm_num)) (by rw [← hgQ, cofVec_minor])
      exact nonneg_extend hbI hr _ (hcoord a) s hs
    · have hr : rowPoly G.N G.E Q ρ j = 0 ∨ ∀ t ∈ Ioo l u, (rowPoly G.N G.E Q ρ j).eval t ≠ 0 :=
        noroot_of_mul_det hKS hgap hl huB (hg ρ) (vecCons j ρ.2.1) ρ.2.2 1 one_ne_zero
          (by rw [rowPoly_mul G.N G.E Q g hgQ, map_one, one_mul])
      have hb' := hrow j
      have e1 := Dmat_pieceVec G.N G.E Q (ρ, e) b j
      have e2 := Dmat_pieceVec G.N G.E Q (ρ, e) s j
      rw [← Dmat_mulVec]
      change 0 ≤ Rst.sgn (σ j) * (D s *ᵥ V (ρ, e) s) j
      change 0 ≤ Rst.sgn (σ j) * (D b *ᵥ V (ρ, e) b) j at hb'
      rw [e2, ← mul_assoc]
      rw [e1, ← mul_assoc] at hb'
      exact nonneg_extend hbI hr _ hb' s hs
  -- the total coefficient is at most `|x|₁ / m`
  have hcsum : m * ∑ ρe, c ρe ≤ ∑ i, x i := by
    rw [hxe', Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ρe _ => ?_
    rw [← Finset.mul_sum]
    by_cases hce : c ρe = 0
    · simp [hce]
    obtain ⟨hP, hcoord, -⟩ := hused ρe hce
    have h1 : ∑ i, V ρe b i = ∑ a, |(Q ρe.1 a).eval b| := by
      simp only [V, pieceVec, Rst.sum_push, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => sgn_mul_eq_abs (hcoord a)
    rw [h1, mul_comm m]
    exact mul_le_mul_of_nonneg_left (hmQ ρe.1 hP b ⟨hb0.le, hbB⟩) (hc ρe)
  -- Interpolation
  set w := restoreWeight l u b with hwdef
  obtain ⟨hw0, hw1, -⟩ := restore_weight_properties hbI
  let v : ι → ℝ := ∑ ρe, c ρe • (w • V ρe l)
  let v' : ι → ℝ := ∑ ρe, c ρe • ((1 - w) • V ρe u)
  have hVnn : ∀ ρe, c ρe ≠ 0 → ∀ s ∈ Icc l u, ∀ i, 0 ≤ V ρe s i := fun ρe hce s hs i =>
    ((hused ρe hce).2.2 s hs).1 i
  have hlI : l ∈ Icc l u := ⟨le_rfl, hlu.le⟩
  have huI : u ∈ Icc l u := ⟨hlu.le, le_rfl⟩
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun ρe _ => ?_
    by_cases hce : c ρe = 0
    · simp [hce]
    · exact mul_nonneg (hc ρe) (mul_nonneg hw0 (hVnn ρe hce l hlI i))
  have hv' : ∀ i, 0 ≤ v' i := by
    intro i
    simp only [v', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun ρe _ => ?_
    by_cases hce : c ρe = 0
    · simp [hce]
    · exact mul_nonneg (hc ρe) (mul_nonneg hw1 (hVnn ρe hce u huI i))
  let ε := K / m * (u - l) ^ 2 * ∑ i, x i
  have hcK : K * (u - l) ^ 2 * ∑ ρe, c ρe ≤ ε := by
    have h1 : 0 ≤ K * (u - l) ^ 2 := mul_nonneg hK (sq_nonneg _)
    have h2 : ∑ ρe, c ρe ≤ (∑ i, x i) / m := by
      rw [le_div_iff₀ hm]; linarith
    calc K * (u - l) ^ 2 * ∑ ρe, c ρe ≤ K * (u - l) ^ 2 * ((∑ i, x i) / m) :=
          mul_le_mul_of_nonneg_left h2 h1
      _ = ε := by simp only [ε]; ring
  have hε : 0 ≤ ε := le_trans (mul_nonneg (mul_nonneg hK (sq_nonneg _))
    (Finset.sum_nonneg fun ρe _ => hc ρe)) hcK
  -- the use of each hand grows by at most `ε`
  have huse : ∀ i, v i + v' i - x i ≤ ε := by
    intro i
    have hxi : x i = ∑ ρe, c ρe * V ρe b i := by
      rw [hxe']; simp [Finset.sum_apply]
    simp only [v, v', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxi, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine le_trans ?_ hcK
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρe _ => ?_
    have := hKf (ρe, Sum.inl i) l b u hl hbI huB
    have h' : w * V ρe l i + (1 - w) * V ρe u i - V ρe b i ≤ K * (u - l) ^ 2 :=
      (le_abs_self _).trans this
    have := mul_le_mul_of_nonneg_left h' (hc ρe)
    linarith
  -- the payoff drops by at most `ε Q`
  have hQpos : 0 ≤ G.Q := Finset.sum_nonneg fun j _ => (G.q_pos j).le
  have hpay : G.bet b x ≤ G.bet l v + G.bet u v' + ε * G.Q := by
    have hxcone : x ∈ restoreCone G.N G.E b σ := ⟨hx, fun j => by
      rw [← Dmat_mulVec]; exact hxc.2 j⟩
    rw [restore_bet_branch G hxcone, hxe']
    simp only [restoreBranch_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ ρe, ∑ j, G.q j * (c ρe * restoreBranch G.N G.E b σ j (V ρe b)) ≤
        G.bet l ((c ρe * w) • V ρe l) + G.bet u ((c ρe * (1 - w)) • V ρe u) +
          c ρe * (K * (u - l) ^ 2) * G.Q := by
      intro ρe
      by_cases hce : c ρe = 0
      · simp [hce]
      have hl' := restore_bet_branch G ((hused ρe hce).2.2 l hlI)
      have hu' := restore_bet_branch G ((hused ρe hce).2.2 u huI)
      rw [G.bet_smul l (mul_nonneg (hc ρe) hw0), G.bet_smul u (mul_nonneg (hc ρe) hw1), hl', hu']
      simp only [Finset.mul_sum, River.Q]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hch := hKf (ρe, Sum.inr (σ, j)) l b u hl hbI huB
      have h' : restoreBranch G.N G.E b σ j (V ρe b) ≤ w * restoreBranch G.N G.E l σ j (V ρe l) +
          (1 - w) * restoreBranch G.N G.E u σ j (V ρe u) + K * (u - l) ^ 2 := by
        change |w * restoreBranch G.N G.E l σ j (V ρe l) + (1 - w) * restoreBranch G.N G.E u σ j (V ρe u) -
          restoreBranch G.N G.E b σ j (V ρe b)| ≤ _ at hch
        linarith [(abs_le.mp hch).1]
      have := mul_le_mul_of_nonneg_left h' (mul_nonneg (hc ρe) (G.q_pos j).le)
      nlinarith
    calc ∑ ρe, ∑ j, G.q j * (c ρe * restoreBranch G.N G.E b σ j (V ρe b))
        ≤ ∑ ρe, (G.bet l ((c ρe * w) • V ρe l) + G.bet u ((c ρe * (1 - w)) • V ρe u) +
          c ρe * (K * (u - l) ^ 2) * G.Q) := Finset.sum_le_sum fun ρe _ => hterm ρe
      _ = (∑ ρe, G.bet l ((c ρe * w) • V ρe l)) + (∑ ρe, G.bet u ((c ρe * (1 - w)) • V ρe u)) +
          K * (u - l) ^ 2 * (∑ ρe, c ρe) * G.Q := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun ρe _ => by ring
      _ ≤ G.bet l v + G.bet u v' + ε * G.Q := by
        have e1 : v = ∑ ρe, (c ρe * w) • V ρe l := Finset.sum_congr rfl fun ρe _ => by rw [smul_smul]
        have e2 : v' = ∑ ρe, (c ρe * (1 - w)) • V ρe u := Finset.sum_congr rfl fun ρe _ => by rw [smul_smul]
        rw [e1, e2]
        gcongr
        · exact G.bet_sum_le Finset.univ l _
        · exact G.bet_sum_le Finset.univ u _
  -- Repair
  have hNL : ∀ i j, G.N i j ≤ ∑ i, ∑ j, |G.N i j| := by
    intro i j
    calc G.N i j ≤ |G.N i j| := le_abs_self _
      _ ≤ ∑ j, |G.N i j| := Finset.single_le_sum (f := fun j => |G.N i j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, |G.N i j| := Finset.single_le_sum (f := fun i => ∑ j, |G.N i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨y, hy, hyx, hyb⟩ := restore_repair G hl hlu huB hgap.1 hgap.2.1 hNL hε hx hv hv' huse hpay
  refine ⟨y, hy, hyx, hyb.trans ?_⟩
  have hL : 0 ≤ ∑ i, ∑ j, |G.N i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hA : 0 ≤ 1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι := by
    have : 0 ≤ (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι :=
      mul_nonneg (mul_nonneg (by linarith) hL) (Nat.cast_nonneg _)
    linarith
  have hX : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hKm : 0 ≤ K / m := div_nonneg hK hm.le
  have key : (1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * G.Q * ε ≤
      (1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * K / m * G.Q *
        maxGap S (fun l u => u - l) ^ 2 * ∑ i, x i := by
    calc (1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * G.Q * ε
        = ((1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * (K / m) * G.Q * ∑ i, x i) *
            (u - l) ^ 2 := by simp only [ε]; ring
      _ ≤ ((1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * (K / m) * G.Q * ∑ i, x i) *
            maxGap S (fun l u => u - l) ^ 2 :=
          mul_le_mul_of_nonneg_left hΔ2 (by positivity)
      _ = _ := by ring
  linarith

/-! ### Theorem 16 -/

theorem restore : Statements.Restore := by
  intro ι κ _ _ N E B hB
  refine ⟨restore_critical_finite N E B, ?_⟩
  classical
  choose g Q hg hgQ hQ using fun ρ : Rst.Idx ι κ => exists_primitive' (polyMinor N E ρ)
  obtain ⟨m, hm, hmQ⟩ := exists_lower (polyMinor N E) Q hQ B
  obtain ⟨K, hK, hKf⟩ := restore_uniform_chord (chordFam N E Q) (chordFam_contDiff N E Q) B
  refine ⟨(1 + (1 + B) * (∑ i, ∑ j, |N i j|) * Fintype.card ι) * K / m, ?_⟩
  intro G hN hE S hS hKS
  subst hN hE
  have h := restore_loss_of_replace G (B := B) (S := S)
    (δ := (1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι) * K / m * G.Q *
      maxGap S (fun l u => u - l) ^ 2) ?_ ?_
  · calc G.loss B S ≤ _ := h
      _ = _ := by ring
  · have hL : 0 ≤ ∑ i, ∑ j, |G.N i j| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hQ0 : 0 ≤ G.Q := Finset.sum_nonneg fun j _ => (G.q_pos j).le
    have : 0 ≤ (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι :=
      mul_nonneg (mul_nonneg (by linarith) hL) (Nat.cast_nonneg _)
    have : 0 ≤ 1 + (1 + B) * (∑ i, ∑ j, |G.N i j|) * Fintype.card ι := by linarith
    positivity
  · intro b hb0 hbB hbS x hx
    exact restore_step G hS hKS Q g hg hgQ hm hmQ hK (fun a l b u => hKf a l b u) hb0 hbB hbS hx

end

end BetSizing
