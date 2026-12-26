import Mathlib

/-!
# Theorem 16, step "Rays": conic decomposition into kernel vectors of submatrices

Pure linear algebra at a fixed size `b`. For a real matrix `A` (later `D(b)`) and a sign pattern `σ`, every `x ≥ 0`
with `σ_j (A x)_j ≥ 0` is a non-negative combination of vectors of the form `± push F (cofVec (A_{R,F}))`, where
`A_{R,F}` is a `k × (k+1)` submatrix and `cofVec` is its vector of signed maximal minors. Each such vector lies in the
same cone. This replaces the extreme rays of the paper: the proof reduces the number of non-tight constraints, and
an extreme vector is identified with a minor vector through a largest non-vanishing minor.
-/

namespace BetSizing.Rst

open Matrix
open scoped BigOperators

noncomputable section

/-! ### Signed maximal minors -/

/-- The signed maximal minors of a `k × (k+1)` matrix; they span its kernel when it has full rank. -/
def cofVec {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin (k + 1)) R) : Fin (k + 1) → R :=
  fun a => (-1) ^ (a : ℕ) * (A.submatrix id a.succAbove).det

theorem cofVec_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k : ℕ}
    (A : Matrix (Fin k) (Fin (k + 1)) R) (a : Fin (k + 1)) :
    cofVec (A.map f) a = f (cofVec A a) := by
  simp only [cofVec, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

/-- Laplace expansion along a new first row `w`. -/
theorem det_vecCons {R : Type*} [CommRing R] {k : ℕ} (w : Fin (k + 1) → R)
    (A : Matrix (Fin k) (Fin (k + 1)) R) :
    (Matrix.of (vecCons w A)).det = ∑ a, w a * cofVec A a := by
  rw [det_succ_row_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (Matrix.of (vecCons w A)).submatrix Fin.succ a.succAbove = A.submatrix id a.succAbove := by
    ext t c
    rfl
  rw [h]
  show (-1) ^ (a : ℕ) * vecCons w A 0 a * _ = _
  rw [show vecCons w A 0 = w from rfl]
  simp only [cofVec]
  ring

/-- The kernel of a `k × (k+1)` matrix is spanned by `cofVec` (Cramer's rule): `(w·c) z = (w·z) c`. -/
theorem cofVec_kernel {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin (k + 1)) R)
    {z : Fin (k + 1) → R} (hz : A *ᵥ z = 0) (w : Fin (k + 1) → R) :
    (∑ a, w a * cofVec A a) • z = (∑ a, w a * z a) • cofVec A := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of (vecCons w A)
  have hMz : M *ᵥ z = vecCons (∑ a, w a * z a) 0 := by
    ext i
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [M, mulVec, dotProduct]
    · have := congrFun hz t
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      show ∑ i, vecCons w A t.succ i * z i = vecCons (∑ a, w a * z a) 0 t.succ
      rw [show vecCons w A t.succ = A t from rfl, show vecCons (∑ a, w a * z a) 0 t.succ = 0 from rfl, this]
  have hadj := congrArg (fun N => N *ᵥ z) (adjugate_mul M)
  rw [← mulVec_mulVec, hMz, smul_mulVec, one_mulVec] at hadj
  rw [← det_vecCons]
  rw [← hadj]
  ext b
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, cons_val_zero, cons_val_succ, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, zero_add, Fin.succAbove_zero, cofVec]
  have h : M.submatrix Fin.succ b.succAbove = A.submatrix id b.succAbove := by
    ext t c
    rfl
  rw [h]
  ring

/-! ### Pushing a vector on positions to the hands -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- Put `v a` on hand `f a`. -/
def push {n : ℕ} (f : Fin n → ι) (v : Fin n → ℝ) : ι → ℝ := fun i => ∑ a, if f a = i then v a else 0

theorem push_mulVec {n : ℕ} (A : Matrix κ ι ℝ) (f : Fin n → ι) (v : Fin n → ℝ) (j : κ) :
    (A *ᵥ push f v) j = ∑ a, A j (f a) * v a := by
  classical
  simp only [mulVec, dotProduct, push, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_ite]

theorem sum_push {n : ℕ} (f : Fin n → ι) (v : Fin n → ℝ) : ∑ i, push f v i = ∑ a, v a := by
  classical
  simp only [push]
  rw [Finset.sum_comm]
  simp

theorem push_apply_of_injective {n : ℕ} {f : Fin n → ι} (hf : Function.Injective f) (v : Fin n → ℝ)
    (a : Fin n) : push f v (f a) = v a := by
  classical
  simp only [push]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hf.ne hb]
  · simp

theorem push_apply_of_not_mem {n : ℕ} {f : Fin n → ι} (v : Fin n → ℝ) {i : ι} (hi : ∀ a, f a ≠ i) :
    push f v i = 0 := by
  classical
  simp [push, hi]

theorem push_smul {n : ℕ} (f : Fin n → ι) (c : ℝ) (v : Fin n → ℝ) : push f (c • v) = c • push f v := by
  classical
  ext i
  simp [push, Finset.mul_sum, mul_ite]

theorem push_nonneg {n : ℕ} (f : Fin n → ι) {v : Fin n → ℝ} (hv : ∀ a, 0 ≤ v a) (i : ι) : 0 ≤ push f v i := by
  classical
  exact Finset.sum_nonneg fun a _ => by split <;> simp [hv a]

/-- A vector supported on the range of an injective `f` is pushed from its restriction. -/
theorem push_comp {n : ℕ} {f : Fin n → ι} (hf : Function.Injective f) {x : ι → ℝ}
    (hx : ∀ i, x i ≠ 0 → ∃ a, f a = i) : push f (x ∘ f) = x := by
  ext i
  by_cases h : ∃ a, f a = i
  · obtain ⟨a, rfl⟩ := h
    exact push_apply_of_injective hf _ a
  · push_neg at h
    rw [push_apply_of_not_mem _ h]
    by_contra hne
    obtain ⟨a, ha⟩ := hx i (Ne.symm hne)
    exact h a ha

/-! ### Cones and the generated cone -/

/-- `1` or `-1`. -/
def sgn (e : Bool) : ℝ := if e then 1 else -1

theorem sgn_ne_zero (e : Bool) : sgn e ≠ 0 := by cases e <;> simp [sgn]

/-- Index of a candidate ray: `k`, `k` rows and `k+1` columns. -/
abbrev Idx (ι κ : Type*) [Fintype ι] := Σ k : Fin (Fintype.card ι), (Fin k → κ) × (Fin (k + 1) → ι)

/-- The minor vector of the candidate `ρ`. -/
def minorVec (A : Matrix κ ι ℝ) (ρ : Idx ι κ) : Fin (ρ.1 + 1) → ℝ := cofVec (A.submatrix ρ.2.1 ρ.2.2)

/-- The cone of weights on which `A x` has the signs `σ`. -/
def cone (A : Matrix κ ι ℝ) (σ : κ → Bool) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ j, 0 ≤ sgn (σ j) * (A *ᵥ x) j}

/-- What a used candidate must satisfy. -/
def Usable (A : Matrix κ ι ℝ) (σ : κ → Bool) (W : ∀ ρ : Idx ι κ, Fin (ρ.1 + 1) → ℝ) (ρ : Idx ι κ) (e : Bool) :
    Prop :=
  minorVec A ρ ≠ 0 ∧ (∀ t, 0 ≤ sgn e * W ρ t) ∧ ∀ j, 0 ≤ sgn (σ j) * (A *ᵥ push ρ.2.2 (sgn e • W ρ)) j

/-- `x` is a non-negative combination of usable candidates. -/
def InGen (A : Matrix κ ι ℝ) (σ : κ → Bool) (W : ∀ ρ : Idx ι κ, Fin (ρ.1 + 1) → ℝ) (x : ι → ℝ) : Prop :=
  ∃ c : Idx ι κ × Bool → ℝ, (∀ ρe, 0 ≤ c ρe) ∧ (∀ ρ e, c (ρ, e) ≠ 0 → Usable A σ W ρ e) ∧
    x = ∑ ρe, c ρe • push ρe.1.2.2 (sgn ρe.2 • W ρe.1)

variable {A : Matrix κ ι ℝ} {σ : κ → Bool} {W : ∀ ρ : Idx ι κ, Fin (ρ.1 + 1) → ℝ}

theorem inGen_add {x y : ι → ℝ} (hx : InGen A σ W x) (hy : InGen A σ W y) : InGen A σ W (x + y) := by
  obtain ⟨c, hc, hcu, rfl⟩ := hx
  obtain ⟨d, hd, hdu, rfl⟩ := hy
  refine ⟨c + d, fun ρe => add_nonneg (hc ρe) (hd ρe), fun ρ e h => ?_, ?_⟩
  · by_cases h1 : c (ρ, e) = 0
    · exact hdu ρ e (by simpa [h1] using h)
    · exact hcu ρ e h1
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρe _ => by simp [add_smul]

theorem inGen_smul {x : ι → ℝ} (hx : InGen A σ W x) {t : ℝ} (ht : 0 ≤ t) : InGen A σ W (t • x) := by
  obtain ⟨c, hc, hcu, rfl⟩ := hx
  refine ⟨t • c, fun ρe => mul_nonneg ht (hc ρe), fun ρ e h => hcu ρ e ?_, ?_⟩
  · intro h0
    simp [h0] at h
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun ρe _ => by simp [smul_smul]

theorem inGen_zero : InGen A σ W 0 := ⟨0, fun _ => le_rfl, fun _ _ h => (h rfl).elim, by simp⟩

/-! ### Moving along a direction until a constraint becomes tight -/

theorem hit {C : Type*} [Fintype C] (α β : C → ℝ) (hα : ∀ c, 0 ≤ α c) (hc : ∀ c, α c = 0 → β c = 0)
    (hneg : ∃ c, β c < 0) :
    ∃ t, 0 < t ∧ (∀ c, 0 ≤ α c + t * β c) ∧ ∃ c, α c ≠ 0 ∧ α c + t * β c = 0 := by
  classical
  let S := Finset.univ.filter fun c => β c < 0
  obtain ⟨c₀, hc₀⟩ := hneg
  have hS : S.Nonempty := ⟨c₀, by simp [S, hc₀]⟩
  obtain ⟨c, hcS, hmin⟩ := S.exists_min_image (fun c => α c / -β c) hS
  have hβ : β c < 0 := (Finset.mem_filter.mp hcS).2
  have hαc : α c ≠ 0 := fun h => hβ.ne (hc c h)
  have hαpos : 0 < α c := lt_of_le_of_ne (hα c) (Ne.symm hαc)
  refine ⟨α c / -β c, div_pos hαpos (neg_pos.mpr hβ), fun d => ?_, c, hαc, ?_⟩
  · by_cases hd : β d < 0
    · have h := hmin d (by simp [S, hd])
      have h2 := (le_div_iff₀ (neg_pos.mpr hd)).mp h
      nlinarith
    · push_neg at hd
      exact add_nonneg (hα d) (mul_nonneg (div_pos hαpos (neg_pos.mpr hβ)).le hd)
  · have hb : β c ≠ 0 := hβ.ne
    field_simp
    ring

/-! ### The decomposition -/

/-- The constraint values: the weights, and the signed rows. -/
def cval (A : Matrix κ ι ℝ) (σ : κ → Bool) (x : ι → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim x fun j => sgn (σ j) * (A *ᵥ x) j

theorem cval_add_smul (x z : ι → ℝ) (t : ℝ) (c : ι ⊕ κ) :
    cval A σ (x + t • z) c = cval A σ x c + t * cval A σ z c := by
  cases c with
  | inl i => simp [cval]
  | inr j => simp [cval, mulVec_add, mulVec_smul]; ring

theorem mem_cone_iff {x : ι → ℝ} : x ∈ cone A σ ↔ ∀ c, 0 ≤ cval A σ x c := by
  constructor
  · rintro ⟨h1, h2⟩ (i | j)
    · exact h1 i
    · exact h2 j
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩

/-- The number of non-tight constraints. -/
def nonTight (A : Matrix κ ι ℝ) (σ : κ → Bool) (x : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c => cval A σ x c ≠ 0).card

/-- Fewer non-tight constraints. -/
theorem nonTight_lt {x y : ι → ℝ} (hsub : ∀ c, cval A σ x c = 0 → cval A σ y c = 0) (c₀ : ι ⊕ κ)
    (h1 : cval A σ x c₀ ≠ 0) (h2 : cval A σ y c₀ = 0) : nonTight A σ y < nonTight A σ x := by
  unfold nonTight
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c₀, by simp [h1], by simp [h2]⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact fun h => hc (hsub c h)

/-- A single minor vector proportional to `x`. -/
theorem inGen_of_ray
    (hW : ∀ ρ, minorVec A ρ ≠ 0 → ∃ γ : ℝ, γ ≠ 0 ∧ minorVec A ρ = γ • W ρ)
    {x : ι → ℝ} (hx : x ∈ cone A σ) (ρ : Idx ι κ) (hρ : minorVec A ρ ≠ 0) {lam : ℝ} (hlam : lam ≠ 0)
    (hx' : ∀ t, 0 ≤ lam * minorVec A ρ t) (hxe : x = push ρ.2.2 (lam • minorVec A ρ)) : InGen A σ W x := by
  classical
  obtain ⟨γ, hγ, hWe⟩ := hW ρ hρ
  let μ := lam * γ
  have hμ : μ ≠ 0 := mul_ne_zero hlam hγ
  let e : Bool := decide (0 < μ)
  have hsg : |μ| * sgn e = μ := by
    by_cases h : 0 < μ
    · simp [e, h, sgn, abs_of_pos h]
    · have h' : μ < 0 := lt_of_le_of_ne (not_lt.mp h) hμ
      simp [e, h, sgn, abs_of_neg h']
  have habs : 0 < |μ| := abs_pos.mpr hμ
  have hvec : |μ| • (sgn e • W ρ) = lam • minorVec A ρ := by
    rw [smul_smul, hsg, hWe, smul_smul]
  refine ⟨fun ρe => if ρe = (ρ, e) then |μ| else 0, fun ρe => by dsimp only; split <;> simp [habs.le], ?_, ?_⟩
  · intro ρ' e' h
    have hh : (ρ', e') = (ρ, e) := by by_contra hne; simp [hne] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    refine ⟨hρ, fun t => ?_, fun j => ?_⟩
    · have h1 := hx' t
      have h2 : |μ| * (sgn e * W ρ' t) = lam * minorVec A ρ' t := by
        have := congrFun hvec t
        simpa [smul_eq_mul, mul_assoc] using this
      rw [← h2] at h1
      exact nonneg_of_mul_nonneg_right (by linarith) habs
    · have h1 := hx.2 j
      rw [hxe, ← hvec, push_smul, mulVec_smul] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have : |μ| * (sgn (σ j) * (A *ᵥ push ρ'.2.2 (sgn e • W ρ')) j) ≥ 0 := by linarith
      exact nonneg_of_mul_nonneg_right (by linarith) habs
  · rw [Finset.sum_eq_single (ρ, e)]
    · dsimp only
      rw [if_pos rfl, ← push_smul, hvec, hxe]
    · intro b _ hb
      simp [hb]
    · simp

/-- The bordered vector of a non-vanishing `r × r` minor: it is killed by every tight row when no `(r+1)`-minor
inside the tight rows and the support survives. -/
theorem border {I : Finset ι} {T : Finset κ} {r : ℕ} (R : Fin r → κ) (C : Fin r → ι)
    (hR : ∀ a, R a ∈ T) (hC : ∀ a, C a ∈ I)
    (hmax : ¬ ∃ (R' : Fin (r + 1) → κ) (C' : Fin (r + 1) → ι), (∀ a, R' a ∈ T) ∧ (∀ a, C' a ∈ I) ∧
      (A.submatrix R' C').det ≠ 0)
    {c' : ι} (hc'I : c' ∈ I) (hc' : ∀ a, C a ≠ c') :
    let z := push (vecCons c' C) (cofVec (A.submatrix R (vecCons c' C)))
    (∀ j ∈ T, (A *ᵥ z) j = 0) ∧ z c' = (A.submatrix R C).det ∧
      (∀ i, z i ≠ 0 → i = c' ∨ ∃ a, C a = i) ∧ (∀ i, z i ≠ 0 → i ∈ I) := by
  intro z
  have hsupp : ∀ i, z i ≠ 0 → i = c' ∨ ∃ a, C a = i := by
    intro i hi
    by_contra h
    push_neg at h
    apply hi
    apply push_apply_of_not_mem
    intro a
    refine Fin.cases ?_ (fun t => ?_) a
    · simpa using (Ne.symm h.1)
    · simpa using h.2 t
  refine ⟨fun j hj => ?_, ?_, hsupp, fun i hi => ?_⟩
  · rw [push_mulVec]
    have hd := det_vecCons (fun a => A j (vecCons c' C a)) (A.submatrix R (vecCons c' C))
    have hM : Matrix.of (vecCons (fun a => A j (vecCons c' C a)) (A.submatrix R (vecCons c' C))) =
        A.submatrix (vecCons j R) (vecCons c' C) := by
      ext s t
      exact Fin.cases rfl (fun u => rfl) s
    rw [hM] at hd
    rw [← hd]
    by_contra hne
    apply hmax
    refine ⟨vecCons j R, vecCons c' C, fun a => ?_, fun a => ?_, hne⟩
    · refine Fin.cases ?_ (fun t => ?_) a <;> simp [hj, hR]
    · refine Fin.cases ?_ (fun t => ?_) a <;> simp [hc'I, hC]
  · simp only [z, push]
    rw [Finset.sum_eq_single 0]
    · simp only [cons_val_zero, if_true, cofVec, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      congr 1
    · intro b _ hb
      obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hb
      simp [hc' t]
    · simp
  · rcases hsupp i hi with rfl | ⟨a, rfl⟩
    · exact hc'I
    · exact hC a

theorem det_ne_zero_injective {r : ℕ} {R : Fin r → κ} {C : Fin r → ι} (h : (A.submatrix R C).det ≠ 0) :
    Function.Injective C := by
  intro a b hab
  by_contra hne
  exact h (det_zero_of_column_eq hne fun t => by simp [hab])

/-- The decomposition, by induction on the number of non-tight constraints. -/
theorem inGen_of_mem_cone
    (hW : ∀ ρ, minorVec A ρ ≠ 0 → ∃ γ : ℝ, γ ≠ 0 ∧ minorVec A ρ = γ • W ρ) :
    ∀ n, ∀ x, x ∈ cone A σ → nonTight A σ x = n → InGen A σ W x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  by_cases hx0 : x = 0
  · rw [hx0]; exact inGen_zero
  let I := Finset.univ.filter fun i => x i ≠ 0
  let T := Finset.univ.filter fun j => (A *ᵥ x) j = 0
  have hI : I.Nonempty := by
    by_contra h
    apply hx0
    ext i
    by_contra hi
    exact h ⟨i, by simpa [I] using hi⟩
  let P : ℕ → Prop := fun r => ∃ (R : Fin r → κ) (C : Fin r → ι), (∀ a, R a ∈ T) ∧ (∀ a, C a ∈ I) ∧
    (A.submatrix R C).det ≠ 0
  -- a non-vanishing minor inside the tight rows and the support has size below `|I|`
  have hlt : ∀ r, P r → r < I.card := by
    rintro r ⟨R, C, hR, hC, hdet⟩
    have hinj := det_ne_zero_injective hdet
    have hle : r ≤ I.card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ) C (fun a _ => hC a) hinj.injOn
      simpa using this
    refine lt_of_le_of_ne hle fun hr => ?_
    -- then `C` enumerates the support and the minor kills `x ∘ C ≠ 0`
    have himg : Finset.univ.image C = I := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        exact hC a
      · rw [Finset.card_image_of_injective _ hinj]
        simp [hr]
    have hcomp : push C (x ∘ C) = x := by
      apply push_comp hinj
      intro i hi
      have : i ∈ Finset.univ.image C := himg ▸ (by simp [I, hi])
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp this
      exact ⟨a, ha⟩
    have hker : A.submatrix R C *ᵥ (x ∘ C) = 0 := by
      ext t
      have h1 := push_mulVec A C (x ∘ C) (R t)
      rw [hcomp] at h1
      have h2 : (A *ᵥ x) (R t) = 0 := (Finset.mem_filter.mp (hR t)).2
      simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [← h1, h2]
    have h0 := eq_zero_of_mulVec_eq_zero hdet hker
    obtain ⟨i, hi⟩ := hI
    have : i ∈ Finset.univ.image C := himg ▸ hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp this
    exact (Finset.mem_filter.mp hi).2 (congrFun h0 a)
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩
  let r := Nat.findGreatest P I.card
  have hPr : P r := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hrlt : r < I.card := hlt r hPr
  have hmax : ¬ P (r + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hrlt
  obtain ⟨R, C, hR, hC, hdet⟩ := hPr
  have hinj := det_ne_zero_injective hdet
  let I' := I \ Finset.univ.image C
  have hI'card : I.card - r ≤ I'.card := by
    have := Finset.le_card_sdiff (Finset.univ.image C) I
    rw [Finset.card_image_of_injective _ hinj] at this
    simpa using this
  have hmemI' : ∀ c ∈ I', c ∈ I ∧ ∀ a, C a ≠ c := by
    intro c hc
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
    exact ⟨h1, fun a ha => h2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)⟩
  have hxsupp : ∀ i, x i ≠ 0 → i ∈ I := fun i hi => by simp [I, hi]
  by_cases hbase : r + 1 = I.card
  · -- Rays: `x` is proportional to the minor vector of `(R, c' :: C)`.
    obtain ⟨c', hc'⟩ : I'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hc'I, hc'C⟩ := hmemI' c' hc'
    let F : Fin (r + 1) → ι := vecCons c' C
    have hFinj : Function.Injective F := by
      intro a b hab
      refine Fin.cases (Fin.cases (fun _ => rfl) (fun t h => ?_) b) (fun s => Fin.cases (fun h => ?_)
        (fun t h => ?_) b) a hab
      · exact (hc'C t (by simpa [F] using h.symm)).elim
      · exact (hc'C s (by simpa [F] using h)).elim
      · simp only [F, cons_val_succ] at h
        rw [hinj h]
    have himg : Finset.univ.image F = I := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        refine Fin.cases ?_ (fun t => ?_) a
        · simpa [F] using hc'I
        · simpa [F] using hC t
      · rw [Finset.card_image_of_injective _ hFinj]
        simp [hbase]
    have hcomp : push F (x ∘ F) = x := by
      apply push_comp hFinj
      intro i hi
      have : i ∈ Finset.univ.image F := himg ▸ hxsupp i hi
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp this
      exact ⟨a, ha⟩
    have hker : A.submatrix R F *ᵥ (x ∘ F) = 0 := by
      ext t
      have h1 := push_mulVec A F (x ∘ F) (R t)
      rw [hcomp] at h1
      have h2 : (A *ᵥ x) (R t) = 0 := (Finset.mem_filter.mp (hR t)).2
      simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [← h1, h2]
    have hcof0 : cofVec (A.submatrix R F) 0 = (A.submatrix R C).det := by
      simp only [cofVec, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      rfl
    have hline := cofVec_kernel (A.submatrix R F) hker (Pi.single 0 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hline
    rw [hcof0] at hline
    have hxc' : x c' ≠ 0 := (Finset.mem_filter.mp hc'I).2
    let lam := x c' / (A.submatrix R C).det
    have hlam : lam ≠ 0 := div_ne_zero hxc' hdet
    have hx'eq : x ∘ F = lam • cofVec (A.submatrix R F) := by
      ext t
      have := congrFun hline t
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
      have hF0 : F 0 = c' := rfl
      rw [hF0] at this
      show x (F t) = x c' / (A.submatrix R C).det * cofVec (A.submatrix R F) t
      rw [div_mul_eq_mul_div, eq_div_iff hdet]
      linarith
    have hcard : r < Fintype.card ι := by
      have := Finset.card_le_univ I
      omega
    let ρ : Idx ι κ := ⟨⟨r, hcard⟩, R, F⟩
    have hρ : minorVec A ρ ≠ 0 := by
      intro h
      have := congrFun h 0
      exact hdet (hcof0 ▸ this)
    refine inGen_of_ray hW hx ρ hρ hlam (fun t => ?_) ?_
    · have := congrFun hx'eq t
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this
      change 0 ≤ lam * cofVec (A.submatrix R F) t
      rw [← this]
      exact hx.1 _
    · change x = push F (lam • cofVec (A.submatrix R F))
      rw [← hx'eq, hcomp]
  · -- Interpolation step of the induction: move along a kernel direction of sum zero.
    have hlt2 : 1 < I'.card := by omega
    obtain ⟨c', hc', c'', hc'', hne⟩ := Finset.one_lt_card.mp hlt2
    obtain ⟨hc'I, hc'C⟩ := hmemI' c' hc'
    obtain ⟨hc''I, hc''C⟩ := hmemI' c'' hc''
    obtain ⟨h1T, h1c, h1s, h1I⟩ := border (A := A) R C hR hC hmax hc'I hc'C
    obtain ⟨h2T, h2c, h2s, h2I⟩ := border (A := A) R C hR hC hmax hc''I hc''C
    set z1 := push (vecCons c' C) (cofVec (A.submatrix R (vecCons c' C)))
    set z2 := push (vecCons c'' C) (cofVec (A.submatrix R (vecCons c'' C)))
    have h1c'' : z1 c'' = 0 := by
      by_contra h
      rcases h1s c'' h with h | ⟨a, ha⟩
      · exact hne h.symm
      · exact hc''C a ha
    have h2c' : z2 c' = 0 := by
      by_contra h
      rcases h2s c' h with h | ⟨a, ha⟩
      · exact hne h
      · exact hc'C a ha
    let S1 := ∑ i, z1 i
    let S2 := ∑ i, z2 i
    let z : ι → ℝ := if S2 = 0 then z2 else S2 • z1 - S1 • z2
    have hzT : ∀ j ∈ T, (A *ᵥ z) j = 0 := by
      intro j hj
      by_cases hS : S2 = 0
      · simp only [z, hS, if_true]; exact h2T j hj
      · simp only [z, hS, if_false, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          h1T j hj, h2T j hj, mul_zero, sub_zero]
    have hzsum : ∑ i, z i = 0 := by
      by_cases hS : S2 = 0
      · simp only [z, hS, if_true]; exact hS
      · simp only [z, hS, if_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        change S2 * S1 - S1 * S2 = 0
        ring
    have hzne : z ≠ 0 := by
      intro h
      by_cases hS : S2 = 0
      · have := congrFun h c''
        simp only [z, hS, if_true, Pi.zero_apply] at this
        exact hdet (h2c ▸ this)
      · have := congrFun h c'
        simp only [z, hS, if_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1c, h2c',
          mul_zero, sub_zero] at this
        exact mul_ne_zero hS hdet this
    have hzI : ∀ i, z i ≠ 0 → i ∈ I := by
      intro i hi
      by_cases hS : S2 = 0
      · simp only [z, hS, if_true] at hi; exact h2I i hi
      · simp only [z, hS, if_false, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
        by_contra hiI
        have e1 : z1 i = 0 := by by_contra h; exact hiI (h1I i h)
        have e2 : z2 i = 0 := by by_contra h; exact hiI (h2I i h)
        simp [e1, e2] at hi
    have hα := mem_cone_iff.mp hx
    have hcompat : ∀ (w : ι → ℝ), (∀ i, w i ≠ 0 → i ∈ I) → (∀ j ∈ T, (A *ᵥ w) j = 0) →
        ∀ c, cval A σ x c = 0 → cval A σ w c = 0 := by
      intro w hwI hwT c hc
      cases c with
      | inl i =>
        by_contra h
        exact (Finset.mem_filter.mp (hwI i h)).2 hc
      | inr j =>
        have hj : (A *ᵥ x) j = 0 := by
          simpa [cval, sgn_ne_zero] using hc
        simp [cval, hwT j (by simp [T, hj])]
    have hneg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → ∃ c, cval A σ w c < 0 := by
      intro w hw hsum
      by_contra h
      push_neg at h
      apply hw
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h (Sum.inl i))).mp hsum i (Finset.mem_univ _)
      simpa [cval] using this
    have hzI' : ∀ i, (-z) i ≠ 0 → i ∈ I := fun i hi => hzI i (by simpa using hi)
    have hzT' : ∀ j ∈ T, (A *ᵥ -z) j = 0 := fun j hj => by simp [mulVec_neg, hzT j hj]
    obtain ⟨t1, ht1, hpos1, c1, hc1, hc1'⟩ := hit (cval A σ x) (cval A σ z) hα (hcompat z hzI hzT)
      (hneg z hzne hzsum)
    obtain ⟨t2, ht2, hpos2, c2, hc2, hc2'⟩ := hit (cval A σ x) (cval A σ (-z)) hα (hcompat (-z) hzI' hzT')
      (hneg (-z) (neg_ne_zero.mpr hzne) (by simp [hzsum]))
    have hmem1 : x + t1 • z ∈ cone A σ := mem_cone_iff.mpr fun c => by rw [cval_add_smul]; exact hpos1 c
    have hmem2 : x + t2 • (-z) ∈ cone A σ := mem_cone_iff.mpr fun c => by rw [cval_add_smul]; exact hpos2 c
    have hlt1 : nonTight A σ (x + t1 • z) < n := hn ▸ nonTight_lt
      (fun c hc => by rw [cval_add_smul, hc, hcompat z hzI hzT c hc]; ring) c1 hc1 (by rw [cval_add_smul]; exact hc1')
    have hlt2 : nonTight A σ (x + t2 • (-z)) < n := hn ▸ nonTight_lt
      (fun c hc => by rw [cval_add_smul, hc, hcompat (-z) hzI' hzT' c hc]; ring) c2 hc2
      (by rw [cval_add_smul]; exact hc2')
    have hsplit : x = (t2 / (t1 + t2)) • (x + t1 • z) + (t1 / (t1 + t2)) • (x + t2 • (-z)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      field_simp
      ring
    rw [hsplit]
    exact inGen_add (inGen_smul (ih _ hlt1 _ hmem1 rfl) (by positivity))
      (inGen_smul (ih _ hlt2 _ hmem2 rfl) (by positivity))

end

end BetSizing.Rst
