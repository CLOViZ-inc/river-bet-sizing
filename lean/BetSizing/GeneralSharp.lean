import BetSizing.General

/-! # Theorem 2 with the two classes of games in which the bound is already sharp

`frame` treats all window games at once: the trap is OOP hand `0`, every other OOP hand has the same weight, and every
IP hand meets `T` of them and loses to `k` of them. The two classes differ only in how the windows are laid out:
`cyclic_loss` closes them to a cycle (`N ≡ 1`), `ranked_loss` puts them on a line (`N ∈ {0,1}`, common ranking). -/

namespace BetSizing

open scoped BigOperators
noncomputable section

/-- A window game with a trap loses at least `genError l u b`, up to the end effects `err`. -/
private theorem frame {B l u b err : ℝ} {S : Finset ℝ} (hS : Menu B S)
    (hg : IsGap S l u) (hlb : l < b) (hbu : b < u) {H m T k : ℕ} (hH : 0 < H) (hT : 0 < T)
    (hr : (k : ℝ) / T = b / (1 + 2 * b)) (N E : Fin H → Fin m → ℝ)
    (hE0 : ∀ i j, 0 ≤ E i j) (hEN : ∀ i j, E i j ≤ N i j)
    (hNrow : ∀ i, ∑ j, N i j = T) (hErow : ∀ i, ∑ j, E i j = k) (herr : 0 ≤ err)
    (hends : T * (1 - err) ≤ ∑ j, min (∑ i, N i j * (1 / (H : ℝ)))
      ((1 + b) * ∑ i, N i j * (1 / (H : ℝ)) - (1 + 2 * b) * ∑ i, E i j * (1 / (H : ℝ)))) :
    ∃ G : River (Fin H) (Fin (m + 1)), (∀ i, G.N i 0 = 1 ∧ G.E i 0 = 1) ∧
      (∀ i j, G.N i (Fin.succ j) = N i j ∧ G.E i (Fin.succ j) = E i j) ∧
      genError l u b - err ≤ G.loss B S := by
  classical
  have hl := hg.nonneg hS
  have hb : 0 < b := by linarith
  have hD := genDen_pos hl hlb hbu
  let a := (b-l) / genDen l u b
  let e := b / (1+2*b)
  have ha : 0 < a := div_pos (by linarith) hD
  have hna : 0 < 1-a := by
    dsimp [a]
    rw [sub_pos, div_lt_one hD]
    unfold genDen
    nlinarith only [mul_pos (show 0 < u-l by linarith) (show 0 < 1+2*b by linarith)]
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  let c := (1-a)/T
  have hc : 0 < c := div_pos hna hT'
  have hcT : c * T = 1-a := div_mul_cancel₀ _ hT'.ne'
  have hck : c * k = (1-a)*e := by
    change (1-a)/T*k = _
    rw [div_mul_eq_mul_div, mul_div_assoc, hr]
  have hp : (∑ _ : Fin H, (1 : ℝ)/H) = 1 := by
    simp [nsmul_eq_mul, hH'.ne']
  let N' (i : Fin H) : Fin (m+1) → ℝ := Fin.cons (α := fun _ => ℝ) 1 (N i)
  let E' (i : Fin H) : Fin (m+1) → ℝ := Fin.cons (α := fun _ => ℝ) 1 (E i)
  let q : Fin (m+1) → ℝ := Fin.cons (α := fun _ => ℝ) a (fun _ => c)
  have hrow (i : Fin H) : ∑ j, q j * N' i j = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [q, N', Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hNrow, hcT]
    ring
  have hm1 : ∑ i : Fin H, ∑ j, 1/(H : ℝ) * q j * N' i j = 1 := by
    simp only [mul_assoc, ← Finset.mul_sum _ _ (1/(H : ℝ)), hrow, mul_one]
    exact hp
  let G : River (Fin H) (Fin (m+1)) :=
    { p := fun _ => 1/H
      q := q
      N := N'
      E := E'
      p_pos := fun _ => by positivity
      q_pos := fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [q, ha, hc]
      E_nonneg := fun i j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [E', hE0]
      E_le := fun i j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [E', N', hEN]
      mass_pos := by rw [hm1]; exact one_pos }
  have hmass : G.mass = 1 := hm1
  have hn0 (x : Fin H → ℝ) : G.n x 0 = ∑ i, x i := by simp [River.n, G, N']
  have he0 (x : Fin H → ℝ) : G.e x 0 = ∑ i, x i := by simp [River.e, G, E']
  have hnj (x : Fin H → ℝ) (j : Fin m) : G.n x j.succ = ∑ i, N i j * x i := by simp [River.n, G, N']
  have hej (x : Fin H → ℝ) (j : Fin m) : G.e x j.succ = ∑ i, E i j * x i := by simp [River.e, G, E']
  have hnsum (x : Fin H → ℝ) : ∑ j : Fin m, G.n x j.succ = T * ∑ i, x i := by
    simp only [hnj]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hNrow, ← Finset.mul_sum]
  have hesum (x : Fin H → ℝ) : ∑ j : Fin m, G.e x j.succ = k * ∑ i, x i := by
    simp only [hej]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hErow, ← Finset.mul_sum]
  have hbet (s : ℝ) (x : Fin H → ℝ) : G.bet s x =
      a * min (∑ i, x i) (-s * ∑ i, x i) +
        c * ∑ j : Fin m, min (G.n x j.succ) ((1+s)*G.n x j.succ - (1+2*s)*G.e x j.succ) := by
    unfold River.bet
    rw [Fin.sum_univ_succ, hn0, he0, Finset.mul_sum _ _ c,
      show (1+s)*(∑ i, x i) - (1+2*s)*(∑ i, x i) = -s * ∑ i, x i by ring]
    rfl
  have htotal : (1-a)-a*b-err ≤ G.bet b G.p := by
    rw [hbet, show (∑ i, G.p i) = 1 from hp, mul_one, min_eq_right (by linarith : -b ≤ 1)]
    simp only [hnj, hej]
    have h1 := mul_le_mul_of_nonneg_left hends hc.le
    have h2 : c * (T * (1-err)) = (1-a)*(1-err) := by rw [← mul_assoc, hcT]
    have h3 := mul_nonneg ha.le herr
    rw [h2] at h1
    refine le_trans ?_ (add_le_add_right h1 _)
    linarith only [h3]
  have hvalAll : (1-a)-a*b-err ≤ G.valueAll B := by
    let x (s : ℝ) := if s = b then G.p else fun _ => 0
    have hplan : x ∈ G.plans {b} := by
      refine ⟨fun s i => ?_,fun i => ?_⟩
      · by_cases h : s = b <;> simp [x,h,(G.p_pos i).le]
      · simp [x,Finset.sum_insert,hb.ne]
    have hx := G.le_value hplan
    have hh := G.value_le_valueAll (S := {b}) (B := B) (by
      intro s hs
      have hu := (hS.2 u (hg.mem_right hS)).2
      simp only [Finset.mem_singleton] at hs
      subst s
      exact ⟨hb,hbu.le.trans hu⟩)
    rw [Finset.sum_insert (by simpa using hb.ne), Finset.sum_singleton, hmass, div_one] at hx
    have hz : G.bet 0 (x 0) = 0 := by
      rw [show x 0 = 0 from ite_eq_right hb.ne]
      exact G.bet_zero_vector 0
    rw [hz, zero_add, show x b = G.p from ite_eq_left rfl] at hx
    exact htotal.trans (hx.trans hh)
  let K := (1-a)-a*u
  have hleft (s : ℝ) :
      (1-a)*(1+s-(1+2*s)*e)-a*s - K = (s-l)*((u-b)/genDen l u b) := by
    dsimp [e,a,K]
    field_simp [hD.ne',show 1+2*b ≠ 0 by linarith]
    simp only [genDen]
    ring
  have hmenu (s : ℝ) (hs : s ∈ insert 0 S) (x : Fin H → ℝ) (hx : ∀ i, 0 ≤ x i) :
      G.bet s x ≤ K * ∑ i, x i := by
    have hm := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin H))) (fun i _ => hx i)
    have h1 : a * min (∑ i, x i) (-s * ∑ i, x i) ≤ a * (-s * ∑ i, x i) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
    rw [hbet]
    rcases hg.2.2.2 s hs with hsl | hus
    · have h2 : c * ∑ j : Fin m, min (G.n x j.succ) ((1+s)*G.n x j.succ - (1+2*s)*G.e x j.succ) ≤
          (1-a)*(1+s-(1+2*s)*e) * ∑ i, x i := by
        calc
          _ ≤ c * ∑ j : Fin m, ((1+s)*G.n x j.succ - (1+2*s)*G.e x j.succ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => min_le_right _ _) hc.le
          _ = ((1+s)*(c*T) - (1+2*s)*(c*k)) * ∑ i, x i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnsum, hesum]
            ring
          _ = _ := by rw [hcT, hck]; ring
      have h3 : (1-a)*(1+s-(1+2*s)*e)-a*s ≤ K := by
        linarith only [hleft s, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsl)
          (div_nonneg (by linarith : 0 ≤ u-b) hD.le)]
      have h4 := mul_le_mul_of_nonneg_right h3 hm
      linarith only [h1, h2, h4]
    · have h2 : c * ∑ j : Fin m, min (G.n x j.succ) ((1+s)*G.n x j.succ - (1+2*s)*G.e x j.succ) ≤
          (1-a) * ∑ i, x i := by
        calc
          _ ≤ c * ∑ j : Fin m, G.n x j.succ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => min_le_left _ _) hc.le
          _ = _ := by rw [hnsum, ← mul_assoc, hcT]
      have h3 : (1-a)-a*s ≤ K := by linarith only [mul_le_mul_of_nonneg_left hus ha.le, show K = (1-a)-a*u from rfl]
      have h4 := mul_le_mul_of_nonneg_right h3 hm
      linarith only [h1, h2, h4]
  have hval : G.value S ≤ K := by
    apply G.value_le
    intro x hx
    have hs := Finset.sum_le_sum (s := insert 0 S) fun s h => hmenu s h (x s) (hx.1 s)
    have he : ∑ s ∈ insert 0 S, K * ∑ i, x s i = K := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hx.2]
      rw [show (∑ i, G.p i) = 1 from hp,mul_one]
    rw [he] at hs
    simpa [hmass] using hs
  refine ⟨G, fun i => ⟨rfl, rfl⟩, fun i j => ⟨rfl, rfl⟩, ?_⟩
  unfold River.loss
  have he : genError l u b = a*(u-b) := by unfold genError a; ring
  linarith only [hvalAll,hval,he,show K = (1-a)-a*u from rfl]

/-! ### Windows on a cycle -/

private theorem cyclic_count (n k : ℕ) [NeZero n] (hkn : k ≤ n) (i : Fin n) :
    (∑ j : Fin n, if (j + i).val < k then (1 : ℝ) else 0) = k := by
  rw [show (∑ j : Fin n, if (j + i).val < k then (1 : ℝ) else 0) =
      ∑ j : Fin n, if j.val < k then (1 : ℝ) else 0 from
    Equiv.sum_comp (Equiv.addRight i) (fun j => if j.val < k then (1 : ℝ) else 0)]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then (1 : ℝ) else 0) n, ← Finset.sum_filter]
  have hf : (Finset.range n).filter (· < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hf]

private theorem cyclic_loss {B l u b : ℝ} {S : Finset ℝ} (hS : Menu B S)
    (hg : IsGap S l u) (hlb : l < b) (hbu : b < u) (T k : ℕ) (hT : 0 < T) (hkT : k ≤ T)
    (hr : (k : ℝ) / T = b / (1 + 2 * b)) :
    ∃ r ∈ losses (fun G => ∀ i j, G.N i j = 1 ∧ (G.E i j = 0 ∨ G.E i j = 1)) B S,
      genError l u b ≤ r := by
  have hb : 0 < b := by linarith [hg.nonneg hS]
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  let _ : NeZero T := ⟨hT.ne'⟩
  have he : (1+2*b)*(b/(1+2*b)) = b := by field_simp
  obtain ⟨G, h0, h1, hG⟩ := frame (err := 0) hS hg hlb hbu hT hT hr
    (fun _ _ : Fin T => 1) (fun i j => if (i+j).val < k then 1 else 0)
    (fun i j => by split <;> norm_num) (fun i j => by split <;> norm_num)
    (fun i => by simp) (fun i => by simpa only [add_comm i] using cyclic_count T k hkT i) le_rfl (by
      have hs : (∑ _ : Fin T, (1 : ℝ) * (1 / T)) = 1 := by simp [nsmul_eq_mul, hT'.ne']
      have hs' (j : Fin T) : (∑ i : Fin T, (if (i+j).val < k then (1 : ℝ) else 0) * (1 / T)) =
          b/(1+2*b) := by
        rw [← Finset.sum_mul, cyclic_count T k hkT, ← div_eq_mul_one_div, hr]
      simp only [hs, hs', he]
      simp)
  refine ⟨_, ⟨T, T+1, G, fun i j => ?_, rfl⟩, by simpa using hG⟩
  refine Fin.cases ⟨(h0 i).1, Or.inr (h0 i).2⟩ (fun j => ⟨(h1 i j).1, ?_⟩) j
  rw [(h1 i j).2]
  split <;> simp

/-! ### Windows on a line -/

private theorem count_Ico (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (s t : ℕ)
    (h : ∀ j, j < n ∧ P j ↔ s ≤ j ∧ j < t) :
    (∑ j : Fin n, if P j.val then (1 : ℝ) else 0) = (t - s : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if P j then (1 : ℝ) else 0) n, ← Finset.sum_filter]
  have hf : (Finset.range n).filter P = Finset.Ico s t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, h]
  simp [hf]

/-- IP hand `i` meets the OOP hands `i ≤ j < i + T` and beats those with `j < i + (T - k)`. -/
private theorem ranked_loss {B l u b : ℝ} {S : Finset ℝ} (hS : Menu B S)
    (hg : IsGap S l u) (hlb : l < b) (hbu : b < u) (T k : ℕ) (hT : 0 < T) (hkT : k ≤ T)
    (hr : (k : ℝ) / T = b / (1 + 2 * b)) (H : ℕ) (hH : 0 < H) :
    ∃ r ∈ losses (fun G => G.Ranked) B S,
      genError l u b - 2 * (1 + 2 * b) * T / H ≤ r := by
  classical
  have hb : 0 < b := by linarith [hg.nonneg hS]
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hkb : (1+2*b)*k = b*T := by
    have h := (div_eq_div_iff hT'.ne' (show 1+2*b ≠ 0 by linarith)).1 hr
    linarith
  let N (i : Fin H) (j : Fin (H+T)) : ℝ := if i.val ≤ j.val ∧ j.val < i.val + T then 1 else 0
  let E (i : Fin H) (j : Fin (H+T)) : ℝ :=
    if i.val + (T - k) ≤ j.val ∧ j.val < i.val + T then 1 else 0
  have hE0 (i j) : 0 ≤ E i j := by dsimp only [E]; split <;> norm_num
  have hN0 (i j) : 0 ≤ N i j := by dsimp only [N]; split <;> norm_num
  have hEN (i j) : E i j ≤ N i j := by
    dsimp only [E, N]
    by_cases h : i.val + (T - k) ≤ j.val ∧ j.val < i.val + T
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.2⟩]
    · rw [ite_eq_right h]; split <;> norm_num
  have hNrow (i : Fin H) : ∑ j, N i j = T := by
    have h := count_Ico (H+T) (fun j => i.val ≤ j ∧ j < i.val + T) i.val (i.val+T)
      (fun j => by have := i.isLt; omega)
    rwa [Nat.add_sub_cancel_left] at h
  have hErow (i : Fin H) : ∑ j, E i j = k := by
    have h := count_Ico (H+T) (fun j => i.val + (T-k) ≤ j ∧ j < i.val + T) (i.val+(T-k)) (i.val+T)
      (fun j => by have := i.isLt; omega)
    rwa [show i.val + T - (i.val + (T-k)) = k by omega] at h
  have hNcol (j : Fin (H+T)) (h1 : T ≤ j.val) (h2 : j.val < H) : ∑ i, N i j = T := by
    have h := count_Ico H (fun i => i ≤ j.val ∧ j.val < i + T) (j.val+1-T) (j.val+1)
      (fun i => by omega)
    rwa [show j.val + 1 - (j.val+1-T) = T by omega] at h
  have hEcol (j : Fin (H+T)) (h1 : T ≤ j.val) (h2 : j.val < H) : ∑ i, E i j = k := by
    have h := count_Ico H (fun i => i + (T-k) ≤ j.val ∧ j.val < i + T) (j.val+1-T) (j.val+1-(T-k))
      (fun i => by omega)
    rwa [show j.val + 1 - (T-k) - (j.val+1-T) = k by omega] at h
  have hEcol' (j : Fin (H+T)) : ∑ i, E i j ≤ T := by
    have h := count_Ico H (fun i => i + (T-k) ≤ j.val ∧ j.val < i + T) (j.val+1-T)
      (min H (j.val+1-(T-k))) (fun i => by omega)
    refine (show ∑ i, E i j = _ from h).trans_le ?_
    exact_mod_cast (show min H (j.val+1-(T-k)) - (j.val+1-T) ≤ T by omega)
  let d := (1+2*b)*(T/(H : ℝ))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hcol (j : Fin (H+T)) : (∑ i, N i j * (1/(H : ℝ))) -
      ((if j.val < T then 1 else 0) + (if H ≤ j.val then 1 else 0)) * d ≤
      min (∑ i, N i j * (1/(H : ℝ)))
        ((1+b) * ∑ i, N i j * (1/(H : ℝ)) - (1+2*b) * ∑ i, E i j * (1/(H : ℝ))) := by
    have hi : 0 ≤ (if j.val < T then (1 : ℝ) else 0) + (if H ≤ j.val then 1 else 0) := by positivity
    refine le_min (sub_le_self _ (mul_nonneg hi hd)) ?_
    simp only [← Finset.sum_mul]
    by_cases h : T ≤ j.val ∧ j.val < H
    · rw [hNcol j h.1 h.2, hEcol j h.1 h.2, ite_eq_right (by omega), ite_eq_right (by omega)]
      apply le_of_eq
      linear_combination (1/(H : ℝ)) * hkb
    · have hi1 : 1 ≤ (if j.val < T then (1 : ℝ) else 0) + (if H ≤ j.val then 1 else 0) := by
        by_cases h1 : j.val < T
        · rw [ite_eq_left h1]; split <;> norm_num
        · rw [ite_eq_right h1, ite_eq_left (by omega)]; norm_num
      have h1 : d ≤ ((if j.val < T then (1 : ℝ) else 0) + (if H ≤ j.val then 1 else 0)) * d :=
        le_mul_of_one_le_left hd hi1
      have h2 : (1+2*b) * ((∑ i, E i j) * (1/(H : ℝ))) ≤ d := by
        dsimp only [d]
        rw [div_eq_mul_one_div (T : ℝ)]
        have := hEcol' j
        gcongr
      have h3 : 0 ≤ b * ((∑ i, N i j) * (1/(H : ℝ))) :=
        mul_nonneg hb.le (mul_nonneg (Finset.sum_nonneg fun i _ => hN0 i j) (by positivity))
      linarith only [h1, h2, h3]
  have hends : T * (1 - 2*(1+2*b)*T/H) ≤ ∑ j, min (∑ i, N i j * (1/(H : ℝ)))
        ((1+b) * ∑ i, N i j * (1/(H : ℝ)) - (1+2*b) * ∑ i, E i j * (1/(H : ℝ))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hcol j)
    have h1 := count_Ico (H+T) (fun j => j < T) 0 T (fun j => by omega)
    have h2 := count_Ico (H+T) (fun j => H ≤ j) H (H+T) (fun j => by omega)
    rw [Nat.sub_zero] at h1
    rw [Nat.add_sub_cancel_left] at h2
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, h1, h2, Finset.sum_comm]
    simp only [← Finset.sum_mul, hNrow]
    simp only [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨G, h0, h1, hG⟩ := frame hS hg hlb hbu hH hT hr N E hE0 hEN hNrow hErow
    (by positivity : 0 ≤ 2*(1+2*b)*T/H) hends
  refine ⟨_, ⟨H, H+T+1, G, ?_, rfl⟩, hG⟩
  refine ⟨fun i => (i.val : ℝ) + (T-k : ℕ) - 1/2,
    Fin.cons (α := fun _ => ℝ) ((H : ℝ) + T) (fun j => (j.val : ℝ)), fun i j => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · have hlt : (i.val : ℝ) + (T-k : ℕ) - 1/2 < (H : ℝ) + T := by
      have h : (i.val : ℝ) + (T-k : ℕ) ≤ (H : ℝ) + T := by
        exact_mod_cast (show i.val + (T-k) ≤ H + T by have := i.isLt; omega)
      linarith
    refine ⟨hlt.ne, Or.inr (h0 i).1, ?_⟩
    rw [(h0 i).1, (h0 i).2]
    exact (ite_eq_left hlt).symm
  · simp only [Fin.cons_succ, (h1 i j).1, (h1 i j).2]
    by_cases h : i.val + (T-k) ≤ j.val
    · have h' : (i.val : ℝ) + (T-k : ℕ) ≤ j.val := by exact_mod_cast h
      have hlt : (i.val : ℝ) + (T-k : ℕ) - 1/2 < j.val := by linarith
      refine ⟨hlt.ne, by dsimp only [N]; split <;> simp, ?_⟩
      rw [ite_eq_left hlt]
      dsimp only [N, E]
      simp only [h, show i.val ≤ j.val by omega, true_and]
    · have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) + (T-k : ℕ) := by
        exact_mod_cast (show j.val + 1 ≤ i.val + (T-k) by omega)
      have hlt : (j.val : ℝ) < (i.val : ℝ) + (T-k : ℕ) - 1/2 := by linarith
      refine ⟨hlt.ne', by dsimp only [N]; split <;> simp, ?_⟩
      rw [ite_eq_right hlt.not_gt]
      dsimp only [E]
      rw [ite_eq_right (fun hh => h hh.1)]

/-! ### The limit -/

private theorem gen_peak {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    ∃ b, l < b ∧ b < u ∧ genError l u b = genBound l u := by
  let A := √(1+2*l)
  let C := √(2+2*u)
  have hA : 0 < A := Real.sqrt_pos.2 (by linarith)
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
  have hAC : 0 < A+C := by positivity
  have eA : A^2 = 1+2*l := Real.sq_sqrt (by linarith)
  have eC : C^2 = 2+2*u := Real.sq_sqrt (by linarith)
  let b := l+(u-l)*A/(A+C)
  have h1 : b-l = (u-l)*A/(A+C) := by dsimp [b]; ring
  have h2 : u-b = (u-l)*C/(A+C) := by dsimp [b]; field_simp; ring
  have hlb : l < b := sub_pos.1 (h1.symm ▸ div_pos (mul_pos (sub_pos.2 hlu) hA) hAC)
  have hbu : b < u := sub_pos.1 (h2.symm ▸ div_pos (mul_pos (sub_pos.2 hlu) hC) hAC)
  refine ⟨b,hlb,hbu,?_⟩
  have hd : genDen l u b = A^2*(u-b)+C^2*(b-l) := by rw [eA,eC]; unfold genDen; ring
  have hd' : genDen l u b = (u-l)*A*C := by rw [hd,h1,h2]; field_simp
  unfold genError genBound
  change (b-l)*(u-b)/genDen l u b = (u-l)/(C+A)^2
  rw [h1,h2,hd']
  have hCA : 0 < C+A := by positivity
  field_simp [hlu.ne']
  ring

/-- It is enough to have losses near `genError l u b` for the `b` for which `α(b) = k/T` is rational. -/
private theorem gen_sharp {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (L : Set ℝ)
    (h : ∀ b, l < b → b < u → ∀ T k : ℕ, 0 < T → k ≤ T → (k : ℝ) / T = b / (1 + 2 * b) →
      ∀ ε > 0, ∃ r ∈ L, genError l u b - ε ≤ r)
    (v : ℝ) (hv : v < genBound l u) : ∃ r ∈ L, v < r := by
  obtain ⟨b,hlb,hbu,hpeak⟩ := gen_peak hl hlu
  have hc : ContinuousAt (genError l u) b := by
    unfold genError genDen
    exact (by fun_prop : Continuous (fun x : ℝ => (x-l)*(u-x))).continuousAt.div
      (by fun_prop : Continuous (fun x : ℝ => (u-l)*(1+2*x)+(x-l))).continuousAt
      (genDen_pos hl hlb hbu).ne'
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.1 hc (genBound l u-v) (by linarith)
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show max l (b-δ) < b from max_lt hlb (by linarith))
  have hlq : l < (q : ℝ) := (le_max_left _ _).trans_lt hq1
  have hqu : (q : ℝ) < u := hq2.trans hbu
  have hq0 : 0 < (q : ℝ) := by linarith
  have hdist := hd (x := (q : ℝ)) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right l (b-δ)).trans_lt hq1])
  rw [Real.dist_eq,hpeak] at hdist
  have hnear : v < genError l u q := by linarith [(abs_lt.1 hdist).1]
  let e : ℚ := q/(1+2*q)
  have hecast : (e : ℝ) = (q : ℝ)/(1+2*(q : ℝ)) := by norm_num [e]
  have he0 : 0 ≤ e := by exact_mod_cast (show 0 ≤ (e : ℝ) by rw [hecast]; positivity)
  have he1 : (e : ℝ) ≤ 1 := by
    rw [hecast,div_le_one (by linarith)]
    linarith
  let k := e.num.natAbs
  have hk : (k : ℝ) = (e.num : ℝ) := by
    have hkz : (k : ℤ) = e.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 he0)
    simpa using congrArg (Int.cast : ℤ → ℝ) hkz
  have hn : 0 < (e.den : ℝ) := by exact_mod_cast e.den_pos
  have hr : (k : ℝ)/e.den = (q : ℝ)/(1+2*(q : ℝ)) := by
    rw [hk, ← Rat.cast_def, hecast]
  have hkn : k ≤ e.den := by
    apply_mod_cast (div_le_one hn).1
      (show (k : ℝ)/e.den ≤ 1 by rwa [hr, ← hecast])
  obtain ⟨r,hrmem,hrle⟩ := h q hlq hqu e.den k e.den_pos hkn hr
    ((genError l u q - v)/2) (by linarith)
  exact ⟨r,hrmem,by linarith⟩

/-- Theorem 2 of the paper. -/
theorem general : Statements.General := by
  intro B S hS
  obtain ⟨l,u,hg,hm⟩ := exists_maxGap hS genBound
  have hl := hg.nonneg hS
  have hR : IsLUB (losses (fun G => G.Ranked) B S) (maxGap S genBound) := by
    constructor
    · rintro _ ⟨m,n,G,_,rfl⟩
      exact general_upper G hS
    · intro v hv
      by_contra! hn
      rw [hm] at hn
      obtain ⟨r,hr,hvr⟩ := gen_sharp hl hg.2.2.1 (losses (fun G => G.Ranked) B S)
        (fun b hlb hbu T k hT hkT hr ε hε => by
          obtain ⟨H,hH⟩ := exists_nat_gt (max 0 (2*(1+2*b)*T/ε))
          have hH0 : 0 < (H : ℝ) := (le_max_left _ _).trans_lt hH
          obtain ⟨r,hrm,hrle⟩ := ranked_loss hS hg hlb hbu T k hT hkT hr H (by exact_mod_cast hH0)
          refine ⟨r,hrm,le_trans ?_ hrle⟩
          have h1 := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hH)
          have h2 : 2*(1+2*b)*T/H ≤ ε := (div_le_iff₀ hH0).2 (by linarith)
          linarith) v hn
      exact (not_lt_of_ge (hv hr)) hvr
  refine ⟨⟨?_, fun v hv => hR.2 fun r hr => hv ?_⟩, hR, ⟨?_, ?_⟩, fun l u => gen_constant⟩
  · rintro _ ⟨m,n,G,_,rfl⟩
    exact general_upper G hS
  · obtain ⟨m,n,G,_,rfl⟩ := hr
    exact ⟨m,n,G,trivial,rfl⟩
  · rintro _ ⟨m,n,G,_,rfl⟩
    exact general_upper G hS
  · intro v hv
    by_contra! hn
    rw [hm] at hn
    obtain ⟨r,hr,hvr⟩ := gen_sharp hl hg.2.2.1
      (losses (fun G => ∀ i j, G.N i j = 1 ∧ (G.E i j = 0 ∨ G.E i j = 1)) B S)
      (fun b hlb hbu T k hT hkT hr ε hε => by
        obtain ⟨r,hrm,hrle⟩ := cyclic_loss hS hg hlb hbu T k hT hkT hr
        exact ⟨r,hrm,by linarith⟩) v hn
    exact (not_lt_of_ge (hv hr)) hvr

end
end BetSizing
