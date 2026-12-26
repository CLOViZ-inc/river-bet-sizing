import BetSizing.Basic
import BetSizing.Statements
import BetSizing.Algebra

namespace BetSizing

open scoped BigOperators
noncomputable section

/-- The number of bluffs per unit of value when the bluff share equals the pot odds. -/
def bluffRatio (s : ℝ) : ℝ := s / (1 + s)

theorem bluffRatio_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bluffRatio s :=
  div_nonneg hs (by linarith)

theorem bluffRatio_pos {s : ℝ} (hs : 0 < s) : 0 < bluffRatio s :=
  div_pos hs (by linarith)

/-- At the balanced ratio, the gain over checking is equity on the bluffs if no value
hand loses. If every bluff loses, the value equity enters with the linear coefficient `-2*s`. -/
theorem balanced_gain {s V eV eW : ℝ} (hs : 0 ≤ s) (_hV : 0 ≤ V)
    (heV : 0 ≤ eV) (heW : eW ≤ bluffRatio s * V)
    (hc : eV = 0 ∨ eW = bluffRatio s * V) :
    min (V + bluffRatio s * V)
      ((1+s)*(V + bluffRatio s * V) - (1+2*s)*(eV + eW)) -
      (V + bluffRatio s * V - (eV + eW)) = eW - (2*s)*eV := by
  have hbal : s * (V + bluffRatio s * V) = (1+2*s) * (bluffRatio s * V) := by
    unfold bluffRatio
    field_simp [show 1 + s ≠ 0 by linarith]
    ring
  rcases hc with h | h
  · rw [min_eq_left, h]
    · ring
    · rw [h]
      nlinarith only [hbal, mul_nonneg (show 0 ≤ 1+2*s by linarith) (sub_nonneg.2 heW)]
  · rw [min_eq_right]
    · rw [h]
      nlinarith only [hbal]
    · rw [h]
      nlinarith only [hbal, mul_nonneg (show 0 ≤ 1+2*s by linarith) heV]

/-- Take an initial segment of the hand weights, splitting the boundary hand if needed. -/
theorem exists_weak_part {ι : Type} [Fintype ι] (a x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) {m : ℝ} (hm : 0 ≤ m) (hmx : m ≤ ∑ i, x i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ x i) ∧ ∑ i, w i = m ∧
      ∀ i j, a i < a j → 0 < w j → w i = x i := by
  classical
  have aux (A : Finset ι) : ∀ m : ℝ, 0 ≤ m → m ≤ ∑ i ∈ A, x i →
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ x i) ∧ (∀ i ∉ A, w i = 0) ∧
        ∑ i ∈ A, w i = m ∧ ∀ i ∈ A, ∀ j ∈ A, a i < a j → 0 < w j → w i = x i := by
    induction A using Finset.strongInductionOn
    rename_i A ih
    ·
      intro m hm hmx
      by_cases hA : A.Nonempty
      · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image A a hA
        have hins : insert i (A.erase i) = A := Finset.insert_erase hi
        have hr := ih (A.erase i) (Finset.erase_ssubset hi)
        have hsplit : ∑ j ∈ A, x j = x i + ∑ j ∈ A.erase i, x j := by
          conv_lhs => rw [← hins]
          rw [Finset.sum_insert (Finset.notMem_erase i A)]
        let t := min m (x i)
        have ht : 0 ≤ t := le_min hm (hx i)
        obtain ⟨w,hw,hout,hsum,horder⟩ := hr (m-t) (sub_nonneg.2 (min_le_left _ _)) (by
          dsimp [t]
          rcases min_choice m (x i) with h | h <;> rw [h]
          · simpa using (Finset.sum_nonneg fun j _ => hx j : 0 ≤ ∑ j ∈ A.erase i, x j)
          · linarith)
        let v (j : ι) := if j = i then t else w j
        refine ⟨v, ?_, ?_, ?_, ?_⟩
        · intro j
          by_cases h : j = i
          · subst j
            change 0 ≤ (if i = i then t else w i) ∧ (if i = i then t else w i) ≤ x i
            rw [ite_eq_left rfl]
            exact ⟨ht,min_le_right _ _⟩
          · simpa [v,h] using hw j
        · intro j hj
          have h : j ≠ i := fun e => hj (e ▸ hi)
          simp [v,h,hout j (fun he => hj (Finset.mem_of_mem_erase he))]
        · rw [← hins, Finset.sum_insert (Finset.notMem_erase i A)]
          have he : ∑ j ∈ A.erase i, v j = ∑ j ∈ A.erase i, w j :=
            Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
          have hvi : v i = t := ite_eq_left rfl
          rw [hvi]
          rw [he, hsum]
          ring
        · intro j hj k hk hjk hkv
          have hki : k ≠ i := by
            intro h
            subst k
            exact (not_lt_of_ge (hmin j hj)) hjk
          have hkw : 0 < w k := by simpa [v,hki] using hkv
          by_cases hji : j = i
          · subst j
            have hm' : x i < m := by
              by_contra! h
              have hzero : ∑ j ∈ A.erase i, w j = 0 := by rw [hsum]; simp [t,min_eq_left h]
              exact (not_lt_of_ge hzero.le) (lt_of_lt_of_le hkw
                (Finset.single_le_sum (fun j _ => (hw j).1) (Finset.mem_erase.2 ⟨hki,hk⟩)))
            simp [v,t,min_eq_right hm'.le]
          · simpa [v,hji] using horder j (Finset.mem_erase.2 ⟨hji,hj⟩)
              k (Finset.mem_erase.2 ⟨hki,hk⟩) hjk hkw
      · have hA' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst A
        have hm' : m = 0 := le_antisymm (by simpa using hmx) hm
        refine ⟨fun _ => 0, fun i => ⟨le_rfl,hx i⟩, by simp, by simp [hm'], by simp⟩
  obtain ⟨w,hw,_,hs,ho⟩ := aux Finset.univ m hm hmx
  exact ⟨w,hw,hs,fun i j => ho i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

private theorem theta_sin {s : ℝ} (hs : 0 ≤ s) : Real.sin (theta s) = bluffRatio s := by
  apply Real.sin_arcsin
  · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (bluffRatio_nonneg hs)
  · exact (div_le_one (by linarith)).2 (by linarith)

private theorem theta_cos {s : ℝ} (hs : 0 ≤ s) :
    Real.cos (theta s) = √(1+2*s)/(1+s) := by
  have h : 0 < 1+s := by linarith
  calc
    Real.cos (theta s) = √(1 - (s/(1+s))^2) := Real.cos_arcsin _
    _ = √((1+2*s)/(1+s)^2) := by
      congr 1
      field_simp
      ring
    _ = _ := by rw [Real.sqrt_div (show 0 ≤ 1+2*s by linarith), Real.sqrt_sq h.le]

theorem indepBound_eq {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) :
    indepBound l u = (√(1 + 2 * u) - √(1 + 2 * l)) ^ 2 / (4 * (1 + l) * (1 + u)) := by
  have hu : 0 ≤ u := hl.trans hlu.le
  have el := Real.sq_sqrt (show 0 ≤ 1 + 2 * l by linarith)
  have eu := Real.sq_sqrt (show 0 ≤ 1 + 2 * u by linarith)
  have h := Algebra.angle (√(1 + 2 * l)) (√(1 + 2 * u))
  rw [el, eu] at h
  have reform (s : ℝ) (hs : 0 ≤ s) :
      2 * √(1 + 2 * s) / (1 + 2 * s + 1) = Real.cos (theta s) ∧
      (1 + 2 * s - 1) / (1 + 2 * s + 1) = Real.sin (theta s) := by
    rw [theta_cos hs,theta_sin hs]
    constructor <;> try unfold bluffRatio
    all_goals
      field_simp [show 1+s ≠ 0 by linarith, show 1+2*s+1 ≠ 0 by linarith]; ring
  rw [(reform l hl).1,(reform u hu).1,(reform l hl).2,(reform u hu).2, ← Real.cos_sub] at h
  have ht := Real.cos_two_mul ((theta u-theta l)/2)
  rw [show 2*((theta u-theta l)/2) = theta u-theta l by ring] at ht
  have hs := Real.sin_sq_add_cos_sq ((theta u-theta l)/2)
  unfold indepBound
  rw [show (1 + 2*l + 1)*(1 + 2*u + 1) = 4*(1+l)*(1+u) by ring] at h
  rw [← Real.cos_neg (theta l-theta u), neg_sub] at h
  linarith


/-- Move a balanced bet to its two endpoints, scaling the bluffs to the endpoint
pot odds and checking any unused bluffs. The hypothesis also covers a separated
strong/weak pair when the caller can tie either hand. -/
theorem balanced_move {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ)
    (hN : ∀ i j, G.N i j = 1) {l b u : ℝ} (hl : 0 ≤ l) (hlb : l < b) (hbu : b < u)
    (v w : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hbal : ∑ i, w i = bluffRatio b * ∑ i, v i)
    (hc : ∀ j, G.e v j = 0 ∨ G.e w j = ∑ i, w i) :
    ∃ y z c : ι → ℝ, (∀ i, 0 ≤ y i ∧ 0 ≤ z i ∧ 0 ≤ c i ∧ y i + z i + c i = v i + w i) ∧
      G.bet b (v+w) ≤ G.bet l y + G.bet u z + G.bet 0 c +
        indepBound l u * (∑ j, G.q j * G.n (v+w) j) := by
  let V := ∑ i, v i
  let W := ∑ i, w i
  let L := (u-b)/(u-l)
  let U := (b-l)/(u-l)
  let r (s : ℝ) := bluffRatio s / bluffRatio b
  let β := (b-l)*(u-b)/((1+l)*(1+b)*(1+u))
  let γ := 1-L*r l-U*r u
  have hb : 0 < b := by linarith
  have hu : 0 ≤ u := by linarith
  have hd : 0 < u-l := by linarith
  have ht := bluffRatio_pos hb
  have hL : 0 ≤ L := div_nonneg (by linarith) hd.le
  have hU : 0 ≤ U := div_nonneg (by linarith) hd.le
  have hLU : L+U = 1 := by dsimp [L,U]; field_simp; ring
  have hsize : L*l+U*u = b := by dsimp [L,U]; field_simp; ring
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => hv i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hr (s : ℝ) (hs : 0 ≤ s) : 0 ≤ r s := div_nonneg (bluffRatio_nonneg hs) ht.le
  have hb' : r b = 1 := div_self ht.ne'
  have hrW (s : ℝ) : r s*W = bluffRatio s*V := by
    change r s * (∑ i, w i) = _
    rw [hbal]
    dsimp [r]
    field_simp
    rfl
  have hβ : 0 ≤ β := by dsimp [β]; positivity [show 0 ≤ b-l by linarith,show 0 ≤ u-b by linarith]
  have hγ : γ * bluffRatio b = β := by
    have h := Algebra.independent_per_hand l b u 0 hl (by linarith) hb.le
    have hr' (s : ℝ) : r s * bluffRatio b = bluffRatio s := by
      dsimp [r]; field_simp
    dsimp [γ]
    rw [sub_mul, sub_mul, one_mul, mul_assoc L, mul_assoc U, hr', hr']
    simpa [bluffRatio, L,U,β] using h
  have hγ0 : 0 ≤ γ := by
    apply nonneg_of_mul_nonneg_left _ ht
    simpa [hγ] using hβ
  let mix (s : ℝ) : ι → ℝ := fun i => v i + r s*w i
  let y := L • mix l
  let z := U • mix u
  let c : ι → ℝ := γ • w
  have hmix : mix b = v+w := by ext i; simp [mix,hb']
  have hcs : ∀ i, 0 ≤ c i := fun i => mul_nonneg hγ0 (hw i)
  have heq (s : ℝ) (j : κ) :
      G.n (mix s) j = V+r s*W ∧ G.e (mix s) j = G.e v j+r s*G.e w j := by
    simp only [River.n, River.e, hN, one_mul, mix, mul_add, Finset.sum_add_distrib,
      show ∀ t i j, G.E i j * (r t*w i) = r t*(G.E i j*w i) from fun _ _ _ => by ring,
      Finset.mul_sum, V,W, and_self, eq_self]
  have hew (j : κ) : G.e w j ≤ W := Finset.sum_le_sum fun i _ => by
    have h := mul_le_mul_of_nonneg_right (G.E_le i j) (hw i)
    simpa [hN] using h
  have hgain (s : ℝ) (hs : 0 ≤ s) :
      G.bet s (mix s) = ∑ j, G.q j * (V-G.e v j + r s*W - (2*s)*G.e v j) := by
    unfold River.bet
    apply Finset.sum_congr rfl
    intro j _
    rw [(heq s j).1,(heq s j).2, hrW s]
    congr 1
    have heV : 0 ≤ G.e v j := Finset.sum_nonneg fun i _ => mul_nonneg (G.E_nonneg i j) (hv i)
    have heW : r s*G.e w j ≤ bluffRatio s*V :=
      (mul_le_mul_of_nonneg_left (hew j) (hr s hs)).trans_eq (hrW s)
    have heither : G.e v j = 0 ∨ r s*G.e w j = bluffRatio s*V := by
      rcases hc j with h | h
      · exact Or.inl h
      · exact Or.inr ((congrArg (r s * ·) h).trans (hrW s))
    have h := balanced_gain hs hV heV heW heither
    linarith only [h]
  have hcheck : G.bet 0 c = ∑ j, G.q j * (γ * (W-G.e w j)) := by
    rw [G.bet_smul 0 hγ0, G.bet_zero hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hn : G.n w j = W := by simp [River.n,hN,W]
    rw [hn]
    ring
  have hβV : β*V = γ*W := by
    change β*V = γ*(∑ i, w i)
    rw [hbal,← mul_assoc,hγ]
  have hbound : β*V ≤ indepBound l u * (V+W) := by
    have h := Algebra.independent_max l b u (√(1+2*l)) (√(1+2*u))
      (Real.sq_sqrt (by linarith)) (Real.sq_sqrt (by linarith))
    have hden : 0 < 4*(1+l)*(1+u) := by positivity
    have hwV : V+W = (1+2*b)/(1+b)*V := by
      change V+(∑ i, w i) = _
      rw [hbal]
      unfold bluffRatio
      field_simp [show 1+b ≠ 0 by linarith]
      ring
    rw [hwV,indepBound_eq hl (by linarith), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hV
    have hp : 0 < (1+l)*(1+b)*(1+u) := by positivity
    have hb1 : 0 < 1+b := by linarith
    rw [div_mul_div_comm]
    change (b-l)*(u-b)/((1+l)*(1+b)*(1+u)) ≤ _
    apply (div_le_div_iff₀ hp (mul_pos hden hb1)).2
    convert mul_le_mul_of_nonneg_right h
      (show 0 ≤ (1+l)*(1+b)*(1+u) by positivity) using 1; ring
  refine ⟨y,z,c,fun i => ⟨mul_nonneg hL (add_nonneg (hv i) (mul_nonneg (hr l hl) (hw i))),
    mul_nonneg hU (add_nonneg (hv i) (mul_nonneg (hr u hu) (hw i))),hcs i,?_⟩,?_⟩
  · change L*(v i+r l*w i)+U*(v i+r u*w i)+γ*w i = _
    dsimp [γ]
    linear_combination v i * hLU
  · rw [← hmix, G.bet_smul _ hL, G.bet_smul _ hU,
      hgain b hb.le,hgain l hl,hgain u hu,hcheck]
    simp only [(heq b _).1, hb', one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h'' := mul_le_mul_of_nonneg_left (hew j) hγ0
    have hsum := congrArg (fun t => t*(V-G.e v j)) hLU
    have hlin := congrArg (fun t => t*(2*G.e v j)) hsize
    have hrest : (1-L*r l-U*r u)*W = γ*W := rfl
    have hcost := mul_le_mul_of_nonneg_left (h''.trans (hβV ▸ hbound))
      (G.q_pos j).le
    have he : G.q j * (V-G.e v j+W-2*b*G.e v j) -
        (L*(G.q j*(V-G.e v j+r l*W-2*l*G.e v j)) +
          U*(G.q j*(V-G.e v j+r u*W-2*u*G.e v j)) +
          G.q j*(γ*(W-G.e w j))) = G.q j*(γ*G.e w j) := by
      linear_combination G.q j * (hrest - hsum + hlin)
    linarith only [hcost,he, mul_comm (G.q j) (indepBound l u * (V+W)),
      mul_assoc (indepBound l u) (G.q j) (V+W),
      mul_assoc (G.q j) (indepBound l u) (V+W),mul_comm (G.q j) (indepBound l u)]


theorem independent_upper {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ)
    (hG : G.IndepNoTies) {B : ℝ} {S : Finset ℝ} (hS : Menu B S) :
    G.loss B S ≤ maxGap S indepBound := by
  classical
  obtain ⟨a,d,hG⟩ := hG
  obtain ⟨l,u,hg,he⟩ := exists_maxGap hS indepBound
  apply G.loss_le_of_replace hS (by rw [he]; unfold indepBound; positivity)
  intro b hb hbB hbS x hx
  obtain ⟨l,u,hg,hl,hlb,hbu,_,_⟩ := exists_gap hS hb hbB hbS
  let m := b/(1+2*b)*(∑ i, x i)
  have hX : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  obtain ⟨w,hw,hsw,hord⟩ := exists_weak_part a x hx (show 0 ≤ m by dsimp [m]; positivity)
    (show m ≤ ∑ i, x i from
      mul_le_of_le_one_left hX ((div_le_one (by linarith)).2 (by linarith)))
  let v (i : ι) := x i-w i
  have hv : ∀ i, 0 ≤ v i := fun i => sub_nonneg.2 (hw i).2
  have hvw : v+w = x := by ext i; change x i-w i+w i = x i; ring
  have hbal : ∑ i, w i = bluffRatio b * ∑ i, v i := by
    simp only [v,Finset.sum_sub_distrib,hsw,m,bluffRatio]
    field_simp [show 1+b ≠ 0 by linarith,show 1+2*b ≠ 0 by linarith]
    ring
  have hc (j : κ) : G.e v j = 0 ∨ G.e w j = ∑ i, w i := by
    by_cases ha : ∃ i, a i < d j ∧ 0 < v i
    · obtain ⟨i,hi,hvi⟩ := ha
      right
      apply Finset.sum_congr rfl
      intro k _
      rw [(hG k j).2.2]
      by_cases hk : a k < d j
      · simp [hk]
      · have ho : a i < a k := hi.trans_le (le_of_not_gt hk)
        have hwk : w k = 0 := by
          by_contra hn
          have h := hord i k ho (lt_of_le_of_ne (hw k).1 (Ne.symm hn))
          dsimp [v] at hvi
          linarith
        simp [hk,hwk]
    · left
      apply Finset.sum_eq_zero
      intro i _
      rw [(hG i j).2.2]
      by_cases hi : a i < d j
      · have hn : v i = 0 := le_antisymm (le_of_not_gt fun h => ha ⟨i,hi,h⟩) (hv i)
        simp [hi,hn]
      · simp [hi]
  obtain ⟨y,z,c,hy,hmove⟩ := balanced_move G (fun i j => (hG i j).2.1) hl hlb hbu
    v w hv (fun i => (hw i).1) hbal hc
  rw [hvw] at hmove
  let T := insert 0 S
  let single (t : ℝ) (f : ι → ℝ) (s : ℝ) (i : ι) := if s = t then f i else 0
  let X (s : ℝ) := single l y s + single u z s + single 0 c s
  have hs (t : ℝ) (ht : t ∈ T) (f : ι → ℝ) (i : ι) : ∑ s ∈ T, single t f s i = f i := by
    simp [single,ht]
  have hsBet (t : ℝ) (ht : t ∈ T) (f : ι → ℝ) :
      ∑ s ∈ T, G.bet s (single t f s) = G.bet t f := by
    rw [Finset.sum_eq_single t]
    · simp [single]
    · intro s _ h
      simp [single,h,River.bet,River.n,River.e]
    · exact fun h => (h ht).elim
  have h0 : (0 : ℝ) ∈ T := Finset.mem_insert_self _ _
  refine ⟨X,fun s i => ?_,fun i => ?_,?_⟩
  · have hnn (t : ℝ) (f : ι → ℝ) (hf : 0 ≤ f i) : 0 ≤ single t f s i := by
      dsimp [single]
      split <;> positivity
    exact add_nonneg (add_nonneg (hnn l y (hy i).1) (hnn u z (hy i).2.1))
      (hnn 0 c (hy i).2.2.1)
  · change ∑ s ∈ T, (single l y s i + single u z s i + single 0 c s i) = x i
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hs l hg.1,hs u hg.2.1,hs 0 h0,(hy i).2.2.2]
    exact congrFun hvw i
  · have hsum := Finset.sum_le_sum (s := T) fun s _ =>
      (add_le_add_left (G.bet_add_le s (single l y s) (single u z s)) _).trans
        (G.bet_add_le s (single l y s + single u z s) (single 0 c s))
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hsBet l hg.1,hsBet u hg.2.1,
      hsBet 0 h0] at hsum
    have hmass : 0 ≤ ∑ j, G.q j * G.n x j := Finset.sum_nonneg fun j _ =>
      mul_nonneg (G.q_pos j).le (by simpa [River.n, (fun i => (hG i j).2.1)] using hX)
    exact hmove.trans (add_le_add hsum (mul_le_mul_of_nonneg_right (le_maxGap indepBound hg) hmass))

/-- The game with a strong and a weak IP hand, and an OOP hand between them or a trap of probability `z`. -/
private def sharpGame (b z : ℝ) (hb : 0 < b) (hz : 0 < z) (hz1 : z < 1) : River (Fin 2) (Fin 2) where
  p := ![(1+b)/(1+2*b), b/(1+2*b)]
  q := ![1-z, z]
  N := fun _ _ => 1
  E := ![![0,1],![1,1]]
  p_pos := by
    intro i
    fin_cases i <;> simp <;> positivity
  q_pos := by
    intro j
    fin_cases j <;> simp <;> linarith
  E_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  E_le := by intro i j; fin_cases i <;> fin_cases j <;> simp
  mass_pos := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have h1 : 0 < (1+b)/(1+2*b) := by positivity
    have h2 : 0 < b/(1+2*b) := by positivity
    nlinarith

/-- The value of a bet in this game. -/
private theorem sharp_bet {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (hz1 : z < 1) (s : ℝ) (x : Fin 2 → ℝ) :
    (sharpGame b z hb hz hz1).bet s x =
      (1-z) * min (x 0 + x 1) ((1+s)*(x 0 + x 1) - (1+2*s)*x 1) +
      z * min (x 0 + x 1) (-s*(x 0 + x 1)) := by
  have e : (1+s)*(x 0 + x 1) - (1+2*s)*(x 0 + x 1) = -s*(x 0 + x 1) := by ring
  simp [River.bet, River.n, River.e, sharpGame, Fin.sum_univ_two, e]

/-- Theorem 3, sharpness: the two-by-two game loses the bound of the gap. -/
theorem independent_sharp {B l u : ℝ} {S : Finset ℝ} (hS : Menu B S) (hg : IsGap S l u) :
    ∃ G : River (Fin 2) (Fin 2), G.IndepNoTies ∧ indepBound l u ≤ G.loss B S := by
  have hl := hg.nonneg hS
  have hlu := hg.2.2.1
  have hu : 0 < u := hl.trans_lt hlu
  obtain ⟨-, huB⟩ := hS.2 u (hg.mem_right hS)
  set s₁ := √(1+2*l) with hs₁
  set s₂ := √(1+2*u) with hs₂
  have e₁ : s₁^2 = 1+2*l := Real.sq_sqrt (by linarith)
  have e₂ : s₂^2 = 1+2*u := Real.sq_sqrt (by linarith)
  have p₁ : 0 < s₁ := Real.sqrt_pos.2 (by linarith)
  have h12 : s₁ < s₂ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have p₂ : 0 < s₂ := p₁.trans h12
  -- the size of the paper: `1 + 2b = √((1+2l)(1+2u))`
  let b := (s₁*s₂-1)/2
  have eb : 1+2*b = s₁*s₂ := by dsimp [b]; ring
  have hlb : l < b := by nlinarith only [eb, e₁, mul_lt_mul_of_pos_left h12 p₁]
  have hbu : b < u := by nlinarith only [eb, e₂, mul_lt_mul_of_pos_right h12 p₂]
  have hb : 0 < b := by linarith
  let z := 1/(2*(1+l)*(1+u))
  have hD : 0 < (1+l)*(1+u) := by positivity
  have hzD : 2*z*((1+l)*(1+u)) = 1 := by dsimp [z]; field_simp
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z < 1 := by
    have : 1 ≤ (1+l)*(1+u) := by nlinarith only [mul_nonneg hl hu.le, hl, hu]
    nlinarith only [hzD, this, mul_le_mul_of_nonneg_left this hz.le]
  let G := sharpGame b z hb hz hz1
  have hG : G.IndepNoTies := by
    refine ⟨![2,0], ![1,3], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [G, sharpGame]; norm_num
  have hb2 : 0 < 1+2*b := by linarith
  have hp : (1+b)/(1+2*b) + b/(1+2*b) = 1 := by field_simp; ring
  have hmass : G.mass = 1 := by
    simp only [River.mass, G, sharpGame, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    linear_combination hp
  refine ⟨G, hG, ?_⟩
  -- betting everything at `b`
  have hall : (1-z) - z*b ≤ G.valueAll B := by
    let x (s : ℝ) := if s = b then G.p else fun _ => 0
    have hplan : x ∈ G.plans {b} := by
      refine ⟨fun s i => ?_, fun i => ?_⟩
      · by_cases h : s = b <;> simp [x, h, (G.p_pos i).le]
      · simp [x, Finset.sum_insert, hb.ne]
    have hx := G.le_value hplan
    have hh := G.value_le_valueAll (S := {b}) (B := B) (by
      intro s hs
      rw [Finset.mem_singleton] at hs
      subst s
      exact ⟨hb, hbu.le.trans huB⟩)
    rw [Finset.sum_insert (by simpa using hb.ne), Finset.sum_singleton, hmass, div_one] at hx
    have h0 : G.bet 0 (x 0) = 0 := by
      have : x 0 = 0 := by simp only [x, ite_eq_right hb.ne]; rfl
      rw [this, G.bet_zero_vector]
    have hbb : G.bet b (x b) = (1-z) - z*b := by
      have hxb : x b = G.p := ite_eq_left rfl
      rw [hxb, sharp_bet]
      have h0' : G.p 0 = (1+b)/(1+2*b) := rfl
      have h1' : G.p 1 = b/(1+2*b) := rfl
      rw [h0', h1', hp, show (1+b)*1 - (1+2*b)*(b/(1+2*b)) = 1 by field_simp; ring, min_self,
        min_eq_right (by linarith)]
      ring
    rw [h0, hbb] at hx
    linarith
  -- prices: the strong hand is worth `lam`, the weak hand nothing
  let lam := 1 - z + l*u/((1+l)*(1+u))
  have hlam : 0 ≤ l*u/((1+l)*(1+u)) := by positivity
  have hbet (s : ℝ) (hs : s ∈ insert 0 S) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) :
      G.bet s x ≤ lam * x 0 := by
    have hs0 : 0 ≤ s := by
      rcases Finset.mem_insert.1 hs with rfl | hs'
      · exact le_rfl
      · exact (hS.2 s hs').1.le
    have h0 := hx 0
    have h1 := hx 1
    rw [sharp_bet]
    have ht : z * min (x 0 + x 1) (-s*(x 0 + x 1)) ≤ z*(-s*(x 0 + x 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hz.le
    rcases le_total 1 (z*(1+s)) with hc | hc
    · have hm : (1-z) * min (x 0 + x 1) ((1+s)*(x 0 + x 1) - (1+2*s)*x 1) ≤ (1-z)*(x 0 + x 1) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h3 := mul_nonneg (show 0 ≤ z*(1+s) - 1 by linarith) h1
      have h4 := mul_nonneg (mul_nonneg hz.le hs0) h0
      have h5 := mul_nonneg hlam h0
      dsimp only [lam]
      nlinarith only [ht, hm, h3, h4, h5]
    · have ht0 : 0 ≤ s/(1+s) := by positivity
      have ht1 : s/(1+s) ≤ 1-z := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have h1s : 1+s ≠ 0 := by linarith
      have hm1 := mul_le_mul_of_nonneg_left
        (min_le_left (x 0 + x 1) ((1+s)*(x 0 + x 1) - (1+2*s)*x 1)) ht0
      have hm2 := mul_le_mul_of_nonneg_left
        (min_le_right (x 0 + x 1) ((1+s)*(x 0 + x 1) - (1+2*s)*x 1)) (sub_nonneg.2 ht1)
      have hgap : s/(1+s) - 2*z*s ≤ l*u/((1+l)*(1+u)) := by
        have hprod : 0 ≤ (s-l)*(s-u) := by
          rcases hg.2.2.2 s hs with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith)
        have hid : l*u/((1+l)*(1+u)) - (s/(1+s) - 2*z*s) = (s-l)*(s-u)/((1+l)*(1+u)*(1+s)) := by
          dsimp only [z]
          field_simp
          ring
        have := div_nonneg hprod (show 0 ≤ (1+l)*(1+u)*(1+s) by positivity)
        linarith
      have h5 := mul_le_mul_of_nonneg_right hgap h0
      have hid : s/(1+s) * (x 0 + x 1) + (1-z-s/(1+s)) * ((1+s)*(x 0 + x 1) - (1+2*s)*x 1) +
          z*(-s*(x 0 + x 1)) = (1 - z + (s/(1+s) - 2*z*s)) * x 0 := by
        field_simp
        ring
      dsimp only [lam]
      linarith only [ht, hm1, hm2, h5, hid]
  have hval : G.value S ≤ lam * ((1+b)/(1+2*b)) := by
    apply G.value_le
    intro x hx
    rw [hmass, mul_one]
    refine (Finset.sum_le_sum fun s hs => hbet s hs (x s) (hx.1 s)).trans ?_
    rw [← Finset.mul_sum, hx.2 0]
    exact le_rfl
  have hfin : (1-z) - z*b - lam*((1+b)/(1+2*b)) = indepBound l u := by
    have h1 : (1-z) - z*b - lam*((1+b)/(1+2*b)) = (b-l)*(u-b)/((1+2*b)*((1+l)*(1+u))) := by
      dsimp only [lam, z]
      field_simp
      ring
    have h2 : 4*((b-l)*(u-b)) = (s₂-s₁)^2*(1+2*b) := by
      have el : l = (s₁^2-1)/2 := by linarith
      have eu : u = (s₂^2-1)/2 := by linarith
      rw [eb, el, eu]
      dsimp only [b]
      ring
    rw [h1, indepBound_eq hl hlu, ← hs₁, ← hs₂, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((1+l)*(1+u)) * h2
  unfold River.loss
  linarith

/-- Theorem 3 of the paper. -/
theorem independent : Statements.Independent := by
  intro B S hS
  obtain ⟨l, u, hg, hm⟩ := exists_maxGap hS indepBound
  obtain ⟨G, hG, hle⟩ := independent_sharp hS hg
  have he : G.loss B S = maxGap S indepBound :=
    le_antisymm (independent_upper G hG hS) (hm ▸ hle)
  refine ⟨⟨⟨2, 2, G, hG, he.symm⟩, ?_⟩, ⟨G, hG, he⟩, fun l u hl hlu => indepBound_eq hl hlu⟩
  rintro _ ⟨m, n, G, hG, rfl⟩
  exact independent_upper G hG hS

end
end BetSizing
