import BetSizing.Basic
import BetSizing.Statements

namespace BetSizing
open scoped BigOperators
open Set

noncomputable section
set_option maxHeartbeats 5000000

namespace River

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

theorem sum_handPay (s : ℝ) (x : ι → ℝ) (c : κ → ℝ) :
    ∑ i, x i * G.handPay i s c =
    ∑ j, G.q j * ((1 - c j) * G.n x j +
      c j * ((1 + s) * G.n x j - (1 + 2 * s) * G.e x j)) := by
  have h (j : κ) : G.q j * ((1 - c j) * G.n x j + c j * ((1 + s) * G.n x j - (1 + 2 * s) * G.e x j)) =
      ∑ i, x i * (G.q j * ((1 - c j) * G.N i j + c j * ((1 + s) * (G.N i j - G.E i j) - s * G.E i j))) := by
    simp only [n, e, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h, handPay, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_checkPay (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, x i * G.checkPay i = G.bet 0 x := by
  rw [G.bet_zero hx]
  simp only [checkPay, n, e, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), Finset.sum_comm (s := (Finset.univ : Finset ι))]
  congr 1 <;> (apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring)

theorem bet_le_call (s : ℝ) (x : ι → ℝ) {c : κ → ℝ}
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1) : G.bet s x ≤ ∑ i, x i * G.handPay i s c := by
  rw [G.sum_handPay]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (G.q_pos j).le
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (G.n x j)
    ((1+s)*G.n x j-(1+2*s)*G.e x j)) (sub_nonneg.mpr (hc j).2)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (G.n x j)
    ((1+s)*G.n x j-(1+2*s)*G.e x j)) (hc j).1
  linarith

private def bestCall (s : ℝ) (x : ι → ℝ) (j : κ) : ℝ :=
  if G.n x j ≤ (1+s)*G.n x j - (1+2*s)*G.e x j then 0 else 1

private theorem bestCall_bounds (s : ℝ) (x : ι → ℝ) (j : κ) :
    0 ≤ G.bestCall s x j ∧ G.bestCall s x j ≤ 1 := by
  unfold bestCall
  split <;> norm_num

private theorem sum_bestCall (s : ℝ) (x : ι → ℝ) :
    ∑ i, x i * G.handPay i s (G.bestCall s x) = G.bet s x := by
  rw [G.sum_handPay]
  apply Finset.sum_congr rfl
  intro j _
  unfold bestCall
  split_ifs with h
  · simp [min_eq_left h]
  · simp [min_eq_right (le_of_not_ge h)]

/-- Weak duality with one price per IP hand. -/
theorem value_le_prices {S : Finset ℝ} {U : ι → ℝ} (h₀ : ∀ i, G.checkPay i ≤ U i)
    (h : ∀ s ∈ S, ∃ c : κ → ℝ, (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧
      ∀ i, G.handPay i s c ≤ U i) :
    G.value S ≤ (∑ i, G.p i * U i) / G.mass := by
  apply G.value_le
  intro x hx
  rw [div_mul_cancel₀ _ (show G.mass ≠ 0 from G.mass_pos.ne')]
  calc
    _ ≤ ∑ s ∈ insert 0 S, ∑ i, x s i * U i := by
      apply Finset.sum_le_sum
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [← G.sum_checkPay _ (hx.1 0)]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₀ i) (hx.1 0 i)
      · obtain ⟨c, hc, hcU⟩ := h s hs
        exact (G.bet_le_call _ _ hc).trans
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcU i) (hx.1 s i))
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hx.2 i]

end River

private theorem finitePlans_convex {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)
    (S : Finset ℝ) : Convex ℝ (G.finitePlans S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun s i => add_nonneg (mul_nonneg ha (hx.1 s i)) (mul_nonneg hb (hy.1 s i)), fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, ← add_mul, hab, one_mul]

/-- Sion's theorem on the two finite-coordinate strategy polytopes. -/
theorem value_theorem : Statements.Value := by
  classical
  intro ι κ _ _ G S hS
  let A := (↑(insert 0 S) : Type)
  let C := (↑S : Type)
  let z : A := ⟨0, Finset.mem_insert_self _ _⟩
  let inc (s : C) : A := ⟨s, Finset.mem_insert_of_mem s.property⟩
  let X := G.finitePlans S
  let Y : Set (C → κ → ℝ) := Set.Icc 0 1
  let f (c : C → κ → ℝ) (x : A → ι → ℝ) :=
    ((∑ i, x z i * G.checkPay i) + ∑ s : C, ∑ i, x (inc s) i * G.handPay i s (c s)) / G.mass
  obtain ⟨x₀, hx₀⟩ := G.plans_nonempty S
  have hX : X.Nonempty := ⟨_, G.restrict_plan hx₀⟩
  have hY : Y.Nonempty := ⟨0, le_rfl, by intro s j; norm_num⟩
  have cX : Convex ℝ X := finitePlans_convex G S
  have cY : Convex ℝ Y := convex_Icc _ _
  have fc (x : A → ι → ℝ) : Continuous (fun c => f c x) := by
    unfold f River.handPay
    fun_prop
  have fx (c : C → κ → ℝ) : Continuous (f c) := by
    unfold f
    fun_prop
  have linC (x : A → ι → ℝ) (c d : C → κ → ℝ) (a b : ℝ) (hab : a+b=1) :
      f (a • c + b • d) x = a * f c x + b * f d x := by
    have he : ∀ s : C, ∀ i, G.handPay i s ((a • c + b • d) s) =
        a * G.handPay i s (c s) + b * G.handPay i s (d s) := by
      intro s i
      simp only [River.handPay, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      linear_combination -G.q j * G.N i j * hab
    have hsum (s : C) : ∑ i, x (inc s) i * G.handPay i s ((a • c + b • d) s) =
        a * (∑ i, x (inc s) i * G.handPay i s (c s)) +
        b * (∑ i, x (inc s) i * G.handPay i s (d s)) := by
      simp only [he, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [f, hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (-(∑ i, x z i * G.checkPay i) / G.mass) * hab
  have linX (c : C → κ → ℝ) (x y : A → ι → ℝ) (a b : ℝ) :
      f c (a • x + b • y) = a * f c x + b * f c y := by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have qC (x : A → ι → ℝ) : QuasiconvexOn ℝ Y (fun c => f c x) :=
    (show ConvexOn ℝ Y (fun c => f c x) from
      ⟨cY, fun c _ d _ a b _ _ hab => (linC x c d a b hab).le⟩).quasiconvexOn
  have qX (c : C → κ → ℝ) : QuasiconcaveOn ℝ X (f c) :=
    (show ConcaveOn ℝ X (f c) from
      ⟨cX, fun x _ y _ a b _ _ _ => (linX c x y a b).ge⟩).quasiconcaveOn
  obtain ⟨c, hc, x, hx, hs⟩ := Sion.exists_isSaddlePointOn hY cY isCompact_Icc
    (fun x _ => (fc x).lowerSemicontinuous.lowerSemicontinuousOn Y) (fun x _ => qC x)
    cX hX (G.finitePlans_compact S)
    (fun c _ => (fx c).upperSemicontinuous.upperSemicontinuousOn X) (fun c _ => qX c)
  let call (s : ℝ) : κ → ℝ := if h : s ∈ S then c ⟨s, h⟩ else 0
  have callS (s : C) : call s = c s := dite_eq_left s.property
  have callB (s : ℝ) (j : κ) : 0 ≤ call s j ∧ call s j ≤ 1 := by
    unfold call
    split
    · exact ⟨hc.1 _ j, hc.2 _ j⟩
    · norm_num
  let plan := River.extendPlan x
  have hp : plan ∈ G.plans S := G.extend_plan hx
  have payoff_restrict (y : ℝ → ι → ℝ) (d : ℝ → κ → ℝ) :
      G.payoff S y d = f (fun s => d s) (fun s => y s) := by
    unfold River.payoff f
    rw [← Finset.sum_coe_sort S (fun s => ∑ i, y s i * G.handPay i s (d s))]
  have f_ext (y : ℝ → ι → ℝ) : G.payoff S y call = f c (fun s => y s) := by
    rw [payoff_restrict]
    exact congrArg (fun d => f d (fun s => y s)) (funext callS)
  have planA : (fun s : A => plan s) = x :=
    funext fun s => River.extendPlan_apply x s.property
  have minPay (y : ℝ → ι → ℝ) (hy : y ∈ G.plans S) :
      G.payoff S y (fun s => G.bestCall s (y s)) =
        (∑ s ∈ insert 0 S, G.bet s (y s)) / G.mass := by
    unfold River.payoff
    rw [Finset.sum_insert (show 0 ∉ S from fun hh => (lt_irrefl 0) (hS 0 hh)),
      G.sum_checkPay _ (hy.1 0)]
    simp only [G.sum_bestCall]
  have minLower (y : ℝ → ι → ℝ) (hy : y ∈ G.plans S) (d : ℝ → κ → ℝ)
      (hd : ∀ s j, 0 ≤ d s j ∧ d s j ≤ 1) :
      (∑ s ∈ insert 0 S, G.bet s (y s)) / G.mass ≤ G.payoff S y d := by
    unfold River.payoff
    rw [Finset.sum_insert (show 0 ∉ S from fun hh => (lt_irrefl 0) (hS 0 hh)),
      G.sum_checkPay _ (hy.1 0)]
    apply div_le_div_of_nonneg_right _ (show 0 ≤ G.mass from G.mass_pos.le)
    apply add_le_add_right
    exact Finset.sum_le_sum fun s _ => G.bet_le_call s (y s) (hd s)
  have upper (y : ℝ → ι → ℝ) (hy : y ∈ G.plans S) : G.payoff S y call ≤ f c x := by
    rw [f_ext]
    exact hs c hc _ (G.restrict_plan hy)
  have lower (d : ℝ → κ → ℝ) (hd : ∀ s j, 0 ≤ d s j ∧ d s j ≤ 1) :
      f c x ≤ G.payoff S plan d := by
    rw [payoff_restrict, planA]
    exact hs _ ⟨fun s j => (hd s j).1, fun s j => (hd s j).2⟩ x hx
  have hv : f c x = G.value S := by
    apply le_antisymm
    · exact (lower _ (fun s j => G.bestCall_bounds s (plan s) j)).trans
        ((minPay plan hp).le.trans (G.le_value hp))
    · obtain ⟨y, hy, hyv⟩ := G.exists_value S
      rw [← hyv]
      exact (minLower y hy call callB).trans (upper y hy)
  refine ⟨plan, hp, call, callB, ?_, ?_, ?_⟩
  · rwa [f_ext, planA]
  · intro d hd
    exact hv.ge.trans (lower d hd)
  · intro y hy
    exact (upper y hy).trans hv.le

end
end BetSizing
