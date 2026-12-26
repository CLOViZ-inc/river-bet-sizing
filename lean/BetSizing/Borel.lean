import BetSizing.Value

namespace BetSizing
open Set MeasureTheory
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 4000000

namespace River
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (G : River ι κ)

private theorem checkPay_nonneg (i : ι) : 0 ≤ G.checkPay i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (G.q_pos j).le (sub_nonneg.mpr (G.E_le i j))

/-- A best reply to the finite game's optimal calls produces feasible prices. -/
private theorem finitePrices (S : Finset ℝ) (hS : ∀ s ∈ S, 0 < s)
    (c : ℝ → κ → ℝ) (hc : ∀ x ∈ G.plans S, G.payoff S x c ≤ G.value S) :
    ∃ L : ι → ℝ, (∀ i, G.checkPay i ≤ L i) ∧
      (∀ s ∈ S, ∀ i, G.handPay i s (c s) ≤ L i) ∧
      ∑ i, G.p i * L i ≤ G.value S * G.mass := by
  classical
  let pay (s : ℝ) (i : ι) := if s = 0 then G.checkPay i else G.handPay i s (c s)
  have hmax (i : ι) : ∃ b ∈ insert 0 S, ∀ s ∈ insert 0 S, pay s i ≤ pay b i :=
    Finset.exists_max_image _ (fun s => pay s i) ⟨0, Finset.mem_insert_self _ _⟩
  choose b hb hopt using hmax
  let x (s : ℝ) (i : ι) := if s = b i then G.p i else 0
  have hx : x ∈ G.plans S := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · dsimp [x]
      split
      · exact (G.p_pos i).le
      · rfl
    · simp only [x, Finset.sum_ite_eq', hb, ite_eq_left]
  refine ⟨fun i => pay (b i) i, fun i => ?_, fun s hs i => ?_, ?_⟩
  · simpa only [pay, ite_eq_left rfl] using hopt i 0 (Finset.mem_insert_self _ _)
  · simpa only [pay, ite_eq_right (hS s hs).ne'] using hopt i s (Finset.mem_insert_of_mem hs)
  have he : (∑ s ∈ insert 0 S, ∑ i, x s i * pay s i) = ∑ i, G.p i * pay (b i) i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [x, ite_mul, zero_mul, Finset.sum_ite_eq', hb, ite_eq_left]
  rw [← he, Finset.sum_insert (show 0 ∉ S from fun h => (lt_irrefl 0) (hS 0 h))]
  simp only [pay, ite_eq_left rfl]
  have he' : ∑ s ∈ S, ∑ i, x s i * pay s i = ∑ s ∈ S, ∑ i, x s i * G.handPay i s (c s) :=
    Finset.sum_congr rfl fun s hs => by simp only [pay, ite_eq_right (hS s hs).ne']
  -- Rewrite the positive-size terms, where the checking branch is absent.
  change (∑ i, x 0 i * G.checkPay i) + (∑ s ∈ S, ∑ i, x s i * pay s i) ≤ _
  rw [he']
  exact (div_le_iff₀ (show 0 < G.mass from G.mass_pos)).mp (hc x hx)

private def callBox (κ : Type*) : Set (κ → ℝ) := Icc 0 1

private def witnesses (s : ℝ) (L : ι → ℝ) : Set (κ → ℝ) :=
  {c | ∀ i, G.handPay i s c ≤ L i}

private lemma witnesses_closed (s : ℝ) (L : ι → ℝ) : IsClosed (G.witnesses s L) := by
  have h (i : ι) : IsClosed {c : κ → ℝ | G.handPay i s c ≤ L i} := by
    apply isClosed_le _ continuous_const
    unfold handPay
    fun_prop
  convert isClosed_iInter h using 1
  ext c
  simp [witnesses]

private lemma handPay_mix (s : ℝ) (i : ι) (x y : κ → ℝ) {a b : ℝ} (hab : a+b=1) :
    G.handPay i s (a • x + b • y) = a * G.handPay i s x + b * G.handPay i s y := by
  simp only [handPay, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination -G.q j * G.N i j * hab

private lemma handPay_cont (i : ι) :
    Continuous (fun p : ℝ × (κ → ℝ) => G.handPay i p.1 p.2) := by
  unfold handPay
  fun_prop

/-- Intersect the closed price constraints on the compact price box. -/
private theorem allPrices {ι κ : Type} [Fintype ι] [Fintype κ] (G : River ι κ) (B : ℝ) :
    ∃ L : ι → ℝ, (∀ i, G.checkPay i ≤ L i) ∧
      (∑ i, G.p i * L i ≤ G.mass * G.valueAll B) ∧
      ∀ s ∈ Ioc 0 B, (callBox κ ∩ G.witnesses s L).Nonempty := by
  classical
  let P : Set (ι → ℝ) := Icc 0 (fun i => G.mass / G.p i)
  let C := callBox κ
  have : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_Icc
  let budget : Set (ι → ℝ) :=
    {L | (∀ i, G.checkPay i ≤ L i) ∧ ∑ i, G.p i * L i ≤ G.mass * G.valueAll B}
  have hb : IsClosed budget := by
    have h (i : ι) : IsClosed {L : ι → ℝ | G.checkPay i ≤ L i} :=
      isClosed_le continuous_const (continuous_apply i)
    have hh : IsClosed {L : ι → ℝ | ∑ i, G.p i * L i ≤ G.mass * G.valueAll B} := by
      apply isClosed_le _ continuous_const
      fun_prop
    convert (isClosed_iInter h).inter hh using 1
    ext L
    simp [budget]
  let K (s : Ioc (0 : ℝ) B) : Set (ι → ℝ) := {L | (C ∩ G.witnesses s L).Nonempty}
  have hk (s : Ioc (0 : ℝ) B) : IsClosed (K s) := by
    let X : Set ((ι → ℝ) × C) := ⋂ i, {a | G.handPay i s (a.2 : κ → ℝ) ≤ a.1 i}
    have hh (i : ι) : IsClosed {a : (ι → ℝ) × C | G.handPay i s (a.2 : κ → ℝ) ≤ a.1 i} := by
      apply isClosed_le
      · exact (G.handPay_cont i).comp (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd))
      · fun_prop
    convert isClosedMap_fst_of_compactSpace X (isClosed_iInter hh) using 1
    ext L
    constructor
    · rintro ⟨c, hc, hw⟩
      exact ⟨(L, ⟨c, hc⟩), by simpa [X, witnesses] using hw, rfl⟩
    · rintro ⟨⟨_, c⟩, he, rfl⟩
      exact ⟨c, c.property, by simpa [X, witnesses] using he⟩
  have hcompact : IsCompact (P ∩ budget) := isCompact_Icc.inter_right hb
  have hfinite (T : Finset (Ioc (0 : ℝ) B)) : ((P ∩ budget) ∩ ⋂ s ∈ T, K s).Nonempty := by
    let F := T.image Subtype.val
    have hF (s : ℝ) (hs : s ∈ F) : 0 < s ∧ s ≤ B := by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      exact t.property
    obtain ⟨_, _, c, hc, _, _, ho⟩ := value_theorem G F (fun s hs => (hF s hs).1)
    obtain ⟨L, hL₀, hLF, hL⟩ := G.finitePrices F (fun s hs => (hF s hs).1) c ho
    have hLpos i := (G.checkPay_nonneg i).trans (hL₀ i)
    have hF₁ : G.value F ≤ 1 := by
      apply G.value_le
      intro x hx
      rw [one_mul]
      exact (Finset.sum_le_sum fun _ _ => G.bet_le _).trans (G.deal_sum hx).le
    have hLf : ∑ i, G.p i * L i ≤ G.mass := hL.trans (by
      simpa using mul_le_mul_of_nonneg_right hF₁ (show 0 ≤ G.mass from G.mass_pos.le))
    refine ⟨L, ⟨⟨hLpos, fun i => ?_⟩, ⟨hL₀, ?_⟩⟩, ?_⟩
    · apply (le_div_iff₀ (G.p_pos i)).2
      rw [mul_comm]
      exact (Finset.single_le_sum (f := fun j => G.p j * L j)
        (fun j _ => mul_nonneg (G.p_pos j).le (hLpos j)) (Finset.mem_univ i)).trans hLf
    · rw [mul_comm]
      exact hL.trans (mul_le_mul_of_nonneg_right (G.value_le_valueAll hF)
        (show 0 ≤ G.mass from G.mass_pos.le))
    · simp only [Set.mem_iInter]
      intro s hs
      exact ⟨c s, ⟨fun j => (hc s j).1, fun j => (hc s j).2⟩,
        hLF s (Finset.mem_image_of_mem _ hs)⟩
  obtain ⟨L, ⟨_, hL₀, hL⟩, hK⟩ := hcompact.inter_iInter_nonempty K hk hfinite
  exact ⟨L, hL₀, hL, fun s hs => Set.mem_iInter.mp hK ⟨s, hs⟩⟩

/-- Squared Euclidean norm has a unique minimum on each witness polytope. -/
private theorem selectCalls (B : ℝ) (L : ι → ℝ)
    (hL : ∀ s ∈ Ioc 0 B, (callBox κ ∩ G.witnesses s L).Nonempty) :
    ∃ c : ℝ → κ → ℝ, Measurable c ∧ (∀ s, c s ∈ callBox κ) ∧
      ∀ s ∈ Ioc 0 B, c s ∈ G.witnesses s L := by
  classical
  let C := callBox κ
  let K (s : ℝ) := C ∩ G.witnesses s L
  let d (c : κ → ℝ) := ∑ j, c j ^ 2
  have hd : Continuous d := by unfold d; fun_prop
  have hC : IsCompact C := isCompact_Icc
  have hK (s : ℝ) : IsCompact (K s) := hC.inter_right (G.witnesses_closed s L)
  have minExists (s : Ioc (0 : ℝ) B) : ∃ c ∈ K s, IsMinOn d (K s) c :=
    (hK s).exists_isMinOn (hL s s.property) hd.continuousOn
  choose c hc hmin using minExists
  have uniq (s : Ioc (0 : ℝ) B) {y : κ → ℝ} (hy : y ∈ K s) (he : d y ≤ d (c s)) : y = c s := by
    let a : ℝ := 1/2
    have ha : 0 ≤ a := by norm_num [a]
    have haa : a+a=1 := by norm_num [a]
    let m := a • c s + a • y
    have hm : m ∈ K s := by
      refine ⟨convex_Icc (0 : κ → ℝ) 1 (hc s).1 hy.1 ha ha haa, fun i => ?_⟩
      rw [G.handPay_mix _ _ _ _ haa]
      have h₁ := mul_le_mul_of_nonneg_left ((hc s).2 i) ha
      have h₂ := mul_le_mul_of_nonneg_left (hy.2 i) ha
      have h₃ : a * L i + a * L i = L i := by rw [← add_mul, haa, one_mul]
      linarith
    have hm' : d (c s) ≤ d m := hmin s hm
    have eq : d m = (d (c s) + d y)/2 - (∑ j, (c s j-y j)^2)/4 := by
      simp only [d, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp [m, a]; ring
    have hz : ∑ j, (c s j-y j)^2 ≤ 0 := by linarith
    funext j
    have hj := Finset.single_le_sum (f := fun j => (c s j-y j)^2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
    nlinarith [hz, hj, sq_nonneg (c s j-y j)]
  -- Sublevel sets of the minimum over K(s) intersected with a closed set.
  let H (A : Set (κ → ℝ)) (q : ℚ) := {s : ℝ | ∃ y ∈ K s ∩ A, d y ≤ q}
  have hH (A : Set (κ → ℝ)) (hA : IsClosed A) (q : ℚ) : IsClosed (H A q) := by
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC
    let W : Set (ℝ × C) := (⋂ i, {p | G.handPay i p.1 (p.2 : κ → ℝ) ≤ L i}) ∩
      {p | (p.2 : κ → ℝ) ∈ A} ∩ {p | d (p.2 : κ → ℝ) ≤ q}
    have hW₀ (i : ι) : IsClosed {p : ℝ × C | G.handPay i p.1 (p.2 : κ → ℝ) ≤ L i} := by
      apply isClosed_le _ continuous_const
      exact (G.handPay_cont i).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    have hcont : Continuous (fun p : ℝ × C => (p.2 : κ → ℝ)) := by fun_prop
    have hW : IsClosed W := ((isClosed_iInter hW₀).inter (hA.preimage hcont)).inter
      (isClosed_le (hd.comp hcont) continuous_const)
    convert isClosedMap_fst_of_compactSpace W hW using 1
    ext s
    constructor
    · rintro ⟨y, ⟨⟨hyC, hyK⟩, hyA⟩, hyq⟩
      exact ⟨(s, ⟨y, hyC⟩), ⟨⟨Set.mem_iInter.mpr hyK, hyA⟩, hyq⟩, rfl⟩
    · rintro ⟨⟨_, y⟩, ⟨⟨hyK, hyA⟩, hyq⟩, rfl⟩
      exact ⟨y, ⟨⟨y.property, Set.mem_iInter.mp hyK⟩, hyA⟩, hyq⟩
  have cut (s : Ioc (0 : ℝ) B) (A : Set (κ → ℝ)) (hA : IsClosed A) :
      c s ∉ A ↔ ∃ q : ℚ, s.val ∈ H univ q ∧ s.val ∉ H A q := by
    constructor
    · intro hs
      by_cases hne : (K s ∩ A).Nonempty
      · obtain ⟨y, hy, hym⟩ := ((hK s).inter_right hA).exists_isMinOn hne hd.continuousOn
        have hlt : d (c s) < d y := by
          apply lt_of_not_ge
          intro he
          exact hs (uniq s hy.1 he ▸ hy.2)
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
        refine ⟨q, ⟨c s, ⟨hc s, mem_univ _⟩, hq₁.le⟩, ?_⟩
        rintro ⟨v, hv, hvq⟩
        exact hq₂.not_ge ((hym hv).trans hvq)
      · obtain ⟨q, hq⟩ := exists_rat_gt (d (c s))
        exact ⟨q, ⟨c s, ⟨hc s, mem_univ _⟩, hq.le⟩, fun ⟨v, hv, _⟩ => hne ⟨v, hv⟩⟩
    · rintro ⟨q, ⟨y, hy, hyq⟩, hnone⟩ hcA
      exact hnone ⟨c s, ⟨hc s, hcA⟩, (hmin s hy.1).trans hyq⟩
  let f (s : ℝ) := if hs : s ∈ Ioc 0 B then c ⟨s, hs⟩ else 0
  refine ⟨f, measurable_of_isClosed fun A hA => ?_, fun s => ?_, fun s hs => ?_⟩
  · apply MeasurableSet.of_compl
    have hrep : (f ⁻¹' A)ᶜ =
        (Ioc 0 B ∩ ⋃ q : ℚ, H univ q \ H A q) ∪ (if (0 : κ → ℝ) ∈ A then ∅ else (Ioc 0 B)ᶜ) := by
      ext s
      by_cases hs : s ∈ Ioc 0 B
      · have hf : f s = c ⟨s, hs⟩ := dite_eq_left hs
        simp only [mem_compl_iff, mem_preimage, hf, mem_union, mem_inter_iff, mem_iUnion, mem_sdiff]
        rw [cut ⟨s, hs⟩ A hA]
        constructor
        · intro h
          exact Or.inl ⟨hs, h⟩
        · rintro (⟨_, h⟩ | h)
          · exact h
          · exfalso
            split_ifs at h
            · exact h
            · exact h hs
      · have hf : f s = 0 := dite_eq_right hs
        simp only [mem_compl_iff, mem_preimage, hf, mem_union, mem_inter_iff, mem_iUnion, mem_sdiff]
        by_cases h₀ : (0 : κ → ℝ) ∈ A <;> simp [h₀, hs]
    rw [hrep]
    apply (measurableSet_Ioc.inter (MeasurableSet.iUnion fun q =>
      (hH univ isClosed_univ q).measurableSet.diff (hH A hA q).measurableSet)).union
    split
    · exact MeasurableSet.empty
    · exact measurableSet_Ioc.compl
  · unfold f
    split
    · exact (hc _).1
    · exact ⟨le_rfl, fun j => by norm_num⟩
  · have hf : f s = c ⟨s, hs⟩ := dite_eq_left hs
    rw [hf]
    exact (hc ⟨s, hs⟩).2

end River

theorem borelStrategy : Statements.BorelStrategy := by
  classical
  intro ι κ _ _ G B hB
  refine ⟨?_, ?_⟩
  · apply isLUB_csSup
    · exact ⟨G.value ∅, ∅, by simp, rfl⟩
    · refine ⟨1, ?_⟩
      rintro _ ⟨F, _, rfl⟩
      apply G.value_le
      intro x hx
      rw [one_mul]
      exact (Finset.sum_le_sum fun _ _ => G.bet_le _).trans (G.deal_sum hx).le
  obtain ⟨L, hL₀, hbudget, hL⟩ := G.allPrices B
  obtain ⟨c, hc, hcb, hcw⟩ := G.selectCalls B L hL
  refine ⟨c, fun j => (measurable_pi_apply j).comp hc,
    fun s j => ⟨(hcb s).1 j, (hcb s).2 j⟩, ?_⟩
  intro μ hsupport hmass
  apply (div_le_iff₀ (show 0 < G.mass from G.mass_pos)).2
  rw [mul_comm]
  apply le_trans _ hbudget
  apply Finset.sum_le_sum
  intro i _
  have : IsFiniteMeasure (μ i) := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  let ν := (μ i).restrict (Ioc 0 B)
  let f (s : ℝ) := G.handPay i s (c s)
  have hf : Measurable f := by
    unfold f River.handPay
    have h (j : κ) : Measurable (fun s => c s j) := (measurable_pi_apply j).comp hc
    fun_prop
  have hCompact : IsCompact (Icc (0 : ℝ) B ×ˢ River.callBox κ) := isCompact_Icc.prod isCompact_Icc
  have hCont : Continuous (fun p : ℝ × (κ → ℝ) => ‖G.handPay i p.1 p.2‖) := by
    unfold River.handPay
    fun_prop
  obtain ⟨R, hR⟩ := (hCompact.image hCont).bddAbove
  have hAE : ∀ᵐ s ∂ν, s ∈ Ioc 0 B := ae_restrict_mem measurableSet_Ioc
  have hInt : Integrable f ν := by
    apply (integrable_const R).mono' hf.aestronglyMeasurable
    filter_upwards [hAE] with s hs
    exact hR ⟨(s, c s), ⟨⟨hs.1.le, hs.2⟩, hcb s⟩, rfl⟩
  have hIntegral : (∫ s in Ioc 0 B, f s ∂μ i) ≤ ((μ i (Ioc 0 B)).toReal) * L i := by
    calc
      _ ≤ ∫ _ : ℝ, L i ∂ν := integral_mono_ae hInt (integrable_const _) (by
        filter_upwards [hAE] with s hs
        exact hcw s hs i)
      _ = _ := by simp [ν, integral_const, measureReal_def]
  have hopen : ({0} : Set ℝ) ∪ Ioc 0 B = Icc 0 B := by
    ext s
    simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Icc]
    constructor
    · rintro (rfl | ⟨hs, hsb⟩)
      · exact ⟨le_rfl, hB.le⟩
      · exact ⟨hs.le, hsb⟩
    · exact fun ⟨hs, hsb⟩ => hs.eq_or_lt.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h, hsb⟩)
  have hsplit : μ i {0} + μ i (Ioc 0 B) = ENNReal.ofReal (G.p i) := by
    have hdisj : Disjoint ({0} : Set ℝ) (Ioc 0 B) := by simp
    rw [← measure_union hdisj measurableSet_Ioc, hopen, ← hmass i]
    rw [← measure_add_measure_compl (μ := μ i) (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) B)),
      hsupport i, add_zero]
  have hreal : (μ i {0}).toReal + (μ i (Ioc 0 B)).toReal = G.p i := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsplit,
      ENNReal.toReal_ofReal (G.p_pos i).le]
  calc
    _ ≤ (μ i {0}).toReal * L i + (μ i (Ioc 0 B)).toReal * L i :=
      add_le_add (mul_le_mul_of_nonneg_left (hL₀ i) ENNReal.toReal_nonneg) hIntegral
    _ = _ := by rw [← add_mul, hreal]

end
end BetSizing
