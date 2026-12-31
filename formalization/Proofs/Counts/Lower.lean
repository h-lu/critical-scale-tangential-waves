module
public import Proofs.Counts.Dimension

/-! Orthogonal families give strict lower bounds on the real counts. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] {t : Option ℝ} {U f g : Field} {a : ℝ}

lemma directions_card {E : Type} [AddCommGroup E] [Module ℝ E] {P : E → Prop}
    (b : ι → E) (h : ∀ c : ι → ℝ, c ≠ 0 → P (∑ i, c i • b i)) :
    Directions ℝ P (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨fun j => b (e.symm j),fun c hc => ?_⟩
  have hne : c ∘ e ≠ 0 := fun he => hc (funext fun j => by simpa using congrFun he (e.symm j))
  have hh := h _ hne
  rw [← e.sum_comp (fun j => c j • b (e.symm j))]
  simpa only [Equiv.symm_apply_apply,Function.comp_apply] using hh

lemma diagonal_sum {c : ι → ℝ} {F : ι → ℝ} {j : ι} (hf : ∀ i, i ≠ j → F i = 0) :
    (∑ i, c i * F i) = c j * F j :=
  Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hi => by rw [hf i hi,mul_zero])

lemma combo_pair {b : ι → Field} (hb : ∀ i, L2Cell t (b i))
    (ho : ∀ i j, i ≠ j → pair t (b i) (b j) = 0) (c : ι → ℝ) (j : ι) :
    pair t (∑ i, c i • b i) (b j) = c j * pair t (b j) (b j) := by
  rw [pair_linear _ hb (hb j)]
  exact diagonal_sum (fun i hi => ho i j hi)

lemma combo_positive {b : ι → Field} (hb : ∀ i, L2Cell t (b i))
    (hp : ∀ i, 0 < pair t (b i) (b i)) (ho : ∀ i j, i ≠ j → pair t (b i) (b j) = 0)
    {c : ι → ℝ} (hc : c ≠ 0) :
    0 < pair t (∑ i, c i • b i) (∑ i, c i • b i) := by
  have hl : L2Cell t (∑ i, c i • b i) :=
    memLp_finsetSum' _ (fun i _ => (hb i).const_smul (c i))
  rw [pair_linear _ hb hl]
  simp_rw [pair_comm t (b _) (∑ i, c i • b i),combo_pair hb ho,← mul_assoc,← sq]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hp i).le)
    ⟨j,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hj) (hp j)⟩

theorem at_least_below {b : ι → Jet} (hU : Matched U)
    (hb : ∀ i, Below (CellForm t) (cellMass t) (cellQ t U) a (b i))
    (hm : ∀ i j, i ≠ j → pair t (b i).1 (b j).1 = 0)
    (he : ∀ i j, i ≠ j → energy t U (b i) (b j) = 0) :
    Directions ℝ (Below (CellForm t) (cellMass t) (cellQ t U) a) (Fintype.card ι) := by
  apply directions_card b
  intro c hc
  have hv := fun i => (hb i).1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  let w := ∑ i, c i • b i
  have hw : CellForm t w := CellForm.sum (hv j).pair.1.val _ (fun i _ => (hv i).smul _)
  have h1 (i) : pair t (b i).1 w.1 = c i * cellMass t (b i) := by
    rw [pair_comm]
    unfold w
    rw [pair_linear_jet c hv (hv i).l2,diagonal_sum (j := i) (fun k hk => hm k i hk),
      pair_self]
    rfl
  have h2 (i) : energy t U (b i) w = c i * cellQ t U (b i) := by
    rw [energy_comm]
    unfold w
    rw [energy_linear hU c hv (hv i),diagonal_sum (j := i) (fun k hk => he k i hk),
      energy_self]
  have h3 : cellMass t w = ∑ i, c i ^ 2 * cellMass t (b i) := by
    change sqMass _ w.1 = _
    rw [← pair_self,pair_linear_jet c hv hw.l2]
    exact Finset.sum_congr rfl fun i _ => by rw [h1,← mul_assoc,← sq]
  have h4 : cellQ t U w = ∑ i, c i ^ 2 * cellQ t U (b i) := by
    rw [← energy_self,energy_linear hU c hv hw]
    exact Finset.sum_congr rfl fun i _ => by rw [h2,← mul_assoc,← sq]
  refine ⟨hw,?_,?_⟩
  · change 0 < cellMass t w
    rw [h3]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hb i).2.1.le)
      ⟨j,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hj) (hb j).2.1⟩
  · change cellQ t U w < a * cellMass t w
    rw [h3,h4,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      rw [mul_left_comm a]
      exact mul_le_mul_of_nonneg_left (hb i).2.2.le (sq_nonneg _)
    · refine ⟨j,Finset.mem_univ _,?_⟩
      rw [mul_left_comm a]
      exact mul_lt_mul_of_pos_left (hb j).2.2 (sq_pos_of_ne_zero hj)


lemma CellKernel.zero (t : Option ℝ) (U : Field) (ha : Allowed t (0 : Field)) :
    CellKernel t U 0 := by
  refine ⟨contDiff_const,ha,MemLp.zero,fun x => ?_⟩
  simp [lap]

lemma CellKernel.add (h : CellKernel t U f) (k : CellKernel t U g) :
    CellKernel t U (f+g) := by
  refine ⟨h.1.add k.1,h.2.1.add k.2.1,h.2.2.1.add k.2.2.1,fun x => ?_⟩
  rw [lap_add h.1.contDiffAt k.1.contDiffAt,Pi.add_apply]
  linarith [h.2.2.2 x,k.2.2.2 x]

lemma CellKernel.smul (h : CellKernel t U f) (a : ℝ) : CellKernel t U (a • f) := by
  refine ⟨h.1.const_smul a,h.2.1.smul a,h.2.2.1.const_smul a,fun x => ?_⟩
  rw [lap_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [congrArg (fun r => a*r) (h.2.2.2 x)]

omit [Fintype ι] in
lemma CellKernel.sum {b : ι → Field} (ha : Allowed t f) (s : Finset ι)
    (h : ∀ i ∈ s, CellKernel t U (b i)) : CellKernel t U (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero t U ha.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem at_least_kernel {b : ι → Field} (hb : ∀ i, CellKernel t U (b i))
    (hp : ∀ i, 0 < pair t (b i) (b i)) (ho : ∀ i j, i ≠ j → pair t (b i) (b j) = 0) :
    Directions ℝ (fun v => CellKernel t U v ∧ v ≠ 0) (Fintype.card ι) := by
  apply directions_card b
  intro c hc
  obtain ⟨i,_⟩ := Function.ne_iff.mp hc
  refine ⟨CellKernel.sum (hb i).2.1 _ (fun j _ => (hb j).smul _),?_⟩
  intro he
  have hh := combo_positive (fun j => (hb j).2.2.1) hp ho hc
  rw [he,pair_zero] at hh
  exact lt_irrefl _ hh


end Tangential
