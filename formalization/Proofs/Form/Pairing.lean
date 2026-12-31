module
public import Proofs.Form.Linear

/-! Real mass and energy pairings. Linearity is proved on their actual
domains, rather than relying on integrals of nonintegrable functions. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set
open scoped ContDiff

def pair (t : Option ℝ) (f g : Field) := ∫ x in region t, f x * g x
def cross (U : Field) (v w : Jet) : Field :=
  fun x => v.2.1 x * w.2.1 x + v.2.2 x * w.2.2 x + 2 * U x * v.1 x * w.1 x
def energy (t : Option ℝ) (U : Field) (v w : Jet) := ∫ x in region t, cross U v w x
abbrev L2Cell (t : Option ℝ) (f : Field) := MemLp f 2 (volume.restrict (region t))

variable {t : Option ℝ} {f g k U : Field} {u v w : Jet}
variable {ι : Type*}

lemma pair_self (t : Option ℝ) (f : Field) : pair t f f = sqMass (region t) f := by
  simp [pair,sqMass,sq]

lemma pair_comm (t : Option ℝ) (f g : Field) : pair t f g = pair t g f := by
  simp only [pair,mul_comm]

@[simp] lemma pair_zero (t : Option ℝ) (g : Field) : pair t 0 g = 0 := by simp [pair]
lemma pair_smul (t : Option ℝ) (a : ℝ) (f g : Field) : pair t (a • f) g = a * pair t f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
lemma pair_smul_right (t : Option ℝ) (a : ℝ) (f g : Field) :
    pair t f (a • g) = a * pair t f g := by rw [pair_comm,pair_smul,pair_comm t g f]

lemma pair_add (hf : L2Cell t f) (hg : L2Cell t g) (hk : L2Cell t k) :
    pair t (f+g) k = pair t f k + pair t g k := by
  simp only [pair,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_mul hk) (hg.integrable_mul hk)
lemma pair_sub (hf : L2Cell t f) (hg : L2Cell t g) (hk : L2Cell t k) :
    pair t (f-g) k = pair t f k - pair t g k := by
  simp only [pair,Pi.sub_apply,sub_mul]
  exact integral_sub (hf.integrable_mul hk) (hg.integrable_mul hk)

lemma pair_sum (s : Finset ι) {b : ι → Field} (hb : ∀ i ∈ s, L2Cell t (b i))
    (hf : L2Cell t f) : pair t (∑ i ∈ s, b i) f = ∑ i ∈ s, pair t (b i) f := by
  simp only [pair,Finset.sum_apply,Finset.sum_mul]
  exact integral_finsetSum _ (fun i hi => (hb i hi).integrable_mul hf)

lemma fst_jet_sum (s : Finset ι) (b : ι → Jet) :
    (∑ i ∈ s, b i).1 = ∑ i ∈ s, (b i).1 := map_sum (LinearMap.fst ℝ _ _) _ _

lemma CellForm.l2 (hv : CellForm t v) : L2Cell t v.1 := hv.2.1.1.1
lemma CellForm.qpair (hv : CellForm t v) (hw : CellForm t w) (hu : Matched U) :
    IntegrableOn (cross U v w) (region t) := by
  have hi := (((hv.add hw).int_density hu).sub (hv.int_density hu)).sub (hw.int_density hu)
  have he : cross U v w = fun x =>
      (density U (v+w) x-density U v x-density U w x)/2 := by
    funext x
    simp only [cross,density,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  rw [he]
  exact hi.div_const 2

lemma energy_self (t : Option ℝ) (U : Field) (v : Jet) :
    energy t U v v = cellQ t U v := by
  simp only [energy,q_eq,cross,density,one_mul,pow_two,mul_assoc]

lemma energy_comm (t : Option ℝ) (U : Field) (v w : Jet) :
    energy t U v w = energy t U w v := by
  apply integral_congr_ae
  filter_upwards with x
  unfold cross; ring

@[simp] lemma energy_zero (t : Option ℝ) (U : Field) (v : Jet) :
    energy t U 0 v = 0 := by simp [energy,cross]

lemma energy_smul (t : Option ℝ) (U : Field) (a : ℝ) (v w : Jet) :
    energy t U (a • v) w = a * energy t U v w := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [cross,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

lemma cross_add (U : Field) (u v w : Jet) : cross U (u+v) w = cross U u w + cross U v w := by
  funext x
  simp only [cross,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

lemma energy_add (h : Matched U) (hu : CellForm t u) (hv : CellForm t v) (hw : CellForm t w) :
    energy t U (u+v) w = energy t U u w + energy t U v w := by
  rw [energy,cross_add]
  exact integral_add (hu.qpair hw h) (hv.qpair hw h)

lemma energy_sub (h : Matched U) (hu : CellForm t u) (hv : CellForm t v) (hw : CellForm t w) :
    energy t U (u-v) w = energy t U u w - energy t U v w := by
  simpa [sub_eq_add_neg] using
    (energy_add h hu (hv.smul (-1)) hw).trans (by rw [energy_smul,neg_one_mul])

lemma energy_sum (h : Matched U) (s : Finset ι) {b : ι → Jet} (hb : ∀ i ∈ s, CellForm t (b i))
    (hw : CellForm t w) : energy t U (∑ i ∈ s, b i) w = ∑ i ∈ s, energy t U (b i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,energy_add h (hb _ (Finset.mem_insert_self _ _))
      (CellForm.sum hw.pair.1.val s h') hw,ih h']

end Tangential

