module
public import Proofs.Form.Jet
public import Proofs.Bounds.Amplitude

/-! Integrability calculus for fields on a line times the tangential
interval. Fast normal decay is preserved under normal exponential growth. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology ContDiff

def NormalBound (f : Field) := Continuous f ∧ Rates.Growth (fun _ : Unit => f)
def NormalDecay (f : Field) := Continuous f ∧ Rates.Rapid (fun _ : Unit => f)
def Localized (t : Option ℝ) (f : Field) := NormalBound f ∧
  ∀ b : ℝ, 0 < b → ∃ g : Line, IntegrableOn g (spanZ t) ∧
    ∀ x, |f x| ≤ Real.exp (-b * |x.1|) * g x.2

variable {f g : Field} {t : Option ℝ} {V : Line} {n : ℕ}

lemma exp_abs_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun s : ℝ => Real.exp (-b * |s|)) := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-b * |s|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun
      (fun _ hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun s : ℝ => Real.exp (-b * |s|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hb 0).congr_fun
      (fun _ hx => by rw [abs_of_nonpos (mem_Iic.mp hx),neg_mul_neg]) measurableSet_Iic
  simpa using h2.union h1

namespace NormalBound
lemma bounded (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : NormalBound f := by
  refine ⟨hf,0,le_rfl,B+1,by linarith [(abs_nonneg _).trans (hb 0)],fun _ x => ?_⟩
  simpa using (hb x).trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))

lemma add (hf : NormalBound f) (hg : NormalBound g) : NormalBound (f+g) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩
lemma sub (hf : NormalBound f) (hg : NormalBound g) : NormalBound (f-g) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩
lemma mul (hf : NormalBound f) (hg : NormalBound g) : NormalBound (f*g) :=
  ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
lemma upper (hV : IsUpper V) : NormalBound (liftLine V) :=
  ⟨(contDiff_line hV.smooth).continuous,(Rates.upper Unit hV 0).2⟩

lemma abs_fst : NormalBound (fun x => |x.1|) := by
  refine ⟨continuous_fst.abs,1,zero_le_one,1,one_pos,fun _ x => ?_⟩
  rw [abs_abs,one_mul,one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

end NormalBound

lemma NormalDecay.bound (hf : NormalDecay f) : NormalBound f := ⟨hf.1,hf.2.growth⟩

lemma PositiveCell.higher (hf : PositiveCell V f) (hV : IsUpper V) (n : ℕ) :
    Rates.Higher Rates.Rapid n (fun _ : Unit => f) :=
  Rates.deficits hV hf.sup_pos (fun _ => hf) (fun _ x _ => hf.2.1.le_sup x)
    (fun _ => hf.smooth hV) n

lemma NormalDecay.of_higher (h : Rates.Higher Rates.Rapid n (fun _ : Unit => f)) :
    NormalDecay f := ⟨(h.base.1 ()).continuous,h.base.2⟩

namespace Localized

lemma add (hf : Localized t f) (hg : Localized t g) : Localized t (f+g) := by
  refine ⟨hf.1.add hg.1,fun b hb => ?_⟩
  obtain ⟨p,hp,hf⟩ := hf.2 b hb
  obtain ⟨q,hq,hg⟩ := hg.2 b hb
  refine ⟨p+q,hp.add hq,fun x => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

lemma mul (hf : Localized t f) (hg : NormalBound g) : Localized t (f*g) := by
  refine ⟨hf.1.mul hg,fun b hb => ?_⟩
  obtain ⟨r,hr,C,hC,hg⟩ := hg.2
  obtain ⟨p,hp,hf⟩ := hf.2 (r+b) (by linarith)
  refine ⟨fun z => C*p z,hp.const_mul C,fun x => ?_⟩
  have hp' := (abs_nonneg _).trans (hf x)
  rw [Pi.mul_apply,abs_mul]
  refine (mul_le_mul (hf x) (hg () x) (abs_nonneg _) hp').trans_eq ?_
  rw [show -b * |x.1| = -(r+b) * |x.1| + r * |x.1| by ring,Real.exp_add]
  ring

lemma mul_left (hf : Localized t f) (hg : NormalBound g) : Localized t (g*f) :=
  mul_comm f g ▸ hf.mul hg

lemma integrable (hf : Localized t f) : IntegrableOn f (region t) := by
  obtain ⟨p,hp,h⟩ := hf.2 1 one_pos
  unfold IntegrableOn
  rw [measure_region]
  refine ((exp_abs_int one_pos).mul_prod hp).mono' hf.1.1.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x

lemma sq (hf : Localized t f) : IntegrableOn (fun x => (f x)^2) (region t) := by
  simp only [pow_two]
  exact (hf.mul hf.1).integrable

lemma l2 (hf : Localized t f) : MemLp f 2 (volume.restrict (region t)) :=
  (memLp_two_iff_integrable_sq hf.1.1.aestronglyMeasurable).mpr hf.sq

lemma confined (hf : Localized t f) (hx : Localized t (dx f)) (hy : Localized t (dy f)) :
    Confined (region t) (jet f) := by
  refine ⟨⟨hf.l2,hx.l2,hy.l2⟩,?_⟩
  simp only [jet,pow_two]
  exact ((hf.mul hf.1).mul_left NormalBound.abs_fst).integrable

lemma of_factor {p : Line} (hp : Continuous p) (hi : IntegrableOn p (spanZ t))
    {B : ℝ} (hb : ∀ z, |p z| ≤ B) (hf : NormalDecay f) :
    Localized t ((fun x : Pt => p x.2)*f) := by
  refine ⟨(NormalBound.bounded (hp.comp continuous_snd) (fun x => hb x.2)).mul hf.bound,
    fun b h => ?_⟩
  obtain ⟨C,hC,hf⟩ := hf.2 b h
  refine ⟨fun z => C*|p z|,hi.abs.const_mul C,fun x => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf () x) (abs_nonneg _)).trans_eq (by ring)

end Localized
end Tangential

