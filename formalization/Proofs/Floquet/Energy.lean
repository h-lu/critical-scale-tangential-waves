module
public import Proofs.Floquet.Divergence

/-! Real polarization of the complex form on the full weak domain. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter MeasureTheory
open scoped InnerProductSpace
variable {T β k B : ℝ} {f g h : CJet} {U : Field} {x : Space T}

def pairing (U : Field) (f g : CJet) : Field :=
  dot f.2.1 g.2.1 + dot f.2.2 g.2.2 + (2:ℝ) • (U*dot f.1 g.1)
def E (T : ℝ) (U : Field) (f g : CJet) := ∫ p in slab T, pairing U f g p

lemma pairing_eq (U : Field) (f g : CJet) :
    pairing U f g = cross U (reJet f) (reJet g) + cross U (imJet f) (imJet g) := by
  ext p
  simp only [pairing,cross,reJet,imJet,splitJet,Function.comp_apply,dot_apply,
    Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma confined_cross {v w : Jet} (h : Matched U) (hv : Confined (slab T) v)
    (hw : Confined (slab T) w) : IntegrableOn (cross U v w) (slab T) := by
  have hi := (((hv.add hw).int_density h).sub (hv.int_density h)).sub (hw.int_density h)
  have he : cross U v w = fun x =>
      (density U (v+w) x-density U v x-density U w x)/2 := by
    funext x
    simp only [cross,density,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  rw [he]
  exact hi.div_const 2

lemma pairing_int (hu : Matched U) (hf : TwistDomain T β f) (hg : TwistDomain T β g) :
    IntegrableOn (pairing U f g) (slab T) := by
  rw [pairing_eq]
  exact (confined_cross hu hf.real.2 hg.real.2).add (confined_cross hu hf.imag.2 hg.imag.2)

lemma E_eq (hu : Matched U) (hf : TwistDomain T β f) (hg : TwistDomain T β g) :
    E T U f g = energy (some T) U (reJet f) (reJet g) + energy (some T) U (imJet f) (imJet g) := by
  rw [E,pairing_eq]
  exact integral_add (confined_cross hu hf.real.2 hg.real.2) (confined_cross hu hf.imag.2 hg.imag.2)

lemma E_self (hu : Matched U) (hf : TwistDomain T β f) : E T U f f = twistQ T U f := by
  rw [E_eq hu hf hf,energy_self,energy_self]; rfl

lemma E_comm (T : ℝ) (U : Field) (f g : CJet) : E T U f g = E T U g f := by
  unfold E
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [pairing,dot_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,mul_comm])

lemma E_add (hu : Matched U) (hf : TwistDomain T β f) (hg : TwistDomain T β g)
    (hh : TwistDomain T β h) : E T U (f+g) h = E T U f h + E T U g h := by
  have he : pairing U (f+g) h = pairing U f h + pairing U g h := by
    simp only [pairing_eq,reJet_add,imJet_add,cross_add]
    abel
  rw [E,he]
  exact integral_add (pairing_int hu hf hh) (pairing_int hu hg hh)

lemma E_neg (T : ℝ) (U : Field) (f g : CJet) : E T U (-f) g = -E T U f g := by
  unfold E
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [pairing,dot_apply,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,Complex.neg_re,Complex.neg_im,
      Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]; ring)

lemma E_sub (hu : Matched U) (hf : TwistDomain T β f) (hg : TwistDomain T β g)
    (hh : TwistDomain T β h) : E T U (f-g) h = E T U f h - E T U g h := by
  have hn : TwistDomain T β (-g) := by simpa using hg.smul (-1)
  rw [sub_eq_add_neg,E_add hu hf hn hh,E_neg,sub_eq_add_neg]

lemma Q_sub (hu : Matched U) (hf : TwistDomain T β f) (hg : TwistDomain T β g) :
    twistQ T U (f-g) = twistQ T U f + twistQ T U g - 2*E T U f g := by
  rw [← E_self hu (hf.sub hg),E_sub hu hf hg (hf.sub hg),E_comm _ _ f,E_comm _ _ g,
    E_sub hu hf hg hf,E_sub hu hf hg hg,E_self hu hf,E_self hu hg,E_comm _ _ g]
  ring

lemma Q_lower (hu : Matched U) (hf : TwistDomain T β f) (hx : Rep k x f.1)
    (hb : ∀ p, -B ≤ 2*U p) : -B*‖x‖^2 ≤ twistQ T U f := by
  have hi := hx.inner hx
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] at hi
  rw [hi,← E_self hu hf,E,← integral_const_mul]
  apply integral_mono ((dot_int hf.l2 hf.l2).const_mul _) (pairing_int hu hf hf)
  intro p
  simp only [pairing,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,dot_sq]
  linarith only [mul_le_mul_of_nonneg_right (hb p) (sq_nonneg ‖f.1 p‖),sq_nonneg ‖f.2.1 p‖,
    sq_nonneg ‖f.2.2 p‖]

end Tangential.Floquet
