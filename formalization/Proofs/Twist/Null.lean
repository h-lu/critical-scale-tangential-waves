module
public import Proofs.Twist.Kernel

/-! Exact null multiplicities and the energy of a periodic real jet
viewed as a complex trial function. -/
@[expose] public noncomputable section
namespace Tangential.Twist
open Floquet Set MeasureTheory
open scoped ContDiff
variable {c : Cells} {W U : Field} {T β : ℝ} {F : ℝ → Field} {P : Line} {u : Jet}

lemma zero_count (h : ValleyPath c F P) (hw : Wave c.upper W T) (hb : ¬IntegerTwist β) :
    Count ℂ (TwistMode T β (c.U W) 0) 0 := by
  refine ⟨⟨0,fun z hz => (hz (Subsingleton.elim z 0)).elim⟩,fun hh => ?_⟩
  obtain ⟨_,hg,_⟩ := Floquet.basis hh
  exact no_mode h hw hb (hg 0)

lemma one_count (h : ValleyPath c F P) (hw : Wave c.upper W T) (hb : IntegerTwist β) :
    Count ℂ (TwistMode T β (c.U W) 0) 1 := by
  constructor
  · refine ⟨fun _ => realField (dy W),fun z hz => ?_⟩
    rw [Fin.sum_univ_one]
    have hn : z 0 ≠ 0 := fun he => hz (funext fun i => by rw [Subsingleton.elim i 0]; exact he)
    exact ⟨(translation h.lines hw hb).smul _,smul_ne_zero hn (tangent_ne hw)⟩
  intro hd
  obtain ⟨v,hv,hv'⟩ := Floquet.basis hd
  choose z hz using fun i => zero_class h hw (hv i).1
  obtain ⟨b,hb',he⟩ := Floquet.excess (ι:=Fin 1) (d:=1+1) (by simp)
    (fun i _ => z i)
  apply (hv' b hb').2
  simp_rw [hz,smul_smul,← Finset.sum_smul,he 0,zero_smul]

def embed (u : Jet) : CJet := (realField u.1,realField u.2.1,realField u.2.2)

lemma embed_re (u : Jet) : reJet (embed u) = u :=
  Prod.ext (real_re _) (Prod.ext (real_re _) (real_re _))
lemma embed_im (u : Jet) : imJet (embed u) = 0 :=
  Prod.ext (real_im u.1) (Prod.ext (real_im u.2.1) (real_im u.2.2))

lemma embed_domain (hb : IntegerTwist β) (hu : CellForm (some T) u) :
    TwistDomain T β (embed u) := by
  have hz := CellForm.zero hu.pair.1.val
  obtain ⟨ht,h₁,h₂,h₃⟩ := hu.2.2
  unfold TwistDomain
  rw [embed_re,embed_im]
  exact ⟨ht,real_twisted hb h₁,real_twisted hb h₂,real_twisted hb h₃,hu.1,hz.1,hu.2.1,hz.2.1⟩

lemma embed_mass (T : ℝ) (u : Jet) : twistMass T (embed u) = cellMass (some T) u := by
  rw [twistMass,embed_re,embed_im]
  simp [sqMass,cellMass,region]

lemma embed_q (T : ℝ) (U : Field) (u : Jet) : twistQ T U (embed u) = cellQ (some T) U u := by
  rw [twistQ,embed_re,embed_im,← energy_self _ _ 0,energy_zero,add_zero]

lemma embed_neg (hb : IntegerTwist β) (hu : Negative (some T) U u) :
    twistBelow T β U 0 (embed u) :=
  ⟨embed_domain hb hu.1,by rw [embed_mass]; exact hu.2.1,
    by rw [embed_mass,embed_q]; exact hu.2.2⟩

lemma first_negative (hc : c.Lines) (hw : Wave c.upper W T) (hb : IntegerTwist β)
    (r : Resolution T β (c.U W)) : r.l 0 < 0 := by
  have hd := Repeat.lower (d:=1) (T:=T) hc hw (by push_cast; ring) ⟨hw.2.1,hw.2.2.1⟩
  obtain ⟨_,hf,_⟩ := basis_test hd
  have hn := embed_neg hb (hf 0)
  obtain ⟨x,hx⟩ := represented r.k hn.1.l2
  by_contra! he
  exact hn.2.2.not_ge (r.lower hn.1 hx fun i hi => (hi.not_ge (he.trans (r.mono (Nat.zero_le i)))).elim)

end Tangential.Twist
