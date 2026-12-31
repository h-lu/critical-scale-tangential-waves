module
public import Proofs.GrowingLine.Observe

/-! All conclusions of Lemma 12.2 for both constant line states, with the original weak hypotheses. -/
@[expose] public noncomputable section
namespace Tangential.GrowingLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingAxis GrowingWeak GrowingODE

variable {c : Cells} {V φ : Line} {W R : Field} {a b ν : ℝ}

def Holds (c : Cells) (W : Field) (ν : ℝ) :=
  ∀ R, Direction c W R → ∀ η ∈ Icc (0:ℝ) 1, ∀ v, WeakZero c W R η v →
    Controlled v.1.1 (fun z => ν*|z|) →
    ∃ f : Field, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] v.1.1 ∧ GrowthConclusion R f η ν

theorem line (hc : c.Lines) (hV : MatchedLine V) (hu : Confines V)
    (hU : potential c W = liftLine (fieldV c V))
    (hR : ∀ R, Direction c W R → R = liftLine (axis c φ))
    (hs : LineSpectrum V a φ) (hb : Separated c V φ a b) (hn : 0 < ν) (ha : ν^2 < b)
    (h0 : a/c.v₀ < 0 ∨ (0 < a/c.v₀ ∧ a/c.v₀ < ν^2)) :
    Holds c W ν := by
  intro R hr η _ v h hg
  rw [hR R hr] at h ⊢
  obtain ⟨q,hq,hne,hf,hi⟩ := resolve hc hV hu hU hs hb hn ha h hg
  obtain ⟨l,e,_,_,hl,_,he,hp,hm,_⟩ := hs
  have h1 := hm 1 le_rfl
  rw [hl,he] at h1
  have hd := smooth (c:=c) hV h1.1
  have hm := axis_l2 hc h1.1
  have hN := normalized hc h1.2
  have hP : ∀ s, 0 < axis c φ s := fun s =>
    div_pos (hp _) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hc.v₀_pos))
  refine ⟨tensor (axis c φ) q,(hd.comp contDiff_fst).mul ((reg hq).comp contDiff_snd),hf,
    fun z => ?_,?_,fun _ => line_avoids hN hm hP hq hne⟩
  · rw [axis_data hN]
    exact initial hq hne z
  · rintro ⟨C,hC,hb'⟩
    have h' := hi ⟨C,hC,fun z => (local_congr hf z).symm.trans_le (hb' z)⟩
    exact hne (h0.elim (GrowingODE.elliptic hq h' hn)
      (fun h => GrowingODE.hyperbolic hq h' hn h.1 h.2))

lemma zero_potential (c : Cells) : potential c 0 = liftLine (fieldV c c.upper) := by
  ext p
  simp only [potential,Cells.normalized,Pi.zero_apply,zero_div,mul_zero,sub_zero,Cells.V,
    liftLine,fieldV,scaled,mul_div_assoc]

lemma lower_potential (c : Cells) :
    potential c (liftLine c.w₀) = liftLine (fieldV c c.lower) := by
  ext p
  simp only [potential,Cells.normalized,Cells.V,Cells.w₀,liftLine,fieldV,scaled,Pi.sub_apply]
  ring

theorem zero (hc : c.Lines) (hu : UpperRate c ν) : Holds c 0 ν := by
  obtain ⟨hn,_,b,hb,ha⟩ := hu
  have hp := first_pos hc
  apply line hc hc.1 hc.isUpper.confines (zero_potential c)
    (fun _ h => h.2.2.2.2.1 rfl) hc.upper_spectrum hb (hp.trans hn) ha
  right
  rw [← first_sq hc]
  exact ⟨sq_pos_of_pos hp,pow_lt_pow_left₀ hn hp.le (by decide)⟩

theorem lower (hc : c.Lines) (hl : LowerRate c ν) : Holds c (liftLine c.w₀) ν := by
  obtain ⟨hn,b,hb,ha⟩ := hl
  exact line hc hc.2.1 hc.lower_confines (lower_potential c)
    (fun _ h => h.2.2.2.2.2.1 rfl) hc.lower_spectrum hb hn ha
    (Or.inl (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc.a_pos) hc.v₀_pos))

end Tangential.GrowingLine

