module
public import Proofs.CylPatch.Solution

/-! Recovery of the ordinary spatial derivatives from the mass translation identities. -/
@[expose] public noncomputable section
namespace Tangential.CylPatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylBase CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

variable {d e j k₁ : SupField}

variable (b : Frame c T) (hχ : Strip T R χ)

lemma at_zero (b : Frame c T) (x : H T) : CylStrip.move hχ 0 x = Wall.mult hχ.pack x := by
  refine (D.embed_dense b).induction_on
    (p:=fun x => CylStrip.move hχ 0 x = Wall.mult hχ.pack x) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [move_embed b]
  apply Lp.ext
  refine (read_ae hχ (smooth_core u.good) 0).trans
    (EventuallyEq.trans ?_ (Wall.mult_rep hχ.pack (D.ae u)).symm)
  filter_upwards with p
  change χ p * u.val (p+0) = χ p * u.val p
  rw [add_zero]

def Reads (x : H T) (hf : Smooth T f) :=
  ∀ ⦃R χ⦄ (hχ : Strip T R χ), (fun t => CylStrip.move hχ t x) = read hχ hf

lemma read_of_ae (b : Frame c T) (hf : Smooth T f) (hx : ⇑x =ᵐ[μ T] f) : Reads x hf :=
  fun _ _ hχ => funext fun t => move_eq b hχ t hx hf.per hf.reg.continuous (read_ae hχ hf t)

lemma Reads.ae (b : Frame c T) {hf : Smooth T f} (hx : Reads x hf) : ⇑x =ᵐ[μ T] f := by
  have hh (n : ℕ) : ∀ᵐ p ∂μ T, |p.1| ≤ (n:ℝ) → x p = f p := by
    obtain ⟨S,ζ,hζ,hp⟩ := pad b.pos n
    have he := congrFun (hx hζ) 0
    change CylStrip.move hζ 0 x = _ at he
    rw [at_zero _ b] at he
    have ha := Wall.mult_ae hζ.pack x
    rw [he] at ha
    filter_upwards [ha.symm.trans (read_ae hζ hf 0)] with p hq hr
    change ζ p * x p = ζ p * f (p+0) at hq
    rwa [hp.value hr,one_mul,one_mul,add_zero] at hq
  filter_upwards [ae_all_iff.mpr hh] with p hp
  obtain ⟨n,hn⟩ := exists_nat_gt |p.1|
  exact hp n hn.le

lemma Reads.derivatives {hf : Smooth T f} (hx : Reads x hf)
    (h : ∀ ⦃R χ⦄ (hχ : Strip T R χ) t, HasFDerivAt (fun q => CylStrip.move hχ q x)
      (row (CylStrip.move hχ t y) (CylStrip.move hχ t z)) t) :
    Reads y hf.first ∧ Reads z hf.second := by
  have he {R χ} (hχ : Strip T R χ) (t : Pt) :
      row (CylStrip.move hχ t y) (CylStrip.move hχ t z) =
        row (read hχ hf.first t) (read hχ hf.second t) := by
    have hd := h hχ t
    rw [hx hχ] at hd
    exact hd.unique (read_deriv hχ hf t)
  constructor
  · intro R χ hχ
    funext t
    simpa only [row_apply,one_smul,zero_smul,add_zero] using DFunLike.congr_fun (he hχ t) (1,0)
  intro R χ hχ
  funext t
  simpa only [row_apply,one_smul,zero_smul,zero_add] using DFunLike.congr_fun (he hχ t) (0,1)

lemma weight_read (hf : Smooth T (b.B x)) :
    ⇑(weight b x) =ᵐ[μ T] liftLine c.upper * (b.B x:Field) := by
  apply Reads.ae b (hf:=(upper b.lines T).mul hf)
  intro R χ hχ
  obtain ⟨S,ζ,hζ,hp⟩ := pad hχ.pos R
  funext t
  rw [weight_eq b hχ hζ t x hp]
  apply Lp.ext
  have hu := move_rep b hχ t (b.R_ae x) hf.per hf.reg.continuous
  refine (Wall.mult_rep (localize hζ (upper b.lines T) t) hu).trans
    (EventuallyEq.trans ?_ (read_ae _ _ t).symm)
  filter_upwards with p
  simp only [localize_apply,Pi.mul_apply,push]
  rw [← mul_assoc,← mul_assoc,mul_comm _ (χ p),← mul_assoc,hp.mul hχ]

lemma components (hf : Smooth T (b.B x)) (i : Fin 7) (hi : i ≠ 6) :
    ⇑(b.component i x) =ᵐ[μ T] graphData (b.B x) i := by
  have hr := read_of_ae b hf (b.R_ae x)
  have h1 := hr.derivatives (y:=b.component 1 x) (z:=b.component 2 x)
    (fun _ _ hχ => value_deriv b hχ x)
  have h2 := h1.1.derivatives (y:=b.component 3 x) (z:=b.component 4 x)
    (fun _ _ hχ => first_deriv b hχ x)
  have h3 := h1.2.derivatives (y:=b.component 4 x) (z:=b.component 5 x)
    (fun _ _ hχ => second_deriv b hχ x)
  fin_cases i
  · have he : b.component 0 x = b.R x := by
      refine b.input_dense.induction_on (p:=fun x => b.component 0 x = b.R x) x
        (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      intro u
      rw [b.component_input,b.R_input]
      rfl
    exact he.symm ▸ b.R_ae x
  · exact h1.1.ae b
  · exact h1.2.ae b
  · exact h2.1.ae b
  · exact h3.1.ae b
  · exact h3.2.ae b
  · exact False.elim (hi rfl)

end Tangential.CylPatch
