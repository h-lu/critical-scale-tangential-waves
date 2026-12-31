module
public import Proofs.GrowingWeak.Mode

/-! The scalar equation for each line mode holds at every section after taking its continuous representative. -/
@[expose] public noncomputable section
namespace Tangential.GrowingWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {V p r : Line} {W : Field} {v : Double} {c : Cells} {η a b : ℝ}

lemma test_zero (h : WeakZero c W (liftLine r) η v) (hV : potential c W = liftLine V)
    (hr : Mode V r b) (hn : coeff r r = 1) (hU : Continuous V)
    (hp : Mode V p a) (ho : p = r ∨ coeff r p = 0) {q : Line} (hq : compactLine q) :
    B V v.1 p q = 0 := by
  have he := equation h hV hr.toNormal hU hp.toNormal hq
  rcases ho with rfl|ho
  · have he' := reflect_B h hp hq (b:=1) ((reflected h hr.val hp.val).mono fun z hz => by
      rw [hz,hn]; ring)
    rw [hn,he',mean] at he
    linarith only [he]
  have he' := reflect_B h hp hq (b:=-1) ((reflected h hr.val hp.val).mono fun z hz => by
    rw [hz,ho]; ring)
  rw [ho,he',mean] at he
  linarith only [he]

lemma weak_second {u : Jet} (hu : localForm u) (hp : Mode V p a)
    (he : ∀ q, compactLine q → B V u p q = 0) :
    LineForm.Weak (moment u.2.2 p) (fun z => a * moment u.1 p z) := by
  have h1 := moment_loc (val hu) hp.val
  have h2 := moment_loc (snd hu) hp.val
  refine (LineForm.weak_iff h2 (locallyIntegrable_iff.mpr fun _ hK =>
    (h1.integrableOn_isCompact hK).const_mul a)).mpr fun q => ?_
  have hq : compactLine q.val := q.property
  have hh := he _ hq
  rw [B_horizontal hu hp hq,(moment_int (val hu) hp.val hq).2,
    (moment_int (snd hu) hp.val hq.der).2] at hh
  simp only [mul_comm (deriv q.val _),mul_left_comm (q.val _) a,
    mul_comm (q.val _) (moment u.1 p _),integral_const_mul]
  linarith only [hh]

def Scalar (a : ℝ) (f : Line) :=
  Differentiable ℝ f ∧ ∀ z, HasDerivAt (deriv f) (a * f z) z

lemma representative {f g : Line} (hg : LocallyIntegrable g volume)
    (h : LineForm.Weak f g) (k : LineForm.Weak g (fun z => a * f z)) :
    ∃ u : Line, f =ᵐ[volume] u ∧ g =ᵐ[volume] deriv u ∧ Scalar a u := by
  obtain ⟨d,hd⟩ := h.exists_ae_eq_add_intervalIntegral_top 0
  let u : Line := fun z => d + ∫ t in (0:ℝ)..z, g t
  have hc : Continuous u := continuous_const.add (intervalIntegral.continuous_primitive
    (fun x y => intervalIntegrable_iff.mpr
      ((hg.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0)
  have hw : LineForm.Weak g (fun z => a * u z) := k.congr_ae_deriv
    (ae_restrict_of_ae (hd.mono fun _ he => congrArg (a*·) he))
  obtain ⟨v,hv,hr⟩ := LineForm.classical_of_weak hw (continuous_const.mul hc)
  have hdv : Differentiable ℝ v := fun z => (hr z).differentiableAt
  have du (z) : HasDerivAt u (v z) z := by
    have he : u = fun z => d + ∫ t in (0:ℝ)..z, v t := by
      ext y
      exact congrArg (d+·) (intervalIntegral.integral_congr_ae (hv.mono fun _ h _ => h))
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hdv.continuous.intervalIntegrable _ _)
      (hdv.continuous.stronglyMeasurableAtFilter _ _) hdv.continuous.continuousAt).const_add _
  have he : deriv u = v := funext fun z => (du z).deriv
  refine ⟨u,hd,?_,fun z => (du z).differentiableAt,?_⟩
  · rwa [he]
  rwa [he]

theorem scalar_mode (h : WeakZero c W (liftLine r) η v) (hV : potential c W = liftLine V)
    (hr : Mode V r b) (hn : coeff r r = 1) (hU : Continuous V)
    (hp : Mode V p a) (ho : p = r ∨ coeff r p = 0) :
    ∃ u : Line, moment v.1.1 p =ᵐ[volume] u ∧ Scalar a u := by
  have h1 := moment_der h.1 hp.val hp.smooth
  have h2 := weak_second h.1 hp (fun _ hq => test_zero h hV hr hn hU hp ho hq)
  obtain ⟨u,hu,_,hs⟩ := representative (moment_loc (snd h.1) hp.val) h1 h2
  exact ⟨u,hu,hs⟩

end Tangential.GrowingWeak

