module
public import Proofs.GrowingSmooth.Realize

/-! Continuous section integrals from one integrable tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSmooth
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest Galerkin
open StripTrace

variable {f g F V R : Field} {p : Line} {η : ℝ} {u : Jet}

lemma section_cont (hd : Differentiable ℝ f) (hi : Integrable f) (hy : Integrable (dy f)) :
    Continuous (sectionInt f) ∧ ∀ z, Integrable (fun s => f (s,z)) := by
  let A : Line := fun s => (∫ y, |f (s,y)|) + ∫ y, |dy f (s,y)|
  have hA : Integrable A := hi.abs.integral_prod_left.add hy.abs.integral_prod_left
  have hm (z : ℝ) : AEStronglyMeasurable (fun s => f (s,z)) volume :=
    (hd.continuous.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable
  have hb (z : ℝ) : ∀ᵐ s : ℝ, ‖f (s,z)‖ ≤ A s := by
    filter_upwards [hi.prod_right_ae,hy.prod_right_ae] with s hs ht
    have he := point (t:=none) (f:=fun y => f (s,y)) (g:=fun y => dy f (s,y))
      (fun y => slice_y hd (s,y)) hs.integrableOn ht.integrableOn (by simp) z
    simpa only [length,spanZ,inv_one,one_mul,Measure.restrict_univ,Real.norm_eq_abs,A] using he
  exact ⟨continuous_of_dominated hm hb hA (Eventually.of_forall fun _ =>
    hd.continuous.comp (continuous_const.prodMk continuous_id')),fun z => hA.mono' (hm z) (hb z)⟩

lemma cut_mem (hf : OnStrips f) (hp : compactLine p) : MemLp (transverse p*f) 2 := by
  obtain ⟨T,hT,ht⟩ := (compactZ hp f).supp
  have hm : MeasurableSet (band T) := measurableSet_lt continuous_snd.abs.measurable measurable_const
  have he : (band T).indicator (transverse p*f) = transverse p*f := indicator_eq_self.mpr (fun {x} hx =>
    Classical.byContradiction fun hn => hx (ht x hn))
  have hb : BoundedField (transverse p) := by
    obtain ⟨B,hB⟩ := hp.2.exists_bound_of_continuous hp.1.continuous
    exact ⟨B,fun x _ => hB x.2⟩
  have hi := hb.l2_mul (hp.1.continuous.comp continuous_snd) (hf T hT)
  exact he ▸ (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hi

lemma cut_int (hf : OnStrips f) (hg : OnStrips g) (hp : compactLine p) :
    Integrable (transverse p*(f*g)) := by
  rw [← mul_assoc,mul_comm _ g]
  exact hg.mul_int (cut_mem hf hp) (compactZ hp f).supp

lemma section_product (hd : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ g)
    (hf : OnStrips f) (hk : OnStrips (dy f)) (hg : OnStrips g) (hl : OnStrips (dy g)) :
    Continuous (sectionInt (f*g)) ∧ ∀ z, Integrable (fun s => f (s,z)*g (s,z)) := by
  suffices ∀ z, ContinuousAt (sectionInt (f*g)) z ∧ Integrable (fun s => f (s,z)*g (s,z)) from
    ⟨continuous_iff_continuousAt.mpr fun z => (this z).1,fun z => (this z).2⟩
  intro z
  obtain ⟨p,hp,heq⟩ := Wall.cut_at (univ_mem (f:=𝓝 z))
  have hq : compactLine p := ⟨hp.smooth,hp.compact⟩
  have ht : Differentiable ℝ (transverse p) := (hp.smooth.comp contDiff_snd).differentiable (by simp)
  have hs := hd.differentiable (by simp)
  have hr := he.differentiable (by simp)
  have hy : Integrable (dy (transverse p*(f*g))) := by
    rw [dy_mul ht (hs.mul hr),dy_transverse,dy_mul hs hr,mul_add]
    exact (cut_int hf hg hq.der).add ((cut_int hk hg hq).add (cut_int hf hl hq))
  have h := section_cont (ht.mul (hs.mul hr)) (cut_int hf hg hq) hy
  have hu : Same (f*g) (transverse p*(f*g)) z := by
    filter_upwards [heq] with t hh s
    simp only [Pi.mul_apply,transverse,hh,one_mul]
  refine ⟨h.1.continuousAt.congr hu.integral.symm,?_⟩
  simpa only [Pi.mul_apply,transverse,heq.self_of_nhds,one_mul] using h.2 z

end Tangential.GrowingSmooth

