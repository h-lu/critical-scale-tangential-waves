module
public import Proofs.Conormal.CoreTest

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {c : Cells} {W f : Field} {l a : ℝ} {v : Jet}

lemma hom_zero (h : Facts c W (2*l)) (hv : StripTest (slab l) v)
    (he : Homogeneous (slab l) (c.U W) v) : v.1 =ᵐ[volume.restrict (slab l)] 0 := by
  have d := doubles h.pos hv
  have hh := reflect_strip d h.matched h.per h.sym he
  obtain ⟨g,hg,hg'⟩ := weak_jacobi h.lines h.wave.1 h.wave.2.2.1 d.form (fun u =>
    full_test hh h.matched d.form u.good)
  obtain ⟨r,rfl⟩ := (h.kernel _).mp hg
  have ha := (map_slab (2*l)).quasiMeasurePreserving.ae_eq_comp hg'
  have hm := Measure.restrict_mono (slab_sub h.pos) (le_refl volume)
  filter_upwards [slab_mem l,ae_mono hm hg',ae_mono hm ha] with p hp hx hy
  have hh := congrFun h.mode.allowed.2 (p.1,-p.2)
  simp only [shift,h.odd] at hh
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,(d.opp (p:=p) hp).1] at hy
  rw [R,sub_eq_neg_add,hh] at hy
  rw [(d.val (p:=p) hp).1,Pi.smul_apply,smul_eq_mul] at hx
  rw [Pi.zero_apply]
  linarith only [hx,hy]

lemma reduce (h : Change c W (2*l) f a) (hv : StripTest (slab l) v)
    (d : ℝ) (he : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      StripPairing (c.U W) (slab l) v φ = d * ∫ s, kEnd W l s * φ (s,l)) :
    ∃ r : ℝ, v.1 =ᵐ[volume.restrict (slab l)] r • physicalVariation W f a := by
  let r := d / (a*l)
  have hr : r * (a*l) = d := div_mul_cancel₀ _ (mul_ne_zero h.nz h.base.pos.ne')
  have hh := strip_add hv (strip_scale h.strip (-r))
  have hz : Homogeneous (slab l) (c.U W) (v + (-r) • jet (physicalVariation W f a)) := by
    intro ψ ht
    rw [pairing_add hv h.strip h.base.matched.1.continuous ht,he ψ ht.reg ht.comp,
      h.pairing ht,neg_mul,← mul_assoc,hr,add_neg_cancel]
  refine ⟨r,?_⟩
  filter_upwards [hom_zero h.base hh hz] with p hp
  change v.1 p + (-r) * physicalVariation W f a p = 0 at hp
  rw [neg_mul,← sub_eq_add_neg,sub_eq_zero] at hp
  exact hp

end Tangential.Conormal
