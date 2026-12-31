module
public import Proofs.Ends.Wave

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Nodal
variable {l : ℝ} {c : Cells} {W : Field} {v u : Jet}

lemma slab_sub (hl : 0 < l) : slab l ⊆ slab (2*l) :=
  fun _ hp => ⟨hp.1,lt_trans hp.2 (by linarith)⟩

lemma strip_of_cell (hl : 0 < l) (h : CellForm (some (2*l)) v) : StripTest (slab l) v := by
  have h' := (Wall.weak_iff isOpen_univ).mp h.1
  have hs := slab_sub hl
  have hm := Measure.restrict_mono hs (le_refl volume)
  exact ⟨(Wall.weak_iff (slab_o l)).mpr ⟨h'.1.mono le_top,h'.2.mono le_top⟩,
    ⟨h.2.1.1.1.mono_measure hm,h.2.1.1.2.1.mono_measure hm,h.2.1.1.2.2.mono_measure hm⟩,
    h.2.1.2.mono_set hs⟩

lemma strip_q_eq (h : StripTest (slab l) v) (k : StripTest (slab l) u)
    (he : v.1 =ᵐ[volume.restrict (slab l)] u.1) (U : Field) :
    cellQ (some l) U v = cellQ (some l) U u := by
  have a := (Wall.weak_iff (slab_o l)).mp h.1
  have b := (Wall.weak_iff (slab_o l)).mp k.1
  rw [q_eq,q_eq,region]
  refine integral_congr_ae ?_
  filter_upwards [he,(a.1.congr_ae he).ae_eq b.1,(a.2.congr_ae he).ae_eq b.2] with p hp hx hy
  simp only [density,hp,hx,hy]

namespace Facts
variable (h : Facts c W (2*l))
include h

lemma pos : 0 < l := by linarith [h.wave.2.1]

lemma inside {p : Pt} (hp : p ∈ slab l) : p ∈ sector (2*l) (dy W) (-1) :=
  h.sector_in (by rwa [mul_div_cancel_left₀ _ two_ne_zero])

lemma outside {p : Pt} (hp : p ∈ slab l) : R (2*l) p ∉ sector (2*l) (dy W) (-1) := by
  intro hn
  have hh := congrFun h.mode.allowed.2 (p.1,-p.2)
  simp only [shift,h.odd] at hh
  have hi := h.wave.2.2.2.2 p.1 p.2 (by rwa [mul_div_cancel_left₀ _ two_ne_zero])
  have h1 := hn.2
  rw [R,sub_eq_neg_add,hh] at h1
  linarith

lemma restrict_val {p : Pt} (hp : p ∈ slab l) : (restricted W (2*l)).1 p = dy W p :=
  indicator_of_mem (h.inside hp) _

lemma restrict_energy (d : Doubles l v u) :
    energy (some (2*l)) (c.U W) (restricted W (2*l)) u =
      ∫ p in slab l, cross (c.U W) (jet (dy W)) v p := by
  rw [energy,region,slab_integral (h.form.qpair d.form h.matched)]
  refine integral_congr_ae ?_
  filter_upwards [slab_mem l] with p hp
  have h₁ := h.inside (p:=p) hp
  have h₂ := h.outside (p:=p) hp
  obtain ⟨h₃,h₄,h₅⟩ := d.val (p:=p) hp
  simp [cross,restricted,part,h₁,h₂,h₃,h₄,h₅,jet]

lemma restrict_q (a : ℝ) :
    cellQ (some l) (c.U W) (a • restricted W (2*l)) = 0 := by
  have he : cellQ (some (2*l)) (c.U W) (a • restricted W (2*l)) = 0 := by
    rw [← energy_self,energy_smul,energy_comm,energy_smul,energy_self,h.qzero,mul_zero,mul_zero]
  rw [q_eq,region,slab_integral ((h.form.smul a).int_density h.matched)] at he
  refine Eq.trans ?_ he
  rw [q_eq,region]
  apply integral_congr_ae
  filter_upwards [slab_mem l] with p hp
  simp [density,restricted,part,h.outside (p:=p) hp]

lemma qzero_of_ae (hv : StripTest (slab l) v) {a : ℝ}
    (he : v.1 =ᵐ[volume.restrict (slab l)] a • dy W) : cellQ (some l) (c.U W) v = 0 := by
  refine (strip_q_eq hv (strip_of_cell h.pos (h.form.smul a)) ?_ _).trans (h.restrict_q _)
  filter_upwards [he,slab_mem l] with p hp hm
  change v.1 p = a * (restricted W (2*l)).1 p
  rw [h.restrict_val (p:=p) hm,hp]; rfl
end Facts

end Tangential.Ends
