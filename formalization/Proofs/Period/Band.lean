module
public import Proofs.Period.Frequency

/-! The trial and spectral bounds are needed only on the stated
frequency set. The exact branch need not be a graph there in advance. -/
@[expose] public noncomputable section
namespace Tangential.PeriodLaw
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P V : Line} {x y a b d : ℝ}
  {S : Set ℝ} {U : ℝ → SupField} {m : Frame c tau}

structure Band (V : Line) (S : Set ℝ) (d : ℝ) (U : ℝ → SupField) : Prop where
  continuous : ContinuousOn U S
  trial : ∀ k ∈ S, Trial V (tau/k) d (stretch k (U k))

def Located (m : Frame c tau) (F : ℝ → Field) (P : Line) (b : ℝ) (f : SupField) (r : ℝ) :=
  ∃ y, Rising (c.frequencyH F P) c.HStar y b ∧ dist (m.waveAt F P y) f ≤ r

lemma Located.transfer {f g : SupField} {r s : ℝ} (h : Located m F P b f r)
    (he : dist f g + r ≤ s) : Located m F P b g s := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨u,hu,(dist_triangle _ f _).trans (by linarith)⟩

namespace Band
variable (h : Band c.upper S d U) (hp : ValleyPath c F P)
include h hp

lemma at_point (hx : x ∈ Ioo 0 c.HStar) (hh : c.frequencyH F P x ∈ S)
    (he : dist (m.waveAt F P x) (U (c.frequencyH F P x)) ≤ d/4) :
    deriv (c.frequencyH F P) x ≠ 0 ∧
      dist (m.waveAt F P x) (U (c.frequencyH F P x)) ≤ d/6 := by
  have ht := h.trial _ hh
  rw [hp.frequency_length hx] at ht
  have hd := ht.positive
  have h1 := (hp.distance m hx _ _ (by positivity)).mp he
  refine ⟨?_,(hp.distance m hx _ _ (by positivity)).mpr
    (ht.improve hp.lines (hp.waveH hx).1 h1)⟩
  rw [hp.frequency_deriv hx]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr tau_pos.ne') (ht.noncritical hp hx h1))
    (pow_ne_zero _ (hp.waveH hx).1.2.1.ne')

lemma along (hy : Rising (c.frequencyH F P) c.HStar y b)
    (he : dist (m.waveAt F P y) (U b) ≤ d/4) (hx : x ∈ Ioc 0 y)
    (hmap : MapsTo (c.frequencyH F P) (Icc x y) S) :
    deriv (c.frequencyH F P) x ≠ 0 ∧
      dist (m.waveAt F P x) (U (c.frequencyH F P x)) ≤ d/6 := by
  apply h.at_point hp ⟨hx.1,hx.2.trans_lt hy.mem.2⟩ (hmap (left_mem_Icc.mpr hx.2))
  by_contra! hn
  let e := fun t => dist (m.waveAt F P t) (U (c.frequencyH F P t))
  have hi := (Icc_subset_Ioo_iff hx.2).mpr ⟨hx.1,hy.mem.2⟩
  have hc : ContinuousOn e (Icc x y) := continuous_dist.comp_continuousOn
    (((hp.wave_cont m).mono hi).prodMk
      (h.continuous.comp (hp.frequency_analytic.continuousOn.mono hi) hmap))
  rw [← hy.value] at he
  obtain ⟨t,ht,he'⟩ := intermediate_value_Icc' hx.2 hc
    (show d/4 ∈ Icc (e y) (e x) from ⟨he,hn.le⟩)
  have ht' : e t ≤ d/6 := (h.at_point hp (hi ht) (hmap ht) (m:=m) he'.le).2
  linarith only [he',ht',(h.trial _ (hmap ht)).positive]

omit h
theorem descend (h : Band c.upper (Icc a b) d U) (ha : 0 < a) (hab : a < b)
    (hi : Located m F P b (U b) (d/4)) : Located m F P a (U a) (d/6) := by
  obtain ⟨y,hy,he⟩ := hi
  obtain ⟨x,hx,hx'⟩ := hy.descend hp.frequency_analytic hp.frequency_zero ha hab
    (fun t ht hh => h.along hp hy he ht hh)
  rw [hx.value] at hx'
  exact ⟨_,hx,hx'⟩

theorem finish (h : Band c.upper (Ioc 0 b) d U) (hi : Located m F P b (U b) (d/4)) :
    ∀ H ∈ Ioo 0 c.HStar, deriv (c.lengthH F P) H < 0 := by
  obtain ⟨y,hy,he⟩ := hi
  exact fun H hH => (hp.period_sign hH).mp (hy.finish hp.frequency_analytic
    (fun _ ht => hp.frequency_pos ht) (fun _ hx hm => (h.along hp hy he hx hm).1) H hH)

end Band
end Tangential.PeriodLaw
