module
public import Proofs.GrowingFlux.Observation

/-! The normal orthogonal component and its pointwise projection and norm identities. -/
@[expose] public noncomputable section
namespace Tangential.Transverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux

def off (R F : Field) : Field := F - transverse (proj R F)*R

variable {R V U f F : Field} {η z : ℝ} {u : Jet} {p : Line}

lemma mult_good (hf : Good f) (hp : ContDiff ℝ ∞ p) : Good (transverse p*f) := by
  intro z
  obtain ⟨q,hq,he⟩ := Wall.cut_at (univ_mem (f:=𝓝 z))
  have hc : compactLine (q*p) := ⟨hq.smooth.mul hp,hq.compact.mul_right⟩
  obtain ⟨g,hg,ht⟩ := hf.mul_left (transverse_growth hc) z
  refine ⟨g,hg,?_⟩
  filter_upwards [he,ht] with t h1 h2 s
  simpa only [Pi.mul_apply,transverse,h1,one_mul] using h2 s

lemma proj_off (i : MemLp (fun s => F (s,z)) 2) (hr : Good R) (hf : Good f) :
    proj f (off R F) z = proj f F z - proj R F z * proj f R z := by
  have h1 := i.integrable_mul (hf.slice z)
  have h2 := ((hr.mul hf).int z).const_mul (proj R F z)
  change _ = (∫ s, F (s,z)*f (s,z)) - proj R F z * (∫ s, R (s,z)*f (s,z))
  erw [← integral_const_mul,← integral_sub h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [off,transverse,Pi.mul_apply,Pi.sub_apply]; ring)

lemma off_slice (i : MemLp (fun s => F (s,z)) 2) (hr : Good R) :
    MemLp (fun s => off R F (s,z)) 2 :=
  i.sub ((hr.slice z).const_mul (proj R F z))

lemma orth (i : MemLp (fun s => F (s,z)) 2) (hr : Good R) (hn : ∀ t, proj R R t = 1) :
    proj R (off R F) z = 0 := by
  rw [proj_off i hr hr,hn,mul_one,sub_self]

lemma norm_le (i : MemLp (fun s => F (s,z)) 2) (hr : Good R) (hn : ∀ t, proj R R t = 1) :
    size (off R F) z ≤ size F z := by
  have hi := off_slice i hr
  have he : size (off R F) z^2 = proj (off R F) F z := by
    have ha := hi.integrable_mul i
    have hb := (hi.integrable_mul (hr.slice z)).const_mul (proj R F z)
    rw [size_sq,proj_symm]
    calc
      _ = proj F (off R F) z - proj R F z * proj R (off R F) z := by
        unfold proj
        erw [← integral_const_mul,← integral_sub ha hb]
        exact integral_congr_ae (Eventually.of_forall fun _ => by
          simp only [off,transverse,Pi.mul_apply,Pi.sub_apply]; ring)
      _ = _ := by rw [orth i hr hn,mul_zero,sub_zero]
  by_contra! h
  have hp := (size_nonneg F z).trans_lt h
  exact (mul_lt_mul_of_pos_left h hp).not_ge
    (by rw [← sq,he]; exact (le_abs_self _).trans (proj_bound hi i))

lemma off_smooth (h : Reduced V R η u) (k : Realizes V R η u F) :
    ContDiff ℝ ∞ (off R F) := by
  rw [off,k.projected h h.axis]
  exact k.smooth.sub (mult_good h.axis (h.smooth h.axis).1).smooth

lemma off_first (h : Reduced V R η u) (k : Realizes V R η u F) (z : ℝ) :
    proj (dy R) (off R F) z = coordM u (dy R) z := by
  rw [proj_off ((k.sections h).2 z) h.axis h.axis.y,proj_normal h.axis h.unit,
    mul_zero,sub_zero,k.projected h h.axis.y]

end Tangential.Transverse

