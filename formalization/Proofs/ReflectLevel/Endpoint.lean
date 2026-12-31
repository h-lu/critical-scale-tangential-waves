module
public import Proofs.ReflectLevel.Partner

/-! Exact endpoint levels and existence of strict comparison directions at every parameter. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

lemma Trial.upper {b : Family g h u R} (t : Trial b n)
    (hη : η ∈ Icc (0:ℝ) 1) (ha : b.r.l n + (1-η)*t.size < a) :
    a ∈ cuts g h u R n η := by
  refine ⟨t.v,fun z hz => (b.passes (t.sum z)).mpr ?_⟩
  have hp := mul_pos (weights hη).1 (t.positive hz)
  have hm : left η * g.mass (t.sum z).1 ≤ g.reflectedMass η (t.sum z) :=
    le_add_of_nonneg_right (mul_nonneg (weights hη).2
      (mass_sq_nonneg g.Ω (t.sum z).2.1))
  have hc : b.paired η (t.sum z) < (a+b.shift) * (left η * g.mass (t.sum z).1) :=
    (t.combined hη z).trans_lt (mul_lt_mul_of_pos_right (by linarith only [ha]) hp)
  have he := pos_of_mul_pos_left ((b.paired_nonneg hη (t.domain z)).trans_lt hc) hp.le
  exact ⟨t.domain z,hp.trans_le hm,hc.trans_le (mul_le_mul_of_nonneg_left hm he.le)⟩

lemma first_pass (hw : Pass g h u R 1 a w) : g.BelowLevel h u a w.1 := by
  obtain ⟨hd,hm,hq⟩ := hw
  norm_num [Geometry.reflectedMass,Geometry.reflectedForm,mean] at hm hq
  exact ⟨hd.1,hm,hq⟩

lemma first_directions (ha : a ∈ cuts g h u R n 1) :
    Directions ℝ (g.BelowLevel h u a) (n+1) := by
  obtain ⟨v,hv⟩ := ha
  refine ⟨fun i => (v i).1,fun z hz => ?_⟩
  simpa only [Prod.fst_sum,Prod.smul_fst] using first_pass (hv z hz)

namespace Family
variable (b : Family g h u R)
include b

lemma nonempty (n : ℕ) (hη : η ∈ Icc (0:ℝ) 1) : (cuts g h u R n η).Nonempty := by
  obtain ⟨t⟩ := b.trial n
  exact ⟨_,t.upper hη (lt_add_one _)⟩

lemma at_one (n : ℕ) : cuts g h u R n 1 = Ioi (b.r.l n) := by
  obtain ⟨t⟩ := b.trial n
  refine Set.ext fun a => ⟨fun ha => (b.r.below_iff n).mp (first_directions ha),fun ha => ?_⟩
  exact t.upper ⟨zero_le_one,le_rfl⟩ (by simpa only [mem_Ioi,sub_self,zero_mul,add_zero] using ha)

lemma endpoint (n : ℕ) : g.reflectedLevel h u R 1 (n+1) = g.eigenvalue h u (n+1) := by
  change sInf (cuts g h u R n 1) = _
  rw [b.at_one,csInf_Ioi,b.r.level]

end Family

end Tangential.ReflectLevel
