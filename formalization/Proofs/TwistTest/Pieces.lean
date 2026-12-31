module
public import Proofs.TwistTest.Phase

/-! The two lifted nodal arcs give consecutive endpoint differences. The shared endpoint has measure zero. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate
open Twist Repeat Nodal

variable {c : Cells} {T β : ℝ} {W Z U : Field} {q : Line}

lemma first_arc (ht : 0 < T) {p : Pt} (hp : p ∈ slab T) :
    p ∈ arc T (T/2) 0 ↔ p ∈ slab (T/2) := by
  have hx : p.2 - (0:ℤ) • T ∈ Ioo 0 T := by rw [zero_smul,sub_zero]; exact hp
  constructor
  · intro h
    have he := local_arc ht (half_pos ht) (halves T) (i:=0) (by decide) hx h
    simpa [seg,slab] using he
  · intro h
    exact ⟨0,by simpa [seg,slab] using h⟩

lemma second_arc (ht : 0 < T) {p : Pt} (hp : p ∈ slab T) (hn : p.2 ≠ T/2) :
    p ∈ arc T (T/2) 1 ↔ p ∉ slab (T/2) := by
  constructor
  · intro h hh
    exact disjoint_left.mp (trial_disjoint ht (i:=0) (j:=1) (by decide))
      ((first_arc ht hp).mpr hh) h
  · intro h
    have hh : T/2 < p.2 := lt_of_le_of_ne (le_of_not_gt fun he => h ⟨hp.1,he⟩) hn.symm
    refine ⟨0,?_⟩
    simpa [seg,mul_div_cancel₀ T two_ne_zero] using And.intro hh hp.2

lemma first_pair (ht : 0 < T) (W U : Field) (v : Jet) :
    energy (some T) U (trial T W 0) v =
      ∫ p in slab (T/2), cross U (jet (dy W)) v p := by
  have hs : slab (T/2) ⊆ slab T := fun p hp => ⟨hp.1,hp.2.trans (half_lt_self ht)⟩
  rw [energy,show region (some T) = slab T from rfl,← inter_eq_right.mpr hs,
    ← setIntegral_indicator (Ends.slab_o _).measurableSet]
  apply integral_congr_ae
  filter_upwards [Ends.slab_mem T] with p hp
  have he := first_arc ht (p:=p) hp
  by_cases ha : p ∈ slab (T/2)
  · simp [trial,part,cross,jet,he.mpr ha,ha]
  simp [trial,part,cross,jet,mt he.mp ha,ha]

lemma total_pair (h : Ends.Facts c W T) {v : Jet} (hv : Confined (slab T) v) :
    energy (some T) (c.U W) (trial T W 0) v + energy (some T) (c.U W) (trial T W 1) v =
      energy (some T) (c.U W) (jet (dy W)) v := by
  have hi (i : Fin 2) : Confined (slab T) (trial T W i) :=
    ((Repeat.side h.lines h.wave (T:=T) ⟨h.wave.2.1,h.wave.2.2.1⟩ (halves T) i.isLt).form
      (repeated T _ _) h.mode.form).2.1
  unfold energy
  change (∫ p in slab T, _) + (∫ p in slab T, _) = ∫ p in slab T, _
  rw [← integral_add (confined_cross h.matched (hi 0) hv) (confined_cross h.matched (hi 1) hv)]
  apply integral_congr_ae
  filter_upwards [Ends.slab_mem T,ae_restrict_of_ae (Ends.ae_snd_ne (T/2))] with p hp hn
  have he := first_arc h.wave.2.1 (p:=p) hp
  have hk := second_arc h.wave.2.1 (p:=p) hp hn
  by_cases ha : p ∈ slab (T/2)
  · simp [trial,part,cross,jet,he.mpr ha,mt hk.mp (not_not.mpr ha)]
  simp [trial,part,cross,jet,mt he.mp ha,hk.mpr ha]

lemma slope_period (h : Ends.Facts c W T) (hz : UnitFrame W Z) :
    slope W Z T = slope W Z 0 := by
  have hp := h.mode.allowed.2.dy (h.mode.smooth.differentiable (by decide))
  apply integral_congr_ae
  filter_upwards with s
  have he : dy (dy W) (s,T) = dy (dy W) (s,0) := by simpa [shift] using congrFun hp (s,0)
  have he' : Z (s,T) = Z (s,0) := by simpa [shift] using congrFun (period_Z h.lines h.wave hz) (s,0)
  simp only [he,he']

def jump (T : ℝ) (W Z : Field) (q : Line) (i : Fin 2) :=
  if i = 0 then slope W Z (T/2) * q (T/2) - slope W Z 0 * q 0
  else slope W Z 0 * q T - slope W Z (T/2) * q (T/2)

lemma evaluate (h : Ends.Facts c W T) (hz : UnitFrame W Z)
    (hq : DeformTest.Profile (some T) q) (i : Fin 2) :
    energy (some T) (c.U W) (trial T W i) (jet (test Z q)) = jump T W Z q i := by
  have h1 := (first_pair h.wave.2.1 W (c.U W) (jet (test Z q))).trans
    (boundary h.lines h.wave.1 (half_pos h.wave.2.1) hz hq)
  fin_cases i
  · exact h1
  have ht := total_pair h (admissible hz hq).confined
  rw [h1,energy,energy,show region (some T) = slab T from rfl,
    boundary h.lines h.wave.1 h.wave.2.1 hz hq,slope_period h hz] at ht
  change (∫ p in slab T, cross (c.U W) (trial T W 1) (jet (test Z q)) p) =
    slope W Z 0 * q T - slope W Z (T/2) * q (T/2)
  linarith only [ht]

end Tangential.TwistTest

