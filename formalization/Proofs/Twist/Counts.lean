module
public import Proofs.Twist.Lower

/-! Exact Bloch counts, with no exclusion of twists close to integers. -/
public noncomputable section
namespace Tangential
open Floquet Twist
variable {c : Cells} {W : Field} {T β : ℝ} {F : ℝ → Field} {P : Line}

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma second_neg (hw : Wave c.upper W T) (hb : ¬IntegerTwist β)
    (r : Resolution T β (c.U W)) : r.l 1 < 0 := by
  refine lt_of_le_of_ne (second_le h.lines hw r) ?_
  intro he
  have hm := r.mode 1
  rw [he] at hm
  exact no_mode h hw hb hm

lemma noninteger_negative (hw : Wave c.upper W T) (hb : ¬IntegerTwist β) :
    Count ℂ (twistBelow T β (c.U W) 0) 2 := by
  obtain ⟨r⟩ := resolution h.lines hw.1 hw.2.1 hw.2.2.1 β
  exact ⟨(r.below_iff 1).mpr (h.second_neg hw hb r),
    fun hd => (two_bound h hw r).not_gt ((r.below_iff 2).mp hd)⟩

theorem all_twists (hq : c.PulseStatement) : c.AllTwists := by
  refine ⟨fun W hw => (hq.2.2.2.2.2 W hw).2.1,fun W T hw β => ?_⟩
  exact ⟨Floquet.spectrum h.lines hw.1 hw.2.1 hw.2.2.1 β,
    fun hb => ⟨integer_negative h hw hb,one_count h hw hb,fun _ => zero_iff h hw hb⟩,
    fun hb => ⟨h.noninteger_negative hw hb,zero_count h hw hb⟩⟩

end ValleyPath

theorem ActionData.twists (h : ActionData c F P) : c.AllTwists :=
  h.toValleyPath.all_twists h.planar.pulse

end Tangential
