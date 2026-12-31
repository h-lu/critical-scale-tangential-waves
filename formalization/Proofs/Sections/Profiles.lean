module
public import Proofs.Sections.Coefficient

/-! The two elliptic profiles W and -∂z W satisfy every analytic and
boundary hypothesis used in the four-variable argument. -/
public noncomputable section
namespace Tangential.Sections
open Set MeasureTheory
open scoped ContDiff
variable {V : Line} {W f : Field} {S : Set ℝ} {t : Option ℝ} {n : ℕ}

lemma SummableField.neg (h : SummableField S f) : SummableField S (-f) := by
  obtain ⟨B,hB⟩ := h.bdd
  exact ⟨h.cont.neg,⟨B,fun x hx => by rw [Pi.neg_apply,abs_neg]; exact hB x hx⟩,h.int.neg⟩

lemma summable (hs : box S ⊆ region t)
    (h : Rates.Higher Rates.Rapid n (fun _ : Unit => f)) (hh : LocalDerivatives t n f) :
    SummableField S f := by
  obtain ⟨C,_,hC⟩ := (h.base.2 1 one_pos).mono (by norm_num : -(1:ℝ) ≤ 0)
  exact ⟨(h.base.1 ()).continuous,⟨C,fun x _ => by simpa using hC () x⟩,
    hh.loc.integrable.mono_set hs⟩

lemma strip_end (h : WaveOrPulse V W) (hV : IsUpper V) (hs : HalfStrip W S) :
    ∃ t, box S ⊆ region t ∧ FiniteEnds t W := by
  rcases hs.span with rfl|⟨b,hb,rfl⟩
  · rcases h with ⟨L,h⟩|⟨h,_⟩
    · have hh := hs.pos 0 (L/2) (by rw [interior_Ici]; exact half_pos h.2.1)
      exact False.elim (hh.ne (h.dy_half _))
    exact ⟨none,subset_univ _,h.decays hV⟩
  exact ⟨some b,fun _ hx => by have hh := hx.2; rw [interior_Icc] at hh; exact hh,hb⟩

lemma profile (h : WaveOrPulse V W) (hV : IsUpper V) (hs : HalfStrip W S) :
    Profile S W := by
  obtain ⟨t,ht,he⟩ := strip_end h hV hs
  have hr := h.positive.higher hV 2
  have hl := h.positive.localized hV he 2
  exact ⟨hs.span,h.positive.axial hV,fun _ _ _ _ => (h.positive.2.2 _).le,
    fun x _ => h.positive.2.2 x,fun t ht hi => .inr (hs.ends _ ht hi),
    summable ht hr hl,summable ht hr.2.1 hl.first,summable ht hr.2.2 hl.second,
    summable ht hr.2.1.2.1 hl.first.first,summable ht hr.2.2.2.2 hl.second.second⟩

lemma profile_deriv (h : WaveOrPulse V W) (hV : IsUpper V) (hs : HalfStrip W S) :
    Profile S (-dy W) := by
  obtain ⟨t,ht,he⟩ := strip_end h hV hs
  have hr := (h.positive.higher hV 3).2.2
  have hl := (h.positive.localized hV he 3).second
  refine ⟨hs.span,(h.positive.axial hV).dy.neg,?_,?_,?_,(summable ht hr hl).neg,?_,?_,?_,?_⟩
  · exact fun s hss z hz => Radial.velocity h.positive hV hs 0 (s,z) hss hz
  · exact fun x hx => neg_pos.mpr (hs.pos _ _ hx.2)
  · exact fun z hz hi => .inl fun s => by simp [hs.ends z hz hi s]
  · rw [dx_neg]; exact (summable ht hr.2.1 hl.first).neg
  · rw [dy_neg]; exact (summable ht hr.2.2 hl.second).neg
  · rw [dx_neg,dx_neg]; exact (summable ht hr.2.1.2.1 hl.first.first).neg
  · rw [dy_neg,dy_neg]; exact (summable ht hr.2.2.2.2 hl.second.second).neg

theorem determinant (h : WaveOrPulse V W) (hV : IsUpper V) (hs : HalfStrip W S) :
    ∀ x ∈ box S ×ˢ box S, x ∈ ordered true → Q W W x ≤ P W W x :=
  (profile h hV hs).compare (fun x => by
    linarith [h.positive.1.2 x]) (delta_sign h.positive hV hs 1 one_pos)

theorem determinant_deriv (h : WaveOrPulse V W) (hV : IsUpper V) (hs : HalfStrip W S) :
    ∀ x ∈ box S ×ˢ box S, x ∈ ordered true → Q (-dy W) (-dy W) x ≤ P (-dy W) (-dy W) x :=
  (profile_deriv h hV hs).compare (fun x => by
    rw [lap_neg,Pi.neg_apply,Pi.neg_apply,h.positive.lap_dy_eq hV]
    ring) (delta_sign h.positive hV hs 2 (by norm_num))

end Tangential.Sections

