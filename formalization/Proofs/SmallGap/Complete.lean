module
public import Proofs.SmallGap.Near

/-! A single coercivity constant for every periodic half-strip, the lower line and the pulse. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open HalfGap Ends

variable {c : Cells} {l d : ℝ} {v u : Jet} {f W U : Field}

lemma reflect_orth {b : ℝ} (hd : Doubles l v u) (ho : Orth (slab l) f v.1)
    (hh : ∀ p, f (R (2*l) p) = b * f p) :
    Orth (slab (2*l)) f u.1 := by
  have h := (Measure.measurePreserving_sub_left volume (2*l)).quasiMeasurePreserving.ae ho
  filter_upwards [ho,h,show ∀ᵐ z : ℝ, z ≠ l from ae_iff.mpr (by simp)] with z hz hz' hn hm
  change 0 < z ∧ z < 2*l at hm
  rcases lt_or_gt_of_ne hn with h1|h1
  · have he (s : ℝ) := (hd.val (p:=(s,z)) ⟨hm.1,h1⟩).1
    simp only [he]
    exact hz ⟨hm.1,h1⟩
  · have hm' : 0 < 2*l-z ∧ 2*l-z < l := ⟨by linarith,by linarith⟩
    have hr (s : ℝ) : R (2*l) (s,2*l-z) = (s,z) := by simp [R]
    have he (s : ℝ) := (hd.opp (p:=(s,2*l-z)) hm').1
    have hf (s : ℝ) := hh (s,2*l-z)
    simp only [hr] at he hf
    specialize hz' hm'
    simp only [hf,he,mul_assoc,integral_const_mul,hz',mul_zero]

def Half (l : ℝ) (f U : Field) (d : ℝ) :=
  ∀ v, StripTest (slab l) v → Orth (slab l) f v.1 →
    d * sqMass (slab l) v.1 ≤ Q (slab l) U v

lemma Half.mono {a : ℝ} (h : Half l f U d) (ha : a ≤ d) : Half l f U a :=
  fun v hv ho => (mul_le_mul_of_nonneg_right ha
    (integral_nonneg fun _ => sq_nonneg _)).trans (h v hv ho)

lemma wave_half (h : Facts c W (2*l)) (ht : Positive c d (2*l) W) :
    Half l (dy W) (c.U W) d := by
  intro v hv ho
  have hu := doubles h.pos hv
  have he := ht _ hu.form (reflect_orth (b:=-1) hu ho (fun p => by
    have hh := congrFun h.mode.allowed.2 (p.1,-p.2)
    simpa only [shift,h.odd,R,sub_eq_neg_add,neg_one_mul] using hh))
  rw [mass_double hu,hu.q h.matched h.sym h.per] at he
  change _ ≤ cellQ (some l) _ _
  linarith only [he]

lemma line_half (hc : c.Lines) (hb : Bound c d) (he : 2*l = c.LStar) :
    Half l (liftLine c.φ) (liftLine c.lower) d := by
  intro v hv ho
  have hl : 0 < l := by linarith [hc.LStar_pos]
  have hu := doubles hl hv
  have ht := hu.form
  have hs := reflect_orth (b:=1) hu ho (fun _ => (one_mul _).symm)
  rw [he] at ht hs
  have hp (j : ℤ) : pair (some c.LStar) (join hl v).1 (c.harmonic j) = 0 := by
    have hj : c.harmonic j = transverse (Angle.q c.LStar j) * liftLine c.φ := by
      ext; exact mul_comm _ _
    rw [pair_comm,hj]
    exact factor_zero ht hs _ (hj ▸ (hc.harmonic_mode j).l2)
  have hm := hb _ ht
  simp only [hp,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,add_zero] at hm
  rw [← he,mass_double hu,hu.q hc.2.1.lift (fun _ _ => rfl) rfl] at hm
  change _ ≤ cellQ (some l) _ _
  linarith only [hm]

theorem halves (hc : c.Planar) :
    ∃ a : ℝ, 0 < a ∧ Half (c.LStar/2) (liftLine c.φ) (liftLine c.lower) a ∧
      (∀ {W l}, Wave c.upper W (2*l) → Half l (dy W) (c.U W) a) ∧
      ∀ v, CellForm none v → Orth Ends.H (dy c.Q) v.1 →
        a * sqMass Ends.H v.1 ≤ Q Ends.H (c.U c.Q) v := by
  obtain ⟨b,hb,hB⟩ := bound hc.1
  obtain ⟨d,ε,hd,hε,hg⟩ := near hc.1
  obtain ⟨a,ha,hp,hw⟩ := estimates hc hε
  refine ⟨min b (min d a),lt_min hb (lt_min hd ha),
    (line_half hc.1 hB (mul_div_cancel₀ _ two_ne_zero)).mono (min_le_left ..),?_,?_⟩
  · intro W l h
    rcases le_or_gt (c.stress W 0) (c.HStar-ε) with hs|hs
    · have hh : Half l (dy W) (c.U W) a := fun _ hv ho =>
        HalfGap.wave (facts hc h) (hw h hs) ha hv ho
      exact hh.mono ((min_le_right ..).trans (min_le_right ..))
    exact (wave_half (facts hc h) (hg h hs)).mono ((min_le_right ..).trans (min_le_left ..))
  intro v hv ho
  exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..))
    (integral_nonneg fun _ => sq_nonneg _)).trans (HalfGap.pulse hc hp ha hv ho)

end Tangential.SmallGap

