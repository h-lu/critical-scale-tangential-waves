module
public import Proofs.WholeGap.Orthogonal

/-! One linear moment on each half controls the form on the whole region. -/
@[expose] public noncomputable section
namespace Tangential.DeformGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap WholeGap Deformation

variable {S Ω : Set Pt} {W U : Field} {T d : ℝ} {c : Cells} {v : Jet}

def RealRank (Ω : Set Pt) (U : Field) (d : ℝ) :=
  ∃ L : Jet →ₗ[ℝ] (Fin 2 → ℝ), ∀ v, StripTest Ω v → L v = 0 →
    d * sqMass Ω v.1 ≤ Q Ω U v

lemma functional (h : Wall.L S (W*W)) :
    ∃ L : Jet →ₗ[ℝ] ℝ, ∀ v, StripTest S v → L v = moment S W v.1 := by
  let p : Submodule ℝ Jet :=
    { carrier := {v | Wall.L S v.1}
      zero_mem' := MemLp.zero
      add_mem' := fun {v w} hv hw => MemLp.add hv hw
      smul_mem' := fun t v hv => MemLp.const_smul hv t }
  let m : p →ₗ[ℝ] ℝ :=
    { toFun := fun v => moment S W v.val.1
      map_add' := by
        intro u v
        have hu : Wall.L S u.val.1 := u.property
        have hv : Wall.L S v.val.1 := v.property
        change (∫ x in S, (u.val.1 x+v.val.1 x) * (W*W) x) = _
        simp only [add_mul]
        exact integral_add (hu.integrable_mul h) (hv.integrable_mul h)
      map_smul' := by
        intro t v
        change (∫ x in S, t * v.val.1 x * (W*W) x) = t * ∫ x in S, v.val.1 x * (W*W) x
        simp only [mul_assoc,integral_const_mul] }
  obtain ⟨L,hL⟩ := m.exists_extend
  exact ⟨L,fun v hv => DFunLike.congr_fun hL (⟨v,hv.2.1.1⟩ : p)⟩

def both (L : Jet →ₗ[ℝ] ℝ) (T : ℝ) : Jet →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![L v,L (back T v)]
  map_add' v w := by
    have he : back T (v+w) = back T v + back T w := by ext <;> simp [back,add_comm]
    ext i
    fin_cases i <;> simp [he]
  map_smul' a v := by
    have he : back T (a • v) = a • back T v := by ext <;> simp [back]
    ext i
    fin_cases i <;> simp [he]

lemma two_sides (hu : Matched (c.U W)) (hp : 0 < moment S W W) (hw : Wall.L S (W*W))
    (he : EvenGap.Estimate S c W d)
    (hs : ∀ v, StripTest Ω v → StripTest S v ∧ StripTest S (back T v))
    (hf : ∀ p, c.U W (R T p) = c.U W p)
    (hi : ∀ f : Field, IntegrableOn f Ω →
      (∫ p in Ω, f p) = (∫ p in S, f p) + ∫ p in S, f (R T p)) :
    RealRank Ω (c.U W) d := by
  obtain ⟨L,hL⟩ := functional hw
  have h0 (v : Jet) (hv : StripTest S v) (hl : L v = 0) :
      0 ≤ ∫ p in S, cost d (c.U W) v p := by
    have hh := he v hv
    rw [← hL v hv,hl,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    rw [integral_cost (hv.2.int_density hu) hv.2.1.integrable_mass]
    linarith only [nonpos_of_mul_nonpos_left hh hp]
  refine ⟨both L T,fun v hv hz => ?_⟩
  obtain ⟨h1,h2⟩ := hs _ hv
  have hx : IntegrableOn (cost d (c.U W) v) Ω :=
    (hv.2.int_density hu).sub (hv.2.1.integrable_mass.const_mul _)
  rw [← sub_nonneg,← integral_cost (hv.2.int_density hu) hv.2.1.integrable_mass,hi _ hx]
  simp_rw [cost_reverse hf v]
  exact add_nonneg (h0 _ h1 (congrFun hz 0)) (h0 _ h2 (congrFun hz 1))

lemma wave_rank {l : ℝ} (h : Facts c W (2*l)) (he : EvenGap.Estimate (slab l) c W d) :
    RealRank (slab (2*l)) (c.U W) d := by
  have hw := h.wave.1
  have hi : Wall.L (slab l) W := (hw.normal_decay h.lines.isUpper).on_slab l |>.l2
  have hs : 0 < volume (slab l) := (slab_o l).measure_pos volume
    ⟨(0,l/2),half_pos h.pos,half_lt_self h.pos⟩
  apply two_sides h.matched (cube_pos (c:=c) hw hs hi) (hw.2.1.l2_mul hw.1.1.continuous hi)
    he _ (reflect_eq h.sym h.per)
  · intro f hf
    rw [slab_integral hf]
    rw [IntegrableOn,slab_measure,integrable_add_measure] at hf
    exact integral_add hf.1 (((mapped (2*l) (slab_o l).measurableSet).integrable_comp_emb
      (embedding _)).mpr hf.2)
  · intro v hv
    have hs : slab l ⊆ slab (2*l) := fun p hp =>
      ⟨hp.1,hp.2.trans (by linarith [h.pos])⟩
    exact ⟨restrict_test (slab_o _) (slab_o _) hs hv,
      restrict_test (slab_o _) (slab_o _) hs (test_reverse hv)⟩

lemma pulse_rank (hc : c.Planar) (he : EvenGap.Estimate Ends.H c c.Q d) :
    RealRank univ (c.U c.Q) d := by
  have hq := hc.2.2.2.1
  have hp := ((hq.2.1 _).mpr rfl).1
  have hw := hp.1
  have hi := (hp.l2 hc.1.isUpper).restrict (s:=Ends.H)
  have hs : 0 < volume Ends.H := H_open.measure_pos volume ⟨(0,1),show (0:ℝ) < 1 from one_pos⟩
  apply two_sides (T:=0) ((hc.1.matched_iff _).mpr (.inr hw)) (cube_pos (c:=c) hw hs hi)
    (hw.2.1.l2_mul hw.1.1.continuous hi) he
  · intro v hv
    have ht : CellForm none v := ⟨hv.1,hv.2,trivial⟩
    exact ⟨plane_strip ht,plane_strip (reverse ht _)⟩
  · intro p
    simp only [Cells.U,R,zero_sub,Pi.sub_apply,liftLine,hq.2.2.1 _ _]
  · intro f hf
    rw [Measure.restrict_univ]
    exact plane_int (integrableOn_univ.mp hf)

end Tangential.DeformGap

