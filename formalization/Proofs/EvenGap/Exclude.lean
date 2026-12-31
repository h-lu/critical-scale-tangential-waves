module
public import Proofs.EvenGap.Center

/-! Crest-centred limiting fields are excluded both at an interior period and at the pulse. -/
@[expose] public noncomputable section
namespace Tangential.EvenGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology


variable {c : Cells} {W f : ℕ → Field} {T a : ℕ → ℝ} {p : ℕ → Pt}

lemma wave_even_zero (hc : c.Planar) {U v : Field} {L : ℝ} (hu : Wave c.upper U L)
    (he : EvenZ v) (hb : BoundedField v) (hj : SlowJacobi (c.U U) v) (hp : Period v L) :
    v = 0 := by
  have hr := Twist.rapid_solution hc.1 hu (a:=0) hj.reg hb
    (fun x => by linarith only [hj.eq x])
  have hk : CellKernel (some L) (c.U U) v :=
    ⟨hj.reg,⟨hu.2.1,hp⟩,(hr.decay.on_slab L).l2,hj.eq⟩
  obtain ⟨b,h⟩ := ((Ends.facts hc hu).kernel v).mp hk
  ext ⟨s,z⟩
  have hh := he s z
  simp only [h,Pi.smul_apply,smul_eq_mul,(Ends.facts hc hu).odd,Pi.zero_apply] at hh ⊢
  linarith

lemma exclude (hc : c.Planar) (hw : ∀ n, Wave c.upper (W n) (T n))
    (ha : ∀ n, |a n| ≤ width c) (hd : ∀ n, Peak c (W n) (T n) (a n) (f n) (p n))
    (ha' : Tendsto a atTop (𝓝 0)) {H : ℝ}
    (hs : Tendsto (fun n => c.stress (W n) 0) atTop (𝓝 H)) (hH : H < c.HStar) : False := by
  obtain ⟨F,P,h⟩ := hc.1.valley_path
  let s := fun n => c.stress (W n) 0
  have hT (n) : c.lengthH F P (s n) = T n := (h.all_waves (hw n)).2.2.symm
  have hW (n) : c.centerH F P (s n) = W n := (h.all_waves (hw n)).2.1.symm
  have hm (n) : s n ∈ Ioo 0 c.HStar := (h.all_waves (hw n)).1
  have hl {V : Field} := nonzero_limit (V:=V) hc.1 hc.2.2.2.1 hw ha hd
  have hn : 0 ≤ H := ge_of_tendsto hs (Eventually.of_forall fun n => (hm n).1.le)
  rcases hn.eq_or_lt with rfl|h0
  · have hh : Tendsto s atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun n => (hm n).1⟩
    have ht : Tendsto T atTop atTop := (h.length_zero.comp hh).congr hT
    have hq := hc.2.2.2.1
    obtain ⟨g,hg,he,hb,hj,_⟩ := hl ((hq.2.1 _).mpr rfl).1.1
      (hc.1.long_wave hq hw ht) ha'
    exact hg (hc.1.pulse_even_zero hq he hb hj)
  have hi : H ∈ Ioo 0 c.HStar := ⟨h0,hH⟩
  have ht : Tendsto T atTop (𝓝 (c.lengthH F P H)) :=
    ((h.length_analytic _ hi).continuousAt.tendsto.comp hs).congr hT
  have hv : Tendsto W atTop (𝓝 (c.centerH F P H)) := by
    have hj := (h.inv_analytic hi).1.continuousAt.tendsto.comp hs
    apply Tendsto.congr (f₁:=c.centerH F P ∘ s) hW
    exact tendsto_pi_nhds.mpr (fun x => h.centered_limit (h.inv_mem hi) hj 0
      (tendsto_const_nhds (x:=x)))
  have hu := (h.waveH hi).1
  obtain ⟨g,hg,he,hb,hj,hp⟩ := hl hu.1 hv ha'
  exact hg (wave_even_zero hc hu he hb hj (hp _ ht))

end Tangential.EvenGap

