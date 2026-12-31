module
public import Proofs.WaveShift.Orders

/-! Phase dependence through the translated elliptic inverse, the continuous representative and the quadratic load. -/
@[expose] public noncomputable section
namespace Tangential.WaveShift
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

variable {E G L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y B : ℝ → ℝ → E} {Z : ℝ → ℝ → G} {m : ℕ}
    {w r : ℝ → V} {q b l : ℝ → M} {U : ℝ → SupField}

lemma view_uniform {d : ℝ → M} (hq : Mass n q) (hb : Mass n b) (hl : Mass n l)
    (hd : Mass n d) : Uniform n (fun s => Flat.view (q s) (b s) (l s) (d s)) := by
  unfold Uniform Flat.view
  simp_rw [move_add,Window.translate]
  exact ((Slice.map _ hq).add (Slice.map _ hb)).add ((Slice.map _ hl).add (Slice.map _ hd))

lemma Uniform.base (h : Uniform n U) : ContDiff ℝ ∞ U := by
  simpa only [move_zero] using Slice.base h

lemma Form.uniform (h : Form (n+1) w) : Uniform n (fun s => Flat.read (w s)) :=
  view_uniform h.down.mass h.down.vert h.down.horiz h.next.vert

lemma Form.square (h : Form (n+1) w) :
    Mass (n+1) (fun s => Wall.mult (Flat.read (w s)) (j (w s))) := by
  have ht := h.down.horiz.variable_mult h.uniform
  exact (ht.add ht).der (h.down.mass.variable_mult h.uniform).base
    fun s => sq_der (h.high s).read (h.high s).uniform.continuous (der_val _)

lemma gain (h : ∀ s, Problem a (w s) (q s) (b s) (l s))
    (ha : ContDiff ℝ ∞ (Flat.move a))
    (hq : Mass n q) (hb : Mass (n+1) b) (hl : Mass (n+1) l) :
    Form (n+1) w := by
  have hu := (hq.load.add (Slice.map (dual x) hb)).add (Slice.map (dual y) hl)
  apply (Slice.pair (ContinuousLinearMap.id ℝ (V →L[ℝ] V))
    (Slice.fixed (form_inverse.comp ha)) hu).congr
  intro s t
  apply (invertible _).inverse_apply_eq.mpr
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left,inner_add_left,dual_apply,dual_apply,dual_apply,(h s).translate t v]

lemma loads (hc : Cut O η) (ha : ContDiff ℝ ∞ (Flat.move a)) (hw : Form n w) (hq : Mass n q) :
    Mass n (fun s => ordinary a hc (w s) (q s)) ∧
      Mass (n+1) (fun s => gx a hc (w s)) ∧ Mass (n+1) (fun s => gy a hc (w s)) :=
  ⟨((hq.add (hw.mass.mult hc.moving)).sub ((hw.tangent ha).mult (first_move hc ha))).sub
      (hw.vert.mult hc.y.moving),
    hw.extra.mult (first_move hc ha),hw.extra.mult (second_move hc ha)⟩

lemma Mass.more (h : ∀ n, Mass n q) (i : ℕ) : Mass i (fun s => Xd (q s)) := by
  apply (Slice.next (h (i+1))).congr
  intro s t
  have hr : R (q s) := fun n => (h n).reg s
  exact (hr.der t).deriv

lemma face_uniform (hq : ∀ n, Mass n q) (hb : ∀ n, Mass n b) (n : ℕ) :
    Uniform n (fun s => face (q s) (b s)) :=
  view_uniform (hq n) (hb n) (Mass.more hq n) (Mass.more hb n)

end Tangential.WaveShift
