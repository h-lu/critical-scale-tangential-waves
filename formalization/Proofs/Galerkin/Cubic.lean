module
public import Proofs.Galerkin.Compact

/-! The actual cubic functional on a strip, its variations and finite-dimensional
continuity. These identities only use L² products that are integrable. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin
open MeasureTheory Set Filter
open scoped ContDiff Topology
variable {c : Cells} {T : ℝ} {f g u : Field}

def tri (T : ℝ) (f g u : Field) := pair (some T) (f*g) u
def cubic (T : ℝ) (f : Field) := tri T f f f

lemma tri_swap (T : ℝ) (f g u : Field) : tri T f g u = tri T u g f := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply]; ring
lemma tri_comm (T : ℝ) (f g u : Field) : tri T f g u = tri T g f u := by rw [tri,mul_comm,tri]
lemma tri_smul (T : ℝ) (f g u : Field) (a : ℝ) : tri T f g (a • u) = a * tri T f g u :=
  pair_smul_right ..

lemma Regular.mul (hf : Regular c.upper T f) (hc : c.Lines) (hg : L2Cell (some T) g) :
    L2Cell (some T) (f*g) :=
  (massNorm_mul hg hf.smooth.continuous (hf.sup_bound hc)).1

lemma tri_add (hf : L2Cell (some T) (f*g)) {u v : Field}
    (hu : L2Cell (some T) u) (hv : L2Cell (some T) v) :
    tri T f g (u+v) = tri T f g u + tri T f g v := by
  simp only [tri,pair_comm (some T) (f*g),pair_add hu hv hf]

lemma tri_sum {ι : Type*} [Fintype ι] {p : ι → Field} (hf : L2Cell (some T) (f*g))
    (hp : ∀ i, L2Cell (some T) (p i)) (a : ι → ℝ) :
    tri T f g (∑ i, a i • p i) = ∑ i, a i * tri T f g (p i) := by
  simp only [tri,pair_comm (some T) (f*g),pair_linear a hp hf]

lemma cubic_smul (T : ℝ) (f : Field) (a : ℝ) : cubic T (a • f) = a^3*cubic T f := by
  rw [cubic,tri_smul,tri_swap,tri_smul,tri_comm,tri_swap,tri_smul,cubic]
  ring

lemma cross_cubic (hc : c.Lines) (hf : Regular c.upper T f) (hg : Regular c.upper T g) (hu : L2Cell (some T) u) (a : ℝ) :
    tri T (f+a • g) (f+a • g) u = tri T f f u +
      2*a*tri T f g u + a^2*tri T g g u := by
  have he : (f+a • g)*(f+a • g) = f*f + (2*a) • (f*g) + a^2 • (g*g) := by
    ext x; simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]; ring
  unfold tri
  rw [he,pair_add ((hf.mul hc hf.base.l2).add ((hf.mul hc hg.base.l2).const_smul _))
      ((hg.mul hc hg.base.l2).const_smul _) hu,
    pair_add (hf.mul hc hf.base.l2) ((hf.mul hc hg.base.l2).const_smul _) hu,pair_smul,pair_smul]

lemma cubic_expand (hc : c.Lines) (hf : Regular c.upper T f) (hg : Regular c.upper T g) (a : ℝ) :
    cubic T (f+a • g) = cubic T f + 3*a*tri T f f g + 3*a^2*tri T g g f + a^3*cubic T g := by
  have hk := hf.add hc.isUpper.smooth (hg.smul a)
  rw [cubic,tri_add (hk.mul hc hk.base.l2) hf.base.l2 (hg.smul a).base.l2,tri_smul,
    cross_cubic hc hf hg hf.base.l2,cross_cubic hc hf hg hg.base.l2,cubic,cubic,
    tri_comm T f g f,tri_swap T g f f,tri_swap T f g g]
  ring

lemma Frame.continuous_cubic (b : Frame c T) (s : Finset Index) :
    Continuous fun a => cubic T (b.synth s a) := by
  have hl (i : ↥s) := b.basis.l2 i
  have expand (a : ↥s → ℝ) : cubic T (b.synth s a) =
      ∑ i : ↥s, a i * ∑ j : ↥s, a j * ∑ k : ↥s, a k * tri T (b.vec i) (b.vec j) (b.vec k) := by
    have hh := b.reg s a
    rw [cubic,show tri T (b.synth s a) (b.synth s a) (b.synth s a) = _ from
      tri_sum (hh.mul b.lines hh.base.l2) hl a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tri_swap,show tri T (b.vec i) (b.synth s a) (b.synth s a) = _ from
      tri_sum ((b.regular i).mul b.lines hh.base.l2) hl a]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tri_comm T (b.vec i) (b.synth s a),tri_swap,tri_comm]
    exact congrArg (a j * ·) (tri_sum ((b.regular i).mul b.lines (hl j)) hl a)
  simp_rw [expand]; fun_prop

end Tangential.Galerkin

