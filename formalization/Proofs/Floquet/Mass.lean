module
public import Proofs.Floquet.Represent

/-! The real component of the complex scalar product agrees with
the sum of the two physical mass pairings. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter Galerkin MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {T k β : ℝ} {u v : CField} {x y : Space T} {c : Cells} {b : Frame c T}

def dot (u v : CField) : Field :=
  (Complex.re ∘ u)*(Complex.re ∘ v) + (Complex.im ∘ u)*(Complex.im ∘ v)

lemma dot_apply (u v : CField) (p : Pt) :
    dot u v p = (u p).re*(v p).re + (u p).im*(v p).im := rfl

lemma dot_sq (u : CField) (p : Pt) : dot u u p = ‖u p‖^2 := by
  rw [dot_apply,Complex.sq_norm,Complex.normSq_apply]

lemma unitary {a : ℂ} (ha : ‖a‖=1) (x y : ℂ) :
    (a*x).re*(a*y).re + (a*x).im*(a*y).im = x.re*y.re + x.im*y.im := by
  have he : a.re*a.re + a.im*a.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,ha,one_pow]
  simp only [Complex.mul_re,Complex.mul_im]
  linear_combination (x.re*y.re+x.im*y.im)*he

lemma dot_period (h : Twisted T β u) (g : Twisted T β v) : Period (dot u v) T := by
  ext p
  change dot u v (p.1,p.2+T) = dot u v p
  rw [dot_apply,dot_apply,h _ _,g _ _,unitary (unit_mul β)]

lemma dot_int (h : CL2 T u) (g : CL2 T v) : IntegrableOn (dot u v) (slab T) :=
  (h.re.integrable_mul g.re).add (h.im.integrable_mul g.im)

lemma integral_dot (h : CL2 T u) (g : CL2 T v) :
    (∫ p in slab T, dot u v p) =
      pair (some T) (Complex.re ∘ u) (Complex.re ∘ v) +
      pair (some T) (Complex.im ∘ u) (Complex.im ∘ v) :=
  integral_add (h.re.integrable_mul g.re) (h.im.integrable_mul g.im)

lemma Rep.inner (hx : Rep k x u) (hy : Rep k y v) :
    (⟪x,y⟫_ℂ).re = ∫ p in slab T, dot u v p := by
  have he : dot (χ (-k)*u) (χ (-k)*v) = dot u v :=
    funext fun p => unitary (norm_χ (-k) p) (u p) (v p)
  rw [← he,integral_dot (phase_l2 _ hx.l2) (phase_l2 _ hy.l2),
    ← pair_of_ae hx.re hy.re,← pair_of_ae hx.im hy.im]
  simp

lemma Rep.mass {f : CJet} (hx : Rep k x f.1) : twistMass T f = ‖x‖^2 := by
  have h := hx.inner hx
  rw [inner_self_eq_norm_sq_to_K,integral_dot hx.l2 hx.l2,pair_self,pair_self] at h
  simp only [Complex.ofReal_re,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] at h
  exact h.symm

lemma Rep.mass_pos {f : CJet} (hx : Rep k x f.1) (h : x ≠ 0) : 0 < twistMass T f := by
  rw [hx.mass]
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

lemma Ordered.rep {w : D T} (o : Ordered b (b.input w) k) (i : ℕ) :
    Rep k (o.basis i) (lift b k (o.source i)) := o.mass i ▸ lift_rep b k _

lemma Ordered.mode {w : D T} (o : Ordered b (b.input w) k) (hk : k*T=tau*β) (i : ℕ) :
    TwistMode T β (c.U w.val) (o.level i) (lift b k (o.source i)) := by
  refine ⟨o.physical hk i,fun h => o.basis.orthonormal.ne_zero i ?_⟩
  have hi := o.rep i
  rw [h] at hi
  exact hi.eq .zero

end Tangential.Floquet
