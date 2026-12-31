module
public import Proofs.Automatic.Bound

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C h d : ℝ} {u : Field}

theorem rayleigh (hg : g.Admissible) (hu : g.Solution h u) {v : Jet} (hv : HOne g.Ω v) :
    g.eigenvalue h u 1 * g.mass v ≤ g.Q h u v := by
  obtain ⟨b⟩ := system_of_smooth hg hu.1 (hu.potential_smooth hg)
  obtain ⟨e⟩ := b.resolution
  obtain ⟨x,hx⟩ := encode hv
  have hl := e.lower x (a:=e.l 0) (fun i hi => False.elim ((e.mono (Nat.zero_le i)).not_gt hi))
  rw [b.diagonal hx,hx.mass] at hl
  rw [e.level 0]
  unfold Geometry.mass at *
  linarith only [hl]

namespace Peak
variable (b : Peak g A a C)

lemma energy (v : Jet) : b.M * form g.Ω (b.r^2) (fun y => b.P y-2*b.w y) v =
    b.h * g.Q b.h b.u v := by
  rw [Geometry.Q,form,form,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hp := b.hp
  have hm := b.mp
  rw [b.r_sq,b.p_val,b.w_val,p,Pi.sub_apply,Geometry.potential]
  field_simp
  ring

lemma negative {v : Field} (hv : HOne g.Ω (jet v)) (hp : 0 < sqMass g.Ω v)
    (he : form g.Ω (b.r^2) (fun y => b.P y-2*b.w y) (jet v) < -d * sqMass g.Ω v) :
    b.h * g.eigenvalue b.h b.u 1 < -(d*b.M) := by
  have hi := mul_lt_mul_of_pos_left he b.mp
  rw [b.energy] at hi
  have hl := mul_le_mul_of_nonneg_left (rayleigh b.geo b.sol hv) b.hp.le
  change b.h * (g.eigenvalue b.h b.u 1 * sqMass g.Ω v) ≤ _ at hl
  rw [← mul_lt_mul_iff_left₀ hp]
  linarith only [hi,hl]

lemma core_pair (hc : 0 < d) :
    ∃ R q : ℝ, 1 ≤ R ∧ 0 < q ∧ ∀ b : Peak g A a C, ∀ x, Core g.Ω b.r b.w x d →
      (∃ y ∈ g.Ω, dist y x ≤ R*b.r ∧ q*b.M < 2*b.p y) ∧
      b.h * g.eigenvalue b.h b.u 1 < -(q*b.M) := by
  obtain ⟨R,q,hR,hq,he⟩ := core_tests hc
  refine ⟨R,q,hR,hq,fun b x hx => ?_⟩
  obtain ⟨⟨y,hy,ht,hi⟩,v,hv,hp,hk⟩ := he b.state hx
  rw [b.p_val,lt_div_iff₀ b.mp] at hi
  exact ⟨⟨y,hy,ht,hi⟩,b.negative hv hp hk⟩

end Peak

end Tangential.Wall.Automatic
