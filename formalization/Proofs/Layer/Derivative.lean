module
public import Proofs.Layer.SmoothData

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Rates
namespace Model
variable {ι : Type*} (b : Model ι)

lemma first_eq_x : b.Agree (b.op (fun i => dx (b.U i)))
    (0 - (fun i => dx (b.Q i))*(b.Q+b.Q) - fun i => dx (b.source i)) := by
  intro i x hx
  have h := b.lap_u.x i x hx
  have hu := (b.us i).differentiable (by simp)
  have hq := (b.q_smooth i).differentiable (by simp)
  have hp := ((b.source_bounds 0).base.1 i).differentiable (by simp)
  simp only [Pi.sub_apply,Pi.mul_apply,dx_sub ((hu.mul hu).sub (hq.mul hq)) hp,
    dx_sub (hu.mul hu) (hq.mul hq),dx_mul hu hu,dx_mul hq hq,Pi.add_apply] at h
  simp only [op,V,Pi.zero_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_dx (b.us i),h]
  ring

lemma first_eq_y : b.Agree (b.op (fun i => dy (b.U i)))
    (0 - (fun i => dy (b.Q i))*(b.Q+b.Q) - fun i => dy (b.source i)) := by
  intro i x hx
  have h := b.lap_u.y i x hx
  have hu := (b.us i).differentiable (by simp)
  have hq := (b.q_smooth i).differentiable (by simp)
  have hp := ((b.source_bounds 0).base.1 i).differentiable (by simp)
  simp only [Pi.sub_apply,Pi.mul_apply,dy_sub ((hu.mul hu).sub (hq.mul hq)) hp,
    dy_sub (hu.mul hu) (hq.mul hq),dy_mul hu hu,dy_mul hq hq,Pi.add_apply] at h
  simp only [op,V,Pi.zero_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_dy (b.us i),h]
  ring

lemma prod_growth {b : Model ι} {F G : ι → Field} (h : b.Bound F) (k : b.Growth G) :
    b.Growth (F*G) := by rw [mul_comm];exact k.mul h

lemma rhs (n : ℕ) :
    Higher b.Growth n (b.op fun i => dx (b.U i)) ∧
    Higher b.Growth n (b.op fun i => dy (b.U i)) := by
  have hq := Higher.add Growth.add (b.q_all n) (b.q_all n)
  have hd := b.q_derivatives n
  have hp := (b.source_bounds (n+1)).map (Q:=b.Growth) (fun _ h => h.growth)
  have hz : Higher b.Growth n 0 := by
    simpa only [sub_self] using Higher.sub Growth.sub hp.1 hp.1
  constructor
  · apply b.first_eq_x.higher (b.op_reg (fun i => dx_smooth (b.us i)))
    exact Higher.sub Growth.sub (Higher.sub Growth.sub hz
      (Higher.mul Growth.add prod_growth hd.1 hq)) hp.2.1
  apply b.first_eq_y.higher (b.op_reg (fun i => dy_smooth (b.us i)))
  exact Higher.sub Growth.sub (Higher.sub Growth.sub hz
    (Higher.mul Growth.add prod_growth hd.2 hq)) hp.2.2

theorem derivatives (n : ℕ) :
    Higher b.Bound n (fun i => dx (b.U i)) ∧ Higher b.Bound n (fun i => dy (b.U i)) := by
  induction n with
  | zero =>
    obtain ⟨hx,hy⟩ := gradient b.u_growth b.lap_control b.us
    have h := b.rhs 0
    have sx := fun i => dx_smooth (b.us i)
    have sy := fun i => dy_smooth (b.us i)
    exact ⟨⟨sx,improve hx h.1.2 sx⟩,sy,improve hy h.2.2 sy⟩
  | succ n ih =>
    have hx : Higher b.Bound n (fun i => dx (b.V i)) := by
      simp only [V,Pi.add_apply,dx_add ((b.us _).differentiable (by simp))
        ((b.us _).differentiable (by simp))]
      exact Higher.add Bound.add ih.1 ih.1
    have hy : Higher b.Bound n (fun i => dy (b.V i)) := by
      simp only [V,Pi.add_apply,dy_add ((b.us _).differentiable (by simp))
        ((b.us _).differentiable (by simp))]
      exact Higher.add Bound.add ih.2 ih.2
    have h := b.rhs (n+1)
    exact ⟨next ih.1 hx hy h.1,next ih.2 hx hy h.2⟩

end Model

end Tangential.Wall.Layer
