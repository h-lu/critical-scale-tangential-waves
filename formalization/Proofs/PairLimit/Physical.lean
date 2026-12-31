module
public import Proofs.PairLimit.Test

/-! Testing against the physical basis recovers the full eigen-equation at the endpoint. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace PairMode Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}

variable {θ A : ℕ → ℝ} {z : graph g.Ω} {X : ℕ → space b}

variable {V : ℕ → space d.tube} {p : space d.tube}


lemma coefficients (r : S.Resolution)
    (he : ∀ i, S.B z (r.vec i) = (a+S.offset)*⟪J g.Ω z,J g.Ω (r.vec i)⟫) :
    S.Eigen z a := by
  classical
  have h0 (i : ℕ) (hi : r.l i ≠ a) : r.coef z i = 0 := by
    have hh := he i
    rw [S.symm,r.pair,r.mass,real_inner_comm] at hh
    change _ = (a+S.offset)*r.coef z i at hh
    exact (mul_eq_zero.mp (show (r.l i-a)*r.coef z i = 0 by
      linarith only [hh])).resolve_left (sub_ne_zero.mpr hi)
  have hf : {i | r.l i = a}.Finite := (r.finite_le a).subset fun _ hi =>
    (show _ = _ from hi).le
  let s := hf.toFinset
  have hx : z = ∑ i ∈ s, r.coef z i • r.vec i := by
    apply J_injective S.dom.opened
    simp only [map_sum,map_smul,r.mass]
    have hs := (r.basis.hasSum_repr (J g.Ω z)).tsum_eq.symm
    simp only [HilbertBasis.repr_apply_apply] at hs
    exact hs.trans (tsum_eq_sum fun i hi => by
      change r.coef z i • r.basis i = 0
      rw [h0 i (fun e => hi (hf.mem_toFinset.mpr e)),zero_smul])
  exact hx.symm ▸ S.sum_eigen s (r.coef z) (v:=r.vec)
    (fun i hi => (show r.l i = a from hf.mem_toFinset.mp hi) ▸ r.eigen i)

lemma one_eval (L : Form g) (he : back b x = 0) (y : space b) :
    eval L 1 z x y = L z (front b y) := by
  have hw : ReflectLevel.left 1 = 1 := by norm_num [ReflectLevel.left]
  simp only [eval,hw,one_mul,he,map_zero,zero_apply,add_zero]

lemma recover (hl : Limits θ V z p) (ht : Tendsto θ atTop (𝓝 1))
    (hθ : ∀ i, θ i ∈ Icc (0:ℝ) 1) (ha : Tendsto A atTop (𝓝 a))
    (hm : ∀ i, UnitMode d.tube d.S (θ i) (A i) (V i)) : d.S.Eigen z a := by
  apply coefficients d.r
  intro i
  obtain ⟨y,hy⟩ := PairMode.test d i
  rw [← hy]
  exact (one_eval d.S.B (erase (d:=d) hl ht) y).symm.trans
    ((hl.equation ht hθ ha hm y).trans
      (congrArg ((a+d.S.offset) * ·) (one_eval (M g) (erase (d:=d) hl ht) y)))

end Tangential.PairLimit
