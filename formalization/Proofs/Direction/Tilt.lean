module
public import Proofs.Direction.Peak

/-! Uniform shifted elliptic estimates at the varying projection scale. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates

open Data

variable {c : Cells} {W : Field}

lemma projected_higher (hc : c.Lines) (hw : PositiveCell c.upper W) (he : EvenZ W)
    (n : ℕ) : Higher (Tilted c.μ) n (fun i => (P c W i)⁻¹ • shift W i) := by
  obtain ⟨D,hD,hd⟩ := peak hc hw he
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨d,hh⟩ := hc.isUpper.confines.lower
  let Y (i) := shift W i
  have hy (i) : PositiveCell c.upper (Y i) := hw.shift _
  let Z : ℝ → Field := (fun _ _ => (2:ℝ)) * (fun _ => liftLine c.upper) - Y
  refine Tail.higher (V:=Z) (d:=d+B) hc.mu_pos.le hD
    (fun i => ((hy i).smooth hc.isUpper).const_smul (P c W i)⁻¹) ?_ ?_ ?_ ?_ n
  · intro i x
    have hp : 0 < P c W i := Tail.proj_pos hc hw i
    rw [smul_eq_mul,abs_of_pos (mul_pos (inv_pos.mpr hp) ((hy i).2.2 _)),inv_mul_le_iff₀ hp]
    exact (hd i x).trans_eq (by ring)
  · intro i
    change lap ((P c W i)⁻¹ • Y i) = Z i * ((P c W i)⁻¹ • Y i)
    rw [lap_smul]
    ext x
    simp only [Z,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftLine]
    linear_combination -(P c W i)⁻¹ * (hy i).1.2 x
  · intro i x
    simp only [Z,Pi.sub_apply,Pi.mul_apply,liftLine]
    linarith only [hh x.1,((hy i).bound x).trans (hb _ (hy i))]
  intro m
  have he' := deficits hc.isUpper hB hy (fun i x _ => ((hy i).2.1.le_sup x).trans
    (hb _ (hy i))) (fun i => (hy i).smooth hc.isUpper) m
  exact Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul
    (higher_const ℝ 2 m) (upper ℝ hc.isUpper m)) (Higher.map (fun _ h => h.growth) he')

lemma mixed_smul (r : ℝ) (f : Field) (i j : ℕ) :
    mixed (r • f) i j = r • mixed f i j := by
  have aux (g : Field) (i : ℕ) : dx^[i] (r • g) = r • dx^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,dx_smul,Function.iterate_succ_apply']
  have aux' (j : ℕ) : dy^[j] (r • f) = r • dy^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,dy_smul,Function.iterate_succ_apply']
  rw [mixed_eq,mixed_eq,aux',aux]

lemma projected_scaled (hc : c.Lines) (hw : PositiveCell c.upper W) (he : EvenZ W)
    (S : Set ℝ) : Scaled S (P c W) (dy W) := by
  intro i j
  obtain ⟨C,hC,hh⟩ := (projected_higher hc hw he (i+j+1)).2.2.mixed 1 one_pos
  have h := hw.smooth hc.isUpper
  refine ⟨C,hC,fun s z _ => ?_⟩
  have hb := hh z (s,0)
  have hp : 0 < P c W z := Tail.proj_pos hc hw z
  simp only [dy_smul,dy_shift (h.differentiable (by simp)),mixed_smul,
    mixed_shift (dy_smooth h),Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    shift,zero_add,abs_zero,mul_zero,add_zero,inv_mul_le_iff₀ hp] at hb
  exact hb.trans_eq (by ring)

end Tangential.Deformation

