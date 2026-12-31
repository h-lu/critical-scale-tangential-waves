module
public import Proofs.Window.Order

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

variable {u : V} {n : ℕ} {f g : M} {a : SupField}

lemma Window.shift (b : Window) (s : ℝ) (z : Pt) :
    T (-s) (b.atPt z) = b.atPt (slide s z) := by
  apply Lp.ext
  refine (T_rep (b.at_rep z) _).trans (EventuallyEq.trans ?_ (b.at_rep _).symm)
  filter_upwards with p
  change b.val (slide (-s) p - z) = b.val (p - slide s z)
  congr 1
  ext <;> simp [slide]
  ring

lemma Window.translate (b : Window) (f : M) (s : ℝ) : move (b.op f) s = b.op (T s f) := by
  apply BoundedContinuousFunction.ext
  intro p
  rw [move_apply,op_apply,op_apply,adj,b.shift]

lemma move_add (a b : SupField) (s : ℝ) : move (a+b) s = move a s + move b s :=
  BoundedContinuousFunction.ext fun _ => rfl

lemma High.uniform (h : High (n+1) u) : ContDiff ℝ (↑n) (move (Flat.read u)) := by
  unfold Flat.read view
  change ContDiff ℝ (↑n) (fun t => move _ t)
  simp_rw [move_add,Window.translate]
  have hk : High n u := h.down (Nat.le_succ _)
  exact ((ContinuousLinearMap.contDiff _ |>.comp hk.mass).add
    (ContinuousLinearMap.contDiff _ |>.comp hk.vert)).add
      ((ContinuousLinearMap.contDiff _ |>.comp hk.horiz).add
        (ContinuousLinearMap.contDiff _ |>.comp h.high_diff.vert))

lemma prod_comm {a b : SupField} (ha : ⇑f =ᵐ[μ D] (a : Field))
    (hb : ⇑g =ᵐ[μ D] (b : Field)) : mult a g = mult b f := by
  apply Lp.ext
  exact (mult_rep a hb).trans ((EventuallyEq.of_eq (mul_comm (a : Field) (b : Field))).trans
    (mult_rep b ha).symm)

lemma sq_slope (ha : ⇑f =ᵐ[μ D] (a : Field)) (t s : ℝ) :
    slope (fun r => T r (mult a f)) t s =
      mult (move a s + move a t) (slope (fun r => T r f) t s) := by
  have hv (r) : ⇑(T r f) =ᵐ[μ D] (move a r : Field) := T_rep ha r
  rw [slope_def_module,slope_def_module,T_mult,T_mult,map_smul,map_add]
  congr 1
  simp only [add_apply,map_sub,prod_comm (hv s) (hv t)]
  abel

lemma sq_der (ha : ⇑f =ᵐ[μ D] (a : Field)) (hc : Continuous (move a)) (hd : Der f g) :
    Der (mult a f) (mult a g + mult a g) := by
  intro t
  rw [hasDerivAt_iff_tendsto_slope]
  have he := (hasDerivAt_iff_tendsto_slope.mp (hd t))
  have hh := ((hc.add_const (move a t)).continuousAt (x:=t)).continuousWithinAt (s:={t}ᶜ)
  have hm : Continuous (fun p : SupField × M => mult p.1 p.2) :=
    (mult.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := hm.continuousAt.tendsto.comp (hh.tendsto.prodMk_nhds he)
  simp only [Function.comp_def,map_add,add_apply] at ht
  rw [show slope (fun r => T r (mult a f)) t =
      (fun s => mult (move a s+move a t) (slope (fun r => T r f) t s)) from
    funext (sq_slope ha t)]
  simpa only [map_add,add_apply,T_mult] using ht

lemma High.square (h : High (n+1) u) : Reg (n+1) (mult (Flat.read u) (j u)) := by
  have hh := (h.down (Nat.le_succ n)).horiz.mult h.uniform
  exact (hh.add hh).der (sq_der h.read h.uniform.continuous (der_val u))

end Tangential.Wall.Flat
