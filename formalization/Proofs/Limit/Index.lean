module
public import Proofs.Limit.Solution

/-! Negative index of a variational solution, and exclusion of the
constant profile beyond the first resonance. -/
public noncomputable section
namespace Tangential
open MeasureTheory Set Filter Galerkin
variable {c : Cells} {T : ℝ} {W : Field} {t : Option ℝ}

lemma PositiveCell.direction (h : PositiveCell c.upper W) (hc : c.Lines) (ha : Allowed t W) :
    Directions ℝ (Negative t (c.U W)) 1 := by
  obtain ⟨v,hv⟩ := h.instability hc.isUpper ha
  have hh := at_least_below (ι := Unit) (b := fun _ => v) ((hc.matched_iff W).mpr (.inr h))
    (a := 0) (fun _ => hv) (fun _ _ hn => (hn (Subsingleton.elim ..)).elim)
    (fun _ _ hn => (hn (Subsingleton.elim ..)).elim)
  simpa [Negative] using hh

lemma index_one_of_orthogonal {g : Field} (hc : c.Lines) (h : PositiveCell c.upper W)
    (ha : Allowed t W) (hg : L2Cell t g)
    (he : ∀ v, CellForm t v → pair t v.1 g = 0 → 0 ≤ cellQ t (c.U W) v) :
    Count ℝ (Negative t (c.U W)) 1 := by
  refine ⟨h.direction hc ha,?_⟩
  have hh := at_most_below (ι := Unit) (b := fun _ => g) (U := c.U W) (a := 0)
    (fun _ => hg) (fun v hv ho => by rw [zero_mul]; exact he v hv (ho ()))
  simpa [Negative] using hh

lemma Galerkin.Maximizers.index {f : Field} {F : ℕ → Field} {s : ℕ → Finset Index}
    {b : Frame c T} (h : Maximizers b s F f) :
    Count ℝ (Negative (some T) (c.U (rescaled T f))) 1 :=
  index_one_of_orthogonal b.lines h.positive_cell h.allowed (h.mul h.mass).last
    (fun _ hv => h.stability hv)

lemma Cells.Lines.not_index_one_lower (hc : c.Lines) (ht : c.LStar < T) :
    ¬ Count ℝ (Negative (some T) (liftLine c.lower)) 1 := by
  have hp := hc.LStar_pos.trans ht
  obtain ⟨l,b,h0,_,_,hb,he⟩ := hc.lower_spectrum.cylinder hc.2.1 hc.lower_confines hp
  have hh : tau/T < c.kStar := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hc.kStar_pos).mp ht
  have h1 : (tau/T)^2 < c.a := by
    have hk := pow_lt_pow_left₀ hh (div_pos tau_pos hp).le (by decide : (2:ℕ) ≠ 0)
    rwa [kStar,Real.sq_sqrt hc.a_pos.le] at hk
  let j : Fin 2 → Index := fun i => (0,i.val)
  have hj : Function.Injective j := by
    intro i k he
    have he' : (i.val:ℤ) = k.val := congrArg Prod.snd he
    exact Fin.ext (by exact_mod_cast he')
  have hm (i : Fin 2) : bands T l (j i) < 0 := by
    fin_cases i <;> norm_num [bands,j,h0,Angle.freq] <;> linarith only [hc.a_pos,h1]
  intro hn
  apply hn.2
  have hl (i) := he (j i)
  have h2 := at_least_below (b := fun i => jet (b (j i))) hc.2.1.lift
    (fun i => (hl i).below (hm i) (by rw [hb.unit]; exact one_pos))
    (fun i k hik => hb.orth _ _ (hj.ne hik)) (fun i k hik => by
      rw [(hl i).energy_left (hl k).form]
      change _ * pair (some T) (b (j i)) (b (j k)) = 0
      rw [hb.orth _ _ (hj.ne hik),mul_zero])
  rwa [Fintype.card_fin] at h2

theorem Cells.Lines.varies_of_index (hc : c.Lines) (ht : c.LStar < T)
    (hw : PositiveCell c.upper W) (hi : Count ℝ (Negative (some T) (c.U W)) 1) : Varies W := by
  by_contra hn
  unfold Varies at hn
  push Not at hn
  let p : Line := fun s => W (s,0)
  have he : W = liftLine p := funext fun x => hn x.1 x.2 0
  rw [he] at hw
  have hq : p = c.w₀ := (hc.2.2.2.2.2.2.2.2.1 _).mp hw
  have hu : c.U W = liftLine c.lower := by
    rw [he,hq]
    ext x
    simp [U,liftLine,w₀]
  rw [hu] at hi
  exact hc.not_index_one_lower ht hi

end Tangential

