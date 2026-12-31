module
public import Proofs.Levels.Finite

@[expose] public noncomputable section
namespace Tangential.Wall.System.Resolution
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u : Field} {b : System g h u} (r : b.Resolution)
  {x : graph g.Ω} {ι : Type*} {j : ι → ℕ}


lemma no_below [Fintype ι] {d : ℕ} (hj : ∀ i, r.l i < a → ∃ t, j t = i)
    (hd : Fintype.card ι < d) : ¬ Directions ℝ (g.BelowLevel h u a) d := by
  intro he
  obtain ⟨f,hf,hf'⟩ := basis_test he
  choose y hy using fun i => encode (hf i).1
  obtain ⟨z,hz,ho⟩ := r.cancel j hd y
  have hv := hf' z hz
  have hx : Rep (∑ i, z i • y i) (∑ i, z i • f i) :=
    Rep.sum _ (fun i _ => (hy i).smul _)
  have hl := r.lower (∑ i, z i • y i) (a:=a) (fun i hi => by
    obtain ⟨t,rfl⟩ := hj i hi
    exact ho t)
  rw [b.diagonal hx,hx.mass] at hl
  apply hv.2.2.not_ge
  unfold Geometry.mass at *
  linarith only [hl]

lemma count_below [Fintype ι] (hj : Function.Injective j) (hl : ∀ i, r.l (j i) < a)
    (hs : ∀ i, r.l i < a → ∃ t, j t = i) :
    Count ℝ (g.BelowLevel h u a) (Fintype.card ι) :=
  ⟨directions_card (fun i => rep (r.vec (j i))) (fun _ => r.below_sum hj hl),
    r.no_below hs (Nat.lt_succ_self _)⟩

lemma below_iff (n : ℕ) : Directions ℝ (g.BelowLevel h u a) (n+1) ↔ r.l n < a := by
  constructor
  · intro ht
    by_contra! he
    refine r.no_below (j:=fun i : Fin n => i.val) ?_ (by simp) ht
    intro i hi
    exact ⟨⟨i,lt_of_not_ge (fun h => hi.not_ge (he.trans (r.mono h)))⟩,rfl⟩
  exact fun ht => ⟨fun i => rep (r.vec i.val),fun _ hn =>
    r.below_sum (j:=fun i : Fin (n+1) => i.val) Fin.val_injective
      (fun i => (r.mono (Nat.le_of_lt_succ i.isLt)).trans_lt ht) hn⟩

lemma mode (i : ℕ) : ∃ f, g.Mode h u (r.l i) f ∧ Rep (r.vec i) (jet f) :=
  b.as_mode (r.eigen i) (by rw [r.mass,r.basis.orthonormal.1];simp)

lemma vanish (hx : b.Eigen x a) (ho : ∀ i, r.l i = a → r.coef x i = 0) : J g.Ω x = 0 := by
  have he (i : ℕ) : ⟪r.basis i,J g.Ω x⟫ = 0 := by
    by_cases hh : r.l i = a
    · exact ho i hh
    rw [← r.mass]
    exact b.orthogonal (r.eigen i) hx hh
  have ht := r.basis.hasSum_repr (J g.Ω x)
  simp only [HilbertBasis.repr_apply_apply,he,zero_smul] at ht
  exact ht.unique hasSum_zero

end Tangential.Wall.System.Resolution
