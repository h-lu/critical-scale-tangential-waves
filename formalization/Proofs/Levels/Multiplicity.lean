module
public import Proofs.Levels.Count

@[expose] public noncomputable section
namespace Tangential.Wall.System.Resolution
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u : Field} {b : System g h u} (r : b.Resolution)
  {x : graph g.Ω} {ι : Type*} {j : ι → ℕ}


lemma mode_dirs [Fintype ι] (hj : Function.Injective j) (hl : ∀ i, r.l (j i) = a) :
    Directions ℝ (g.Mode h u a) (Fintype.card ι) := by
  choose f hf hr using r.mode
  apply directions_card (fun i => f (j i))
  intro z hz
  have hx := b.sum_eigen Finset.univ z (a:=a) (v:=fun i => r.vec (j i))
    (fun i _ => by rw [← hl i];exact r.eigen _)
  apply b.mode_of_rep hx (r.positive hj hz)
  · have hh (i : ι) : ContinuousOn (z i • f (j i)) g.closed :=
      (continuousOn_const (c:=z i)).smul (hf (j i)).1.1.continuousOn
    simpa only [← Finset.sum_apply] using continuousOn_finsetSum (f:=fun i => z i • f (j i))
      Finset.univ (fun i _ => hh i)
  have he : Rep (r.combine j Finset.univ z) (∑ i, z i • jet (f (j i))) :=
    Rep.sum _ fun i _ => (hr _).smul _
  have ho := he.val
  rw [fst_jet_sum] at ho
  exact ho

lemma count_mode [Fintype ι] (hj : Function.Injective j) (hl : ∀ i, r.l (j i) = a)
    (hs : ∀ i, r.l i = a → ∃ t, j t = i) :
    Count ℝ (g.Mode h u a) (Fintype.card ι) := by
  refine ⟨r.mode_dirs hj hl,fun hh => ?_⟩
  obtain ⟨f,hf,hf'⟩ := basis_test hh
  choose y hy hy' using fun i => b.from_mode (hf i)
  obtain ⟨z,hz,ho⟩ := r.cancel j (Nat.lt_succ_self _) y
  have hv := hf' z hz
  have he := b.sum_eigen Finset.univ z (v:=y) (fun i _ => hy' i)
  have ht := r.vanish he (fun i hi => by obtain ⟨t,rfl⟩ := hs i hi; exact ho t)
  have hx : Rep (∑ i, z i • y i) (∑ i, z i • jet (f i)) :=
    Rep.sum _ (fun i _ => (hy i).smul _)
  have hm := hx.mass
  rw [fst_jet_sum,ht,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hm
  exact hv.2.2.2.1.ne hm

lemma level (n : ℕ) : g.eigenvalue h u (n+1) = r.l n := by
  have he : {a | Directions ℝ (g.BelowLevel h u a) (n+1)} = Ioi (r.l n) :=
    Set.ext fun _ => r.below_iff n
  unfold Geometry.BelowLevel at he
  rw [Geometry.eigenvalue,Tangential.level,he,csInf_Ioi]

lemma finite_le (a : ℝ) : {i | r.l i ≤ a}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (r.top.eventually (eventually_gt_atTop a))
  exact (finite_Iio N).subset fun i (hi : r.l i ≤ a) =>
    lt_of_not_ge fun h => (hN i h).not_ge hi

lemma exactly (p : ℝ → Prop) (hp : {i | p (r.l i)}.Finite) :
    Exactly {i | 1 ≤ i ∧ p (g.eigenvalue h u i)} {i | p (r.l i)}.ncard := by
  have he : {i | 1 ≤ i ∧ p (g.eigenvalue h u i)} = Nat.succ '' {i | p (r.l i)} := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp [r.level]
  rw [he]
  exact ⟨hp.image _,ncard_image_of_injective _ Nat.succ_injective⟩

end Tangential.Wall.System.Resolution
