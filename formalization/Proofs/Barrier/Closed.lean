module
public import Proofs.Barrier.Edge

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {x : Pt}

def part (S : Set Pt) (v : Pt) (f : Field) : Field :=
  fun z => fderivWithin ℝ f (closure S) z v

lemma smooth_part (d : Domain S) (v : Pt) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    ContDiffOn ℝ ∞ (part S v u) (closure S) :=
  (hu.fderivWithin d.unique (by simp)).clm_apply contDiffOn_const

lemma part_x (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    EqOn (part S (1,0) u) (dx u) S := by
  intro p hp
  have hh := d.opened.mem_nhds hp
  rw [part,fderivWithin_of_mem_nhds (mem_of_superset hh subset_closure)]
  exact (dx_eq ((hu.contDiffAt (mem_of_superset hh subset_closure)).differentiableAt (by simp))).symm

lemma part_y (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    EqOn (part S (0,1) u) (dy u) S := by
  intro p hp
  have hh := d.opened.mem_nhds hp
  rw [part,fderivWithin_of_mem_nhds (mem_of_superset hh subset_closure)]
  exact (dy_eq ((hu.contDiffAt (mem_of_superset hh subset_closure)).differentiableAt (by simp))).symm

def speed (S : Set Pt) (u : Field) : Field :=
  fun p => part S (1,0) u p ^ 2 + part S (0,1) u p ^ 2

lemma speed_cont (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    ContinuousOn (speed S u) (closure S) :=
  ((smooth_part d _ hu).continuousOn.pow 2).add ((smooth_part d _ hu).continuousOn.pow 2)

lemma speed_eq (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    EqOn (speed S u) (gradSq u) S := by
  intro z hz
  simp only [speed,part_x d hu hz,part_y d hu hz,gradSq]

lemma bound_lap (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    ∃ B, ∀ p ∈ S, |lap u p| ≤ B := by
  let x : Pt := (1,0)
  let y : Pt := (0,1)
  obtain ⟨B,hB⟩ := d.compact.exists_bound_of_continuousOn
    (((smooth_part d x (smooth_part d x hu)).add (smooth_part d y (smooth_part d y hu))).continuousOn)
  refine ⟨B,fun p hp => ?_⟩
  have hx : dx (part S x u) p = dx (dx u) p := by
    apply EventuallyEq.deriv_eq
    exact (show Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        ((d.opened.eventually_mem hp).mono fun _ h => part_x d hu h)
  have hy : dy (part S y u) p = dy (dy u) p := by
    apply EventuallyEq.deriv_eq
    exact (show Tendsto (fun t : ℝ => (p.1,t)) (𝓝 p.2) (𝓝 p) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        ((d.opened.eventually_mem hp).mono fun _ h => part_y d hu h)
  have ht := hB p (subset_closure hp)
  have ex : part S x (part S x u) p = dx (part S x u) p := part_x d (smooth_part d x hu) hp
  have ey : part S y (part S y u) p = dy (part S y u) p := part_y d (smooth_part d y hu) hp
  rw [ex,ey,hx,hy] at ht
  exact ht

lemma bound_speed (d : Domain S) (hu : ContDiffOn ℝ ∞ u (closure S)) :
    ∃ B, ∀ p ∈ S, |gradSq u p| ≤ B := by
  obtain ⟨B,hB⟩ := d.compact.exists_bound_of_continuousOn (speed_cont d hu)
  exact ⟨B,fun p hp => by rw [← speed_eq d hu hp];exact hB p (subset_closure hp)⟩

end Tangential.Wall.Barrier
