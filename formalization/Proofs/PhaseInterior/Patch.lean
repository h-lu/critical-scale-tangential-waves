module
public import Proofs.PhaseInterior.Compact

/-! The summed profiles and frequencies on an open, rotation-stable neighbourhood of the closed disk. -/
@[expose] public noncomputable section
namespace Tangential.PhaseInterior
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseBuild PhaseOrbit
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

open PhaseScale

def patch (g : Geometry) (c : Cells) := band g c ∩ {p : Point | |p.1| < 2}

def read (f : Profile) : Data := fun p s => f (p.1,p.2.1,s,p.2.2)

lemma read_write (u : Data) : read (write u) = u := rfl
lemma write_read (f : Profile) : write (read f) = f := rfl

lemma opened (hg : g.Admissible) (c : Cells) : IsOpen (patch g c) :=
  (open_band hg _).inter (isOpen_lt continuous_fst.abs continuous_const)

lemma stable_patch (g : Geometry) (c : Cells) : Stable (patch g c) :=
  fun p hp t => ⟨PhaseOrbit.stable g c p hp.1 t,hp.2⟩

lemma narrow (hu : Regular g c u) : Family (patch g c) u :=
  PhaseJoint.compose hu.family (hu.family.opened.inter
    (isOpen_lt continuous_fst.abs continuous_const)) (A:=id) (fun _ hp => hp.1)
      (fun _ _ => contDiffAt_id)

variable (d : Built g c A I)

include d in
lemma zone_patch : zone I ⊆ patch g c := by
  intro p hp
  exact ⟨zone_band d.act d.geo d.range.2 hp,by
    change |p.1| < 2
    rw [abs_of_nonneg hp.1.1]
    exact hp.1.2.trans_lt (by norm_num)⟩

lemma realizedW (ht : 0 < t) : Regular g c (read (d.W t)) := by
  obtain ⟨N,hN⟩ := d.profile.radii.finite d.coeff.W 0 ht
  let a := fun i => PhaseSum.piece d.ζ d.ε 0 i t
  have he : read (d.W t) = ∑ i ∈ Finset.range N, a i • d.coeff.u i := by
    funext p s
    rw [read,Built.W,hN.self_of_nhds]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,PhaseUpper.Formal.W,value]
    rfl
  rw [he]
  clear hN he
  induction N with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact Regular.zero d.geo c
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((d.coeff.regular d.act d.geo _).smul _)

lemma realizedK (ht : 0 < t) :
    ∃ k, Freq g c k ∧ ∀ p ∈ band g c, d.K t (PhaseUpper.toSpeed p) = k p := by
  obtain ⟨N,hN⟩ := d.speed.radii.finite d.coeff.K 0 ht
  let a := fun i => PhaseSum.piece d.ζ d.ε 0 i t
  refine ⟨∑ i ∈ Finset.range N, a i • d.coeff.k i,?_,fun p hp => ?_⟩
  · clear hN
    induction N with
    | zero => rw [Finset.range_zero,Finset.sum_empty]; exact Freq.zero g c
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact ih.add ((d.coeff.speed d.act d.geo _).smul _)
  rw [Built.K,hN.self_of_nhds]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a,
    fun i => (d.coeff.rep i).equal p hp]

lemma numerator (ht : 0 < t) :
    Family (patch g c) (read (drift t (d.K t) (d.W t))) := by
  obtain ⟨k,hk,he⟩ := realizedK d ht
  have hw := realizedW d ht
  refine (narrow (PhaseLaw.drift_reg hk hw t)).congr (fun p hp => ?_)
  funext s
  exact (PhaseWindow.write_move hw (x:=(p.1,p.2.1,s,p.2.2)) hp.1 (he p hp.1) t).symm

end Tangential.PhaseInterior
