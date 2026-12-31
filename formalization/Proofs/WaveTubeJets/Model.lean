module
public import Proofs.WaveTubeJets.Normals

/-! Positive order mixed bounds in the stretched tube, uniform for all small solutions. -/
@[expose] public noncomputable section
namespace Tangential.WaveTubeJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall Wall.Layer Rates

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {ι : Type*} {m : Model ι} {F G : ι → Field} {i j k : ℕ} {C B R e : ℝ}
  {u v f : Field}

def pullback (m : Model ι) (g : Geometry) (a : ι) : Field :=
  fun x => m.pull g m.U a x.2 x.1

lemma regular (m : Model ι) (hg : g.Admissible) (a : ι) :
    ContDiff ℝ ∞ (pullback m g a) :=
  (m.us a).comp (f:=fun x : Pt => (m.h a)⁻¹ • g.tube x.1 x.2)
    (hg.frame.tube_smooth.const_smul _)

lemma control (hg : g.Admissible) (ho : tubeSet g ⊆ m.O)
    (i j : ℕ) (hp : 0 < i+j) :
    m.Control g.r₀ (fun a r y => m.h a ^ (i+j)*mixed (pullback m g a) i j (y,r)) := by
  cases j with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      have he : (fun a r y => m.h a ^ (i+1+0)*mixed (pullback m g a) (i+1) 0 (y,r)) =
          (fun a r => m.h a ^ i • iteratedDeriv i (m.D (m.pull g m.U) a r)) := by
        funext a r y
        simp only [Nat.add_zero,pow_succ,mixed,iteratedDeriv_zero,iteratedDeriv_succ',
          Model.D,Pi.smul_apply,iteratedDeriv_const_smul_field,smul_eq_mul,pullback,mul_assoc]
      rw [he]
      exact (Model.track_D hg ho m.us (m.derivatives i)).last
  | succ j =>
    have ht : m.Track g.r₀ i (normalJet m g m.U (j+1)) := by
      rw [normal_succ m g m.us]
      obtain ⟨hx,hy⟩ := coefficients m hg i
      obtain ⟨hu,hv⟩ := m.derivatives (i+j)
      exact ((track_normals hg ho hu).mul hx).add ((track_normals hg ho hv).mul hy)
    have he : (fun a r y => m.h a ^ (i+(j+1))*mixed (pullback m g a) i (j+1) (y,r)) =
        (fun a r => m.h a ^ i • iteratedDeriv i (normalJet m g m.U (j+1) a r)) := by
      funext a r y
      unfold normalJet
      rw [Pi.smul_apply,smul_eq_mul,iteratedDeriv_const_mul_field,pow_add,mul_assoc]
      rfl
    rw [he]
    exact ht.last

def zoom (b : Patch g) (hC : 0 < C) (i : Sample g C) : Field :=
  dilate (pullback (b.model hC) g i) i.h

lemma zoom_smooth (b : Patch g) (hC : 0 < C) (i : Sample g C) :
    ContDiff ℝ ∞ (zoom b hC i) := smooth_dilate (regular _ b.geo _) _

lemma zoom_eq (b : Patch g) (hC : 0 < C) (i : Sample g C) (hx : |i.h*x.2| < g.r₀) :
    zoom b hC i x =
      (i.u (g.tube (i.h*x.1) (i.h*x.2)) - g.p (g.tube (i.h*x.1) (i.h*x.2))) / i.h := by
  let m := b.model hC
  let z := m.path g i (i.h*x.2) (i.h*x.1)
  have he : i.h • z = g.tube (i.h*x.1) (i.h*x.2) := m.path_eq _ _ _ _
  have hs := he.symm ▸ b.band (tube_valid b.geo (i.h*x.1) hx).1
  exact (b.u_eq i z hs).trans (by rw [he])

lemma estimate (b : Patch g) (hC : 0 < C) (i j : ℕ) (hp : 0 < i+j) :
    ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a : Sample g C, a.h = h →
      ∀ x : Pt, |h*x.2| < g.r₀ → |mixed (zoom b hC a) i j x| ≤ B := by
  obtain ⟨B,hB,hs⟩ := (control (m:=b.model hC) b.geo b.band i j hp).2
  refine ⟨B,hB,?_⟩
  filter_upwards [hs] with h he a ha x hx
  rw [zoom,Deformation.mixed_dilate (regular _ b.geo _),Pi.smul_apply,smul_eq_mul,ha,dilate]
  subst h
  exact he a rfl (a.h*x.2) hx (a.h*x.1)

end Tangential.WaveTubeJets
