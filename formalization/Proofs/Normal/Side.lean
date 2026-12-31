module
public import Proofs.Normal.Trace

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Open part and the relative region including the wall. -/
def side (O : Set Pt) := D ∩ O
def rim (O : Set Pt) := closure D ∩ O
variable {O : Set Pt} {f g : Field} {p : Pt} {n : ℕ}

lemma side_open (hO : IsOpen O) : IsOpen (side O) := opened.inter hO
lemma side_sub (O : Set Pt) : side O ⊆ rim O := fun _ h => ⟨subset_closure h.1,h.2⟩
lemma unique_rim (hO : IsOpen O) : UniqueDiffOn ℝ (rim O) := by
  unfold rim
  rw [closure_D,show {p : Pt | 0 ≤ p.2} = univ ×ˢ Ici (0:ℝ) by ext; simp]
  exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)).inter hO

lemma hor_event (hO : IsOpen O) (hp : p ∈ rim O) :
    ∀ᶠ t in 𝓝 p.1, (t,p.2) ∈ rim O := by
  have he : Continuous (fun t : ℝ => (t,p.2)) := by fun_prop
  filter_upwards [he.continuousAt (x:=p.1) (hO.mem_nhds hp.2)] with t ht
  exact ⟨by rw [closure_D]; exact (show 0 ≤ p.2 by have ha := hp.1; rwa [closure_D] at ha),ht⟩

def LineX (O : Set Pt) (f : Field) :=
  ∀ p ∈ rim O, DifferentiableAt ℝ (fun s => f (s,p.2)) p.1

def Grade (O : Set Pt) (n : ℕ) (f : Field) :=
  ContDiffOn ℝ n f (rim O) ∧ LineX O f

def Horizontal (O : Set Pt) (n : ℕ) (f : Field) :=
  ∀ i : ℕ, Grade O n (dx^[i] f)

lemma Horizontal.base (h : Horizontal O n f) : Grade O n f := h 0
lemma Horizontal.next (h : Horizontal O n f) : Horizontal O n (dx f) := fun i => h (i+1)
lemma Horizontal.cont (h : Horizontal O n f) : ContinuousOn f (rim O) := h.base.1.continuousOn

lemma LineX.deriv (h : LineX O f) (hp : p ∈ rim O) :
    HasDerivAt (fun s => f (s,p.2)) (dx f p) p.1 := (h p hp).hasDerivAt

lemma slice_rim (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f (rim O)) (hp : p ∈ rim O) :
    HasDerivAt (fun s => f (s,p.2)) (fderivWithin ℝ f (rim O) p (1,0)) p.1 :=
  (hf.differentiableOn (by simp) _ hp).hasFDerivWithinAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) (hor_event hO hp)

lemma horiz_of_smooth (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f (rim O)) : Horizontal O n f := by
  intro i
  have hh : ContDiffOn ℝ ∞ (dx^[i] f) (rim O) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ((ih.fderivWithin (unique_rim hO) (by simp : ∞+1 ≤ ∞)).clm_apply
        (contDiffOn_const (c:=((1,0):Pt)))).congr (fun p hp => (slice_rim hO ih hp).deriv)
  exact ⟨hh.of_le (by simp),fun p hp => (slice_rim hO hh hp).differentiableAt⟩

lemma xevent (hO : IsOpen O) (h : EqOn f g (rim O)) (hp : p ∈ rim O) :
    (fun s => f (s,p.2)) =ᶠ[𝓝 p.1] (fun s => g (s,p.2)) :=
  (hor_event hO hp).mono fun _ hh => h hh

lemma iterate_eq (hO : IsOpen O) (h : EqOn f g (rim O)) (i : ℕ) :
    EqOn (dx^[i] f) (dx^[i] g) (rim O) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact fun _ hp => (xevent hO ih hp).deriv_eq

lemma Grade.congr (h : Grade O n f) (hO : IsOpen O) (he : EqOn g f (rim O)) : Grade O n g :=
  ⟨h.1.congr (fun _ => @he _),fun p hp => (h.2 p hp).congr_of_eventuallyEq (xevent hO he hp)⟩

end Tangential.Wall.Flat
