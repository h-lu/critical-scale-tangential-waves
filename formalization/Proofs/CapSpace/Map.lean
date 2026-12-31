module
public import Proofs.CapSpace.Pair

/-! Strong state map and its section derivative in Hilbert coordinates. -/
@[expose] public noncomputable section
namespace Tangential.CapSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
open PhaseDecay hiding wave

variable {p q : Point} {f k u v : Line} {X Y : Pair} {B C e : ℝ}

lemma skew_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {F G : E → Space} (hf : ContDiffAt ℝ ∞ F z) (hg : ContDiffAt ℝ ∞ G z) :
    ContDiffAt ℝ ∞ (fun x => skew (F x) (G x)) z :=
  (hf.fst.inner ℝ hg.snd).sub (hf.snd.inner ℝ hg.fst)

lemma skew_d {F G : ℝ → Space} {F' G' : Space}
    (hf : HasDerivAt F F' t) (hg : HasDerivAt G G' t) :
    HasDerivAt (fun x => skew (F x) (G x)) (skew F' (G t) + skew (F t) G') t := by
  have fst {f : ℝ → Space} {z : Space} (h : HasDerivAt f z t) :
      HasDerivAt (fun t => (f t).1) z.1 t :=
    (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t h
  have snd {f : ℝ → Space} {z : Space} (h : HasDerivAt f z t) :
      HasDerivAt (fun t => (f t).2) z.2 t :=
    (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t h
  convert ((fst hf).inner ℝ (snd hg)).sub ((snd hf).inner ℝ (fst hg)) using 1
  · rfl
  unfold skew
  ring

def data (U V : Data) (p : Point) : Space := (pack (U p),pack (V p))

lemma data_reg {U V : Data} {L : Set Point} (hu : Family L U) (hv : Family L V) (hp : p ∈ L) :
    ContDiffAt ℝ ∞ (data U V) p :=
  ((regular hu).prodMk (regular hv)).contDiffAt (hu.opened.mem_nhds hp)

lemma data_d {U V : Data} {L : Set Point} (hu : Family L U) (hv : Family L V) (hp : p ∈ L)
    (q : Point) : fderiv ℝ (data U V) p q = data (step q U) (step q V) p := by
  rw [show data U V = fun z => (lift U z,lift V z) from rfl,
    ((strong hu hp).prodMk (strong hv hp)).fderiv]
  rfl

def sheet (d : Built g c A I₀) (h : ℝ) := data (pos d h) (mom d h)
def col (d : Built g c A I₀) (h : ℝ) (q : Point) :=
  data (step q (pos d h)) (step q (mom d h))

lemma sheet_eq (d : Built g c A I₀) (h : ℝ) (p : Point) :
    sheet d h p = toSpace (d.approx.sectionAt g h p.1 p.2.1 p.2.2) := rfl

variable (hh : d.Valid h) (hp : p ∈ zone I₀)
include hh hp

lemma sheet_sq : squarePair (d.approx.sectionAt g h p.1 p.2.1 p.2.2) :=
  ⟨PhaseLine.square (p:=p) (profile d hh).param (zone_patch d hp),
   PhaseLine.square (p:=p) (momentum d hh).param (zone_patch d hp)⟩

lemma col_eq (v : Pt) :
    col d h (phaseDir v) p = toSpace (d.approx.column g h p.1 p.2.1 p.2.2 v) := by
  rw [column d hh hp]
  rfl

lemma area_eq : skew (col d h ex p) (col d h ey p) = PhaseSection.form d h p := by
  rw [← omega_eq d hh hp,← skew_eq (PhaseSection.square d hh hp _) (PhaseSection.square d hh hp _),
    ← col_eq hh hp,← col_eq hh hp]
  rfl

lemma sheet_reg : ContDiffAt ℝ ∞ (sheet d h) p :=
  data_reg (profile d hh) (momentum d hh) (zone_patch d hp)

lemma col_reg (q : Point) : ContDiffAt ℝ ∞ (col d h q) p :=
  data_reg ((profile d hh).next q) ((momentum d hh).next q) (zone_patch d hp)

lemma sheet_d (q : Point) : fderiv ℝ (sheet d h) p q = col d h q p :=
  data_d (profile d hh) (momentum d hh) (zone_patch d hp) q

lemma col_d (q w : Point) : fderiv ℝ (col d h q) p w =
    data (step w (step q (pos d h))) (step w (step q (mom d h))) p :=
  data_d ((profile d hh).next q) ((momentum d hh).next q) (zone_patch d hp) w

omit hh hp in
lemma along (L : Point →L[ℝ] Space) (v : Pt) :
    L (phaseDir v) = v.1 • L ex + v.2 • L ey := by
  rw [plane (phaseDir v) rfl rfl,map_add,map_smul,map_smul]
  rfl

end Tangential.CapSpace
