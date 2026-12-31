module
public import Proofs.Layer.Error

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {C : ℝ}

/-- A single cutoff works for every h and every solution. -/
structure Patch (g : Geometry) where
  geo : g.Admissible
  φ : Field
  cut : Cut g.Ω φ
  O : Set Pt
  opened : IsOpen O
  inside : O ⊆ g.Ω
  band : tubeSet g ⊆ O
  one : ∀ x ∈ O, φ x = 1

lemma patch_exists (hg : g.Admissible) : Nonempty (Patch g) := by
  obtain ⟨φ,hφ,he⟩ := cut_exists hg.isOpen (tube_compact hg) (tube_inside hg)
  exact ⟨⟨hg,φ,hφ,g.Ω ∩ _root_.interior {x | φ x = 1},hg.isOpen.inter isOpen_interior,
    inter_subset_left,fun x hx => ⟨tube_inside hg hx,mem_interior_iff_mem_nhds.mpr (he x hx)⟩,
    fun _ hx => interior_subset hx.2⟩⟩

structure Sample (g : Geometry) (C : ℝ) where
  h : ℝ
  u : Field
  one : h ≤ 1
  sol : g.Solution h u
  size : g.Size (u-g.m) (C*h)

namespace Patch
variable (b : Patch g) (i : Sample g C)

def q := b.φ * g.q
def p := b.φ * g.p
def w := b.φ * (i.u-g.p)
def U := i.h⁻¹ • dilate (b.w i) i.h

lemma mul_smooth {f : Field} (hf : ContDiffOn ℝ ∞ f g.closed) : Cut g.Ω (b.φ*f) :=
  b.cut.times (fun _ hx => hf.contDiffAt
    (mem_of_superset (b.geo.isOpen.mem_nhds hx) subset_closure))

lemma ws : ContDiff ℝ ∞ (b.w i) :=
  (b.mul_smooth ((i.sol.smooth b.geo).sub b.geo.smooth_p)).smooth

lemma us : ContDiff ℝ ∞ (b.U i) := (smooth_dilate (b.ws i) _).const_smul i.h⁻¹

lemma identity (f : Field) {x : Pt} (hx : x ∈ b.O) : b.φ*f =ᶠ[𝓝 x] f := by
  filter_upwards [b.opened.mem_nhds hx] with t ht
  rw [Pi.mul_apply,b.one _ ht,one_mul]

lemma u_eq (z : Pt) (hz : i.h • z ∈ b.O) :
    b.U i z = (i.u (i.h • z) - g.p (i.h • z))/i.h := by
  rw [div_eq_inv_mul]
  change i.h⁻¹ * b.w i (i.h • z) = _
  rw [w,(b.identity _ hz).eq_of_nhds,Pi.sub_apply]

lemma q_eq : EqOn b.q g.q b.O := fun _ h => (b.identity _ h).eq_of_nhds

lemma size (z : Pt) (hz : i.h • z ∈ b.O) :
    |b.U i z - (|b.q (i.h • z)/i.h|)| ≤ C := by
  have hh := i.sol.1
  have ht := i.size _ (subset_closure (b.inside hz))
  rw [Pi.sub_apply,Geometry.m,sub_add_eq_sub_sub] at ht
  rw [b.u_eq i z hz,b.q_eq hz,abs_div,abs_of_pos hh,← sub_div,abs_div,
    abs_of_pos hh,div_le_iff₀ hh]
  exact ht

lemma pde (z : Pt) (hz : i.h • z ∈ b.O) :
    lap (b.U i) z = b.U i z^2 - (b.q (i.h • z)/i.h)^2 - i.h * lap b.p (i.h • z) := by
  have he := b.geo.isOpen.mem_nhds (b.inside hz)
  have hu := i.sol.2.1.2.contDiffAt he
  have hp := (classical_of_smooth b.geo.smooth_p).2.contDiffAt he
  have hl : lap (b.w i) (i.h • z) = lap i.u (i.h • z) - lap g.p (i.h • z) :=
    (local_lap (b.identity _ hz)).trans (lap_sub hu hp)
  have hh := i.sol.1
  rw [b.u_eq i z hz,b.q_eq hz,p,local_lap (b.identity g.p hz),U,lap_smul,
    lap_dilate (c2 (b.ws i)),Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change i.h⁻¹*(i.h^2 * lap (b.w i) (i.h • z)) = _
  rw [hl]
  field_simp
  linarith only [i.sol.2.2.2 _ (b.inside hz)]

def model (hC : 0 < C) : Model (Sample g C) where
  O := b.O
  opened := b.opened
  h := Sample.h
  pos := fun i => i.sol.1
  one := Sample.one
  q := b.q
  qs := (b.mul_smooth b.geo.smooth_q).smooth
  qc := (b.mul_smooth b.geo.smooth_q).compact
  P := lap b.p
  ps := Model.lap_reg (b.mul_smooth b.geo.smooth_p).smooth
  U := b.U
  us := b.us
  C := C
  cp := hC
  approx := b.size
  pde := b.pde

end Patch

end Tangential.Wall.Layer
