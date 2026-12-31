module
public import Proofs.SelectLaw.Action

/-! The component identity on the real arclength cover and global rigidity below the minimum action. -/
@[expose] public noncomputable section
namespace Tangential.SelectLaw
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField SelectStress SectionSample SelectCell SelectAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {T K ε : ℝ} {u v f W : Field} {i j : ℕ} {C B β R : ℝ}
    {L Y Z₁ : Steps} {U D : Solutions} {φ : ℕ → ℕ} {H S : Line} {X : ℕ → Pt}

namespace Rule
variable (w : Rule d H)
include w

lemma segment (hp : ∀ z ∈ uIcc y t, 0 < H z) :
    g.limitingI c H t = g.limitingI c H y := by
  rcases lt_trichotomy y t with h|rfl|h
  · rw [uIcc_of_le h.le] at hp
    obtain ⟨z,_,he⟩ := mv_step (fun z hz => w.derivative_zero (hp z hz)) h
    exact sub_eq_zero.mp (by simpa using he)
  · rfl
  rw [uIcc_of_ge h.le] at hp
  obtain ⟨z,_,he⟩ := mv_step (fun z hz => w.derivative_zero (hp z hz)) h
  exact (sub_eq_zero.mp (by simpa using he)).symm

lemma local_eq (hp : 0 < H t) :
    ∀ᶠ z in 𝓝 t, g.limitingI c H z = g.limitingI c H t := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (w.cont.continuousAt.eventually (lt_mem_nhds hp))
  filter_upwards [Metric.ball_mem_nhds t hr] with z hz
  exact w.segment fun x hx => h ((convex_ball t r).ordConnected.uIcc_subset
    (Metric.mem_ball_self hr) hz hx)

lemma on_connected {D : Set ℝ} (hd : IsPreconnected D) (hy : y ∈ D)
    (hc : ∀ z ∈ D, g.limitingI c H y < g.J c z) (ht : t ∈ D) :
    g.limitingI c H t = g.limitingI c H y := by
  let E := {z | g.limitingI c H z = g.limitingI c H y}
  have ho (z : ℝ) (hz : z ∈ D) (h : z ∈ E) : z ∈ _root_.interior E := by
    have he : g.limitingI c H z = g.limitingI c H y := h
    have hp := w.positive (he.trans_lt (hc z hz))
    exact mem_interior_iff_mem_nhds.mpr ((w.local_eq hp).mono fun _ h' => h'.trans he)
  have hs : IsClosed E := isClosed_eq w.action_cont continuous_const
  have hu : D ⊆ _root_.interior E ∪ Eᶜ := by
    intro z hz
    by_cases he : z ∈ E
    · exact Or.inl (ho z hz he)
    exact Or.inr he
  by_contra hn
  obtain ⟨z,_,hz,he⟩ := hd _ _ isOpen_interior hs.isOpen_compl hu
    ⟨y,hy,ho y hy rfl⟩ ⟨t,ht,hn⟩
  exact he (interior_subset hz)

lemma component (hp : 0 < H y) :
    let I := g.limitingI c H
    let C := connectedComponentIn {z | 0 < H z} y
    (∀ z ∈ C, I z = I y) ∧ C = connectedComponentIn {z | I y < g.J c z} y := by
  intro I C
  let D := connectedComponentIn {z | I y < g.J c z} y
  have hy : y ∈ C := mem_connectedComponentIn hp
  have hy' : y ∈ D := mem_connectedComponentIn (w.interior hp)
  have hc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hd : IsPreconnected D := isPreconnected_connectedComponentIn
  have he (z) (hz : z ∈ C) : I z = I y :=
    w.segment fun t ht => connectedComponentIn_subset _ _ (hc.ordConnected.uIcc_subset hy hz ht)
  have hf (z) (hz : z ∈ D) : I z = I y :=
    w.on_connected hd hy' (fun t ht => connectedComponentIn_subset _ _ ht) hz
  refine ⟨he,Subset.antisymm (hc.subset_connectedComponentIn hy ?_)
    (hd.subset_connectedComponentIn hy' ?_)⟩
  · intro z hz
    exact (he z hz).symm.trans_lt (w.interior (connectedComponentIn_subset _ _ hz))
  intro z hz
  exact w.positive ((hf z hz).trans_lt (connectedComponentIn_subset _ _ hz))

lemma global (hy : g.limitingI c H y < g.Imax c) (z : ℝ) :
    g.limitingI c H z = g.limitingI c H y :=
  w.on_connected isPreconnected_univ (mem_univ y)
    (fun t _ => hy.trans_le (d.geo.imax_le d.act t)) (mem_univ _)

theorem components : g.ComponentLaw c H := by
  refine ⟨fun _ hp => w.component hp,fun _ hz => boundary hz,fun _ hi => w.global hi,?_⟩
  rintro ⟨y,hy⟩ z
  have h₀ := (w.zero_iff y).mpr hy
  exact (w.zero_iff z).mp ((w.global (h₀.trans_lt (d.geo.imax_pos d.act)) z).trans h₀)

end Rule

end Tangential.SelectLaw
