module
public import Proofs.IndexLimit.Bound

/-! Moving-point convergence on expanding bands and uniform coefficient comparisons on each compact rectangle. -/
@[expose] public noncomputable section
namespace Tangential.IndexLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut IndexBlock

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z D α β : ℝ}
    {p : Data} {F : ℕ → Data} {φ : ℕ → ℕ} {X : ℕ → Pt}

structure Near (F : ℕ → Data) (U : Field) : Prop where
  matched : Matched U
  expand : Tendsto (fun k => (F k).inner) atTop atTop
  bounded : ∃ e D, 0 < e ∧ 0 < D ∧ ∀ᶠ k in atTop, Bound (F k) e D
  along : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ X : ℕ → Pt, ∀ x, Tendsto X atTop (𝓝 x) →
    Tendsto (fun k => (F (φ k)).mx (X k)) atTop (𝓝 1) ∧
    Tendsto (fun k => (F (φ k)).my (X k)) atTop (𝓝 1) ∧
    Tendsto (fun k => (F (φ k)).lo (X k)) atTop (𝓝 (2 * U x)) ∧
    Tendsto (fun k => (F (φ k)).hi (X k)) atTop (𝓝 (2 * U x))

namespace Near

variable (w : Near F U)
include w

lemma outer : Tendsto (fun k => (F k).outer) atTop atTop := by
  obtain ⟨_,_,_,_,hb⟩ := w.bounded
  exact tendsto_atTop_mono' _ (hb.mono fun k hk => hk.smaller) w.expand

lemma slide (a : ℝ) (hm : Matched (shift U a)) :
    Near (fun k => (F k).zoom 1 a) (shift U a) := by
  obtain ⟨e,D,he,hD,hb⟩ := w.bounded
  refine ⟨hm,by simpa only [Data.zoom,div_one] using w.expand,
    ⟨e,D,he,hD,hb.mono fun k hk => hk.slide a⟩,?_⟩
  intro φ wφ X x hx
  have ha := w.along φ wφ _ _ (((smooth_coords 1 a).continuous.tendsto x).comp hx)
  simpa only [Data.zoom,Function.comp_apply,one_pow,one_mul,coords,shift] using ha

omit w in
lemma compact (R T : ℝ) {P : Data → Pt → Prop}
    (hP : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ X : ℕ → Pt, ∀ x, Tendsto X atTop (𝓝 x) →
      ∀ᶠ k in atTop, P (F (φ k)) (X k)) :
    ∀ᶠ k in atTop, ∀ x ∈ rect R 0 T, P (F k) x := by
  by_contra hn
  have hh := not_eventually.mp hn
  simp only [not_forall,exists_prop] at hh
  obtain ⟨i,hi,hbad⟩ := frequently_iff_seq_forall.mp hh
  obtain ⟨j,_,wφ⟩ := strictMono_subseq_of_tendsto_atTop hi
  choose X hX hb using fun k => hbad (j k)
  have hc (k) : X k ∈ Icc (-R) R ×ˢ Icc 0 T :=
    ⟨abs_le.mp (le_of_lt (hX k).1),Ioo_subset_Icc_self (hX k).2⟩
  obtain ⟨x,_,ψ,wψ,hx⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hc
  obtain ⟨k,hk⟩ := (hP _ (wφ.comp wψ) _ _ hx).exists
  exact hb _ hk

lemma below (ha' : α < 1) (hgap : ∀ x, α*(2*U x-δ/2) < 2*U x)
    (R T : ℝ) :
    ∀ᶠ k in atTop, ∀ x ∈ rect R 0 T,
      α ≤ (F k).mx x ∧ α ≤ (F k).my x ∧ α*(2*U x-δ/2) ≤ (F k).lo x := by
  refine compact (F:=F) R T (P:=fun p x => α ≤ p.mx x ∧ α ≤ p.my x ∧ α*(2*U x-δ/2) ≤ p.lo x) ?_
  intro φ wφ X x hx
  obtain ⟨w₁,w₂,w₃,_⟩ := w.along φ wφ X x hx
  have hh := (((w.matched.1.continuous.continuousAt.tendsto.comp hx).const_mul 2).sub_const
    (δ/2)).const_mul α
  filter_upwards [w₁.eventually (lt_mem_nhds ha'),w₂.eventually (lt_mem_nhds ha'),
    hh.eventually_lt w₃ (hgap x)] with k w₁ w₂ w₃ using ⟨w₁.le,w₂.le,w₃.le⟩

lemma above (ha' : 1 < α) (hgap : ∀ x, 2*U x < α*(2*U x+δ)) (R T : ℝ) :
    ∀ᶠ k in atTop, ∀ x ∈ rect R 0 T,
      (F k).mx x ≤ α ∧ (F k).my x ≤ α ∧ (F k).hi x ≤ α*(2*U x+δ) := by
  refine compact (F:=F) R T (P:=fun p x => p.mx x ≤ α ∧ p.my x ≤ α ∧ p.hi x ≤ α*(2*U x+δ)) ?_
  intro φ wφ X x hx
  obtain ⟨w₁,w₂,_,w₃⟩ := w.along φ wφ X x hx
  have hh := (((w.matched.1.continuous.continuousAt.tendsto.comp hx).const_mul 2).add_const
    δ).const_mul α
  filter_upwards [w₁.eventually (gt_mem_nhds ha'),w₂.eventually (gt_mem_nhds ha'),
    w₃.eventually_lt hh (hgap x)] with k w₁ w₂ w₃ using ⟨w₁.le,w₂.le,w₃.le⟩

end Near

end Tangential.IndexLimit
