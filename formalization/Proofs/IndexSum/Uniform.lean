module
public import Proofs.IndexSum.Fit

/-! A compactness argument gives uniformly bounded lengths, while retaining a separate choice at each starting point. -/
@[expose] public noncomputable section
namespace Tangential.IndexSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexBlock IndexLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {i j m : ℕ} {C B T M R l ε e z D α β k w v : ℝ}
    {p : Data} {F : ℕ → Data} {φ ψ : ℕ → ℕ} {X L : Steps} {K : Line}

def Start (p : Data) (K : Line) (h a M ε : ℝ) :=
  ∃ T ∈ Icc 1 M, Bracket p a (a+T) (expected K h a (a+T)) (ε*T)

lemma Fits.start (hw : Fits F X (K y) (ε/2)) (hK : Continuous K) (he : 0 < ε)
    (hl : Tendsto L atTop (𝓝[>] 0)) (hx : Tendsto (fun k => L k * X k) atTop (𝓝 y))
    {Z₁ : Steps} (hZ : Tendsto Z₁ atTop atTop) :
    ∀ᶠ k in atTop, Start (F k) K (L k) (X k) (Z₁ k) ε := by
  obtain ⟨T,hT,ht⟩ := hw
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have h₀ := tendsto_nhdsWithin_iff.mp hl
  have hx' : Tendsto (fun k => L k * (X k+T)) atTop (𝓝 y) := by
    simpa only [zero_mul,add_zero,mul_add] using hx.add (h₀.1.mul_const T)
  obtain ⟨d,hd,hg⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x:=y)) _ (half_pos he)
  filter_upwards [ht,hZ.eventually (eventually_ge_atTop T),h₀.2,
    hx.eventually (lt_mem_nhds (sub_lt_self y hd)),
    hx'.eventually (gt_mem_nhds (lt_add_of_pos_right y hd))] with k hk htk hL ha hb
  have hh : 0 < L k := hL
  have hg' (s) (hs : s ∈ Icc (L k * X k) (L k * (X k+T))) :
      K s ∈ Icc (K y-ε/2) (K y+ε/2) := by
    have ht' : dist s y < d := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2]
    have h := hg ht'
    rw [Real.dist_eq,abs_lt] at h
    constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := expected_bounds hK hh (le_add_of_nonneg_right hT'.le) hg'
  rw [add_sub_cancel_left] at h₁ h₂
  exact ⟨T,⟨hT,htk⟩,hk.enlarge (by linarith only [h₂]) (by linarith only [h₁])⟩

lemma uniform (hw : Covers F L l K) (hK : Continuous K) (he : 0 < ε)
    (hl : Tendsto L atTop (𝓝[>] 0)) :
    ∃ M ≥ 1, ∀ᶠ n in atTop, ∀ a : ℝ, L n*a ∈ Icc 0 l → Start (F n) K (L n) a M ε := by
  by_contra hn
  have hs (k : ℕ) : ∃ n ≥ k, ∃ a : ℝ, L n*a ∈ Icc 0 l ∧
      ¬ Start (F n) K (L n) a ((k:ℝ)+1) ε := by
    by_contra h
    push Not at h
    exact hn ⟨k+1,by linarith [Nat.cast_nonneg (α:=ℝ) k],eventually_atTop.mpr ⟨k,h⟩⟩
  choose i hi X hX hbad using hs
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨j,hj,hij⟩ := strictMono_subseq_of_tendsto_atTop ht
  obtain ⟨y,hy,q,hq,hx⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun k => L (i (j k))*X (j k)) (fun k => hX (j k))
  obtain ⟨ψ,hψ,h⟩ := hw (i ∘ j ∘ q) (hij.comp hq) (X ∘ j ∘ q) y hy hx (ε/2) (half_pos he)
  have hZ : Tendsto (fun k => ((j (q (ψ k)) : ℕ):ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp
      (hj.tendsto_atTop.comp (hq.tendsto_atTop.comp hψ.tendsto_atTop)))
  obtain ⟨k,hk⟩ := (h.start hK he (hl.comp ((hij.comp hq).comp hψ).tendsto_atTop)
    (hx.comp hψ.tendsto_atTop) hZ).exists
  exact hbad _ hk

end Tangential.IndexSum
