module
public import Proofs.Blowup.Normalize
public import Proofs.Bounds.Amplitude

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {c : Cells} {y t : ℝ} {u v : Field}

lemma cap (hr : c.Reduction) (ha : c.AmplitudeBound) (hu : Matched u) (z : Pt) :
    0 ≤ c.upper z.1 - u z ∧ c.upper z.1 - u z ≤ c.B₂ := by
  have h : Matched (c.U (liftLine c.upper - u)) := by
    rwa [Cells.U,sub_sub_cancel]
  rcases (hr.1 _).mp h with h|h
  · change 0 ≤ (liftLine c.upper - u) z ∧ (liftLine c.upper - u) z ≤ c.B₂
    rw [h,Pi.zero_apply]
    exact ⟨le_rfl,ha.1.le⟩
  exact ⟨(h.2.2 z).le,(h.bound z).trans (ha.2.1 _ h).2⟩

lemma Bmax_bound (hg : g.Admissible) (ha : c.AmplitudeBound) (y : ℝ) :
    c.B₂ * twoThirds (g.κ y) ≤ g.Bmax c := by
  obtain ⟨z,hz⟩ := hg.k_max
  refine mul_le_mul_of_nonneg_left (le_csSup ⟨twoThirds (g.κ z),?_⟩ (mem_range_self y)) ha.1.le
  rintro _ ⟨x,rfl⟩
  exact Real.rpow_le_rpow (hg.pos x).le (hz x) (by norm_num)

lemma Bmax_pos (hg : g.Admissible) (ha : c.AmplitudeBound) : 0 < g.Bmax c :=
  (mul_pos ha.1 (twoThirds_pos (hg.pos 0))).trans_le (Bmax_bound hg ha 0)

lemma profile_gap (hg : g.Admissible) (hr : c.Reduction) (ha : c.AmplitudeBound)
    (hu : Profile g y t u) (hv : Profile g y t v) : v 0 - u 0 ≤ g.Bmax c := by
  have hu' := (cap hr ha (hu.matched hg) (t/twoThirds (g.κ y),0)).2
  have hv' := (cap hr ha (hv.matched hg) (t/twoThirds (g.κ y),0)).1
  rw [scaled_value,origin] at hu' hv'
  refine le_trans ?_ (Bmax_bound hg ha y)
  rw [← div_le_iff₀ (twoThirds_pos (hg.pos y)),div_eq_inv_mul]
  linarith only [hu',hv']

variable {H : ℕ → ℝ} {X : ℕ → Pt} {U V : ℕ → Field} {C D b : ℝ}

theorem pair_bound (s : Focus g H X y t) (hr : c.Reduction) (ha : c.AmplitudeBound)
    (hC : 0 < C) (hD : 0 < D)
    (hs : ∀ n, g.Solution (H n) (U n)) (he : ∀ n, g.Size (U n-g.m) (C*H n))
    (ht : ∀ n, g.Solution (H n) (V n)) (hf : ∀ n, g.Size (V n-g.m) (D*H n))
    (hb : ∀ n, b ≤ (V n (X n) - U n (X n))/H n) : b ≤ g.Bmax c := by
  obtain ⟨σ,u,hσ,hu,lu⟩ := s.profile hC hs he
  obtain ⟨τ,v,hτ,hv,lv⟩ := (s.subseq hσ.tendsto_atTop).profile (U:=V ∘ σ) hD
    (fun n => ht (σ n)) (fun n => hf (σ n))
  refine le_trans ?_ (profile_gap s.geo hr ha hu hv)
  apply ge_of_tendsto' ((lv.point 0).sub ((lu.point 0).comp hτ.tendsto_atTop))
  intro n
  simp only [Function.comp_apply,scan,move,smul_zero,add_zero,← sub_div,sub_sub_sub_cancel_right]
  exact hb _

end Tangential.Wall.Blowup
