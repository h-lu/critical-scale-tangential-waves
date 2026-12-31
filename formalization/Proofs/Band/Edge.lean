module
public import Proofs.Band.Pin

/-! When the residual is small a normalized pinned field can peak
only at an endpoint. Uniform positivity near a trough controls both
outward derivatives there. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter
open scoped Topology ContDiff
variable {c : Cells} {W f : Field} {T b s ε : ℝ}

lemma edge (hb : 0 < b) (hb' : b ≤ 1) (ht : 2 < T)
    (hp : ∀ p : Pt, T/2-1 ≤ p.2 → p.2 ≤ T/2 → 4*b ≤ chord c W W p)
    (hf : ContDiff ℝ 2 f) (hu : Uniform (window T) f 1)
    (hr : Uniform (window T) (err c W f) b) (he : f (s,T/2) = 1) :
    b ≤ 2*dy f (s,T/2) := by
  let g := (2:ℝ) • f - (1:Field)
  have hg : ContDiff ℝ 2 g := (hf.const_smul (2:ℝ)).sub contDiff_const
  have hw (x : Pt) (hx : T/2-1 ≤ x.1) (hy : x.1 ≤ T/2) : (x.2,x.1) ∈ window T :=
    abs_le.mpr ⟨by change -(T/2) ≤ x.1; linarith,hy⟩
  have hn : b ≤ dy g (s,T/2) := by
    refine Tangent.boundary (L:=T/2) (s:=s) hb hb' (smooth_swap hg) ?_ ?_ ?_
    · intro x hx hy
      change 2 * f (x.2,x.1) - 1 ≤ 1
      linarith only [(abs_le.mp (hu _ (hw x hx hy))).2]
    · intro x hx hy hz
      change 0 < 2 * f (x.2,x.1) - 1 at hz
      have hh := (abs_le.mp (hr _ (hw x hx hy))).1
      simp only [err,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
        Cells.U,liftLine] at hh
      have hl := mul_le_mul_of_nonneg_right (hp (x.2,x.1) hx hy)
        (show 0 ≤ f (x.2,x.1) by linarith)
      unfold chord at hl
      have h0 : lap (1:Field) = 0 := by ext; simp [lap,dx,dy]
      rw [lap_swap,show g = _ from rfl,lap_sub (f:=(2:ℝ) • f) (g:=(1:Field))
        (hf.const_smul (2:ℝ)).contDiffAt contDiff_const.contDiffAt,lap_smul,h0]
      change 4*b*(2*f (x.2,x.1)-1) ≤ 2*lap f (x.2,x.1)-0
      linarith only [hl,hh,hb]
    change 2*f (s,T/2)-1=1
    rw [he]
    norm_num
  unfold g at hn
  rw [dy_sub (f:=(2:ℝ) • f) (g:=1)
    ((hf.const_smul (2:ℝ)).differentiable (by decide)) (differentiable_const _),dy_smul,
    show dy (1:Field) = 0 by ext; simp [dy],sub_zero] at hn
  exact hn

structure Control (c : Cells) (T ε : ℝ) : Prop where
  pos : 0 < ε
  center : ∀ {W f}, Approx c T ε W f → ∀ p : Pt, |p.2| < T/2 → f p ≠ 1
  right : ∀ {W f}, Wave c.upper W T → ContDiff ℝ 2 f → Uniform (window T) f 1 →
    Uniform (window T) (err c W f) ε → ∀ s, f (s,T/2) = 1 → 2*ε ≤ dy f (s,T/2)

lemma control (hc : c.Lines) (hq : c.PulseStatement) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T in atTop, Control c T ε := by
  obtain ⟨b,hb,hb',he⟩ := Tangent.trough_strip hc hq
  obtain ⟨a,ha,hh⟩ := exclude hc hq
  let ε := min a (b/4)
  have hp : 0 < ε := by unfold ε; positivity
  have hs : ε ≤ b/4 := min_le_right ..
  refine ⟨ε,hp,?_⟩
  filter_upwards [he,hh] with T ht hn
  refine ⟨hp,fun {W f} h => hn W f ⟨h.wave,h.reg,h.size,h.value,
    fun x hx => (h.residual x hx).trans (min_le_left ..)⟩,?_⟩
  intro W f hw hf hu hr s hy
  have h := edge hb hb' ht.1 (ht.2 W hw) hf hu
    (fun _ h => (hr _ h).trans (by linarith)) hy
  linarith only [hs,h]

lemma Control.left (h : Control c T ε) (hw : Wave c.upper W T) (hf : ContDiff ℝ 2 f)
    (hu : Uniform (window T) f 1) (hr : Uniform (window T) (err c W f) ε)
    (he : f (s,-(T/2)) = 1) : dy f (s,-(T/2)) ≤ -(2*ε) := by
  have he' : stretch (-1) f (s,T/2) = 1 := by simpa only [stretch_apply,neg_one_mul]
  have hh (p : Pt) (hp : p ∈ window T) : (p.1,-p.2) ∈ window T := by
    change |-p.2| ≤ _
    rwa [abs_neg]
  have hu' : Uniform (window T) (stretch (-1) f) 1 := by
    intro p hp
    rw [stretch_apply,neg_one_mul]
    exact hu _ (hh p hp)
  have hr' : Uniform (window T) (err c W (stretch (-1) f)) ε := by
    intro p hp
    have hy := hr _ (hh p hp)
    simp only [err,lap,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
      dx_stretch,ddy_stretch,stretch_apply,neg_one_mul,neg_sq,one_pow,one_mul,Cells.U,
      liftLine,hw.2.2.2.1 p.1 p.2] at hy ⊢
    exact hy
  have hl := h.right hw (smooth_stretch hf _) hu' hr' s he'
  rw [dy_stretch,Pi.smul_apply,smul_eq_mul,neg_one_mul,stretch_apply,neg_one_mul] at hl
  exact le_neg.mpr hl

end Tangential.Band
