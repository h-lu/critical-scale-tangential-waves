module
public import Proofs.Jet.PrincipalPDE

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C h : ℝ} {c : Cells}
namespace Chart
variable (b : Chart g)

def view (A : ℝ → Field) : Family := fun h y =>
  h⁻¹ • Blowup.lens (g.γ y) h (b.φ * (A h - g.p))

lemma translate (hs : Selected g A h a C) (hh : h ≤ 1) (y : ℝ) :
    b.view A h y = Blowup.lens (h⁻¹ • g.γ y) 1
      (b.U (C:=C) ⟨h,A h,hh,hs.sol,hs.size⟩) := by
  funext z
  let i : Layer.Sample g C := ⟨h,A h,hh,hs.sol,hs.size⟩
  change h⁻¹ * b.w i (g.γ y + h • z) =
    h⁻¹ * b.w i (h • (h⁻¹ • g.γ y + (1:ℝ) • z))
  rw [one_smul,smul_add,smul_inv_smul₀ hs.hp.ne']

lemma view_val (hh : 0 < h) (y : ℝ) (z : Pt) (hz : h*‖z‖ ≤ b.δ) :
    b.view A h y z = g.Bh A h (Blowup.move (g.γ y) h z) := by
  rw [view,Pi.smul_apply,smul_eq_mul,Blowup.lens,Function.comp_apply,
    (b.identity _ (b.ok y h z hh.le hz)).eq_of_nhds,Pi.sub_apply,Geometry.Bh,div_eq_inv_mul]

lemma solves_view (hs : Small fun t => Selected g A t a C) :
    Solves b.δ (b.view A) (b.view A) b.forcing := by
  filter_upwards [small_iff.mp hs,small_one] with h hs hh
  let i : Layer.Sample g C := ⟨h,A h,hh.2,hs.sol,hs.size⟩
  constructor
  · intro y
    rw [b.translate hs hh.2]
    exact Blowup.lens_smooth (c2 (b.us i)) _ _
  intro y z hz
  rw [b.translate hs hh.2,Blowup.lens_lap (c2 (b.us i)),one_pow,one_smul]
  let w := Blowup.move (h⁻¹ • g.γ y) 1 z
  have he : h • w = Blowup.move (g.γ y) h z := by
    simp [w,Blowup.move,smul_add,smul_inv_smul₀ hs.hp.ne']
  have hw : i.h • w ∈ b.O := he.symm ▸ b.ok y h z hh.1.le hz
  change lap (b.U i) w = b.U i w * b.U i w + b.forcing h y z
  rw [b.pde i w hw]
  change _ - (b.q (h • w)/h)^2 - h*lap b.p (h • w) = _
  simp only [forcing,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Q_val,P,scale,read,ray,he]
  ring

lemma view_bound (hC : 0 < C) (hs : Small fun t => Selected g A t a C) :
    Moderate b.δ (b.view A) := by
  obtain ⟨D,hD,n,hb⟩ := (b.Q_series 0).moderate
  refine ⟨C+D,add_pos hC hD,0+n,?_⟩
  filter_upwards [small_iff.mp hs,hb] with h hs hb y z hz
  have hx := b.ok y h z hs.hp.le hz
  have ht := hs.size _ (subset_closure (b.inside hx))
  rw [Pi.sub_apply,Geometry.m,sub_add_eq_sub_sub] at ht
  have he : |b.view A h y z - (|b.Q h y z|)| ≤ C := by
    rw [b.view_val hs.hp y z hz,b.Q_val,b.q_eq hx,Geometry.Bh,abs_div,abs_of_pos hs.hp,
      ← sub_div,abs_div,abs_of_pos hs.hp,div_le_iff₀ hs.hp]
    exact ht
  have hl := add_bound (n:=0) hC.le hD.le (by simpa using he) (hb y z hz)
  rw [b.view_val hs.hp y z hz,abs_of_pos (hs.pos.trans_le (hs.gap _ (subset_closure (b.inside hx))))]
  rw [b.view_val hs.hp y z hz] at hl
  linarith only [hl,le_abs_self (g.Bh A h (Blowup.move (g.γ y) h z) - (|b.Q h y z|))]

lemma view_positive (hc : c.Lines) (hs : Small fun t => Selected g A t a C) :
    Positive b.δ (a/2) (b.view A + fixed (principal g c)) := by
  filter_upwards [small_iff.mp hs] with h hs y z hz
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,b.view_val hs.hp y z hz,mul_div_cancel₀ _ two_ne_zero]
  exact (hs.gap _ (subset_closure (b.inside (b.ok y h z hs.hp.le hz)))).trans
    (le_add_of_nonneg_right (principal_pos b.geo hc _ _).le)

lemma expansion (hc : c.Lines) (ha : 0 < a) (hC : 0 < C)
    (hs : Small fun t => Selected g A t a C) (n : ℕ) :
    Expands b.δ (n+1) (b.view A) :=
  quadratic b.positive (half_pos ha) (b.view_positive hc hs) (b.solves_view hs)
    (b.view_bound hC hs) (principal_nice b.geo hc) (principal_pde b.geo hc) b.source n

end Chart

end Tangential.Wall.Jet
