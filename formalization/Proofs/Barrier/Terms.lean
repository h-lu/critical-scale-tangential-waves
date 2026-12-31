module
public import Proofs.Barrier.Normal

@[expose] public noncomputable section
namespace Tangential.Wall.Barrier
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Setup
variable {g : Geometry} (b : Setup g) (h : ℝ) {x : Pt}

def N (x : Pt) := b.d^2/b.X h x^3 * gradSq g.q x
def L (x : Pt) := h*lap g.p x + h*slope b.d (g.q x/h)*lap g.q x
def G (x : Pt) := b.E h x * (b.K^2 * gradSq b.f x + h*(b.K * lap b.f x))

variable {h}
lemma at_two {u : Field} (hs : ContDiffOn ℝ ∞ u g.closed)
    (hg : g.Admissible) (hx : x ∈ g.Ω) : ContDiffAt ℝ 2 u x :=
  (classical_of_smooth hs).2.contDiffAt ((domain hg).opened.mem_nhds hx)

lemma lap_core (hh : 0 < h) (hx : x ∈ g.Ω) :
    h * lap (b.core h) x = b.N h x + b.L h x := by
  have hu := (round_smooth b.pos h).comp_contDiffOn b.geo.smooth_q
  rw [core,lap_add (at_two b.geo.smooth_p b.geo hx) (at_two hu b.geo hx),mul_add,
    lap_round b.pos hh (at_two b.geo.smooth_q b.geo hx)]
  unfold N X L
  ring

lemma lap_film (hh : 0 < h) (x : Pt) :
    h * lap (b.film h) x = b.G h x := by
  rw [film,lap_edge hh _ _ (b.sign.smooth.of_le (by simp)).contDiffAt,G,E,mul_assoc h b.K]

lemma lap_lo (hh : 0 < h) (hx : x ∈ g.Ω) :
    h * lap (b.lo h) x = b.N h x + b.L h x - b.G h x := by
  have hc := at_two (b.smooth_core h) b.geo hx
  have hf := at_two (b.smooth_film h).contDiffOn b.geo hx
  have ha : ContDiffAt ℝ 2 (b.core h + fun _ => -(h*b.d/2)) x := hc.add contDiffAt_const
  rw [lo,lap_sub ha hf,lap_add hc contDiffAt_const,lap_const,
    Pi.zero_apply,add_zero,mul_sub,b.lap_core hh hx,b.lap_film hh]

lemma lap_hi (hh : 0 < h) (hx : x ∈ g.Ω) :
    h * lap (b.hi h) x = b.N h x + b.L h x + b.G h x := by
  have hc := at_two (b.smooth_core h) b.geo hx
  have hf := at_two (b.smooth_film h).contDiffOn b.geo hx
  have ha : ContDiffAt ℝ 2 (b.core h + fun _ => h*b.C) x := hc.add contDiffAt_const
  rw [hi,lap_add ha hf,lap_add hc contDiffAt_const,lap_const,
    Pi.zero_apply,add_zero,mul_add,b.lap_core hh hx,b.lap_film hh]

lemma n_mem (h : ℝ) (hx : x ∈ g.Ω) : b.N h x ∈ Icc 0 (b.M/b.d) := by
  have hd := b.pos
  have hm := b.mpos
  have hu : b.d ≤ b.X h x := le_R _ _
  have hv := (le_abs_self _).trans (b.bound x hx).2.2.1
  unfold N
  constructor
  · have ht := hd.trans_le hu
    unfold gradSq
    positivity
  calc
    _ ≤ b.d^2 / b.d^3 * b.M := by gcongr; unfold gradSq; positivity
    _ = _ := by field_simp

lemma l_le (hh : 0 < h) (hx : x ∈ g.Ω) : |b.L h x| ≤ 2*h*b.M := by
  obtain ⟨hp,hq,_⟩ := b.bound x hx
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hh]
  calc
    _ ≤ h*b.M + h*1*b.M := by gcongr; exact slope_le b.pos _
    _ = _ := by ring

lemma g_le (hh : h ∈ Ioo 0 b.width) (hx : x ∈ g.Ω) :
    |b.G h x| ≤ b.E h x * (2*b.M) := by
  obtain ⟨_,_,_,hp,hq⟩ := b.bound x hx
  have he := (b.charge_mem hh.1 (subset_closure hx)).1
  rw [G,abs_mul,abs_of_nonneg he]
  apply mul_le_mul_of_nonneg_left _ he
  refine (abs_add_le ..).trans ?_
  rw [abs_mul h,abs_of_pos hh.1,two_mul]
  exact add_le_add hp ((mul_le_of_le_one_left (abs_nonneg _) (b.unit hh)).trans hq)

end Setup

end Tangential.Wall.Barrier
