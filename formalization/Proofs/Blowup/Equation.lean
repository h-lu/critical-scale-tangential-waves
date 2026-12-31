module
public import Proofs.Blowup.Control

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {H : ℕ → ℝ} {X : ℕ → Pt} {y t C : ℝ} {U : ℕ → Field}

structure Sequence (g : Geometry) (H : ℕ → ℝ) (X : ℕ → Pt) (y t C : ℝ)
    (U : ℕ → Field) extends Focus g H X y t where
  d : Layer.Patch g
  positive : 0 < C
  sol : ∀ n, g.Solution (H n) (U n)
  size : ∀ n, g.Size (U n-g.m) (C*H n)

namespace Sequence
variable (s : Sequence g H X y t C U)

def localize (n : ℕ) := s.d.φ * (U n - g.p)
def view (n : ℕ) : Field := (H n)⁻¹ • lens (X n) (H n) (s.localize n)

lemma smooth (n : ℕ) : ContDiff ℝ ∞ (s.localize n) :=
  (s.d.mul_smooth (((s.sol n).smooth s.geo).sub s.geo.smooth_p)).smooth

lemma reg (n : ℕ) : ContDiff ℝ 2 (s.view n) :=
  (lens_smooth (c2 (s.smooth n)) (X n) (H n)).const_smul (H n)⁻¹

lemma eq_scan (n : ℕ) (z : Pt) (hz : move (X n) (H n) z ∈ s.d.O) :
    s.view n z = scan g H X U n z := by
  rw [view,Pi.smul_apply,smul_eq_mul,lens,Function.comp_apply,localize,
    (s.d.identity _ hz).eq_of_nhds,Pi.sub_apply,scan,div_eq_inv_mul]

lemma agrees (z : Pt) : ∀ᶠ n in atTop, s.view n z = scan g H X U n z :=
  ((s.moves z).eventually s.tube_nhds).mono fun _ hz => s.eq_scan _ _ (s.d.band hz)

lemma bounded : Limited s.view := by
  intro K hc
  obtain ⟨M,hM,hb⟩ := s.values s.positive s.size K hc
  refine ⟨M,hM,?_⟩
  filter_upwards [hb,s.moves_uniform hc s.tube_nhds] with n hn ht z hz
  rw [s.eq_scan n z (s.d.band (ht _ hz))]
  exact hn _ hz

lemma pde (n : ℕ) (z : Pt) (hz : move (X n) (H n) z ∈ s.d.O) :
    lap (s.view n) z = s.view n z^2 - (g.q (move (X n) (H n) z)/H n)^2 -
      H n * lap s.d.p (move (X n) (H n) z) := by
  let x := move (X n) (H n) z
  have hm := s.geo.isOpen.mem_nhds (s.d.inside hz)
  have hu := (s.sol n).2.1.2.contDiffAt hm
  have hp := (classical_of_smooth s.geo.smooth_p).2.contDiffAt hm
  have hl : lap (s.localize n) x = lap (U n) x - lap g.p x :=
    (local_lap (s.d.identity _ hz)).trans (lap_sub hu hp)
  have hh := s.pos n
  rw [s.eq_scan n z hz,view,lap_smul,lens_lap (c2 (s.smooth n)),Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,lens,Function.comp_apply,hl,Layer.Patch.p,
    local_lap (s.d.identity _ hz),scan]
  unfold x
  field_simp
  linarith only [(s.sol n).2.2.2 _ (s.d.inside hz)]

lemma rhs : Limited fun n => lap (s.view n) := by
  intro K hc
  obtain ⟨B,hB,hb⟩ := s.bounded K hc
  obtain ⟨D,hD,hd⟩ := s.q_control K hc
  obtain ⟨M,hM⟩ := Barrier.bound_lap (domain s.geo) (s.d.mul_smooth s.geo.smooth_p).smooth.contDiffOn
  refine ⟨B^2+D^2+|M|,by positivity,?_⟩
  filter_upwards [hb,hd,s.moves_uniform hc s.tube_nhds,
    s.zero.eventually (gt_mem_nhds one_pos)] with n hn ht h₁ h₂ z hz
  have hv := s.d.band (h₁ z hz)
  rw [s.pde _ _ hv]
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans ?_) ?_)
  · rw [abs_pow,abs_pow]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hn z hz) _)
      (pow_le_pow_left₀ (abs_nonneg _) (ht z hz) _)
  rw [abs_mul,abs_of_pos (s.pos n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (le_of_lt h₂)).trans
    ((hM _ (s.d.inside hv)).trans (le_abs_self M))

end Sequence

end Tangential.Wall.Blowup
