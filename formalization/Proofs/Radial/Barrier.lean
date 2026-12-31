module
public import Proofs.Radial.Principle

/-! A bounded oscillatory addition to the odd normal barrier gives a
strictly positive supersolution up to and including the symmetry axis. -/
@[expose] public noncomputable section
namespace Tangential.Radial
open Set Filter
open scoped ContDiff Topology
variable {V : Line} {W : Field}

def ripple (k : ℝ) : Field := (fun _ => (2:ℝ)) + liftLine (Short.barrier 0 k)

lemma ripple_reg (k : ℝ) : ContDiff ℝ 2 (ripple k) :=
  contDiff_const.add (contDiff_line (by unfold Short.barrier; fun_prop))

lemma ripple_le (k : ℝ) (x : Pt) : 1 ≤ ripple k x ∧ ripple k x ≤ 3 := by
  simp only [ripple,Pi.add_apply,liftLine,Short.barrier]
  constructor <;> linarith [Real.neg_one_le_cos (k*(x.1-0/4)),Real.cos_le_one (k*(x.1-0/4))]

lemma ripple_lap (k : ℝ) (x : Pt) : lap (ripple k) x =
    -k^2 * Short.barrier 0 k x.1 := by
  have hc : ContDiff ℝ 2 (liftLine (Short.barrier 0 k)) :=
    contDiff_line (by unfold Short.barrier; fun_prop)
  rw [ripple,lap_add (contDiffAt_const (c := (2:ℝ))) hc.contDiffAt,Short.lap_bar]
  simp [lap,dx,dy]

lemma ripple_short (k : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ s ∈ Ico 0 δ, 1/2 ≤ Short.barrier 0 k s := by
  have hc : Continuous (Short.barrier 0 k) := by unfold Short.barrier; fun_prop
  have hh : 1/2 < Short.barrier 0 k 0 := by norm_num [Short.barrier]
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (lt_mem_nhds hh))
  exact ⟨δ,hδ,fun s hs => (hd (show s ∈ Metric.ball (0:ℝ) δ by
    simpa [Real.dist_eq,abs_of_nonneg hs.1] using hs.2)).le⟩

theorem barrier (hw : PositiveCell V W) (hV : IsUpper V) :
    Nonempty (StrictBarrier (right 0) ((2:ℝ) • (liftLine V-W))) := by
  let B := supAbs univ W
  have hB : 0 < B := hw.sup_pos
  have hb (x : Pt) : W x ≤ B := (le_abs_self _).trans (hw.2.1.le_sup _)
  obtain ⟨C,hC,hc⟩ := Trace.uniform_second hV hB
  obtain ⟨d,hd,hs⟩ := hV.lower_slope (add_pos hB (hV.pos 0))
  let a := min 1 (V 0*d/(d+C))
  have h0 := hV.pos 0
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha' : a*(d+C) ≤ V 0*d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let b := Trace.comparison d W
  let U := (2:ℝ) • (liftLine V-W)
  have hU (x : Pt) : -(2*B+1) ≤ U x-a := by
    change _ ≤ 2*(V x.1-W x)-a
    linarith [hV.pos x.1,hb x,show a ≤ 1 from min_le_left _ _]
  have hpos (x) (hx : x ∈ right 0) : 0 ≤ b x := by
    rcases (show 0 ≤ x.1 from hx).eq_or_lt with h|h
    · obtain ⟨s,z⟩ := x
      change 0 = s at h
      subst s
      simp [b,Trace.comparison,Trace.linear,liftLine,hw.dx_zero hV]
    exact (Trace.pos hw hV hd h).le
  have hl (x : Pt) (hx : 0 < x.1) : V 0*d*x.1 ≤ (U x-a)*b x - lap b x := by
    have hu := Trace.upper hw hV (d := d) (hc _ hw le_rfl) hx
    have h1 := Trace.lower hw hV hd hb hs hx
    have h2 := mul_le_mul_of_nonneg_left hu ha.le
    change _ ≤ (2*(liftLine V-W) x-a)*Trace.comparison d W x - lap (Trace.comparison d W) x
    linarith only [h1,h2,mul_le_mul_of_nonneg_right ha' hx.le]
  let k := Real.sqrt (6*(2*B+1))
  have hk : k^2 = 6*(2*B+1) := Real.sq_sqrt (by positivity)
  obtain ⟨δ,hδ,hh⟩ := ripple_short k
  let M := (k^2+3*(2*B+1))/(V 0*d*δ)
  have hm : 0 < M := by unfold M; positivity
  have hm' : M*(V 0*d*δ) = k^2+3*(2*B+1) := div_mul_cancel₀ _ (by positivity)
  have hreg := (Trace.regular hw hV (t := none) trivial d).1
  have hsm : ContDiff ℝ 2 (M • b) := hreg.const_smul M
  refine ⟨⟨M • b + ripple k,a,1,ha,one_pos,hsm.add (ripple_reg k),fun x hx => ?_,?_⟩⟩
  · exact (ripple_le k x).1.trans (le_add_of_nonneg_left (mul_nonneg hm.le (hpos _ hx)))
  have he (x : Pt) (hx : 0 < x.1) :
      lap (M • b + ripple k) x ≤ (U x-a)*(M • b + ripple k) x := by
    rw [lap_add hsm.contDiffAt (ripple_reg _).contDiffAt,lap_smul,ripple_lap,
      Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hl _ hx) hm.le
    have h2 := mul_le_mul_of_nonneg_right (hU x)
      (zero_le_one.trans (ripple_le k x).1)
    have h3 := mul_le_mul_of_nonneg_left (ripple_le k x).2 (by positivity : 0 ≤ 2*B+1)
    rcases lt_or_ge x.1 δ with h|h
    · have h4 := mul_le_mul_of_nonneg_left (hh _ ⟨hx.le,h⟩) (sq_nonneg k)
      linarith only [h1,h2,h3,h4,hk,show 0 < M*(V 0*d*x.1) by positivity]
    have h4 : -1 ≤ Short.barrier 0 k x.1 := Real.neg_one_le_cos _
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg k)
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (mul_pos h0 hd).le) hm.le
    linarith only [h1,h2,h3,h5,h6,hm']
  intro x hx
  have hu : Continuous U := ((contDiff_line hV.smooth).continuous.sub hw.1.1.continuous).const_smul _
  have hg : ContDiff ℝ 2 (M • b + ripple k) := hsm.add (ripple_reg k)
  have hs' : closure (Ioi 0 ×ˢ (univ : Set ℝ)) ⊆
      {x | lap (M • b + ripple k) x ≤ (U x-a)*(M • b + ripple k) x} :=
    closure_minimal (fun x h => he x h.1) (isClosed_le (cont_lap hg)
      ((hu.sub continuous_const).mul hg.continuous))
  rw [closure_prod_eq,closure_Ioi,closure_univ] at hs'
  exact hs' ⟨hx,trivial⟩

end Tangential.Radial

