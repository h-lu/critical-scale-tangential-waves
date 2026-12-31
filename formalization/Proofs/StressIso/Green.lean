module
public import Proofs.StressIso.Weak

/-! Integration by parts for the three weak jets in the frozen graph domain. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

abbrev Ang := some tau
variable {c : Cells} {v w : GraphJet} {f g : Field} {k : ℝ}

def First (j : Jet) := WeakJet univ j ∧ PeriodJet tau j ∧ SquareJet (slab tau) j
variable {i j : Jet}

lemma First.form (hj : First j) :
    FormPartial Ang (1,0) j.1 j.2.1 ∧ FormPartial Ang (0,1) j.1 j.2.2 := by
  obtain ⟨hx,hy⟩ := weak_jet_iff.mp hj.1
  obtain ⟨hp,hq,hr⟩ := hj.2.1
  obtain ⟨hu,hv,hw⟩ := hj.2.2
  exact ⟨⟨hx,⟨tau_pos,hp⟩,⟨tau_pos,hq⟩,hu,hv⟩,⟨hy,⟨tau_pos,hp⟩,⟨tau_pos,hr⟩,hu,hw⟩⟩

lemma First.ibp (hj : First j) (hf : Core tau f) :
    pair Ang j.2.1 f = -pair Ang j.1 (dx f) ∧ pair Ang j.2.2 f = -pair Ang j.1 (dy f) := by
  obtain ⟨hx,hy⟩ := hj.form
  obtain ⟨hs,ht⟩ := (hf.form tau_pos).pair
  have ex := (hx.mul hs).x_zero
  have ey := (hy.mul ht).y_zero
  rw [integral_add' (hx.derL2.integrable_mul hs.valL2)
    (hx.valL2.integrable_mul hs.derL2)] at ex
  rw [integral_add' (hy.derL2.integrable_mul ht.valL2)
    (hy.valL2.integrable_mul ht.derL2)] at ey
  exact ⟨eq_neg_of_add_eq_zero_left ex,eq_neg_of_add_eq_zero_left ey⟩

lemma first (hv : GraphDomain v) : First v.1 := hv.1 _ (by simp)
lemma second_s (hv : GraphDomain v) : First (secondS v) := hv.1 _ (by simp)
lemma second_z (hv : GraphDomain v) : First (secondZ v) := hv.1 _ (by simp)

lemma green (hc : c.Lines) (hv : GraphDomain v) (hf : Core tau f) (k : ℝ) :
    pair Ang (graphOp c.upper k v) f = pair Ang v.1.1 (graphOp c.upper k (graphJet f)) := by
  have ex : pair Ang v.2.1 f = pair Ang v.1.1 (dx (dx f)) := by
    exact ((second_s hv).ibp hf).1.trans (by
      change -pair Ang v.1.2.1 (dx f) = _
      rw [((first hv).ibp hf.first).1,neg_neg])
  have ey : pair Ang v.2.2.2 f = pair Ang v.1.1 (dy (dy f)) := by
    exact ((second_z hv).ibp hf).2.trans (by
      change -pair Ang v.1.2.2 (dy f) = _
      rw [((first hv).ibp hf.second).2,neg_neg])
  have ep : pair Ang (liftLine c.upper*v.1.1) f = pair Ang (liftLine c.upper*f) v.1.1 :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only [Pi.mul_apply]; ring)
  obtain ⟨M,hM⟩ := hc.isUpper.matched.2.2
  have hl {u : GraphJet} (hu : GraphDomain u) {g : Field} (hg : L2Cell Ang g) :
      pair Ang (graphOp c.upper k u) g = 2 * pair Ang (liftLine c.upper*u.1.1) g -
        (pair Ang u.2.1 g + k^2 * pair Ang u.2.2.2 g) := by
    have ha := (hu.potential hc.isUpper hM).1
    have hb := hu.squares.2.2.2.1
    have hd := hu.squares.2.2.2.2.2.1.const_smul (k^2)
    rw [graphOp,pair_sub (ha.const_smul _) (hb.add hd) hg,pair_add hb hd hg,pair_smul,pair_smul]
  rw [hl hv hf.l2,pair_comm _ v.1.1,hl hf.domain hv.squares.1,ex,ey,ep,
    pair_comm _ v.1.1,pair_comm _ v.1.1]
  rfl

lemma eq_of_pair (b : Frame c tau) (hf : L2Cell Ang f) (hg : L2Cell Ang g)
    (he : ∀ u, Core tau u → pair Ang f u = pair Ang g u) :
    f =ᵐ[volume.restrict (slab tau)] g := by
  have hh : hf.toLp f = hg.toLp g := by
    apply b.ext_inner
    intro u
    rw [pair_of_ae hf.coeFn_toLp (b.input_ae _),pair_of_ae hg.coeFn_toLp (b.input_ae _)]
    exact he _ (u.good.operator b.lines.isUpper)
  have eh := hf.coeFn_toLp.symm
  rw [hh] at eh
  exact eh.trans hg.coeFn_toLp

lemma First.ext (b : Frame c tau) (hi : First i) (hj : First j)
    (h : i.1 =ᵐ[volume.restrict (slab tau)] j.1) :
    i.2.1 =ᵐ[volume.restrict (slab tau)] j.2.1 ∧
    i.2.2 =ᵐ[volume.restrict (slab tau)] j.2.2 := by
  have hh (g : Field) : pair Ang i.1 g = pair Ang j.1 g :=
    integral_congr_ae (h.mono fun p hp => congrArg (· * g p) hp)
  exact ⟨eq_of_pair b hi.2.2.2.1 hj.2.2.2.1 (fun _ hu => by
    rw [(hi.ibp hu).1,(hj.ibp hu).1,hh]),eq_of_pair b hi.2.2.2.2 hj.2.2.2.2 (fun _ hu => by
    rw [(hi.ibp hu).2,(hj.ibp hu).2,hh])⟩

lemma norm_congr (hc : c.Lines) (hv : GraphDomain v) (hw : GraphDomain w)
    (h : v.1.1 =ᵐ[volume.restrict (slab tau)] w.1.1) : graphNorm v = graphNorm w := by
  obtain ⟨b⟩ := frame hc tau_pos
  obtain ⟨hx,hy⟩ := First.ext b (first hv) (first hw) h
  obtain ⟨hs,ht⟩ := First.ext b (second_s hv) (second_s hw) hx
  have hu := (First.ext b (second_z hv) (second_z hw) hy).2
  have he {a d : Field} (ha : a =ᵐ[volume.restrict (slab tau)] d) :
      l2Norm (slab tau) a = l2Norm (slab tau) d :=
    congrArg Real.sqrt (integral_congr_ae (ha.mono fun _ h' => congrArg (· ^ 2) h'))
  have hz : (fun p => p.1*v.1.1 p) =ᵐ[volume.restrict (slab tau)] (fun p => p.1*w.1.1 p) :=
    h.mono fun p hp => congrArg (p.1 * ·) hp
  simp only [secondS,secondZ] at hs ht hu
  rw [graphNorm,graphNorm,he h,he hx,he hy,he hs,he ht,he hu,he hz]

end Tangential.StressGraph
