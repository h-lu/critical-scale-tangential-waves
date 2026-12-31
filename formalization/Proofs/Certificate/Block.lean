module
public import Proofs.Certificate.Bounds

/-! Two divisions read the central digit without allocating the
single power whose exponent is the sum of the two shifts. -/
@[expose] public section
namespace Tangential.Certificate

def readBlock (b n t : Nat) (v : Int) :=
  let B := digits b 1
  let K := digits b t
  let q := (2*v / digits b n + K) / (2*K)
  (q+B/2)%B-B/2

theorem readBlock_eq (b n t : Nat) (v : Int) : readBlock b n t v = digit b (n+t) v := by
  have hp : 0 < digits b n := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  have he : digits b (n+t) = digits b n * digits b t := by
    unfold digits
    rw [Nat.mul_add,Nat.pow_add]
    rfl
  unfold readBlock digit
  dsimp only
  rw [he,← Int.add_mul_ediv_left (2*v) (digits b t) (Int.ne_of_gt hp),
    Int.ediv_ediv_of_nonneg (Int.le_of_lt hp),Int.mul_left_comm (digits b n) 2]

def Tape.block (x : Tape) (b s n m r : Nat) : Int :=
  readBlock b n (n+m) (x.code * pack b s m (moments r m)) + Int.ofNat x.budget*10000

theorem Tape.block_eq (x : Tape) (b s n m r : Nat) :
    x.block b s n m r = x.upper b s (n+n) m r := by
  unfold block upper central
  rw [readBlock_eq,Nat.add_assoc]

def Triple.blocks (x : Triple) (b s n m : Nat) (B : Int) :=
  let r := m+m
  let c := (x.a.mul x.a).block b s n r 0 + x.xy.block b s n r 1 +
    x.xz.block b s n r 2 + x.yz.block b s n r 3 + (x.c.mul x.c).block b s n r 4
  x.valid b s m && decide (c ≤ B)

theorem Triple.blocks_eq (x : Triple) (b s n m : Nat) (B : Int) :
    x.blocks b s n m B = x.check b s n m B := by
  unfold blocks check cost
  simp only [Tape.block_eq]

def Panel.blocks (v : Panel) (i : Nat) (B : Int) :=
  (v.trial i).blocks Grid.bits v.grid.stride (v.grid.offset+v.grid.offset) (v.grid.m+v.grid.m)
    (B*(D^2)^2*10^7)

theorem Panel.blocks_ok {v : Panel} {i : Nat} {B : Int} (h : v.blocks i B = true) :
    v.check i B = true := by
  unfold blocks at h
  rw [Triple.blocks_eq] at h
  exact h

end Tangential.Certificate
