module
public import Proofs.Certificate.Block

/-! Dyadic extraction for packed certificates. For negative integers the
payload of negSucc is one less than the absolute value. Shifting *that*
payload preserves Euclidean division, including exact multiples. -/
@[expose] public section
namespace Tangential.Certificate.Dyadic

def down (v : Int) (k : Nat) : Int :=
  match v with
  | .ofNat a => .ofNat (a >>> k)
  | .negSucc a => .negSucc (a >>> k)

theorem down_eq (v : Int) (k : Nat) : down v k = v / Int.ofNat (2^k) := by
  cases v with
  | ofNat a => rw [down, Nat.shiftRight_eq_div_pow]; rfl
  | negSucc a =>
    rw [down, Nat.shiftRight_eq_div_pow]
    cases e : 2^k with
    | zero => exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) e)
    | succ d => rfl

def low (v : Int) (k : Nat) : Int :=
  match v with
  | .ofNat a => .ofNat (a &&& (2^k - 1))
  | .negSucc a => Int.subNatNat (2^k) ((a &&& (2^k - 1)) + 1)

theorem low_eq (v : Int) (k : Nat) : low v k = v % Int.ofNat (2^k) := by
  cases v <;> rw [low, Nat.and_two_pow_sub_one_eq_mod] <;> rfl

/-- The two floor operations perform the original rounding before
extracting the signed digit. No large denominator is constructed. -/
def read (b k : Nat) (v : Int) : Int :=
  let q := down (down (2*v) (b*k) + 1) 1
  let h := digits b 1 / 2
  low (q+h) b - h

theorem read_eq (b k : Nat) (v : Int) : read b k v = digit b k v := by
  have e := readBlock_eq b k 0 v
  rw [Nat.add_zero] at e
  rw [← e]
  unfold read readBlock
  simp only [down_eq, low_eq, digits, Nat.mul_one, Nat.mul_zero, Nat.pow_zero]
  rfl

def upper (x : Tape) (b s n m r : Nat) : Int :=
  read b (n+m) (x.code * pack b s m (moments r m)) + Int.ofNat x.budget * 10000

theorem upper_eq (x : Tape) (b s n m r : Nat) :
    upper x b s n m r = x.upper b s n m r := by
  rw [upper, read_eq]
  rfl

def test (x : Triple) (b s n m : Nat) (bound : Int) :=
  let q := n+n
  let r := m+m
  let c := upper (x.a.mul x.a) b s q r 0 + upper x.xy b s q r 1 +
    upper x.xz b s q r 2 + upper x.yz b s q r 3 + upper (x.c.mul x.c) b s q r 4
  x.valid b s m && decide (c ≤ bound)

theorem test_eq (x : Triple) (b s n m : Nat) (bound : Int) :
    test x b s n m bound = x.check b s n m bound := by
  simp only [test, upper_eq, Triple.check, Triple.cost]
  rfl

theorem grid_eq (g : Grid) (x : Triple) (B : Int) :
    test x Grid.bits g.stride (g.offset+g.offset) (g.m+g.m) B = g.test x B :=
  test_eq _ _ _ _ _ _

theorem panel_eq (v : Panel) (i : Nat) (B : Int) :
    test (v.trial i) Grid.bits v.grid.stride (v.grid.offset+v.grid.offset)
      (v.grid.m+v.grid.m) (B*(D^2)^2*10^7) = v.check i B :=
  grid_eq _ _ _

theorem blocks_eq (v : Panel) (i : Nat) (B : Int) :
    test (v.trial i) Grid.bits v.grid.stride (v.grid.offset+v.grid.offset)
      (v.grid.m+v.grid.m) (B*(D^2)^2*10^7) = v.blocks i B := by
  rw [panel_eq, Panel.blocks, Triple.blocks_eq]
  rfl

end Tangential.Certificate.Dyadic
