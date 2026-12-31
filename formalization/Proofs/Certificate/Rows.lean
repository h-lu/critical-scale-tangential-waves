module
public import Proofs.Certificate.Words

/-! Each natural in a table encodes one row, starting at normal index
zero. All inputs are just integers. The same decoder is used in the
actual functions and the finite checks. The two signs are counted
separately, including at zero. -/
@[expose] public section
namespace Tangential.Certificate

abbrev Table := List Nat
def entry (u : Nat) : Int := Int.ofNat (u % (2^68)) - Int.ofNat (2^67)
def rest (u : Nat) : Nat := u / (2^68)

def row (f : Nat → Int) (i : Nat) : Nat → Nat → Series
  | 0, _ => []
  | m+1, u =>
    let v := f i * entry u
    ⟨i,0,v⟩ :: ⟨-Int.ofNat i,0,v⟩ :: row f (i+1) m (rest u)

def liftRow (j : Int) (x : Series) : Series := x.map fun a => {a with j := j}
def rows (m : Nat) (f : Nat → Nat → Int) (j : Nat) : Table → Series
  | [] => []
  | u :: l =>
    let a := row (f j) 0 m u
    liftRow j a ++ liftRow (-Int.ofNat j) a ++ rows m f (j+1) l

def rowCode (b m : Nat) (f : Nat → Int) (i : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | r+1, u =>
    f i * entry u * (digits b (m+i) + digits b (m-i)) +
      rowCode b m f (i+1) r (rest u)

def tableCode (b s m n : Nat) (f : Nat → Nat → Int) (j : Nat) : Table → Int
  | [] => 0
  | u :: l =>
    rowCode b m (f j) 0 m u *
      (digits b (s*(n+j)) + digits b (s*(n-j))) + tableCode b s m n f (j+1) l

def rowWeight (f : Nat → Int) (i : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, u => (f i * entry u).natAbs + rowWeight f (i+1) r (rest u)

def tableWeight (m : Nat) (f : Nat → Nat → Int) (j : Nat) : Table → Nat
  | [] => 0
  | u :: l => 4 * rowWeight (f j) 0 m u + tableWeight m f (j+1) l

def unit (_ _ : Nat) : Int := 1
def normal (_ i : Nat) : Int := Int.ofNat (i*i)
def angle (j _ : Nat) : Int := Int.ofNat (j*j)

end Tangential.Certificate
