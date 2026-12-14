module

public import Silmaril.Calculi.Forth.Typed.State

/-! # A heterogeneous Forth with a finite choice and an unbounded call -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Examples

inductive Kind where
  | flag | num
  deriving DecidableEq

abbrev Cell := Bool ⊕ Int

def sort : Cell → Kind
  | .inl _ => .flag
  | .inr _ => .num

/-- One primitive duplicates the top cell at either sort. -/
def spec : Spec Cell Unit Kind where
  cell t a := sort a = t
  lit := sort
  literal _ := rfl
  flag := (· = .flag)
  prim _ e := ∃ t, e = ⟨[t], [t, t]⟩

inductive Name where
  | yes | no | loop

def machine : Machine Cell Name Unit where
  dict
    | .yes => some [.lit (.inr 7)]
    | .no => some [.lit (.inr 9)]
    | .loop => some [.call .loop]
  applyPrim _ := StackOp.dup.apply
  test := Sum.elim id (fun _ => false)

def sig : Signatures Name Kind
  | .yes | .no => some ⟨[], [.num]⟩
  | .loop => some ⟨[], []⟩

def loop : HasType spec sig [.call .loop] [] [] :=
  .cons (.call ⟨⟨[], []⟩, rfl, [], rfl, rfl⟩) .nil

def choose : Finite spec machine.dict [.branch .yes .no, .prim ()] [.flag] [.num, .num] :=
  .cons (j := [.num])
    (.branch rfl (.call rfl (.lit (.inr 7 : Cell))) (.call rfl (.lit (.inr 9 : Cell))))
    (.prim ⟨⟨[.num], [.num, .num]⟩, ⟨.num, rfl⟩, [], rfl, rfl⟩)

def argument (b : Bool) : Stack spec [.flag] := ⟨[.inl b], .cons rfl .nil⟩

end Silmaril.Calculi.Forth.Typed.Examples
