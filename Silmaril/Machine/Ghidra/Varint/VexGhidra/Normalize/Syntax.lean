module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Defs

/-! Single-context, instruction-aligned common-end CFG normalization.
See the adjacent README for the upstream projection and certification boundary. -/

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize
open Vex
open Codec (Layout State)
open Vex.Raw (Block Stmt)

-- Nested expression lists need a mutually recursive equality decision.
mutual
def exprEq (x y : Raw.Expr) : Decidable (x = y) := by
  cases x <;> cases y
  all_goals first | (apply isFalse; intro h; cases h <;> done) | skip
  case const.const => exact decidable_of_iff _ (iff_of_eq (Raw.Expr.const.injEq _ _ _ _)).symm
  case get.get => exact decidable_of_iff _ (iff_of_eq (Raw.Expr.get.injEq _ _ _ _)).symm
  case tmp.tmp => exact decidable_of_iff _ (iff_of_eq (Raw.Expr.tmp.injEq _ _)).symm
  case opaque.opaque => exact decidable_of_iff _ (iff_of_eq (Raw.Expr.opaque.injEq _ _ _ _)).symm
  case op.op a b c d =>
    letI := exprsEq b d
    exact decidable_of_iff _ (iff_of_eq (Raw.Expr.op.injEq _ _ _ _)).symm
  case load.load a b c d e f =>
    letI := exprEq c f
    exact decidable_of_iff _ (iff_of_eq (Raw.Expr.load.injEq _ _ _ _ _ _)).symm
  case ite.ite a b c d e f =>
    letI := exprEq a d
    letI := exprEq b e
    letI := exprEq c f
    exact decidable_of_iff _ (iff_of_eq (Raw.Expr.ite.injEq _ _ _ _ _ _)).symm
  case ccall.ccall a b c d e f =>
    letI := exprsEq c f
    exact decidable_of_iff _ (iff_of_eq (Raw.Expr.ccall.injEq _ _ _ _ _ _)).symm

def exprsEq (x y : List Raw.Expr) : Decidable (x = y) := by
  cases x <;> cases y
  all_goals first | exact isTrue rfl | (apply isFalse; intro h; cases h <;> done) | skip
  case cons.cons a b c d =>
    letI := exprEq a c
    letI := exprsEq b d
    exact decidable_of_iff _ (iff_of_eq (List.cons.injEq _ _ _ _)).symm
end
local instance : DecidableEq Raw.Expr := exprEq
deriving instance DecidableEq for Raw.Stmt, Raw.Block

/-- No temporary bindings or control transfers before the boundary. -/
def straight : Stmt → Bool
  | .mark .. => true
  | .put off _ => off != offRIP
  | _ => false

def sync (a : Nat) : Stmt := .put offRIP (.const 64 a)

def boring (pc : Nat) (tys : List Nat) (body : List Stmt) (target : Nat) : Block :=
  { address := pc, types := tys, statements := body, next := .const 64 target }

def target (b : Block) : Nat :=
  match b.next with
  | .const _ a => a
  | _ => 0

def splitOK (b p t : Block) : Bool :=
  let xs := p.statements.dropLast
  let a := target p
  let z := target t
  xs.all straight && decide (a < bitMod 64 ∧ z < bitMod 64 ∧
    p = boring b.address t.types (xs ++ [sync a]) a ∧
    t = boring a t.types t.statements z ∧
    b = boring b.address t.types (xs ++ sync a :: t.statements) z)

def lookup (bs : List Block) (pc : Nat) := bs.find? (·.address == pc)

def checkAt (src dst : List Block) (pc : Nat) : Bool :=
  match lookup src pc, lookup dst pc with
  | some b, some p =>
    decide (b = p) || (lookup dst (target p)).any (splitOK b p)
  | none, none => true
  | _, _ => false

def checkRound (src dst : List Block) : Bool :=
  (src ++ dst).all fun b => checkAt src dst b.address

def checkRounds : Nat → List Block → Bool
  | 0, _ => true
  | n+1, bs => checkRound bs (round bs) && checkRounds n (round bs)
