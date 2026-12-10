module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded

open Core CoreAdapter

/-- Active expansions, innermost first. The pin uses one name-indexed
table. Here a symbol is identified by its Core key, so correspondence to
the OCaml comparator requires consistent symbol descriptions per key. -/
abbrev Key := (Digest × Nat) ⊕ ImplementationConstant

def key : Core.Name Sym → Key
  | .sym s => .inl s.key
  | .impl i => .inr i

abbrev Stack := List Key

/-- bmc_globals.ml:89–90, at the capture's bmc_max_depth setting. -/
def pinned : Nat := 3

inductive Site where
  | run (label : Sym)
  | call (name : Core.Name Sym)

def Site.name : Site → Key
  | .run s => key (.sym s)
  | .call f => key f

def Site.limit (d : Nat) : Site → Nat
  | .run _ => d
  | .call _ => max d 10

/-- Test the old count before descending. Siblings keep the parent stack.
A cutoff rejects this no-error fragment instead of interpreting PEerror. -/
def enter (d : Nat) (s : Stack) (atSite : Site) : Option Stack :=
  if s.count atSite.name < atSite.limit d then some (atSite.name :: s) else none

/-- No effect transfer or save anywhere in the subtree, including under
bound, unsequenced operands and inactive alternatives. Cases here have
the reader's two branches. Pure calls are checked separately. -/
def plain : Nat → Body → Bool
  | 0, _ => false
  | n+1, .mk _ e => match e with
    | .pure _ | .action _ => true
    | .bound x => plain n x
    | .sseq _ x y | .wseq _ x y | .if_ _ x y => plain n x && plain n y
    | .case_ _ arms => match arms with
      | [(_,x),(_,y)] => plain n x && plain n y
      | _ => false
    | .nd xs | .unseq xs => xs.all (plain n)
    | _ => false

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded
