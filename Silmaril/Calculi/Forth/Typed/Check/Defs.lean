module

public import Silmaril.Calculi.Forth.Typed.Framing

/-! # Proof-producing, forward stack checking -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T : Type} {S : Spec A P T}

/-- Match one prefix exactly and keep the remaining tail. -/
def instantiate? [DecidableEq T] {R : Effect T → Prop} (e : Effect T) (h : R e)
    (i : Shape T) : Option (Σ o, Profile R i o) :=
  let u := i.drop e.input.length
  if hi : i = e.input ++ u then some ⟨e.output ++ u, e, h, u, hi, rfl⟩ else none

/-- The checker chooses at most one primitive profile. It need not
search all possible typings of an overloaded instruction. -/
structure Checker (S : Spec A P T) where
  flag : DecidablePred S.flag
  prim (p : P) (i : Shape T) : Option (Σ o, PrimType S p i o)

abbrev Declarations (N T : Type) := List (N × Effect T)

def signatures [DecidableEq N] (decls : Declarations N T) : Signatures N T :=
  fun n => lookup n decls

namespace Checker

/-- Two clients of the same instruction traversal. Calls are either
signature instantiations or expansions of dictionary bodies. -/
structure Builder (S : Spec A P T) (F : N → Shape T → Shape T → Type)
    (B : Code A N P → Shape T → Shape T → Type) where
  nil {i} : B [] i i
  lit {ws i o} (a : A) : B ws (S.lit a :: i) o → B (.lit a :: ws) i o
  prim {ws p i j o} : PrimType S p i j → B ws j o → B (.prim p :: ws) i o
  call {ws n i j o} : F n i j → B ws j o → B (.call n :: ws) i o
  branch {ws l r t i j o} : S.flag t → F l i j → F r i j → B ws j o → B (.branch l r :: ws) (t :: i) o

variable [DecidableEq T] (c : Checker S)

def walk {F : N → Shape T → Shape T → Type} {B : Code A N P → Shape T → Shape T → Type}
    (b : Builder S F B) (call : ∀ n i, Option (Σ o, F n i o)) :
    (ws : Code A N P) → (i : Shape T) → Option (Σ o, B ws i o)
  | [], i => some ⟨i, b.nil⟩
  | .lit a :: ws, i => do
    let ⟨o, rest⟩ ← walk b call ws (S.lit a :: i)
    return ⟨o, b.lit a rest⟩
  | .prim p :: ws, i => do
    let ⟨j, first⟩ ← c.prim p i
    let ⟨o, rest⟩ ← walk b call ws j
    return ⟨o, b.prim first rest⟩
  | .call n :: ws, i => do
    let ⟨j, first⟩ ← call n i
    let ⟨o, rest⟩ ← walk b call ws j
    return ⟨o, b.call first rest⟩
  | .branch .. :: _, [] => none
  | .branch l r :: ws, t :: i =>
    letI := c.flag t
    if ok : S.flag t then do
      let ⟨j, yes⟩ ← call l i
      let ⟨k, no⟩ ← call r i
      if same : k = j then
        let ⟨o, rest⟩ ← walk b call ws j
        return ⟨o, b.branch ok yes (same ▸ no) rest⟩
      else none
    else none

def signed (sig : Signatures N T) : Builder S (CallType sig) (HasType S sig) where
  nil := .nil
  lit a := .cons (.lit a)
  prim h := .cons (.prim h)
  call h := .cons (.call h)
  branch h l r := .cons (.branch h l r)

def declared? (sig : Signatures N T) (n : N) (i : Shape T) : Option (Σ o, CallType sig n i o) :=
  match h : sig n with
  | none => none
  | some e => instantiate? e h i

def check (sig : Signatures N T) (ws : Code A N P) (i : Shape T) :
    Option (Σ o, HasType S sig ws i o) :=
  c.walk (signed sig) (declared? sig) ws i

def checkDecl (sig : Signatures N T) (d : Dictionary A N P) (decl : N × Effect T) : Bool :=
  match d decl.1 with
  | none => false
  | some ws => decide ((c.check sig ws decl.2.input).map Sigma.fst = some decl.2.output)

/-- Each supplied declaration is checked against the whole table.
Duplicate names are refused. Unused, undeclared dictionary entries
do not participate in recursive checking. -/
def validate [DecidableEq N] (d : Dictionary A N P) (decls : Declarations N T) : Bool :=
  decide (decls.map Prod.fst).Nodup && decls.all (c.checkDecl (signatures decls) d)

def expanded (d : Dictionary A N P) :
    Builder S (fun n => Finite S d [.call n]) (Finite S d) where
  nil := .skip
  lit a := .cons (.lit a)
  prim h := .cons (.prim h)
  call h := .cons h
  branch h l r := .cons (.branch h l r)

/-- The limit bounds nested dictionary lookups, including branch arms.
Program length and execution time do not count against this limit. -/
def expand (d : Dictionary A N P) :
    Nat → (ws : Code A N P) → (i : Shape T) → Option (Σ o, Finite S d ws i o)
  | 0 => c.walk (expanded d) (fun _ _ => none)
  | depth + 1 => c.walk (expanded d) fun n i =>
    match h : d n with
    | none => none
    | some ws => (expand d depth ws i).map fun p => ⟨p.1, .call h p.2⟩

end Checker
end Silmaril.Calculi.Forth.Typed
