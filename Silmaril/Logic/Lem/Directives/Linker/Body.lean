module

public import Silmaril.Logic.Lem.Directives.Linker.Use

/-! # Declaration-site checking of curried templates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker
open Core Elaboration

variable {w : World} {ns : Namespace}

abbrev Bodies (w : World) (ns : Namespace) := (ps : List String) → Recur w ns ps

/-- Always check the source with the enclosing policy, even if an ordinary
reference was used for type inference. -/
def checkAt (go : Bodies w ns) (sig : Signature) (e : Surface.Expr) :
    Check (Checked w ns sig.params [] Fin.elim0 e.val sig.result) := do
  requireType e.span sig.result (← go sig.params [] Fin.elim0 e (some sig.result))

structure CheckedBody (w : World) (ns : Namespace) (e : Surface.Expr) (spec : Option Signature) where
  sig : Signature
  checked : Checked w ns sig.params [] Fin.elim0 e.val sig.result
  agrees : spec = none ∨ spec = some sig

def checkFresh (go : Bodies w ns) (e : Surface.Expr) :
    (spec : Option Signature) → Check (CheckedBody w ns e spec)
  | some sig => do return ⟨sig, ← checkAt go sig e, .inr rfl⟩
  | none => do
    if let some u := hintExpr w ns [] e then
      let g ← generalizeResolved e.span u
      return ⟨g.sig, ← checkAt go g.sig e, .inl rfl⟩
    let ⟨a, t⟩ ← go [] [] Fin.elim0 e none
    return ⟨⟨[], a⟩, t, .inl rfl⟩

/-- An alternative proof procedure may establish equations beyond beta
conversion. A successful answer supplies the entire polymorphic equation
for the actual body and canonical symbol in the designated model. -/
abbrev VerifierAt (w : World) :=
  (k : Key) → (sig : Signature) → (c : w.frag.Const sig.scheme) →
  w.lookup k = some ⟨sig.scheme, c⟩ → (b : Body w.frag sig.scheme) →
  Option (PLift (@Term.value _ w.types _ _ w.runtime b = w.runtime _ c))

abbrev Verifier := (w : World) → VerifierAt w

structure Verified (w : World) (ns : Namespace) (k : Key) (e : Surface.Expr) where
  sig : Signature
  checked : Checked w ns sig.params [] Fin.elim0 e.val sig.result
  symbol : w.frag.Const sig.scheme
  lookup : w.lookup k = some ⟨sig.scheme, symbol⟩
  eqn : @Term.value _ w.types _ _ w.runtime checked.term = w.runtime _ symbol

/-- Reuse the linked scheme exactly, including unused parameters. Synthetic
parameter names cannot bind type variables written in a replacement. -/
def checkReplacementAt (verify : VerifierAt w) (go : Bodies w ns) (k : Key)
    (count : Nat) (e : Surface.Expr) : Check (Verified w ns k e) :=
  match found : w.lookup k with
  | none => reject e.span "representation requires a preceding definition"
  | some ⟨s, c⟩ => do
    unless count ≤ arity s.body do reject e.span "too many representation formals"
    let ⟨sig, hs⟩ := asSignature (inferredNames s.arity) s (by simp [inferredNames])
    let sym := hs.symm ▸ c
    have id : w.lookup k = some ⟨sig.scheme, sym⟩ := by cases hs; exact found
    let rhs ← checkAt go sig e
    let some ⟨eq⟩ := verify k sig sym id rhs.term
      | reject e.span "no checked equation for target representation"
    return ⟨sig, rhs, sym, id, eq⟩

def checkReplacement (verify : Verifier) (go : Bodies w ns) (k : Key)
    (count : Nat) (e : Surface.Expr) : Check (Verified w ns k e) :=
  checkReplacementAt (verify w) go k count e

end Silmaril.Logic.Lem.Directives.Linker
