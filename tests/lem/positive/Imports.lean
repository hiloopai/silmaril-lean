module

public import Silmaril.Logic.Lem.Library.Whole.Supplied
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Read
public import Silmaril.Logic.Lem.Recursion.Clauses.Source
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Adapter

/-! # Reading imports under optional test policies -/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.Positive

open Elaboration Recursion
open Reconstruction.Whole (Bundle)
open Unfold.Written.Local (Selector)
variable {t : Surface.Target} {p : Lem.Standard.Prepared t} {r q : Elaboration.Rules}

/-- Retain the supplied operation and its inclusion in the actual policy.
At a recursive site the selector must rule out competing installations. -/
structure Imports (p : Lem.Standard.Prepared t) (r : Elaboration.Rules) where
  base : Elaboration.Rules
  supply : Library.Whole.Supplied p base
  into : Component base r p.types
  pick : Selector r

namespace Imports

def ofSupply (a : Library.Whole.Supplied p r) : Imports p r :=
  ⟨r, a, .refl _, .global a.governs⟩

def lift (a : Imports p r) (inc : Component r q p.types) (pick : Selector q) : Imports p q :=
  ⟨a.base, a.supply, a.into.trans inc, pick⟩

def bundle (a : Imports p r) : Bundle (some r) p.types :=
  a.supply.withOrderedOver a.into (Unfold.Written.Local.bundle a.pick p.types)

/-- The binary fold has two alternatives, matching a unary leaf
followed by a binary node. -/
def binaryShape : Surface.DeclNode → Bool
  | .value (.recursive _ [⟨.function _ [_], _, ⟨_, .cases (some _)
      [(⟨_, .app _ [_]⟩, _), (⟨_, .app _ [_,_]⟩, _)]⟩⟩]) => true
  | _ => false

private theorem alternatives {ns a d c} (h : Nominal.Binary.Site t ns a d c) : binaryShape d := by
  cases h; rfl

theorem binary_shape {g w s d pub v} (h : Nominal.Binary.Installs g t w s d pub v) :
    binaryShape d.val := by
  cases h with
  | mk _ _ _ x _ _ _ _ _ _ _ => exact alternatives x.site

def binary (g : Datatype.Adapter.Prepared) (t : Surface.Target) : Selector (Nominal.Binary.rules g t) :=
  fun _ _ _ ts bs _ _ =>
    if h : binaryShape (.value (.recursive ts bs)) then none
    else some ⟨fun x => (h (binary_shape x)).elim, fun _ no => no.elim⟩

/-- Every member of an unsigned clause group has a fresh name.
A preceding signature for even one member excludes this rule. -/
def unsigned (s : Scope) : Surface.DeclNode → Bool
  | .value (.recursive _ bs) => bs.all (fun b => s.available (Source.name b))
  | _ => false

theorem clauses_unsigned {w s d pub v cs} (h : Clauses.Step t w s d pub v cs) :
    unsigned s d := by
  cases h with
  | single _ _ _ a _ => simp [unsigned, a.1]
  | group m _ _ _ a b _ _ _ _ =>
    unfold unsigned Clauses.Rows.bindings Clauses.Position.arrange
    cases m.position <;> cases m.consFirst <;> simp [m.same, a.1, b.1]

def clauses (t : Surface.Target) : Selector (Clauses.rules t) :=
  fun _ s _ ts bs _ _ =>
    let d := Surface.DeclNode.value (.recursive ts bs)
    if h : Clauses.eligible d ∧ unsigned s d then none
    else some ⟨False.elim, fun _ x => (h ⟨x.2, clauses_unsigned x.1⟩).elim⟩

open Source.Written (decl)

theorem binary_declines {g w s span ts bs pub v}
    (h : Nominal.Binary.Installs g t w s (decl span ts bs) pub v) :
    binary g t w s span ts bs pub v = none := by
  have yes : binaryShape (.value (.recursive ts bs)) := binary_shape h
  simp [binary, yes]

theorem clauses_declines {w s span ts bs pub v cs}
    (h : (Clauses.rules t).declarationStep w s (decl span ts bs) pub v cs) :
    clauses t w s span ts bs pub v = none := by
  have yes : Clauses.eligible (.value (.recursive ts bs)) ∧ unsigned s (.value (.recursive ts bs)) :=
    ⟨h.2, clauses_unsigned h.1⟩
  simp [clauses, yes]

end Imports
end Silmaril.Logic.Lem.Tests.Positive
