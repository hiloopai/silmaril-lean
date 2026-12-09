module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity

open Silmaril.Logic.Smt
open Decision (app bv lv wireName isSpec tested condition)

def ff : SE := .atom "false"
def tt : SE := .atom "true"
def disj (a b : SE) : SE := app "or" [a,b]

/-- The unsimplified drop-continuation leaves and grouping are part of the
profile. In particular the empty `or` and binary `or false false` stay distinct. -/
def prefixDrop : SE := disj (disj (disj (disj (disj ff ff) ff) ff) ff) ff

def caseDrop : SE :=
  let datum := lv tested
  let specified := isSpec datum
  let unspecified := app "is" [.atom (wireName "unspecified_Int"), datum]
  disj (conj (conj (neg (app "or" [])) specified) ff)
    (conj (conj (neg (app "or" [specified])) unspecified)
      (disj (conj (bv "seq_0!140") ff) (conj (bv "seq_1!141") ff)))

def armDrop (p : SE) : SE :=
  let drop := disj (disj (disj ff ff) (disj ff ff)) ff
  disj (conj p drop) (conj (neg p) drop)

def armScope : Scope := ⟨neg prefixDrop, neg caseDrop, conj (neg (disj ff ff)) tt⟩

def expectedGuard (p : SE) : Branch.Row → SE
  | .initial => tt
  | .prefix => conj (neg ff) (conj (neg ff) tt)
  | .guard => conj (neg ff) tt
  | .yes => armScope.wrap p
  | .no => armScope.wrap (neg p)
  | .result => conj (neg (disj prefixDrop (disj caseDrop (armDrop p))))
      (conj (neg ff) tt)

/-- The row role selects a *typed* action ID. Upstream IDs are looked up by
provenance, not inferred from list order or the captured guard's form. -/
def typedId (s : Branch.Shape) : Branch.Row → Nat
  | .initial => s.global.aid .create
  | .prefix => s.global.aid .store
  | .guard => s.body.guard.id
  | .yes => s.body.yes.id
  | .no => s.body.no.id
  | .result => s.body.result.id

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

/-- Check the actual raw guard tree at each mapped row, not a simplified
formula or a display graph. -/
def Matches (k : Skeleton.Certificate c o first u es) (g : Capture) : Prop :=
  ∀ i : Fin Branch.Rows, rowGuard u k.bindings (typedId k.shape (Branch.Row.ofIndex i)) =
    some (expectedGuard g.positive (Branch.Row.ofIndex i))

instance (k : Skeleton.Certificate c o first u es) (g : Capture) : Decidable (Matches k g) :=
  inferInstanceAs (Decidable (∀ i : Fin Branch.Rows,
    rowGuard u k.bindings (typedId k.shape (Branch.Row.ofIndex i)) =
      some (expectedGuard g.positive (Branch.Row.ofIndex i))))

/-- Retain absence or evaluation failure as `none`, never silently inactive. -/
def observed (k : Skeleton.Certificate c o first u es) (v : Valuation) (i : Fin Branch.Rows) :
    Option Value :=
  (rowGuard u k.bindings (typedId k.shape (Branch.Row.ofIndex i))).bind (observe v)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity
