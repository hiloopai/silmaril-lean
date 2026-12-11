module

public import Silmaril.Logic.Lem.Numeric.Adapter.Check
public import Silmaril.Logic.Lem.Numeric.Vector.Symbols
public import Silmaril.Logic.Lem.Numeric.Adapter.Call
public import Silmaril.Logic.Lem.Numeric.Adapter.Declaration
public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # The numeric component of the standard Lem file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration
open Core (TypeModel)

def rules (target : Surface.Target) (T : TypeModel) : Rules where
  target := target
  builtins := vectorHead :: scalarTypes
  typeBindings := [("vector", Source.vectorProfile.nominal [] "vector")]
  basis := Basis.onWith (Vector.model T) Vector.symbolEq
  step w _ ps ls Γ e a t cs := vectorStep T w ps ls Γ e a t cs
  expression w ns ps ls Γ e _ term := Call w ns ps ls Γ e term
  declaration w s d p v := Declaration target T w s d.val p v

variable {target : Surface.Target} {T : TypeModel} {w : World} {r : Rules}

/-- The same inclusion can supply the vector view to the pattern resolver. -/
def operations (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T) : Operations T w r where
  policy := hr
  types := hd
  vec := includeThrough (i.includes hr hd) (Basis.onSelf (Vector.model T))
  permits := i.rules.2.2.2 w.frame

theorem calls (inc : (rules target T).Included r) (hr : w.rules = some r) : Calls w r :=
  ⟨hr, inc.2.1 w.frame⟩

def defineFamily (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T)
    (s : Scope) (d : Surface.Decl) (p : Publication) (x : String) (rhs : Surface.Expr)
    (shape : ∀ v, Defines T w.frame s x rhs v → Declaration target T w.frame s d.val p v)
    (nums : Numerals w.frame s.visible := .absent) :
    Check (Installation w s d p) :=
  let key := s.key x
  if fresh : s.visible.constructorAt [x] = none ∧ w.lookup key = none ∧ w.familyAt key = none then
    let reserved := fun path => r.reserved s.visible (.ident path)
    match checkDefinition w s.visible rhs (s.familySpecs.lookup x) (4 * d.span.stop.offset + 1) reserved nums with
    | .error err => .error err
    | .ok b =>
      if agree : agreesWithSpec s x b.sig then
        letI := Vector.types T
        let D := w.dataIncludes hr hd
        let V := (operations i hr hd).vec
        let symbols := batch hd D V b.sig.scheme b.term key
        let v := w.install symbols
        let e : Extension w v := .install w symbols (by simp [hr])
        have meaning : Defines T w.frame s x rhs v.frame :=
          ⟨fresh.1, fresh.2.1, fresh.2.2, b, hd, hd, agree,
            ⟨⟨e.hom, e.runtimeAt_reduct hd⟩, fun _ _ h => e.family h⟩, realizes_batch hd D V _ _ key fresh.2.2⟩
        .ok ⟨v, e, r, hr, i.rules.2.2.1 _ _ _ _ _ (shape _ meaning)⟩
      else reject d.span "numeric signature changed after declaration"
  else reject d.span "conflicting numeric definition or constructor pattern"

def install (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T) (s : Scope)
    (d : Surface.Decl) (p : Publication) (nums : Numerals w.frame s.visible := .absent) :
    Option (Check (Installation w s d p)) :=
  match h : d.val with
  | .value (.plain ts b) =>
    match hb : bindingRhs b with
    | none => none
    | some (x, rhs) =>
      if requested s x.val rhs then
        if ok : selected target ts = true ∧ p = {families := [x.val]} then
          some (defineFamily i hr hd s d p x.val rhs (by
            intro v proof
            rw [h, ok.2]
            exact .binding ok.1 hb proof) nums)
        else some (reject d.span "incorrect numeric target or publication")
      else none
  | _ => match specification s d.val with
    | none => none
    | some (.error e) => some (.error e)
    | some (.ok ⟨expected, effect⟩) =>
      if eq : expected = p then
        some (.ok ⟨w, .id w, r, hr, i.rules.2.2.1 _ _ _ _ _ (.spec (eq ▸ effect))⟩)
      else some (reject d.span "incorrect numeric publication")

def adapter (target : Surface.Target) (T : TypeModel) :
    Elaboration.Adapter (rules target T) (Vector.types T) := fun _ i => {
  plan := plan
  propose w _ _ := proposePattern w.frame
  install _ hr hd s d p _ := install i hr hd s d p
  expressionKeys _ hr hd ns ps go ls Γ δ e hint :=
    (operations i hr hd).hookKeys ns ps go ls Γ δ e hint <|>
    (calls i.rules hr).hookKeys ns ps go ls Γ δ e hint
  expression _ hr hd ns ps go ls Γ e hint :=
    (operations i hr hd).hookKeys ns ps go ls Γ (.empty Γ) e hint <|>
    (calls i.rules hr).hook ns ps go ls Γ e hint }

/-- Use the same hooks on an enclosing datatype model that retains the two
initial interpretations. See `Vector.types_eq`. -/
def adapterAt (target : Surface.Target) (D : TypeModel) (h : Vector.types D = D) :
    Elaboration.Adapter (rules target D) D :=
  Eq.mp (congrArg (Elaboration.Adapter (rules target D)) h) (adapter target D)

/-- Import a particular public symbol from a completed development.
The caller supplies both lists in the signature order within each kind.
The result must have exactly the requested closed Core type. -/
def specialize {fs : List Surface.File} {D : TypeModel} (inc : (rules target T).Included r)
    (b : DevelopmentWith r D fs) (path : Surface.Path) (sizes : List Nat) (args : List (Core.Ty 0))
    (a : Core.Ty 0) :
    Check (Imported b.world (publicNames b.exports) path sizes args a) :=
  let c := calls inc (w := b.world) b.files.extension.rules_eq
  c.explicit (publicNames b.exports) path sizes args a

end Silmaril.Logic.Lem.Numeric.Adapter
