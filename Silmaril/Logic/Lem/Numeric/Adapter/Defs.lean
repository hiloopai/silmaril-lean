module

public import Silmaril.Logic.Lem.Numeric.Adapter.Check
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
  basis := Basis.on (Vector.model T)
  step w ns ps ls Γ e a t cs := vectorStep T w ps ls Γ e a t cs ∨ Annotated w.frag ns ps ls Γ e t cs
  expression w ns ps ls Γ e _ term := Call w ns ps ls Γ e term
  declaration w s d p v := Declaration target T w s d.val p v

variable {target : Surface.Target} {T : TypeModel} {w : World} {r : Rules}

/-- The same inclusion can supply the vector view to the pattern resolver. -/
def operations (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T) : Operations T w r where
  policy := hr
  types := hd
  vec := includeThrough (i.includes hr hd) (Basis.onSelf (Vector.model T))
  permits _ _ _ _ _ _ _ _ h := i.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.inl h)

theorem calls (inc : (rules target T).Included r) (hr : w.rules = some r) : Calls w r :=
  ⟨hr, inc.2.1 w.frame⟩

def defineFamily (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T)
    (s : Scope) (d : Surface.Decl) (p : Publication) (x : String) (rhs : Surface.Expr)
    (shape : ∀ v, Defines T w.frame s x rhs v → Declaration target T w.frame s d.val p v) :
    Check (Installation w s d p) :=
  let key := s.key x
  if fresh : s.visible.constructorAt [x] = none ∧ w.lookup key = none ∧ w.familyAt key = none then
    match checkBody w.frame s.visible rhs (s.familySpecs.lookup x) (4 * d.span.stop.offset + 1) with
    | .error err => .error err
    | .ok b =>
      if agree : agreesWithSpec s x b.sig then
        letI := Vector.types T
        let D := w.dataIncludes hr hd
        let V := (operations i hr hd).vec
        let symbols := batch hd D V b.sig.scheme b.checked.term key
        let v := w.install symbols
        let interp : Realization (w.runtimeAt hd) b.sig.scheme b.checked.term (v.runtimeAt hd) :=
          ⟨Core.Hom.right, batch_correct hd D V _ _ key⟩
        have found : v.familyAt key = some interp.family :=
          World.install_family symbols fresh.2.2 (a := ⟨_, _, b.sig.scheme, Core.Hom.id _⟩)
            (by simp [symbols, batch])
        have meaning : Defines T w.frame s x rhs v.frame :=
          ⟨fresh.1, fresh.2.1, fresh.2.2, b, hd, hd, agree, interp, found⟩
        .ok ⟨v, .install w symbols (by simp [hr]), r, hr, i.rules.2.2.1 _ _ _ _ _ (shape _ meaning)⟩
      else reject d.span "numeric signature changed after declaration"
  else reject d.span "conflicting numeric definition or constructor pattern"

def install (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T) (s : Scope)
    (d : Surface.Decl) (p : Publication) : Option (Check (Installation w s d p)) :=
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
            exact .binding ok.1 hb proof))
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
  install _ hr hd s d p _ := install i hr hd s d p
  expression w hr hd ns ps go ls Γ e hint :=
    (operations i hr hd).hook ns ps go ls Γ e hint <|>
    (calls i.rules hr).hook ns ps go ls Γ e hint <|>
    annotationHook hr (fun _ _ _ _ _ _ _ _ h => i.rules.2.2.2 w.frame _ _ _ _ _ _ _ _ (.inr h))
      ns ps go ls Γ e hint }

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
    Check (Checked b.world (publicNames b.exports) [] [] Fin.elim0 (.ident path) a) := do
  let c := calls inc (w := b.world) b.files.extension.rules_eq
  requireType (ps := []) path.root.span a (← c.explicit (publicNames b.exports) path sizes args)

end Silmaril.Logic.Lem.Numeric.Adapter
