module

public import Silmaril.Logic.Lem.Numeric.Adapter.Check
public import Silmaril.Logic.Lem.Numeric.Vector.Symbols
public import Silmaril.Logic.Lem.Numeric.Adapter.Call
public import Silmaril.Logic.Lem.Numeric.Adapter.Declaration
public import Silmaril.Logic.Lem.Elaboration.File.Defs
public import Silmaril.Logic.Lem.Elaboration.World.Carriers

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

/-- Preserve reducible symbol projections when the prepared carriers
agree with the vector model only by an extensional equality. -/
def operationsAt {D : TypeModel} (h : Vector.types T = D) (i : Component (rules target T) r D)
    (hr : w.rules = some r) (hd : w.types = D) : Operations T w r where
  policy := hr
  types := hd.trans h.symm
  vec := Basis.includeAt (Vector.model T) h hd (i.includes hr hd)
  permits := i.rules.2.2.2 w.frame

theorem operationsAt_eq {D : TypeModel} (h : Vector.types T = D) (i : Component (rules target T) r D)
    (hr : w.rules = some r) (hd : w.types = D) :
    operationsAt h i hr hd =
      operations (cast (congrArg (Component (rules target T) r) h.symm) i) hr (hd.trans h.symm) := by
  cases h; rfl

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

/-- A selected pure representation defines a still-pending family. Use
the same symbol batch as a plain binding, with the RHS checked under
declared names instead of patterns. -/
def defineRepresentation (i : Component (rules target T) r (Vector.types T))
    (hr : w.rules = some r) (hd : w.types = Vector.types T) (s : Scope)
    (d : Surface.Decl) (p : Publication) (dst : Surface.Target) (path : Surface.Path)
    (xs : List Surface.Name) (e : Surface.Expr) (x : String)
    (node : d.val = .directive (.termRep dst .function path xs (.replacement e)))
    (nums : Numerals w.frame s.visible) : Check (Installation w s d p) :=
  match spec : s.familySpecs.lookup x with
  | none => reject d.span "missing numeric specification"
  | some (ns, ty) => do
    let fuel := 4 * d.span.stop.offset + 1
    let ⟨⟨sig, signed⟩⟩ ← (Source.signatureIn ns fuel ty).map ULift.up
    let ⟨⟨k, addr⟩⟩ ← (Directives.Linker.address s.visible .function path).map ULift.up
    if slot : (target == dst) ∧ k = s.key x ∧ Directives.Linker.locked target s.visible path (s.key x) = false ∧
        p = {families := [x]} then
      if ok : distinct (xs.map Directives.variablePattern) ∧ Directives.Inactive.Replacement.quoted e = false ∧
          s.pendingFamilies.lookup x = some sig ∧ TupleShape.clear (sig.scheme.body.erase (fun _ => 0)) then
        if fresh : s.visible.constructorAt [x] = none ∧ w.lookup (s.key x) = none ∧ w.familyAt (s.key x) = none then
          let some ⟨ν, admitted⟩ := witness? sig.scheme.ranges | reject d.span "no witness for numeric constraints"
          let read := resolveGuarded w.frame s.visible sig (fun a => r.reserved s.visible (.ident a))
          let ⟨b⟩ ← (Directives.Linker.Sized.operand (hints w.frame s.visible sig nums ν false)
            (Source.identifierIn read) fuel e xs [] sig.scheme.body).map ULift.up
          have src : Directives.Linker.Sized.Promise target dst s path xs e x sig :=
            ⟨slot.1, slot.2.1 ▸ addr, slot.2.2.1, ok.1, ok.2.1, ok.2.2.1, ⟨ns, ty, spec, signed⟩, ok.2.2.2, ν, admitted⟩
          let data := w.dataIncludes hr hd
          let vec := (operations i hr hd).vec
          let symbols := batch hd data vec sig.scheme b.term (s.key x)
          have rule : Declaration target T w.frame s d.val p (w.install symbols).frame := by
            obtain ⟨m, found⟩ := realizes_batch hd data vec sig.scheme b.term (s.key x) fresh.2.2
            rw [node, slot.2.2.2]
            exact .representation ⟨sig, src, fresh, b, hd, hd, m, found⟩
          return ⟨_, .install w symbols (by simp [hr]), r, hr, i.rules.2.2.1 _ _ _ _ _ rule⟩
        else reject d.span "conflicting numeric definition"
      else reject d.span "invalid numeric representation or ambiguous tuple grouping"
    else reject d.span "incorrect numeric representation subject, target or publication"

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
  | .directive (.termRep dst .function path xs (.replacement e)) =>
    (Directives.Linker.Sized.pending? s path).map fun x => defineRepresentation i hr hd s d p dst path xs e x h nums
  | _ => match specification s d.val with
    | none => none
    | some (.error e) => some (.error e)
    | some (.ok ⟨expected, effect⟩) =>
      if eq : expected = p then
        some (.ok ⟨w, .id w, r, hr, i.rules.2.2.1 _ _ _ _ _ (.spec (eq ▸ effect))⟩)
      else some (reject d.span "incorrect numeric publication")

def adapterUsing {D : TypeModel} (h : Vector.types T = D) :
    Elaboration.Adapter (rules target T) D := fun _ i => {
  plan := plan
  propose w _ _ := proposePattern w.frame
  install _ hr hd s d p _ :=
    install {i with primitives := h.symm ▸ i.primitives} hr (hd.trans h.symm) s d p
  expressionKeys _ hr hd ns ps go ls Γ δ e hint :=
    (operationsAt h i hr hd).hookKeys ns ps go ls Γ δ e hint <|>
    (calls i.rules hr).hookKeys ns ps go ls Γ δ e hint
  expression _ hr hd ns ps go ls Γ e hint :=
    (operationsAt h i hr hd).hookKeys ns ps go ls Γ (.empty Γ) e hint <|>
    (calls i.rules hr).hook ns ps go ls Γ e hint }

def adapter (target : Surface.Target) (T : TypeModel) :
    Elaboration.Adapter (rules target T) (Vector.types T) := adapterUsing rfl

theorem adapterUsing_eq {D : TypeModel} (h : Vector.types T = D) :
    adapterUsing h = cast (congrArg (Elaboration.Adapter (rules target T)) h) (adapter target T) := by
  cases h; rfl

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
