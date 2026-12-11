module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Source
public import Silmaril.Logic.Lem.Recursion.Reify.Defs

/-! # Reading the original RHS using a scoped guide recovered from a fold -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression
open Directives.Linker (beta)
variable {w : World} {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope}
  {d : Surface.DeclNode} {X : Forms []} {I : TypeModel}

abbrev mapScheme : Scheme := ⟨2, Library.Lists.Mapping.mapTy⟩
abbrev extra := single mapScheme

/-- A slot for a labeled list can exist even if no branch uses it.
In that case the fresh symbol must disappear from the guide before
it is read. It is never installed in the declaring world. -/
def mapModel : @Model I extra
  | _, .fresh, _ => List.map

def mapSlot (m : Option (MapSymbol w.frag)) : MapSymbol (w.frag.sum extra) :=
  match m with | some k => .inl k | none => .inr .fresh

def MapLaw (M : @Model I w.frag) (m : Option (MapSymbol w.frag)) : Prop :=
  ∀ k ∈ m, w.lookup ["List", "map"] = some ⟨_, k⟩ ∧ ∀ α, M _ k α = List.map

def mapSlot? (a : Family) (w : World) (on : w.rules.isSome) :
    Option {m : Option (MapSymbol w.frag) // MapLaw (w := w) w.runtime m} := do
  if a.maps then
    let v ← Library.Lists.Mapping.map? w on
    return ⟨some v.val.sym, by rintro _ ⟨⟩; exact ⟨v.val.found, v.property⟩⟩
  else return ⟨none, by intro k hk; cases hk⟩

/-- Contract newly introduced applications while leaving original redexes
(e.g. let bindings and pattern code) available to other readers. -/
def plug {F : Fragment} {l k} {Γ : Ctx 0 l} {Δ : Ctx 0 k} {a : Ty 0}
    (σ : Directives.Inline.Sub F Γ Δ) : Term F Γ a → Term F Δ a
  | .var i => beta (σ i)
  | .global r => .global r
  | .bool b => .bool b
  | .lam b => .lam (plug (σ.push _) b)
  | .app f z =>
    if f matches .lam .. then .app (plug σ f) (plug σ z)
    else Directives.Inline.apply (plug σ f) (plug σ z)

variable (x : Layout P t s d) (b : x.Terms w.frag) (m : Option (MapSymbol w.frag))

/-- Substitution preserves global identities and all type arguments.
Beta contracts applications of the newly introduced slot functions. -/
def guide (i : x.family.Id) (c : x.family.G.Tag i) (explicit : Bool) :
    Term (w.frag.sum extra) (ctx (x.rows.env i c)) (x.family.out i) :=
  plug
    (restore (x.rows.env i c) (w.data.comp Hom.left) (mapSlot (w := w) m) explicit)
    ((b i c).map Hom.left)

variable (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag)

/-- Syntactic evidence only. No quantification over interpretations
and no comparison of runtime values. -/
structure Certificate where
  trees : Trees x.rows w.lookup X
  meets : ∀ i c, (trees i c).Meets code ok
  aligns : ∀ i c, ∃ explicit, ((trees i c).emit code).map Hom.left = guide x b m i c explicit

def readRow? (ext : Read.Step w s.visible code ok) (fuel : Nat) (i : x.family.Id)
    (c : x.family.G.Tag i) (explicit : Bool) :
    Option {z : Tree w.lookup s.visible [] X (locals (x.rows.env i c))
      (ctx (x.rows.env i c)) (x.rows.rhs i c).val (x.family.out i) //
      z.Meets code ok ∧ ∃ f, (z.emit code).map Hom.left = guide x b m i c f} :=
  let g := guide x b m i c explicit
  match Reify.oldTerm (ctx (x.rows.env i c)) (x.family.out i) g.erase with
  | none => none
  | some v => do
    let row ← Read.read w s.visible code ok ext fuel _ _ (x.rows.rhs i c).val v.val
    let equal := (congrArg (Term.map Hom.left) row.emits).trans (Term.erase_injective v.property)
    return ⟨row.tree, row.meets, explicit, equal⟩

def read? (ext : Read.Step w s.visible code ok) (fuel := 256) :
    Option (Certificate x b m code ok) := do
  let rows ← Read.children? fun i : x.family.Id => Read.children? fun c : x.family.G.Tag i =>
    let row := readRow? x b m code ok ext fuel i c
    row false <|> row true
  return ⟨fun i c => (rows i c).val, fun i c => (rows i c).property.1, fun i c => (rows i c).property.2⟩

def ordinary? (fuel := 256) :
    Option (Certificate x b m (X := ordinary []) noForms (fun _ _ => True)) :=
  read? x b m noForms (fun _ _ => True) (fun _ => Read.decline w s.visible _ _) fuel

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
