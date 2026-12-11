module

public import Silmaril.Logic.Lem.Directives.Inactive.Site

/-! # Typing an ordinary OCaml-only name absent from both runtime tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

def Spine.onlyOCaml : (ts : Surface.Targets) → Option (PLift (ts = .only [.ocaml]))
  | .only [.ocaml] => some ⟨rfl⟩
  | _ => none

namespace Unused
attribute [local instance] Elaboration.instDecidableEqSpan Private.profileEq
variable {ss : Sources} {t : Surface.Target} {d : Spine t ss} {path : Key} {l : Surface.Span}

/-- An explicit type must come from a plain local val at the original
scope. A missing type is eligible for ordinary inference only at a fresh
name. In particular a pending or qualified promise cannot become unsigned. -/
inductive Expected (a : Directives.Inactive.Site d path l) (x : String) :
    Option Signature → Shape.Binding → Prop where
  | fresh {g} : a.scope.available x → declared d.development (path ++ [x]) = none → Expected a x none g
  | specified {sig} (v : SpecSite) (g : Shape.Scheme sig.scheme) :
      v ∈ fileSpecs d.development.files → v.key = path ++ [x] →
      v.publication.unavailable = some (x, v.alias?, sig) →
      SpecifiesIn v.scope.visible v.spec sig → Shape.TypeOf v.scope.visible sig.params v.spec.body.val g.val →
      Private.preceding a.scope v.span → (atSpan d.source.inputs v.span).length = 1 →
      a.scope.visible.values.lookup x = some (path ++ [x]) →
      a.scope.visible.unavailableAt (path ++ [x]) = some sig →
      declared d.development (path ++ [x]) = some (.value sig.scheme) → Expected a x (some sig) ⟨_, g⟩

def instances (a : Directives.Inactive.Site d path l) :=
  (Private.visible d a.world a.rules a.scope.visible).context.factories

/-- The term lives in the linked world at the skipped declaration.
No private primitive, placeholder or later symbol is added to this world. -/
structure Body (d : Spine t ss) (path : Key) (x : String) (l : Surface.Span) (rhs : Surface.Expr) where
  site : Directives.Inactive.Site d path l
  absent : site.world.vacant (path ++ [x]) ∧ d.world.vacant (path ++ [x])
  ordinary : site.scope.visible.constructorAt [x] = none
  spec : Option Signature
  checked : Definition site.world site.scope.visible rhs spec
  group : Shape.Scheme checked.sig.scheme
  grouped : Shape.Of site.world site.scope.visible checked.sig.params [] Fin.elim0 (.empty _) rhs.val group
  origin : Expected site x spec ⟨_, group⟩
  loaded : ∃ rs, Classes.Adapter.Installed site.world (instances site) rs

def Body.shape {x rhs} (a : Body d path x l rhs) : Shape.Binding := ⟨_, a.group⟩

def check (d : Spine t ss) (path : Key) (x : String) (l : Surface.Span) (rhs : Surface.Expr) (fuel := 512) :
    Check (Body d path x l rhs) := do
  let k := path ++ [x]
  if !d.world.vacant k then reject l "name has a selected implementation"
  let a ← Directives.Inactive.locate d path l fuel
  let w := a.world
  let ns := a.scope.visible
  if off : w.vacant k ∧ d.world.vacant k ∧ ns.constructorAt [x] = none then
    let some ⟨rs, installed⟩ := Classes.Adapter.load w (instances a) | reject l "invalid preceding instance table"
    let hook := d.hooks.runGroup w a.rules a.types
    if fresh : a.scope.available x ∧ declared d.development k = none then
      let ⟨body⟩ ← (checkDefinitionKeys (some k) fuel w hook (d.hooks.propose w a.rules a.types) ns rhs none).map ULift.up
      let some g := Shape.readNode w ns body.sig.params [] Fin.elim0 (.empty _) fuel rhs.val body.sig.result
        | reject l "unknown tuple grouping at an unsigned unused definition"
      return ⟨a, ⟨off.1, off.2.1⟩, off.2.2, none, body, g.val, g.property, .fresh fresh.1 fresh.2, rs, installed⟩
    else
      let some ⟨v, hv⟩ := (fileSpecs d.development.files).attach.find? fun v => v.val.key == k
        | reject l "missing plain type-only val"
      let ⟨⟨sig, typed⟩⟩ ← (signatureIn v.scope.visible fuel v.spec).map ULift.up
      if ok : v.key = k ∧ v.publication.unavailable = some (x, v.alias?, sig) ∧
          Private.preceding a.scope v.span ∧ (atSpan d.source.inputs v.span).length = 1 ∧
          ns.values.lookup x = some k ∧ ns.unavailableAt k = some sig ∧
          declared d.development k = some (.value sig.scheme) then
        let some g := Shape.specification fuel typed | reject l "unknown tuple grouping of the type-only val"
        let _ ← (Pattern.Linker.checkParameterShape fuel v.spec.body rhs).map ULift.up
        let hint := if TupleShape.clear sig.result then none else some g.val
        let ⟨body⟩ ← (checkBodyGroup fuel w hook ns sig rhs hint).map ULift.up
        let some r := Shape.readExpected w ns sig.params [] Fin.elim0 (.empty _) fuel rhs.val sig.result hint
          | reject l "unknown tuple grouping at a signed unused definition"
        if eq : r.val = g.val then
          have origin : Expected a x (some sig) ⟨_, g.val⟩ := by
            obtain ⟨key, pub, before, unique, name, prior, final⟩ := ok
            exact .specified v g.val hv key pub typed g.property before unique name prior final
          return ⟨a, ⟨off.1, off.2.1⟩, off.2.2, some sig, ⟨sig, body, .inl rfl⟩,
            g.val, eq ▸ r.property, origin, rs, installed⟩
        else reject l "tuple grouping disagrees with the type-only val"
      else reject l "no preceding plain signature at the unavailable key"
  else reject l "expected an ordinary name with no selected implementation"

structure Pair (h : Spine .hol ss) (i : Spine .isabelle ss) (path : Key) (l : Surface.Span)
    (ts : Surface.Targets) (b : Surface.Binding Surface.Expr) where
  targets : ts = .only [.ocaml]
  name : Surface.Name
  rhs : Surface.Expr
  source : bindingRhs b = some (name, rhs)
  hol : Body h path name.val l rhs
  isa : Body i path name.val l rhs
  spec : hol.spec = isa.spec
  shape : hol.shape = isa.shape
  scope : sameScope hol.site.scope.visible isa.site.scope.visible
  factories : instances hol.site = instances isa.site

def checkPair (h : Spine .hol ss) (i : Spine .isabelle ss) (path : Key) (l : Surface.Span)
    (ts : Surface.Targets) (b : Surface.Binding Surface.Expr) : Check (Pair h i path l ts b) := do
  let some ⟨only⟩ := Spine.onlyOCaml ts | reject l "expected an OCaml-only binding"
  match source : bindingRhs b with
  | none => reject l "expected a named OCaml-only binding"
  | some (x, rhs) =>
    let a ← (check h path x.val l rhs).mapError fun e => {e with message := "HOL4: " ++ e.message}
    let c ← (check i path x.val l rhs).mapError fun e => {e with message := "Isabelle/HOL: " ++ e.message}
    if same : a.spec = c.spec ∧ a.shape = c.shape ∧
        sameScope a.site.scope.visible c.site.scope.visible ∧ instances a.site = instances c.site then
      return ⟨only, x, rhs, source, a, c, same.1, same.2.1, same.2.2.1, same.2.2.2⟩
    else reject l "different types, scopes or instance tables at unused binding"

/-- Evidence for a row with no runtime profile. Keep the source occurrence
and both typing derivations, including the exact target set and key. -/
structure AtRow (h : Spine .hol ss) (i : Spine .isabelle ss) (s : Site) where
  path : Key
  binding : Surface.Binding Surface.Expr
  member : (path, ⟨s.span, .value (.plain s.targets binding)⟩) ∈ declarations h.source.inputs
  ordinary : s.kind = .ordinary
  pair : Pair h i path s.span s.targets binding
  key : path ++ [pair.name.val] = s.key

def atRow? (h : Spine .hol ss) (i : Spine .isabelle ss) (s : Site) : Option (AtRow h i s) := do
  let some ⟨only⟩ := Spine.onlyOCaml s.targets | none
  if ordinary : s.kind = .ordinary then
    (declarations h.source.inputs).attach.findSome? fun
      | ⟨(path, ⟨l, .value (.plain (.only [.ocaml]) b)⟩), mem⟩ =>
        if here : l = s.span then do
          let p ← (checkPair h i path s.span s.targets b).toOption
          if k : path ++ [p.name.val] = s.key then
            return ⟨path, b, by simpa only [only, here] using mem, ordinary, p, k⟩
          else none
        else none
      | _ => none
  else none

end Unused
end Silmaril.Logic.Lem.CrossTarget
