module

import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Datatype.Source.Types.Check
meta import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Datatype.Source.Types.Check

/-! # Mixed profiles and two distinct assignments at one imported Core scheme

A regression policy for abbreviations over primitive types and a single
symbolic expression. Numeric and datatype formation use their existing
source judgments. The family rule states the value for every admitted size.
-/

namespace Silmaril.Logic.Lem.Elaboration.FamilyTests
open Core

private abbrev width : Numeric.Scheme 0 1 := ⟨[.le (.lit 1) (.var 0)], .nat⟩
private def symbol : Numeric.Family width.fragment := ⟨0, 1, width, Hom.id _⟩
private def model [TypeModel] : Model width.fragment
  | _, .mk ν _, _ => ν 0

private def batch (w : World) (k : Key) : Primitives w where
  frag := width.fragment
  families := [(k, symbol)]
  names _ := none
  fresh _ _ h := nomatch h
  unique _ _ _ h := nomatch h
  reference := @model w.types
  implementation := @model w.types
  correct := rfl
  abstractModel := fun [_] => model

private inductive Effect (s : Scope) : Surface.DeclNode → Publication → Prop where
  | spec {x ascii ty sig} : Numeric.Source.Specifies ty sig →
      Effect s (.spec x ascii ty) {pendingFamily := some (x.val, ascii, sig)}
  | binding {x ps ty body} : Datatype.Source.Forms .initial (Datatype.Source.profile ps) ty.val (.ty body) →
      Effect s (.types [⟨x, ps, none, .abbrev ty⟩])
        {typeBindings := [(x.val, {params := Datatype.Source.profile ps, body})]}
  | alias {path x k} : s.visible.Resolves (components path) k →
      Effect s (.directive (.asciiRep .all .function path x)) {aliases := [(x, k)]}

private def lexical (s : Scope) (d : Surface.DeclNode) : Option (Check {p // Effect s d p}) :=
  match d with
  | .spec x ascii ty =>
    if (Numeric.Source.partition (ty.quant.getD ⟨[], [], []⟩).params).sizes.isEmpty then none
    else some <| do
      let ⟨sig, h⟩ ← Numeric.Source.signature 100 ty
      return ⟨{pendingFamily := some (x.val, ascii, sig)}, .spec h⟩
  | .types [⟨x, ps, none, .abbrev ty⟩] => some <| do
    let ⟨body, h⟩ ← Datatype.Source.lowerType .initial (Datatype.Source.profile ps) ty
    return ⟨{typeBindings := [(x.val, {params := _, body})]}, .binding h⟩
  | .directive (.asciiRep .all .function path x) => some <| do
    let ⟨k, h⟩ ← s.visible.resolve path.root.span (components path)
    return ⟨{aliases := [(x, k)]}, .alias h⟩
  | _ => none

private def sizeBinding : Surface.DeclNode → Option String
  | .value (.plain _ b) => do
    let (x, e) ← bindingRhs b
    let .lengthVar "n" := e.val | none
    return x.val
  | _ => none

private def rules : Rules where
  target := .hol
  declaration w s d p v := (Effect s d.val p ∧ w = v) ∨
    ∃ x, sizeBinding d.val = some x ∧ p = {families := [x]} ∧
      (s.pendingFamilies.lookup x).map (·.params.sizes) = some ["n"] ∧
      letI := v.types
      ∃ i : Pattern.Includes v.runtime model, v.familyAt (s.key x) = some (symbol.map i.hom)

private def hooks : Hooks (some rules) .unit where
  plan _ s d :=
    ((lexical s d.val).map (·.map Subtype.val)) <|>
    (sizeBinding d.val).map (fun x => .ok {families := [x]})
  install w hr _ s d p _ :=
    match h : sizeBinding d.val with
    | none => (lexical s d.val).map fun c => c.bind fun ⟨q, eq⟩ =>
      if ok : q = p then .ok ⟨w, .id _, rules, hr, .inl ⟨ok ▸ eq, rfl⟩⟩
      else reject d.span "wrong lexical publication"
    | some x => some <| do
      if ok : p = {families := [x]} ∧ (s.pendingFamilies.lookup x).map (·.params.sizes) = some ["n"] then
        match fresh : w.familyAt (s.key x) with
        | some _ => reject d.span "duplicate family"
        | none =>
          let _ := w.types
          let b := batch w (s.key x)
          have found := World.install_family b fresh (a := symbol) (by simp [b, batch])
          return ⟨w.install b, .install w b (by simp [hr]), rules, hr,
            .inr ⟨x, h, ok.1, ok.2, ⟨Hom.right, rfl⟩, found⟩⟩
      else reject d.span "expected a pending width specification"

private def producer := ("base.lem", "type pair ''n 'a = 'a * bool
  val extent [`size`] : forall ''n. ''n >= 1 => nat
  let {isabelle} size = ''n
  let {hol} extent = ''n
  let yes = true")

private def client := ("use.lem", "import Base module B = Base
  declare ascii_rep function B.size = `original`
  type pair 'a = list 'a
  val both : B.pair (1 + 2) bool
  let both = (true, false)
  val xs : pair bool
  let xs = [true]
  let extent = false
  assert imported : B.yes
  assert local : extent")

private def read (w : World) (k : Key) (n : Nat) : Option Nat := do
  let f ← w.frame.familyAt k
  let ν : Numeric.Assignment f.lengths := fun _ => n
  if ok : Numeric.Satisfies f.scheme.ranges ν then
    let c := f.symbol ν ok
    if eq : (⟨f.arity, f.scheme.body.erase ν⟩ : Scheme) = ⟨0, .nat⟩ then
      let inst : w.frag.Const ⟨0, .nat⟩ := eq ▸ c
      return w.runtime _ inst Fin.elim0
    else none
  else none

private def works : Check Bool :=
  (linkSourcesWith _ _ hooks [producer]).bind fun d =>
  (parseSources [client]).bind fun fs =>
  (linkAfter hooks d.development fs).bind fun b => do
  let ⟨k, _⟩ ← (publicNames b.exports).resolve default ["Use", "original"]
  let some (ns, _) := b.familySpec k | return false
  return k == ["Base", "extent"] && (ns.typeBindingAt ["pair"]).isSome &&
    (b.world.lookup k).isNone && (b.world.familyAt ["Use", "original"]).isNone &&
    [0, 2, 9].map (read b.world k) == [none, some 2, some 9] &&
    b.claims.map Claim.run == [true, false]

#guard works.toOption == some true

private def fails (src msg : String) : Bool :=
  match linkSourcesWith _ _ hooks [("bad.lem", src)] with
  | .ok _ => false
  | .error e => e.span.start.file == "bad.lem" && e.message.contains msg

#guard fails "val x : forall ''n. nat let x = ''n" "incorrectly typed"
#guard fails "val x : forall ''n. ''n >= 1 => nat module N = struct let x = true end" "no active numeric"
#guard fails "val x [`alias`] : forall ''n. nat let alias = false" "ASCII alias"
#guard fails "type t ''n 'a = 'a val x : t bool 1 let x = true" "argument kinds"
#guard fails "type t 'a = 'a type t 'b = list 'b" "publication"
#guard fails "type t 'a 'a = 'a" "publication"

-- A fabricated pending declaration must not attribute another name to
-- the val seen by imported clients.
private def forged (p : Publication) : Bool :=
  let h := {hooks with plan := fun _ _ _ => some (.ok p)}
  match linkSourcesWith _ _ h [("base.lem", "val size [`count`] : forall ''n. nat")] with
  | .error err => err.message.contains "pending signature changes"
  | .ok _ => false

#guard forged {pendingFamily := some ("other", some "count", ⟨⟨[], ["n"]⟩, width⟩)}
#guard forged {pendingFamily := some ("size", none, ⟨⟨[], ["n"]⟩, width⟩)}
#guard forged {pending := some ("size", some "other", ⟨[], .nat⟩)}

-- The same nominal head is exposed at two different argument orders.
-- Expanding "plus" adds one to its first argument before specialization.
private def params : Datatype.Source.Profile := ⟨[.ty, .length], ["a"], ["n"]⟩
private def head := params.head [] "raw"
private def plus : Datatype.Source.Entry :=
  ⟨⟨[.length, .ty], ["a"], ["n"]⟩,
    .named head (fun _ => .add (.var 0) (.lit 1)) (fun _ => .param 0), none⟩

private def seed : Rules where
  target := .isabelle
  builtins := head :: scalarTypes
  typeBindings := [("raw", params.nominal [] "raw"), ("plus", plus)]

private def seeded (text : String) : Bool :=
  (linkSourcesWith seed .unit {} [("seed.lem", text)]).toOption.isSome

#guard seeded "val f : forall 'a. plus (1 + 2) 'a -> raw 'a 4 let f x = x"
#guard !seeded "val f : plus 1 bool -> raw bool 1 let f x = x"
#guard !seeded "val f : raw 2 bool -> raw bool 2 let f x = x"
#guard !({seed with typeBindings := [("raw", plus)]} : Rules).validTypes

private def nominal : Namespace := .table [] [] [] {types := [("t", head)]}
private def aliasNS : Namespace := .table [] [] [] {typeBindings := [("t", plus)]}

#guard ((nominal.overlay aliasNS).typeAt ["t"]).isNone
#guard ((aliasNS.overlay nominal).typeBindingAt ["t"]).isNone

-- Even unadvertised slots cannot impersonate another kind of symbol.
private def collision : Bool :=
  let k := ["Bad", "x"]
  let s : Scope := {path := ["Bad"], visible := .mk [] [] []}
  let w := World.start rules .unit
  let v := w.install (batch w k)
  let dup := v.install (batch v k)
  let both := v.extend k ⟨0, .bool⟩ (.bool true)
  v.compatibleNames w.lookup && !v.compatibleNames both.lookup &&
    !({} : Publication).provided s v dup && !({} : Publication).provided s v both &&
    !({values := ["x"]} : Publication).provided s w v &&
    !({families := ["x"], values := ["x"]} : Publication).valid s

#guard collision

end Silmaril.Logic.Lem.Elaboration.FamilyTests
