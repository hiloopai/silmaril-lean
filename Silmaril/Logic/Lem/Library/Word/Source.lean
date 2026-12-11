module

public import Silmaril.Logic.Lem.Library.Word.Templates
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs

/-! # Source sites accepted by the word policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

open Core Elaboration

def catalogue : List Symbol := symbols ++ sizeOps.map Symbol.sized ++ bitOps.map Symbol.compat32

def find? (t : Surface.Target) (k : Key) :=
  catalogue.find? fun e => e.enabled t && e.key == k

def Symbol.sizeOp? : Symbol → Option SizeOp
  | .sized o => some o
  | _ => none

def Symbol.publication (e : Symbol) : Publication :=
  { values := [e.name], metadata := if e.sizeOp?.isSome then [Classes.Adapter.qualifiedTag e.name] else [] }

/-- Require the compatibility printer at the val itself. Inactive directives
may intervene. The site is checked again against the published key. -/
def Symbol.printerOK (s : Scope) (e : Symbol) : Bool :=
  match e with
  | .compat32 _ =>
    match s.remaining.tail.find? (fun d => active .isabelle d.val) with
    | some ⟨_, .directive (.termRep .isabelle .function ⟨x, []⟩ xs rhs)⟩ =>
      x.val == e.name && Template.read xs rhs == some (e.template .isabelle)
    | _ => false
  | _ => true

/-- A Size-qualified scheme includes the explicit parameter order and the
class requirements checked against the scoped inventory. -/
inductive Specifies (s : Scope) (ty : Surface.Scheme) : Symbol → Elaboration.Signature → Prop where
  | plain {e sig} : e.sizeOp? = none → e.printerOK s → SpecifiesIn s.visible ty sig → Specifies s ty e sig
  | sized {o} (info : Classes.Adapter.Inventory)
      (a : Classes.Source.SignatureIn s.visible (info.constraints s.visible) ty) :
      a.qualified = o.qualified → Specifies s ty (.sized o) ⟨a.sig.params, a.qualified.lower.body⟩

theorem Specifies.ordinary {s ty e sig} (h : Specifies s ty e sig) (ordinary : e.sizeOp? = none) :
    SpecifiesIn s.visible ty sig := by
  cases h with
  | plain _ _ source => exact source
  | sized => cases ordinary

theorem Specifies.requirements {s ty o sig} (h : Specifies s ty (.sized o) sig) :
    ∃ (info : Classes.Adapter.Inventory) (a : Classes.Source.SignatureIn s.visible (info.constraints s.visible) ty),
      a.qualified = o.qualified ∧ sig.params = a.sig.params := by
  cases h with
  | plain no _ _ => cases no
  | sized info a eq => exact ⟨info, a, eq, rfl⟩

/-- A qualified external and a derivation in the type namespace at the val.
The binder of native_size occurs in the target template. -/
inductive Origin (t : Surface.Target) (s : Scope) (e : Symbol) : Surface.DeclNode → Prop where
  | intro {x ty sig} : find? t (s.key x.val) = some e →
      e.enabled t = true → s.path = e.owner → x.val = e.name → s.available e.name = true →
      Specifies s ty e sig → sig.scheme = e.scheme →
      (e = .nativeSize → sig.params = ["a"]) → Origin t s e (.spec x none ty)

def checkSpec (t : Surface.Target) (s : Scope) (d : Surface.Decl) :
    Check {e // Origin t s e d.val} :=
  match d with
  | ⟨span, .spec x none ty⟩ => do
    let ⟨sig, proof⟩ ← signatureIn s.visible (1 + (span.stop.offset - span.start.offset)) ty
    match found : find? t (s.key x.val) with
    | none => reject span "unknown word external"
    | some e =>
      letI := Adapter.sameScheme
      if ordinary : e.sizeOp? = none ∧ e.printerOK s = true then
        if ok : e.enabled t = true ∧ s.path = e.owner ∧ x.val = e.name ∧ s.available e.name = true ∧
            sig.scheme = e.scheme ∧ (e = .nativeSize → sig.params = ["a"]) then
          return ⟨e, .intro found ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 (.plain ordinary.1 ordinary.2 proof)
            ok.2.2.2.2.1 ok.2.2.2.2.2⟩
        else reject span "conflicting word external or signature"
      else reject span "word external needs its class inventory or matching printer"
  | _ => reject d.span "expected word external specification"

def opaque? (P : Profile) : Surface.TypeDef → Option TypeCtor
  | ⟨x, [.ty _], none, .opaque⟩ =>
      if x.val == "mword" then some wordHead else if x.val == "itself" then some itselfHead else none
  | ⟨x, [], none, .opaque⟩ => (P.lookup x.val).map fun _ => Scalar.head ["Machine_word"] x.val
  | _ => none

def typeRepOK (t : Surface.Target) (P : Profile) (c : TypeCtor) :
    List Surface.Param → Surface.TypeNode → Bool
  | [.ty x], .backend h [⟨_, .var y⟩] => x.val == y &&
      ((c == itselfHead && h == "itself") ||
       (c == wordHead && h == (if t == .hol then "words$word" else "Word.word")))
  | [], .backend h [] =>
      c == Scalar.head ["Machine_word"] c.name && (P.lookup c.name).map toString == some h
  | _, _ => false

/-- The pinned val has only an OCaml printer and is called only
by the OCaml definition of wordFromNatural. Neither prover supplies it. -/
def ocamlInjection : Scheme := ⟨1, .arr (.prod .nat Scalar.natural) (mword (.param 0))⟩

def ocamlOnly (t : Surface.Target) (key : Key) : Bool :=
  (t matches .hol | .isabelle) && key == ["Machine_word", "ocaml_inject"]

/-- Metadata changes no runtime interpretation. A function template also
requires the term's scheme at the installation site. -/
def site? (t : Surface.Target) (P : Profile) (s : Scope) (node : Surface.DeclNode) :
    Option (Publication × Option Symbol) := do
  guard (active t node)
  let metadata (label : String) : Publication := {metadata := [label]}
  match node with
  | .spec x none ty =>
    guard (ocamlOnly t (s.key x.val) && s.available x.val)
    let sig ← (signatureIn s.visible (1 + ty.body.span.stop.offset) ty).toOption
    guard (sig.val.scheme == ocamlInjection)
    return (Unavailable.specPub x.val none sig.val, none)
  | .backendModules .openImport _ names =>
    guard (theoryImports t s.path == some names)
    return (metadata "backend imports", none)
  | .directive (.renameModule _ x) =>
    guard ((s.path == ["Word"] && x.val == "Lem_word") ||
      (s.path == ["Machine_word"] && x.val == "Lem_machine_word"))
    return (metadata "module rename", none)
  | .types [decl] =>
    guard (s.path == ["Machine_word"])
    return ({types := [← opaque? P decl]}, none)
  | .directive (.typeRep dst id ps ty) =>
    let c ← s.visible.typeAt (components id)
    guard (dst == t && s.path == c.modulePath && typeRepOK t P c ps ty.val)
    return (metadata ("type_rep " ++ c.name), none)
  | .directive (.sorts .isabelle id [some "len"]) =>
    let c ← s.visible.typeAt (components id)
    guard (t == .isabelle && s.path == c.modulePath && (c == wordHead || c == itselfHead))
    return (metadata ("sorts " ++ c.name), none)
  | .directive (.termRep dst .function id ps rhs) =>
    let k ← (s.visible.resolve id.root.span (components id)).toOption
    let e ← find? t k.val
    guard (dst == t && s.path == e.owner && Template.read ps rhs == some (e.template t))
    return (metadata ("target_rep " ++ e.name), some e)
  | _ => none

/-- Inverting a type-only specification recovers its exact type, qualified
name and unavailable publication. This site creates no runtime value. -/
theorem ocaml_spec {t P sc x ty pub op} (h : site? t P sc (.spec x none ty) = some (pub, op)) :
    (t = .hol ∨ t = .isabelle) ∧ sc.key x.val = ["Machine_word", "ocaml_inject"] ∧
    op = none ∧ ∃ a, SpecifiesIn sc.visible ty a ∧ a.scheme = ocamlInjection ∧
      pub = Unavailable.specPub x.val none a := by
  simp [site?, Option.bind_eq_some_iff, guard, ocamlOnly] at h
  obtain ⟨_, ⟨on, k, _⟩, a, ⟨src, _⟩, eq, pub, rfl⟩ := h
  exact ⟨by cases t <;> simp_all, k, rfl, a, src, eq, pub.symm⟩

/-- The compatibility module has no HOL implementation. Require the
same checked Isabelle declaration before recording its type alone. -/
def inactiveKey (t : Surface.Target) (key : Key) : Bool :=
  t == .hol && key.dropLast == ["BitwiseCompatibility"] && (find? .isabelle key).isSome

def proposal (t : Surface.Target) (P : Profile) (s : Scope) (d : Surface.Decl) : Option Publication :=
  match d.val with
  | .spec x .. =>
    if inactiveKey t (s.key x.val) then do
      let _ ← (checkSpec .isabelle s d).toOption
      let result ← Unavailable.propose t s false d.val
      return (← result.toOption).val
    else if ocamlOnly t (s.key x.val) then (site? t P s d.val).map Prod.fst
    else (find? t (s.key x.val)).map Symbol.publication
  | _ => (site? t P s d.val).map Prod.fst

/-- Commit to a diagnostic on malformed word representations, even if a
later hook would accept a generic presentation directive. -/
def plan (t : Surface.Target) (P : Profile) (s : Scope) (d : Surface.Decl) : Option (Check Publication) :=
  match proposal t P s d with
  | some p => some (.ok p)
  | none =>
    let ours := match d.val with
      | .spec x .. => ocamlOnly t (s.key x.val) || inactiveKey t (s.key x.val)
      | .directive (.termRep _ _ id ..) => (find? t (s.key id.root.val)).isSome
      | .directive (.typeRep _ id ..) | .directive (.sorts _ id ..) =>
        s.path == ["Machine_word"] &&
          (["mword", "itself"].contains id.root.val || (P.lookup id.root.val).isSome)
      | _ => false
    if active t d.val && ours then some (reject d.span "incorrect word representation or unavailable specification") else none

end Silmaril.Logic.Lem.Library.Word
