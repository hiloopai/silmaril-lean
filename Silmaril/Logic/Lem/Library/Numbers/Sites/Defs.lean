module

public import Silmaril.Logic.Lem.Library.Numbers.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Printers

/-! # Checking numerical printer obligations without changing a frame -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers
open Core Elaboration
variable {D : TypeModel}

def Catalogue.printer (C : Catalogue D) (k : Key) : Option (Ty 0 × Printers.Printer) :=
  match C.lookup k with
  | some e => (Printers.external C.target k).map (e.ty, ·)
  | none =>
    -- HOL4 overloads ~. At these two integer schemes it is a printer
    -- for scalar negation, even though the Boolean checker also owns ~.
    if C.target == .hol && (k == Scalar.External.intNegate.key || k == Scalar.External.integerNegate.key) then
      let e := if k == Scalar.External.intNegate.key then Scalar.External.intNegate else .integerNegate
      some (e.ty, .body 1 (Printers.call "~"))
    else Printers.ordinary C.target k

/-- The two unused float types in Num have unresolved target names.
If requested, leave their interpretations to the supplied type model. -/
def Catalogue.withFloatHeads (C : Catalogue D) : Catalogue D :=
  {C with opaqueNames := ["float64", "float32"] ++ C.opaqueNames}

namespace Sites

/-- These are present as specifications but have no Isabelle meaning.
Use metadata, with no key to look up or to call. -/
def unavailable : Surface.Target → Key → Option (Ty 0)
  | .isabelle, ["Num_extra", "naturalOfString"] => some (.arr Scalar.string Scalar.natural)
  | .isabelle, ["Num_extra", "integerDiv_t"] | .isabelle, ["Num_extra", "integerRem_t"]
  | .isabelle, ["Num_extra", "integerRem_f"] => some (binary Scalar.integer)
  | _, _ => none

def missingSite (x : String) : Publication := {metadata := ["unavailable " ++ x]}
def warningSite (x : String) : Publication := {metadata := ["warning " ++ x]}

inductive Records (C : Catalogue D) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Prop where
  | missing {x ty sig a} : unavailable C.target (s.key x.val) = some a →
      s.available x.val = true → SpecifiesIn s.visible ty sig → sig.scheme = ⟨0, a⟩ →
      w.lookup (s.key x.val) = none → Records C w s (.spec x none ty) (missingSite x.val)
  | warning {ts x msg} : selected C.target ts → (unavailable C.target (s.key x.val)).isSome →
      (s.exports.symbols.sources.lookup (s.key ("unavailable " ++ x.val))).isSome →
      w.lookup (s.key x.val) = none → Records C w s (.directive (.compileMessage ts ⟨x, []⟩ msg)) (warningSite x.val)
  | termPrinter {dst x xs rhs a rep} : selected C.target (.only [dst]) →
      C.printer (s.key x.val) = some (a, rep) → s.visible.Resolves [x.val] (s.key x.val) →
      (w.lookup (s.key x.val)).map Sigma.fst = some ⟨0, a⟩ → (w.bodyAt (s.key x.val)).isSome →
      Directives.operandsOK .function (Directives.arity a) xs rhs →
      Directives.Linker.formalsOK s.visible (xs.map Directives.variablePattern) →
      rep.matches s.visible xs rhs →
      Records C w s (.directive (.termRep dst .function ⟨x, []⟩ xs rhs)) (Printers.termSite x.val)
  | typePrinter {dst x rhs token} : selected C.target (.only [dst]) → s.path = ["Num"] →
      TypeIn s.visible [] (.app ⟨x, []⟩ []) (Printers.sourceType x.val) →
      Printers.typeToken C.target x.val = some token → Printers.typeBody rhs.val = some token →
      Records C w s (.directive (.typeRep dst ⟨x, []⟩ [] rhs)) (Printers.typeSite x.val)

variable (C : Catalogue D)

def rules : Rules where
  target := C.target
  declaration w s d p v := Records C w s d.val p ∧ v = w

/-- Only exact foreign forms are considered for metadata. Leave other
replacements to the shared directive checker. -/
def proposal (s : Scope) (d : Surface.DeclNode) : Option Publication := do
  match d with
  | .spec x .. =>
    guard (unavailable C.target (s.key x.val)).isSome
    return missingSite x.val
  | .directive (.compileMessage ts ⟨x, []⟩ _) =>
    guard (selected C.target ts && (unavailable C.target (s.key x.val)).isSome)
    return warningSite x.val
  | .directive (.termRep dst .function ⟨x, []⟩ xs rhs) =>
    guard (selected C.target (.only [dst]))
    let (_, rep) ← C.printer (s.key x.val)
    guard (rep.matches s.visible xs rhs)
    return Printers.termSite x.val
  | .directive (.typeRep dst ⟨x, []⟩ [] rhs) =>
    guard (selected C.target (.only [dst]) && s.path == ["Num"])
    let token ← Printers.typeToken C.target x.val
    guard (Printers.typeBody rhs.val == some token)
    return Printers.typeSite x.val
  | _ => none

def record {r : Rules} (inc : (rules C).Included r) (w : World) (hr : w.rules = some r)
    (s : Scope) (d : Surface.Decl) (p : Publication) (h : Records C w.frame s d.val p) :
    Check (Installation w s d p) :=
  if p.metadata.any fun x => (s.exports.symbols.sources.lookup (s.key x)).isSome then
    reject d.span "duplicate number metadata"
  else .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ ⟨h, rfl⟩⟩

def install {r : Rules} (inc : (rules C).Included r) (w : World) (hr : w.rules = some r)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Check (Installation w s d p) :=
  match d with
  | ⟨span, .spec x none ty⟩ =>
    (signatureIn s.visible (1 + (span.stop.offset - span.start.offset)) ty).bind fun ⟨sig, hs⟩ =>
    match found : unavailable C.target (s.key x.val), fresh : w.lookup (s.key x.val) with
    | some a, none =>
      letI := Adapter.sameScheme
      if ok : s.available x.val = true ∧ sig.scheme = ⟨0, a⟩ ∧ p = missingSite x.val then
        record C inc w hr s _ p (ok.2.2.symm ▸ .missing found ok.1 hs ok.2.1 fresh)
      else reject span "incorrect unavailable number specification"
    | _, _ => reject span "unexpected unavailable number operation"
  | ⟨span, .directive (.compileMessage ts ⟨x, []⟩ msg)⟩ =>
    match fresh : w.lookup (s.key x.val) with
    | none =>
      if ok : selected C.target ts ∧ (unavailable C.target (s.key x.val)).isSome ∧
          (s.exports.symbols.sources.lookup (s.key ("unavailable " ++ x.val))).isSome ∧
          p = warningSite x.val then
        record C inc w hr s ⟨span, .directive (.compileMessage ts ⟨x, []⟩ msg)⟩ p
          (ok.2.2.2.symm ▸ .warning ok.1 ok.2.1 ok.2.2.1 fresh)
      else reject span "unresolved number warning"
    | _ => reject span "unexpected linked number operation"
  | ⟨span, .directive (.termRep dst .function ⟨x, []⟩ xs rhs)⟩ =>
    match found : C.printer (s.key x.val), s.visible.resolve span [x.val] with
    | some (a, rep), .ok ⟨k, resolves⟩ =>
      if Directives.Linker.locked C.target s.visible ⟨x, []⟩ k then reject span "locked numerical printer"
      else if ok : selected C.target (.only [dst]) ∧ k = s.key x.val ∧ p = Printers.termSite x.val ∧
          (w.lookup (s.key x.val)).map Sigma.fst = some ⟨0, a⟩ ∧ (w.bodyAt (s.key x.val)).isSome ∧
          Directives.operandsOK .function (Directives.arity a) xs rhs ∧
          Directives.Linker.formalsOK s.visible (xs.map Directives.variablePattern) ∧
          rep.matches s.visible xs rhs then
        record C inc w hr s ⟨span, .directive (.termRep dst .function ⟨x, []⟩ xs rhs)⟩ p (by
          obtain ⟨on, key, pub, val, body, operands, args, shape⟩ := ok
          exact pub.symm ▸ .termPrinter on found (key ▸ resolves) val body operands args shape)
      else reject span "invalid numerical printer"
    | _, _ => reject span "unresolved numerical printer"
  | ⟨span, .directive (.typeRep dst ⟨x, []⟩ [] rhs)⟩ =>
    match found : Printers.typeToken C.target x.val with
    | none => reject span "unknown numeric type printer"
    | some token =>
      (lowerTypeIn s.visible [] 2 ⟨x.span, .app ⟨x, []⟩ []⟩).bind fun ⟨a, ha⟩ =>
      if ok : selected C.target (.only [dst]) ∧ s.path = ["Num"] ∧ p = Printers.typeSite x.val ∧
          a = Printers.sourceType x.val ∧ Printers.typeBody rhs.val = some token then
        record C inc w hr s ⟨span, .directive (.typeRep dst ⟨x, []⟩ [] rhs)⟩ p (by
          obtain ⟨on, owner, pub, ty, shape⟩ := ok
          exact pub.symm ▸ .typePrinter on owner (ty ▸ ha) found shape)
      else reject span "incorrect numeric type printer"
  | d => reject d.span "expected numerical metadata"

def adapter (T : TypeModel) : Elaboration.Adapter (rules C) T := fun _ c => {
  plan _ s d := (proposal C s d.val).map Except.ok
  install w hr _ s d p _ :=
    if proposal C s d.val == some p then some (install C c.rules w hr s d p) else none }

/-- This entire component is disjoint from named value installations. -/
theorem excludes {s d pub} (h : pub.values ≠ []) : Excludes (rules C) s d pub := by
  refine fun _ _ => ⟨fun ⟨record, _⟩ => ?_, fun _ bad => bad⟩
  cases d; cases record <;> exact h rfl

theorem preserves {w s d pub v} (h : (rules C).declaration w s d pub v) : v = w := h.2

end Sites
end Silmaril.Logic.Lem.Library.Numbers
