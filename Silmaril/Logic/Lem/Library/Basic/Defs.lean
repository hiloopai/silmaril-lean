module

public import Silmaril.Logic.Lem.Library.Basic.Operations
public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Linking Basic_classes comparisons on the two prover targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Basic
open Core Elaboration

def Op.publication (o : Op) : Publication := {values := [o.name]}

inductive Specifies (s : Scope) (o : Op) : Surface.DeclNode → Prop where
  | intro {x ty sig} : s.path = ["Basic_classes"] → x.val = o.name →
      s.available o.name = true → SpecifiesIn s.visible ty sig → sig.scheme = o.scheme →
      Specifies s o (.spec x none ty)

def Op.Realized (o : Op) (v : Frame) : Prop :=
  ∃ c : v.frag.Const o.scheme, v.lookup o.key = some ⟨o.scheme, c⟩ ∧
    ∀ δ, o.Law δ (v.runtime o.scheme c δ)

/-- The inequality body is ordinary Lem. Neither notation replaces a
body or assigns a meaning to backend text. -/
def infixToken (t : Surface.Target) (x : String) : Option String :=
  if x = Op.structural.name then some "="
  else if x = "unsafe_structural_inequality" then
    some (if t == .hol then "<>" else "\\<noteq>")
  else none

def notationSite (x : String) : Publication :=
  {metadata := ["target_rep " ++ x], subjects := [["Basic_classes", x]]}

inductive Declaration (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Frame → Prop where
  | value {o d v} : Specifies s o d → w.lookup o.key = none → o.Realized v →
      Declaration t w s d o.publication v
  | printer {id token dst} : (t == dst) = true → s.path = ["Basic_classes"] → infixToken t id.val = some token →
      s.visible.Resolves [id.val] (s.key id.val) → Directives.Linker.locked t s.visible ⟨id, []⟩ (s.key id.val) = false →
      (w.lookup (s.key id.val)).map Sigma.fst = some Op.structural.scheme →
      Declaration t w s (.directive (.termRep dst .function ⟨id, []⟩ [] (.operator .default token)))
        (notationSite id.val) w

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Adapter.prover t = true ∧ Declaration t w s d.val p v

def operation? (x : String) := [Op.structural, .pairBy].find? (·.name == x)

def proposal (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option Publication := do
  guard (s.path == ["Basic_classes"] && Adapter.prover t && active t d.val)
  match d.val with
  | .spec x .. => return (← operation? x.val).publication
  | .directive (.termRep _ .function ⟨id, []⟩ ..) =>
    guard (infixToken t id.val).isSome
    return notationSite id.val
  | _ => none

variable {t : Surface.Target} {r : Rules} {D : TypeModel}

/-- The source checker and term builder are executable for any certified
symbol map. They never apply the polymorphic comparator during installation. -/
def install (inc : (rules t).Included r) (ht : Adapter.prover t = true)
    (w : World) (hr : w.rules = some r) (q : Option (@Sugar.Full w.types _ w.runtime))
    (s : Scope) (d : Surface.Decl) (p : Publication) : Check (Installation w s d p) :=
  match d with
  | ⟨span, .spec x none ty⟩ => do
    let some o := operation? x.val | reject span "unknown Basic_classes comparison"
    (signatureIn s.visible (1 + span.stop.offset - span.start.offset) ty).bind fun ⟨sig, hsig⟩ =>
      letI := Adapter.sameScheme
      if h : s.path = ["Basic_classes"] ∧ x.val = o.name ∧ s.available o.name = true ∧
          sig.scheme = o.scheme ∧ p = o.publication then
        match fresh : w.lookup o.key with
        | some _ => reject span "duplicate Basic_classes comparison"
        | none => do
          let L := Sugar.Library.mk (w.dataIncludes hr rfl) (w.listsIncludes hr rfl)
          let some ⟨u, law⟩ := compile L q o
            | reject span "structural equality needs a full predicate interpretation"
          let v := w.extend o.key o.scheme u
          have value : o.Realized v.frame := ⟨.inr .fresh, ite_eq_left rfl, law⟩
          have origin : Specifies s o (.spec x none ty) := .intro h.1 h.2.1 h.2.2.1 hsig h.2.2.2.1
          return ⟨v, .add w o.key o.scheme u fresh, r, hr, inc.2.2.1 _ _ _ _ _
            ⟨ht, h.2.2.2.2.symm ▸ .value origin fresh value⟩⟩
      else reject span "invalid Basic_classes comparison specification"
  | ⟨span, .directive (.termRep dst .function ⟨id, []⟩ [] (.operator .default token))⟩ => do
    (s.visible.resolve span [id.val]).bind fun ⟨k, resolved⟩ => do
      if h : (t == dst) = true ∧ s.path = ["Basic_classes"] ∧ infixToken t id.val = some token ∧
          k = s.key id.val ∧ Directives.Linker.locked t s.visible ⟨id, []⟩ k = false ∧
          (w.lookup k).map Sigma.fst = some Op.structural.scheme ∧ p = notationSite id.val then
        return ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ ⟨ht, by
          obtain ⟨on, owner, sign, rfl, free, found, rfl⟩ := h
          exact .printer on owner sign resolved free found⟩⟩
      else reject span "invalid Basic_classes comparison notation"
  | d => reject d.span "unexpected Basic_classes comparison declaration"

def hooks (inc : (rules t).Included r) (full? : Option (@Sugar.Full D _ (r.basis D).reference)) :
    Hooks (some r) D where
  plan t s d := (proposal t s d).map Except.ok
  install w hr hd s d p _ :=
    if ht : Adapter.prover t then
      if proposal t s d == some p then
        let q : Option (@Sugar.Full D _ (w.runtimeAt hd)) := full?.map fun full =>
          ⟨full.hom.comp (w.includes hr hd).hom, (includeThrough (w.includes hr hd) full).agrees⟩
        some (install inc ht w hr (by cases hd; exact q) s d p)
      else none
    else none

def adapter (t : Surface.Target) (D : TypeModel) : Elaboration.Adapter (rules t) D :=
  fun _ i => hooks i.rules none

end Silmaril.Logic.Lem.Library.Basic
