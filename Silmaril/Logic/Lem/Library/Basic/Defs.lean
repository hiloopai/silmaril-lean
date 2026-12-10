module

public import Silmaril.Logic.Lem.Library.Basic.Operations
public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Linking Basic_classes comparisons on the two prover targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Basic
open Core Elaboration

def structuralSite : Publication := {values := [Op.structural.name]}

/-- The prover targets have no body for this specification. The pair algorithm
is available separately, without adding a prover symbol. -/
def pairSite (sig : Signature) : Publication :=
  Unavailable.specPub Op.pairBy.name none sig

def Op.publication (o : Op) (sig : Signature) : Publication :=
  match o with
  | .structural => structuralSite
  | .pairBy => pairSite sig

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
  | value {d v} : Specifies s .structural d → w.lookup Op.structural.key = none →
      Op.structural.Realized v → Declaration t w s d structuralSite v
  | unavailable {d sig} : Specifies s .pairBy d →
      Unavailable.Effect t s d (pairSite sig) ∧ sig.scheme = Op.pairBy.scheme ∧ w.lookup Op.pairBy.key = none →
      Declaration t w s d (pairSite sig) w
  | printer {id token dst} : (t == dst) = true → s.path = ["Basic_classes"] → infixToken t id.val = some token →
      s.visible.Resolves [id.val] (s.key id.val) → Directives.Linker.locked t s.visible ⟨id, []⟩ (s.key id.val) = false →
      (w.lookup (s.key id.val)).map Sigma.fst = some Op.structural.scheme →
      Declaration t w s (.directive (.termRep dst .function ⟨id, []⟩ [] (.operator .default token)))
        (notationSite id.val) w

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Adapter.prover t = true ∧ Declaration t w s d.val p v

def operation? (x : String) := [Op.structural, .pairBy].find? (·.name == x)

def proposal (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option (Check Publication) := do
  guard (s.path == ["Basic_classes"] && Adapter.prover t && active t d.val)
  match d.val with
  | .spec x _ ty =>
    let o ← operation? x.val
    return (signatureIn s.visible (1 + d.span.stop.offset - d.span.start.offset) ty).map
      fun sig => o.publication sig.val
  | .directive (.termRep _ .function ⟨id, []⟩ ..) =>
    guard (infixToken t id.val).isSome
    return .ok (notationSite id.val)
  | _ => none

variable {t : Surface.Target} {r : Rules} {D : TypeModel}

def installOp (inc : (rules t).Included r) (ht : Adapter.prover t = true)
    (w : World) (hr : w.rules = some r) (q : Option (@Sugar.Full w.types _ w.runtime))
    (s : Scope) (span : Surface.Span) (p : Publication) {x ty sig} (checked : SpecifiesIn s.visible ty sig) :
    (o : Op) → w.lookup o.key = none → Specifies s o (.spec x none ty) → sig.scheme = o.scheme →
      p = o.publication sig → Check (Installation w s ⟨span, .spec x none ty⟩ p)
  | .pairBy, fresh, origin, shape, pub =>
    have effect : Unavailable.Effect t s (.spec x none ty) (pairSite sig) := by
      cases origin with | intro _ name _ _ _ => rw [pairSite, ← name]; exact .spec checked
    .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ ⟨ht, pub.symm ▸ .unavailable origin ⟨effect, shape, fresh⟩⟩⟩
  | .structural, fresh, origin, _, pub => do
    let L := Sugar.Library.mk (w.dataIncludes hr rfl) (w.listsIncludes hr rfl)
    let some q := q | reject span "structural equality needs a full predicate interpretation"
    let u := structural L q
    let v := w.extend Op.structural.key Op.structural.scheme u
    have value : Op.structural.Realized v.frame := ⟨.inr .fresh, rfl, structural_law L q⟩
    return ⟨v, .add w _ _ u fresh, r, hr, inc.2.2.1 _ _ _ _ _ ⟨ht, pub.symm ▸ .value origin fresh value⟩⟩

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
          sig.scheme = o.scheme ∧ p = o.publication sig then
        match fresh : w.lookup o.key with
        | some _ => reject span "duplicate Basic_classes comparison"
        | none => do
          have origin : Specifies s o (.spec x none ty) := .intro h.1 h.2.1 h.2.2.1 hsig h.2.2.2.1
          installOp inc ht w hr q s span p hsig o fresh origin h.2.2.2.1 h.2.2.2.2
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
  plan := proposal
  install w hr hd s d p _ :=
    if ht : Adapter.prover t then
      if (proposal t s d).bind Except.toOption == some p then
        let q : Option (@Sugar.Full D _ (w.runtimeAt hd)) := full?.map fun full =>
          ⟨full.hom.comp (w.includes hr hd).hom, (includeThrough (w.includes hr hd) full).agrees⟩
        some (install inc ht w hr (by cases hd; exact q) s d p)
      else none
    else none

def adapter (t : Surface.Target) (D : TypeModel) : Elaboration.Adapter (rules t) D :=
  fun _ i => hooks i.rules none

end Silmaril.Logic.Lem.Library.Basic
