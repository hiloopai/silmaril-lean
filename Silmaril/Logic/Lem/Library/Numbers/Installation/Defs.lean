module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Check
public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs

/-! # Original monomorphic `val` jobs in the Lem number and string catalogue -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Installation
open Core Elaboration CrossTarget.Scheduled

variable {D : TypeModel} {w v : World} {C : Catalogue D}

/-- One definition. No hidden notes, primitives, replacement or other export. -/
inductive Defines (k : Key) {sc : Scheme} (body : Body w.frag sc) :
    {v : World} → Extension w v → Prop where
  | add (fresh : w.lookup k = none) : Defines k body (.add w k sc body fresh)

def defines? (k : Key) {sc : Scheme} (body : Body w.frag sc) :
    {v : World} → (f : Extension w v) → Option (PLift (Defines k body f))
  | _, .add _ name sig u fresh none =>
    if h : name = k ∧ sig = sc then by
      obtain ⟨rfl, rfl⟩ := h
      exact (Directives.Linker.sameSyntaxWith w.symbolEq u.erase body.erase).map fun eq =>
        ⟨by cases Term.erase_injective eq.down; exact Defines.add fresh⟩
    else none
  | _, _ => none

/-- The preceding inclusion supplies the reference operation at the designated
runtime. Candidate models may change its denotation. -/
structure Binding (C : Catalogue D) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  op : Op D
  member : op ∈ C.operations
  spec : Specifies C s op d.val
  publication : p = op.publication
  types : w.types = D
  imports : @Pattern.Includes D _ _ (w.runtimeAt types) C.model
  defines : Defines op.key ((op.body member).map imports.hom) f

def check? (C : Catalogue D) (f : Extension w v) (hd : w.types = D)
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) C.model) (s : Scope) (p : Publication) :
    (d : Surface.Decl) → Option (Binding C f s d p)
  | ⟨l, .spec x none ty⟩ =>
    match hit : C.lookup (s.key x.val) with
    | none => none
    | some e => do
      let ⟨sig, hs⟩ ← (signatureIn s.visible (1 + l.stop.offset - l.start.offset) ty).toOption
      let _ := Adapter.sameScheme
      if ok : s.key x.val = e.key ∧ s.available e.name = true ∧ sig.scheme = e.scheme ∧ p = e.publication then
        let mem := List.mem_of_find?_eq_some hit
        let ⟨defn⟩ ← defines? e.key ((e.body mem).map i.hom) f
        return ⟨e, mem, .intro hit ok.1 ok.2.1 hs ok.2.2.1, ok.2.2.2, hd, i, defn⟩
      else none
  | _ => none

/-- Use the same transported table and component as the Standard adapter. -/
def table {t} (plan : Standard.Prepared t) := Standard.numbersAt plan.rationals.eq_types plan.numbers

def atInstallation? {t r s d p} (plan : Standard.Prepared t) (i : Component plan.rules r plan.types)
    (hr : w.rules = some r) (hd : w.types = plan.types) (x : CheckedInstallation w s d p) :
    Option (Binding (table plan) x.extension s d p) :=
  let part := (Component.left (a := plan.numberRules) (b := plan.externalRules) rfl).trans plan.externalPart
  let base := includeThrough (part.trans i).primitives (Basis.onSelf (table plan).model)
  check? (table plan) x.extension hd (includeThrough (w.includes hr hd) base) s p d

def atSite? {t r fs} (plan : Standard.Prepared t) (i : Component plan.rules r plan.types)
    (b : DevelopmentWith r plan.types fs) (a : Site b.world) :
    Option (Binding (table plan) a.install.extension a.scope a.decl a.pub) :=
  atInstallation? plan i (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
    (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install

open Reconstruction.Whole

def contract (C : Catalogue D) : Contract :=
  fun f s d p _ => Nonempty (Binding C f s d p)

variable {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}

theorem Binding.operands_eq (a : Binding C f s d p) : operands d.val = [] := by
  have h := a.spec
  generalize d.val = node at h ⊢
  cases h; rfl

/-- No written RHS at this val. Authorization still requires the original
header and the complete definition transition. -/
def Binding.installation (a : Binding C f s d p) :
    Reconstruction.Whole.Installation (contract C) f s d p :=
  let empty := congrArg List.length a.operands_eq
  ⟨fun i => (Fin.cast empty i).elim0, ⟨a⟩, fun i => (Fin.cast empty i).elim0⟩

def Binding.slot (a : Binding C f s d p) : w.frag.Const a.op.scheme :=
  a.imports.hom _ (.op a.op a.member)

/-- Equality of functions in the candidate's own carriers. Values of
the other slots, even those of the same scheme, are unrestricted. -/
def Binding.Agrees (a : Binding C f s d p) (N : Interpretation v.frag) : Prop :=
  ∃ c, v.lookup a.op.key = some ⟨a.op.scheme, c⟩ ∧
    N.terms _ c = (N.reduct f.hom).terms _ a.slot

/-- Select by the written name, before testing publication, signature or body.
An intercepted specification must not disappear from the audit. -/
def candidate (C : Catalogue D) (s : Scope) : Surface.DeclNode → Option Key
  | .spec x .. => (C.lookup (s.key x.val)).map (fun _ => s.key x.val)
  | _ => none

theorem Binding.selected (a : Binding C f s d p) : candidate C s d.val = some a.op.key := by
  have h := a.spec
  generalize d.val = node at h ⊢
  cases h with | intro hit key _ _ _ => rw [candidate, hit, Option.map_some, key]

/-- An exact census. Each catalogue key must occur once among actual
specification jobs. Each selected occurrence needs its own binding. -/
structure Complete (C : Catalogue D) (xs : List (Site v)) : Prop where
  populated : C.operations ≠ []
  distinct : (C.operations.map Op.key).Nodup
  census : (xs.filterMap fun z => candidate C z.scope z.decl.val).Perm (C.operations.map Op.key)
  checks : ∀ z ∈ xs, (candidate C z.scope z.decl.val).isSome →
    Nonempty (Binding C z.install.extension z.scope z.decl z.pub)

def complete? {t r fs} (plan : Standard.Prepared t) (i : Component plan.rules r plan.types)
    (b : DevelopmentWith r plan.types fs) :
    Option (PLift (Complete (table plan) (sites b.files))) :=
  let C := table plan
  let xs := sites b.files
  let labels := xs.filterMap fun z => candidate C z.scope z.decl.val
  let keys := C.operations.map Op.key
  if h : !C.operations.isEmpty ∧ keys.Nodup ∧ labels.Perm keys then
    if ok : xs.all (fun z => !(candidate C z.scope z.decl.val).isSome || (atSite? plan i b z).isSome) then
      some ⟨⟨by simpa using h.1, h.2.1, h.2.2, fun z mem sel => by
        have yes := List.all_eq_true.mp ok z mem
        exact ⟨(atSite? plan i b z).get (by simpa [C, sel] using yes)⟩⟩⟩
    else none
  else none

end Silmaril.Logic.Lem.Library.Numbers.Installation
