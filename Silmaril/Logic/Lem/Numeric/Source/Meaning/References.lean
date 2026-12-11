module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Symbolic
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Reference
public import Silmaril.Logic.Lem.Classes.Reconstruction.Dictionaries
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Closed

/-! # Dictionary and family meanings in a specialized Lem scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (Model TypeModel TyEnv Val)
open Elaboration (Frame Namespace World)
open Classes.Adapter (numeralClass conversion)
open Numeric.Adapter.Constrained (Slots Use Refers bindings)

variable {ns : Namespace} {w : Frame} {ps : List String} {s : Signature}
  {ν : Assignment s.params.sizes.length} {T : TypeModel}

/-- The absolute Num.Numeral method and the factory table must be
visible in the world that supplies the conversion. -/
inductive Visible (ns : Namespace) : (w : Frame) → List (Classes.Entry w.frag) → Prop where
  | mk (v : World) {r} (hr : v.rules = some r) (m : Elaboration.NoteMap Classes.Adapter.Note r.Note) {rs} :
      Classes.Adapter.HasNumerals v (Classes.Adapter.inventory ((v.notesFor hr).filterMap m.get?) ns).context ns →
      Classes.Adapter.Installed v (Classes.Adapter.inventory ((v.notesFor hr).filterMap m.get?) ns).context.factories rs →
      Visible ns v.frame rs

/-- The dictionary, independent of a proposed result term or raw
payload. A closed selection has a value at every ordinary assignment. -/
structure Number (w : Frame) (ns : Namespace) {n : Nat} (a : Core.Ty n) where
  base : TypeModel
  scalar : w.types = Library.Scalar.types base
  entries : List (Classes.Entry w.frag)
  visible : Visible ns w entries
  concrete : Classes.isParam a = false
  evidence : Classes.Evidence w.frag ⟨numeralClass, a⟩
  selected : Classes.Selected entries evidence
  closed : letI := Library.Scalar.types base
    ∀ δ, (evidence.interpret (w.runtimeAt scalar) δ (fun _ => none)).isSome

theorem Number.closedAt {n} {a : Core.Ty n} (p : Number w ns a)
    (M : @Model (Library.Scalar.types p.base) w.frag) (δ : TyEnv n) :
    (p.evidence.interpret M δ (fun _ => none)).isSome :=
  Proofs.closed p.evidence _ M δ (p.closed δ)

def Number.valueAt {n} {a : Core.Ty n} (p : Number w ns a) (hd : w.types = T)
    (M : @Model w.types w.frag) (δ : TyEnv n) (k : Nat) : @Val n T δ a :=
  letI := Library.Scalar.types p.base
  let d := (p.evidence.interpret (p.scalar ▸ M) δ (fun _ => none)).get (p.closedAt _ δ)
  let out := (Classes.Dictionary.get δ d conversion : Nat → Val δ a) k
  Eq.ndrec (motive := fun U => @Val n U δ a) out (p.scalar.symm.trans hd)

def Number.value {n} {a : Core.Ty n} (p : Number w ns a) (hd : w.types = T) (δ : TyEnv n) (k : Nat) :
    @Val n T δ a :=
  p.valueAt hd w.runtime δ k

/-- A visible, unshadowed use with total dictionary resolution. The
class judgment specifies the selected factories and the invoked field
or qualified symbol. It makes no mention of a proposed lowering. -/
def Invokes {v : World} (b : Adapter.Constrained.Scope v) (ds : Slots s) (ls : Locals s)
    (u : Use v.frag s) (ok : Satisfies s.scheme.ranges ν)
    (M : @Model T v.frag) (δ : TyEnv s.params.types.length) (ρ : @Core.Env _ _ T δ (ctx ls ν)) :
    @Val _ T δ (u.type.erase ν) → Prop :=
  letI := T
  let r := u.atSize ν ok
  Classes.Denotes M b.entries δ ((bindings ds ls ν).values ρ) (r.val.term r.property) ρ

/-- The shared class forest, specialized in the numeric scope. Its
abstract leaves have typed slots among the surrounding binders. -/
abbrev Forest {v : World} (ds : Slots s) (ls : Locals s)
    (u : Use v.frag s) (ok : Satisfies s.scheme.ranges ν) :=
  let r := (u.atSize ν ok).val
  Classes.Reconstruction.Arguments (bindings ds ls ν) r.sym r.args

inductive Methods {v : World} (b : Adapter.Constrained.Scope v) (ds : Slots s)
    (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) :
    Site s.params.types → {n : Nat} → (Fin n → Site s.params.types) → Type 1 where
  | ref {ls p} (u : Use v.frag s) (args : Forest ds ls u ok) :
      (names ls).finIdxOf? p.root.val = none → Refers b p u →
      (∀ i, Classes.Selected b.entries (args.tree i)) →
      Methods b ds ν ok (place ν ls (.ident p) u.type) Fin.elim0

def Methods.value {v : World} {b : Adapter.Constrained.Scope v} {ds : Slots s}
    {ok : Satisfies s.scheme.ranges ν} (M : @Model T v.frag) : Meanings T (Methods b ds ν ok)
  | δ, _, _, _, .ref (ls := ls) u args _ _ _, _, ρ =>
    letI := T
    show Val δ (u.type.erase ν) from (u.atSize ν ok).property ▸ args.meaning M δ ((env ν δ ls).symm ρ)

/-- Two atomic rules specific to declarations. Forwarding uses the exact
source spine with distinct ordered binders, including all hidden indices. -/
inductive Atoms (w : Frame) (ns : Namespace) (s : Signature) (ν : Assignment s.params.sizes.length) :
    Site s.params.types → {n : Nat} → (Fin n → Site s.params.types) → Type 1 where
  | numeral {ls raw k a} : Number w ns (a.erase ν) → Atoms w ns s ν (place ν ls (.lit (.num raw k)) a) Fin.elim0
  | forward {e} : Adapter.Forward w ns e s → Atoms w ns s ν (place ν [] e s.scheme.body) Fin.elim0

def Atoms.valueAt (hd : w.types = T) (M : @Model w.types w.frag)
    (ok : Satisfies s.scheme.ranges ν) : Meanings T (Atoms w ns s ν)
  | δ, _, _, _, .numeral (k := k) p, _, _ => p.valueAt hd M δ k
  | δ, _, _, _, .forward f, _, _ => (hd ▸ M : @Model T w.frag) _ (f.family.symbol ν ok) δ

def Atoms.value (hd : w.types = T) (ok : Satisfies s.scheme.ranges ν) : Meanings T (Atoms w ns s ν) :=
  Atoms.valueAt hd w.runtime ok

def references (w : Frame) (ns : Namespace) (s : Signature) (ν : Assignment s.params.sizes.length)
    (X : Forms s.params.types) : Forms s.params.types :=
  Forms.sum (Instances (Instances.present w) ns s.params.types) (Forms.sum (Atoms w ns s ν) X)

/-- Interpret lexical and family references, including numeral dictionaries,
at the supplied incoming assignment. Carriers and source selection are fixed. -/
noncomputable def valuesAt (hd : w.types = T) (M : @Model w.types w.frag)
    (ok : Satisfies s.scheme.ranges ν) {X : Forms s.params.types}
    (μ : Meanings T X) : Meanings T (references w ns s ν X) :=
  letI := T
  fun δ => Handler.sum (Instances.value (Instances.interpretation (hd ▸ M)) δ)
    (Handler.sum (Atoms.valueAt hd M ok δ) (μ δ))

noncomputable def values (hd : w.types = T) (ok : Satisfies s.scheme.ranges ν) {X : Forms s.params.types}
    (μ : Meanings T X) : Meanings T (references w ns s ν X) :=
  valuesAt hd w.runtime ok μ

end Silmaril.Logic.Lem.Numeric.Source.Meaning
