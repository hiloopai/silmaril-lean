module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Pending qualified signatures in a whole Lem file -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification
open Core Elaboration
open Lem.Reconstruction.Whole (Contract InstallReaderAt operands)
open Declarations (prior Recorded)

variable {t : Surface.Target} {r : Rules} {D : TypeModel}
    (inc : Component (Adapter.rules t) r D) {w v : World}

/-- A reservation only prepends the checked specification note.
No symbol, family, equation or alternative expansion is installed. -/
inductive Posted (on : w.rules = some r) (k : Key) (q : Adapter.Spec) :
    {v : World} → Extension w v → Prop where
  | mk (n : NoteType w.rules) :
      inc.notes.get? (cast (congrArg NoteType on) n) = some (.specification k q) →
      Posted on k q ((Extension.id w).comp (.note w n))

structure Reservation (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication) where
  on : w.rules = some r
  name : Surface.Name
  ascii : Option String
  ty : Surface.Scheme
  written : d.val = .spec name ascii ty
  constrained : Source.predicates ty ≠ []
  sig : Source.SignatureIn s.visible ((prior inc on s).constraints s.visible) ty
  reserved : p = Adapter.signatureNames name.val ascii sig
  available : s.available name.val ∧ s.validAlias name.val ascii
  fresh : w.lookup (s.key name.val) = none ∧ w.familyAt (s.key name.val) = none
  posted : Posted inc on (s.key name.val) (sig.sig.params, sig.qualified) f

def contract : Contract := fun f s d p _ => Nonempty (Reservation inc f s d p)

variable {inc} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}
    {on : w.rules = some r} {k : Key} {q : Adapter.Spec} (b : Reservation inc f s d p)

theorem Posted.recorded (h : Posted inc on k q f) : Recorded inc on f (.specification k q) := by
  cases h with | mk n hn =>
    change ((cast (congrArg NoteType on) n :: w.notesFor on).filterMap inc.notes.get?) = _
    erw [List.filterMap_cons, hn]; rfl

theorem Posted.preserves (h : Posted inc on k q f) :
    Development.installs f = false ∧ HEq v.lookup w.lookup ∧ HEq v.familyAt w.familyAt ∧
      ∀ N : Interpretation v.frag, HEq (N.reduct f.hom) N := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩

theorem Posted.absent (h : Posted inc on k q f) (fresh : w.lookup k = none ∧ w.familyAt k = none) :
    v.lookup k = none ∧ v.familyAt k = none := by cases h; exact fresh

theorem Reservation.frozen :
    (prior inc (f.rules_eq.trans b.on) s).spec s b.name.val = some (b.sig.sig.params, b.sig.qualified) := by
  unfold prior; rw [b.posted.recorded]
  change ((prior inc b.on s).add (.specification _ _)).spec s _ = _
  simp [Adapter.Inventory.add, Adapter.Inventory.spec]; rfl

/-- The symbol must be supplied later in the original block. -/
theorem Reservation.discharged {target reg u fs} (a : Build target reg u fs)
    (h : Job.install s d p ∈ a.files.jobs) :
    ∃ c, a.world.lookup (s.key b.name.val) = some ⟨b.sig.qualified.lower, c⟩ :=
  a.pending h (congrArg Publication.pending b.reserved)

theorem Reservation.noOperands (b : Reservation inc f s d p) : operands d.val = [] := by rw [b.written]; rfl

def Reservation.installation : Lem.Reconstruction.Whole.Installation (contract inc) f s d p :=
  ⟨fun j => (j.cast (congrArg List.length b.noOperands)).elim0, ⟨b⟩,
    fun j => (j.cast (congrArg List.length b.noOperands)).elim0⟩

def law (inc : Component (Adapter.rules t) r D) : Contract.Law (contract inc) :=
  fun {_ _ f s d p} i => ∃ b : Reservation inc f s d p, i = b.installation

theorem Reservation.matches : law inc b.installation := ⟨b, rfl⟩

variable (inc)

def posted? (hr : w.rules = some r) (k : Key) (q : Adapter.Spec) :
    {v : World} → (f : Extension w v) → Option (PLift (Posted inc hr k q f))
  | _, .comp (.id _) (.note _ n) =>
    match h : inc.notes.get? (cast (congrArg NoteType hr) n) with
    | some (.specification key spec) =>
      if eq : key = k ∧ spec = q then some ⟨.mk n (by rw [eq.1, eq.2] at h; exact h)⟩ else none
    | _ => none
  | _, _ => none

/-- Compare the dependent fields without transporting the rest of
the publication through their equality proofs during kernel replay. -/
def samePublication (a b : Publication) : Decidable (a = b) :=
  let rest := fun (p : Publication) => { p with pending := none, schemeKeys := [] }
  decidable_of_iff (a.pending = b.pending ∧ a.schemeKeys = b.schemeKeys ∧ rest a = rest b)
    ⟨fun ⟨hp, hk, hr⟩ => by
      change { rest a with pending := a.pending, schemeKeys := a.schemeKeys } =
        { rest b with pending := b.pending, schemeKeys := b.schemeKeys }
      rw [hp, hk, hr], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

def read? (hr : w.rules = some r) (f : Extension w v) (s : Scope) (d : Surface.Decl) (p : Publication)
    (fuel := 256) : Option (Reservation inc f s d p) :=
  match h : d.val with
  | .spec name ascii ty => do
    let k := s.key name.val
    if ok : Source.predicates ty ≠ [] ∧ (s.available name.val ∧ s.validAlias name.val ascii) ∧
        (w.lookup k).isNone ∧ (w.familyAt k).isNone then
      let a ← (Source.signatureIn s.visible ((prior inc hr s).constraints s.visible) fuel ty).toOption
      letI := samePublication p (Adapter.signatureNames name.val ascii a)
      if eq : p = Adapter.signatureNames name.val ascii a then do
        let ⟨posted⟩ ← posted? inc hr k (a.sig.params, a.qualified) f
        return ⟨hr, name, ascii, ty, h, ok.1, a, eq, ok.2.1,
          ⟨Option.isNone_iff_eq_none.mp ok.2.2.1, Option.isNone_iff_eq_none.mp ok.2.2.2⟩, posted⟩
      else none
    else none
  | _ => none

def install (fuel := 256) : InstallReaderAt (law inc) (some r) D :=
  fun {_ s d p} hr _ i => (read? inc hr i.extension s d p fuel).map fun b => ⟨b.installation, b.matches⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification
