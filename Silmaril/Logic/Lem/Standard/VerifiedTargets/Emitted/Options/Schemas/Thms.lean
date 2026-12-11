module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas

/-! # All-type adequacy of the four native Maybe propositions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
open Core Library.Structural Shallow.MaybeClaims

variable {D : TypeModel} {old : List TypeCtor} {G : Datatype.Group (Maybe.header old)}
  (e : G = Maybe.group old) (h : G.Realizes D) (A B : HOL.Pointed)

theorem inputs_unique {t ss} {d : Standard.Linked t ss} {L : Options.Inputs d.development.world}
    (ok : Options.inputs? d = some L) : Standard.Variant.Unique d.prepared.groups (Maybe.schema L.old) :=
  Proofs.inputs_unique ok

theorem coordinates_bit {w} (L : Options.Inputs w) :
    (coordinates rfl L.valid bit).symm = L.view := rfl

theorem specializes (isa : Bool) (o : Options.Op) (ho : o ≠ .ne) :
    (key isa (specialize o ho).sym, (specialize o ho).type) = (name isa o, (ref o).type) := by
  cases o <;> first | exact (ho rfl).elim | rfl

theorem imported {isa} {r : Ref Options.fragment 0} (hr : r ∈ (table isa).instances) :
    Ground.op r.sym ≠ .ne := by
  obtain ⟨o, h, rfl⟩ := List.mem_map.mp hr
  intro bad; cases bad; cases isa <;> simp at h

/-- The ground table and its polymorphic presentation agree on the
qualified name, instantiated type and denotation, even for equality. -/
theorem import_agrees {w} (L : Options.Inputs w) {isa} (r : Ref Options.fragment 0)
    (hr : r ∈ (table isa).instances) :
    letI := w.types
    let s := specialize (Ground.op r.sym) (imported hr)
    (key isa s.sym, s.type) = ((table isa).name r, r.type) ∧
      HEq (s.eval (model (coordinates rfl L.valid)) Fin.elim0) (r.eval (Options.model L.view) Fin.elim0) := by
  obtain ⟨o, h, rfl⟩ := List.mem_map.mp hr
  exact ⟨specializes isa o _, Proofs.specializes_eval L o _⟩

/-- Boolean conjunction is the remaining shared primitive. -/
theorem both_agrees {D : TypeModel} (c : Coordinates D) (isa : Bool) :
    letI := D
    let s : Ref fragment 0 := ⟨_, .both, Fin.elim0⟩
    let r := Boolean.ref (.bin .conj)
    (key isa s.sym, s.type) = ((Boolean.table isa).name r, r.type) ∧
      s.eval (model c) Fin.elim0 = r.eval Library.Boolean.model Fin.elim0 := ⟨rfl, rfl⟩

theorem absent_eq : coordinates e h A none = nothing e h A := Proofs.absent_eq e h A

theorem present_eq (v : A.carrier) : coordinates e h A (some v) = just e h A v :=
  Proofs.present_eq e h A v

theorem elim_eq {T : Type} (d : T) (f : A.carrier → T) (o : Input D A) :
    ((coordinates e h A).symm o).elim d f = cases e h A d f o :=
  Proofs.elim_eq e h A d f o

theorem map_eq (f : A.carrier → B.carrier) (o : Input D A) :
    coordinates e h B (((coordinates e h A).symm o).map f) =
      cases e h A (nothing e h B) (fun v => just e h B (f v)) o :=
  Proofs.map_eq e h A B f o

theorem bind_eq (o : Input D A) (f : A.carrier → Input D B) :
    coordinates e h B (((coordinates e h A).symm o).bind ((coordinates e h B).symm ∘ f)) =
      cases e h A (nothing e h B) f o :=
  Proofs.bind_eq e h A B o f

/-- A detected input and a group with the same nominal header in
the very same preparation induce the same interpretation. -/
theorem interpretation_of_inputs {t ss} (d : Standard.Linked t ss) (p : Standard.Prepared t) (prep : d.prepared = p)
    (f : Datatype.Adapter.Family) (mem : f ∈ p.groups.families)
    (old : List TypeCtor) (hdr : f.schema.header = Maybe.header old)
    {G : Datatype.Group (Maybe.header old)}
    (e : G = Maybe.group old) (h : G.Realizes p.types)
    (L : Options.Inputs d.development.world) (ok : Options.inputs? d = some L) :
    interpretation rfl L.valid = interpretation e h :=
  Proofs.interpretation_of_inputs d p prep f mem old hdr e h L ok

/-- Compare the operations and quantified bodies, independently of
the proofs that the linked source propositions hold. -/
theorem comparison (isa : Bool) (l : Law) :
    (l.sentence isa).holds (interpretation e h) ↔ l.source e h :=
  Proofs.comparison e h isa l

open HOL4.FromLem in
theorem hol4_iff (l : Law) (V : Family.Supply) :
    Family.family.holds (interpretation e h) (Family.sentence V (l.sentence false)) ↔ l.source e h :=
  (Family.sat_iff ..).trans (comparison e h false l)

theorem isabelle_iff (l : Law) :
    (ToIsabelle.translate (l.sentence true)).holds (ToIsabelle.expand (interpretation e h)) ↔ l.source e h := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand, comparison]

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
