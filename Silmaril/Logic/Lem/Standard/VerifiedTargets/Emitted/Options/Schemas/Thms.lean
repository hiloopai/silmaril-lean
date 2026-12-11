module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Maybe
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

/-- No scheme here has a hidden parameter. A kernel name and the
instantiated type determine the declaration and all its arguments. -/
theorem typed_key_injective {n} (isa : Bool) :
    Function.Injective (fun r : Ref fragment n => (key isa r.sym, r.type)) :=
  Proofs.typed_key_injective isa

/-- Agreement on the overlap for any occurrence with the same typed key. -/
theorem agrees_of_key {w} (L : Options.Inputs w) {isa} (r : Ref Options.fragment 0)
    (hr : r ∈ (table isa).instances) (s : Ref fragment 0)
    (same : (key isa s.sym, s.type) = ((table isa).name r, r.type)) :
    letI := w.types
    HEq (s.eval (model (coordinates rfl L.valid)) Fin.elim0) (r.eval (Options.model L.view) Fin.elim0) := by
  have h := import_agrees L r hr
  have eq := typed_key_injective isa (same.trans h.1.symm)
  subst s; exact h.2

/-- Boolean conjunction is the remaining shared primitive. -/
theorem both_agrees {D : TypeModel} (c : Coordinates D) (isa : Bool) :
    letI := D
    let s : Ref fragment 0 := ⟨_, .both, Fin.elim0⟩
    let r := Boolean.ref (.bin .conj)
    (key isa s.sym, s.type) = ((Boolean.table isa).name r, r.type) ∧
      s.eval (model c) Fin.elim0 = r.eval Library.Boolean.model Fin.elim0 := ⟨rfl, rfl⟩

section
variable {w : Elaboration.World} (L : Options.Inputs w)
  (r : Ref Options.fragment 0) (s : Ref fragment 0)

open HOL4.FromLem in
/-- Use the HOL4 agreement returned by `Joint.hol4` under any binders. -/
theorem hol4_overlap {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
    (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ w.types B N.families)
    (hr : r ∈ (table false).instances)
    (ok : Globals.AgreesAt (Options.declaredGlobals B S) (Options.model L.view) N Fin.elim0 r)
    (same : (key false s.sym, s.type) = ((table false).name r, r.type)) :
    letI := w.types
    ∀ Δ η, HEq (s.eval (model (coordinates rfl L.valid)) Fin.elim0)
      (Instances.hol4 (Options.declaredGlobals B S) N std Δ η r) :=
  fun Δ η => (agrees_of_key L r hr s same).trans
    (heq_of_eq ((Instances.hol4_iff _ N std _ r).mpr ok Δ η).symm)

/-- Use the single shared Isabelle slot at the given specialization. -/
theorem isabelle_overlap (o : Order.Inputs w) (locals : List (Ty 0))
    {N : HOLLight.Model (Joint.table.layout locals).sig}
    (E : Lem.ToHOL.AtomEquiv w.types (Joint.table.layout locals) Fin.elim0 N)
    (hr : r ∈ (table true).instances)
    (ok : ∀ k ∈ Joint.table.instances, (Instances.ofSlots (Joint.table.binding locals) E).agrees
      (Joint.model o.view L.view) k)
    (same : (key true s.sym, s.type) = Joint.table.key (r.map Joint.options.map)) :
    letI := w.types
    HEq (s.eval (model (coordinates rfl L.valid)) Fin.elim0)
      (Instances.ofSlots (Joint.table.binding locals) E (r.map Joint.options.map)) := by
  have hit := ok _ (Joint.options.mem r hr)
  exact (agrees_of_key L r hr s (same.trans (Joint.options.key_eq hr))).trans
    (heq_of_eq (hit.trans (Joint.option_ok _ _ r hr)).symm)

end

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

/-- Matching the nominal header within the link's preparation
identifies its option interpretation. -/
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
