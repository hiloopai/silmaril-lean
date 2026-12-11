module

public import Silmaril.Logic.Lem.Library.Collections.Installation.Defs
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Reading type-only comparison and extremum specifications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Installation
open Core Elaboration
open Classes.Reconstruction.Declarations (Recorded prior)
open Elaboration.Unavailable (specPub qualifiedPub)
open Reconstruction.Whole (Contract InstallReaderAt operands)

variable {D : TypeModel} {t : Surface.Target} {r : Rules} (lib : Supply D)
    (cls : Component (Classes.Adapter.rules t) r D) {w v : World}

/-- No expression or foreign operation is installed. For extrema the
one new note retains the qualified profile at this precise site. -/
inductive Missing (o : Op) (s : Scope) :
    {w v : World} → Extension w v → Surface.Decl → Publication → Prop where
  | plain {w l x ty sig} : lib o = none → s.key x.val = o.slot.key →
      Unavailable.Records t w.frame s (.spec x none ty) (specPub x.val none sig) →
      Missing o s (.id w) ⟨l, .spec x none ty⟩ (specPub x.val none sig)
  | extremum {w l x ty sig} (hr : w.rules = some r) (n : NoteType w.rules) :
      lib o = none → s.key x.val = o.slot.key →
      Unavailable.Extrema t w.frame s (.spec x none ty) (qualifiedPub x.val sig) →
      Origin t s (prior cls hr s) o (.spec x none ty) →
      Recorded cls hr (.note w n) (.typeOnly o.slot.key o.profile) →
      Missing o s (.note w n) ⟨l, .spec x none ty⟩ (qualifiedPub x.val sig)

def missing? (hr : w.rules = some r) (o : Op) (s : Scope) (p : Publication) :
    {v : World} → (f : Extension w v) → (d : Surface.Decl) → Option (PLift (Missing lib cls o s f d p))
  | _, .id _, ⟨l, .spec x none ty⟩ => do
    let ⟨sig, src⟩ ← (signatureIn s.visible (1 + (l.stop.offset - l.start.offset)) ty).toOption
    letI := Adapter.sameScheme
    if h : (lib o).isNone ∧ Unavailable.eligible t o ∧ s.key x.val = o.slot.key ∧
        o.slot.ascii = none ∧ s.available x.val ∧ sig.scheme = o.slot.profile.plain ∧
        w.vacant o.slot.key ∧ p = specPub x.val none sig then
      return ⟨by
        obtain ⟨no, elig, key, alt, free, eq, absent, rfl⟩ := h
        simp only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] at absent
        exact .plain (Option.isNone_iff_eq_none.mp no) key (.spec o elig key alt free src eq absent.1 absent.2)⟩
    else none
  | _, .note _ n, ⟨l, .spec x none ty⟩ => do
    let some (_, sig) := p.qualifiedUnavailable | none
    if h : (lib o).isNone ∧ s.key x.val = o.slot.key ∧ p = qualifiedPub x.val sig then
      let ⟨ok⟩ ← (Unavailable.checkExtremum (t := t) w (prior cls hr s) s ⟨l, .spec x none ty⟩ p o).toOption
      let ⟨posted⟩ ← posted? cls hr n (.typeOnly o.slot.key o.profile)
      return ⟨by
        obtain ⟨no, key, rfl⟩ := h
        exact .extremum hr n (Option.isNone_iff_eq_none.mp no) key ok.1 (ok.2 rfl).2 posted⟩
    else none
  | _, _, _ => none

def typeOnly : Contract :=
  fun f s d p _ => ∃ o, Missing lib cls o s f d p

def typeOnlyLaw : Contract.Law (typeOnly lib cls) :=
  fun {w v f _ _ p} _ => p.values = [] ∧ p.families = [] ∧ Development.installs f = false ∧
    HEq v.lookup w.lookup ∧ HEq v.familyAt w.familyAt ∧
    ∀ N : Interpretation v.frag, HEq (N.reduct f.hom) N

variable {lib cls} {o : Op} {s : Scope} {f : Extension w v} {d : Surface.Decl} {p : Publication}

theorem Missing.noOperands (h : Missing lib cls o s f d p) : operands d.val = [] := by cases h <;> rfl

theorem typeOnly_valid (i : Reconstruction.Whole.Installation (typeOnly lib cls) f s d p) :
    typeOnlyLaw lib cls i := by
  obtain ⟨_, h⟩ := i.authorized
  cases h <;> exact ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩

/-- The locked key is absent throughout every separated link containing this job. -/
theorem Missing.absent (h : Missing lib cls o s f d p) {u reg fs z} (b : Build t reg u fs)
    (job : Job.install s d p ∈ b.files.jobs) (sep : b.separated) (pre : Extension z b.world) :
    z.lookup o.slot.key = none ∧ z.familyAt o.slot.key = none := by
  cases h with
  | plain _ key _ => exact Unavailable.absent b job key sep pre
  | extremum _ _ _ key _ _ _ => rw [← key]; exact (b.qualifiedAbsent job rfl sep pre).2.2

def typeOnlyReader (lib : Supply D) (cls : Component (Classes.Adapter.rules t) r D) :
    InstallReaderAt (typeOnlyLaw lib cls) (some r) D :=
  fun {_ s d p} hr _ i => do
    let .spec x .. := d.val | none
    guard (p.unavailable.isSome || p.qualifiedUnavailable.isSome)
    let o ← external? t (s.key x.val)
    let ⟨h⟩ ← missing? lib cls hr o s p i.extension d
    let zero := congrArg List.length h.noOperands
    let a : Reconstruction.Whole.Installation (typeOnly lib cls) i.extension s d p :=
      ⟨fun j => (j.cast zero).elim0, ⟨o, h⟩, fun j => (j.cast zero).elim0⟩
    return ⟨a, typeOnly_valid a⟩

end Silmaril.Logic.Lem.Library.Collections.Installation
