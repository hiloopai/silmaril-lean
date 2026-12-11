module

public import OrderingBatch
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms
meta import Lean.Util.CollectAxioms

/-! # All comparator instances and client propositions in one Isabelle/HOL model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
open Lem.ToHOL
open scoped Shallow
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
attribute [local irreducible] linked client installed terms
noncomputable section

theorem selection : OrderingInput.target = .isabelle := rfl

theorem unique : Set.InjOn I.key {r | r ∈ I.instances} :=
  fun _ hx _ hy => List.inj_on_of_nodup_map (show (I.instances.map I.key).Nodup by decide +kernel) hx hy

theorem same_slot {r s} (hr : r ∈ I.instances) (hs : s ∈ I.instances) :
    I.slot r = I.slot s ↔ I.key r = I.key s :=
  ImportsTable.slot_eq_iff unique hr hs

abbrev Room := ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod
def premises := I.premises locals specification domains
def sentence (v : Closed F .bool) (hv : v ∈ terms) :=
  I.sentence locals v (fun _ h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, h⟩))
    (fun _ h => coverage (List.mem_flatMap.mpr ⟨v, hv, h⟩))

variable (Z : Room) (E : AtomEquiv D (I.layout locals) Fin.elim0 Z.obj.as.object)
def initialSlots := ∀ r ∈ base, (Instances.ofSlots (I.binding locals) E).agrees M r

theorem determined (init : initialSlots Z E) :
    (∀ p ∈ premises, Isabelle.Pure.Valid Z.obj.as p) ↔
      ∀ r ∈ I.instances, AgreesAt (Ground.fromIsabelle I locals Z E) M r :=
  Ground.isabelle_equations_iff _ _ _ E specification domains init

private theorem aligned_sentence {D : Core.TypeModel} (I : ImportsTable F) (M : @Core.Model D F)
    (ls : List (Core.Ty 0)) (Z : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj (I.layout ls).sign).Mod)
    (E : AtomEquiv D (I.layout ls) Fin.elim0 Z.obj.as.object)
    (ok : ∀ r ∈ I.instances, AgreesAt (Ground.fromIsabelle I ls Z E) M r)
    (v : Closed F .bool) (hd hr) :
    Isabelle.Pure.Valid Z.obj.as (I.sentence ls v hd hr) ↔ v.value M Fin.elim0 = true := by
  classical
  let R := transferSlots (Ground.repIsabelle I ls Z E) (fun r hr => ok r (List.mem_dedup.mp hr))
  exact I.sentence_iff ls M Z R v hd hr

theorem consumers_iff (init : initialSlots Z E) (laws : ∀ p ∈ premises, Isabelle.Pure.Valid Z.obj.as p)
    (v : Closed F .bool) (hv : v ∈ terms) :
    Isabelle.Pure.Valid Z.obj.as (sentence v hv) ↔ verdict v = true :=
  aligned_sentence I M locals Z E ((determined Z E init).mp laws) v _ _

theorem joint :
    ∃ (Z : Room) (E : AtomEquiv D (I.layout locals) Fin.elim0 Z.obj.as.object),
      initialSlots Z E ∧ (∀ p ∈ premises, Isabelle.Pure.Valid Z.obj.as p) ∧
      ∀ v (hv : v ∈ terms), Isabelle.Pure.Valid Z.obj.as (sentence v hv) ↔ verdict v = true := by
  obtain ⟨Z, E, same, eqs⟩ := I.isabelle_exists locals specification domains
  have init : initialSlots Z E := fun r hr => same r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  exact ⟨Z, E, init, eqs, consumers_iff Z E init eqs⟩

run_elab do
  for thm in [``same_slot, ``joint, ``determined, ``consumers_iff] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
