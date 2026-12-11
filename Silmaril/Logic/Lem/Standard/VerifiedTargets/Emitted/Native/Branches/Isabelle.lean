module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Defs

/-! # Compile an entire table of native equations and consumers in one Isabelle/HOL room -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Lem.ToHOL
universe u
section
variable {D : TypeModel} {F : Fragment} {l : Layout 0} (b : Binding F l)
  {N : HOLLight.Model.{u} l.sig} (A : AtomEquiv D l Fin.elim0 N)

/-- Invert the carrier map on the value of the *declared* constant.
An absent slot has no effect on a covered expression. -/
noncomputable def Instances.ofSlots : Instances D F := by
  classical
  exact fun r => if h : r ∈ b.refs then
    (A.encode (HOLLight.Carrier.assignment []) r.type (b.covers h)).symm
      (N.constant (b.refs.idxOf r) _ (b.lookup (List.getElem?_idxOf h)) [])
    else (r.type.denote Fin.elim0).point

end

namespace ImportsTable

variable {F : Fragment} (I : ImportsTable F) (locals : List (Ty 0))

/-- Sufficient binder types for an entire batch, shared across
the branch axioms and all the accepted consumer readbacks. -/
def batchDomains (bs : List (Branch F)) (rows : List Fields) :=
  bs.flatMap Branch.domains ++ (rows.filterMap fun xs => read I (xs.take 4) .bool xs).flatMap Lem.ToHOL.domains

theorem domains_of_read {bs rows xs v} (hit : xs ∈ rows) (h : read I (xs.take 4) .bool xs = some v) :
    domains v ⊆ I.batchDomains bs rows :=
  fun _ hd => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_filterMap.mpr ⟨xs, hit, h⟩, hd⟩)

noncomputable section
open Classical

def layout : Layout 0 := makeLayout locals I.instances.dedup
def binding : Binding F (I.layout locals) := ⟨I.instances.dedup, rfl⟩

/-- Both the equations and their consumers use the same ground
specialization of the qualified import, even under a binder. -/
def slot (r : Ref F 0) := I.instances.dedup.idxOf r

theorem name_slot {r : Ref F 0} (hr : r ∈ I.instances) :
    (I.binding locals).refs[I.slot r]?.map (fun s => (I.name s, s.type)) = some (I.name r, r.type) := by
  rw [show (I.binding locals).refs[I.slot r]? = some r from List.getElem?_idxOf (List.mem_dedup.mpr hr)]
  rfl

def emit {a} (v : Closed F a) := Lem.ToHOL.emit (I.layout locals).types (fun _ r => I.slot r) 0 0 v

theorem represents {a} (v : Closed F a) (hd : domains v ⊆ locals) (hr : refs v ⊆ I.instances) :
    Represents (I.binding locals) 0 v (I.emit locals v) :=
  represents_shared _ _ (fun _ hx => makeLayout_covers (hd hx)) (fun _ hx => List.mem_dedup.mpr (hr hx))

theorem emptyFits : Fits (I.layout locals).types (Fin.elim0 : Ctx 0 0) [] :=
  Fits.empty fun i => i.elim0

def sentence (v : Closed F .bool) (hd : domains v ⊆ locals) (hr : refs v ⊆ I.instances) :=
  Isabelle.HOL.translate ((I.represents locals v hd hr).sequent (I.emptyFits locals))

def equation (b : Branch F) (hd : b.domains ⊆ locals) (hr : b.refs ⊆ I.instances) :=
  Isabelle.HOL.translate ((I.represents locals b.left (fun _ h => hd (List.mem_append_left _ h))
    (fun _ h => hr (List.mem_append_left _ h))).equation
    (I.represents locals b.right (fun _ h => hd (List.mem_append_right _ h))
    (fun _ h => hr (List.mem_append_right _ h))) (I.emptyFits locals))

variable {D : TypeModel} (K : @Model D F)
  (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod)
  (R : Representation (I.binding locals) K Fin.elim0 N.obj.as.object)

include R in
theorem equation_iff (b : Branch F) (hd hr) :
    Isabelle.Pure.Valid N.obj.as (I.equation locals b hd hr) ↔ b.Holds K :=
  ((Isabelle.HOL.sequentCorridor _).sat N _).trans
    ((R.equation_iff _ _ _).trans ⟨fun h => h _, fun h xs => by
      cases (show xs = (fun i => i.elim0) from funext fun i => i.elim0); exact h⟩)

include R in
theorem sentence_iff (v : Closed F .bool) (hd hr) :
    Isabelle.Pure.Valid N.obj.as (I.sentence locals v hd hr) ↔ v.value K Fin.elim0 = true :=
  ((Isabelle.HOL.sequentCorridor _).sat N _).trans
    ((R.sat_iff _ _).trans ⟨fun h => h _, fun h xs => by
      cases (show xs = (fun i => i.elim0) from funext fun i => i.elim0); exact h⟩)

variable {M : @Model D F} {base bs}
  (s : Branch.Specifies I M base bs) (dom : bs.flatMap Branch.domains ⊆ locals)

def premises : Set (Isabelle.Pure.Sentence (I.layout locals).sign) :=
  Set.range fun b : {b // b ∈ bs} => I.equation locals b.val
    (fun _ hx => dom (List.mem_flatMap.mpr ⟨b.val, b.property, hx⟩))
    (fun _ hx => s.covered (List.mem_flatMap.mpr ⟨b.val, b.property, hx⟩))

include R in
theorem premises_iff :
    (∀ p ∈ I.premises locals s dom, Isabelle.Pure.Valid N.obj.as p) ↔ ∀ b ∈ bs, b.Holds K := by
  constructor
  · intro h b hb; exact (I.equation_iff locals K N R b _ _).mp (h _ ⟨⟨b, hb⟩, rfl⟩)
  · rintro h _ ⟨⟨b, hb⟩,rfl⟩; exact (I.equation_iff locals K N R b _ _).mpr (h b hb)

/-- The aligned interpretation witnesses these premises jointly. -/
theorem consistent :
    ∀ p ∈ I.premises locals s dom, Isabelle.Pure.Valid
      (Isabelle.HOL.expand ((I.binding locals).model M Fin.elim0)) p :=
  (I.premises_iff locals M (Isabelle.HOL.model _) ((I.binding locals).representation M Fin.elim0) s dom).mpr
    ((s.iff M).mpr (fun _ _ => rfl)).2

end
end ImportsTable

theorem ClaimTable.Observation.domains {F t ss k xs bs rows} {d : Standard.Linked t ss}
    {T : ClaimTable d.development.world F} {q : Shallow.NamedClaim d.development k}
    (c : T.Observation q xs) (hit : xs ∈ rows) :
    Lem.ToHOL.domains c.checked.term ⊆ T.names.batchDomains bs rows := by
  have h := c.checked.decoded
  rw [Subject.decode, c.checked.fields.1, Option.bind_some] at h
  exact T.names.domains_of_read hit h

variable {α : Type} {A : α → Ty 0} {D : TypeModel}
  (I : ImportsTable (Ground.fragment A)) (locals : List (Ty 0))
  (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod)
  (E : AtomEquiv D (I.layout locals) Fin.elim0 N.obj.as.object)

noncomputable def Ground.fromIsabelle := Ground.ofRead (Instances.ofSlots (I.binding locals) E)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
