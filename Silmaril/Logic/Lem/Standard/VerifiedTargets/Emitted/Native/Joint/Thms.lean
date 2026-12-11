module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint

/-! # Preserving equations and consumer satisfaction in a common signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Lem.ToHOL
variable {D : TypeModel} {F G : Fragment} {I : ImportsTable F} {J : ImportsTable G}

namespace ImportsTable

theorem slot_eq_iff (unique : Set.InjOn I.key {r | r ∈ I.instances})
    {r s} (hr : r ∈ I.instances) (hs : s ∈ I.instances) :
    I.slot r = I.slot s ↔ I.key r = I.key s :=
  Proofs.slot_eq_iff unique hr hs

namespace Placement
universe u
variable (p : I.Placement J) {M : @Model D F} {N : @Model D G} (ok : p.Agrees M N)

include ok in
theorem value {a} (v : Closed F a) (hr : refs v ⊆ I.instances) :
    (v.map p.map).value N Fin.elim0 = v.value M Fin.elim0 :=
  Proofs.value p ok v hr

variable (locals : List (Ty 0)) (Z : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (J.layout locals).sign).Mod)
  (R : Representation (J.binding locals) N Fin.elim0 Z.obj.as.object)

include R ok in
theorem sentence_iff (v : Closed F .bool) (hd hr) :
    Isabelle.Pure.Valid Z.obj.as (p.sentence locals v hd hr) ↔ v.value M Fin.elim0 = true := by
  rw [sentence, J.sentence_iff locals N Z R, p.value ok v hr]

include R ok in
theorem equation_iff (b : Branch F) (hd hr) :
    Isabelle.Pure.Valid Z.obj.as (p.equation locals b hd hr) ↔ b.Holds M := by
  refine (J.equation_iff locals N Z R (b.map p.map) _ _).trans ?_
  simp only [Branch.Holds, Branch.map]
  rw [p.value ok b.left (List.append_subset.mp hr).1, p.value ok b.right (List.append_subset.mp hr).2]

end Placement
end ImportsTable

namespace Ground
variable {α ι : Type} {A : α → Ty 0} (J : ImportsTable (fragment A))
  (r : ι → Ref (fragment A) 0) (v : ∀ i, @Val _ D Fin.elim0 (r i).type)

/-- Index all requested specializations, including repeats across
tables. Values may differ at different types of the same name. -/
theorem realizable_iff (unique : Set.InjOn J.key {t | t ∈ J.instances}) (hit : ∀ i, r i ∈ J.instances) :
    (∃ M : @Model D (fragment A), ∀ i, (r i).eval M Fin.elim0 = v i) ↔
      ∀ i j, J.key (r i) = J.key (r j) → HEq (v i) (v j) :=
  Proofs.realizable_iff J r v unique hit

/-- Exactly the same criterion in the target room, with one
carrier identification for all requests. -/
theorem slots_realizable_iff (locals : List (Ty 0))
    (unique : Set.InjOn J.key {t | t ∈ J.instances}) (hit : ∀ i, r i ∈ J.instances) :
    (∃ (Z : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj (J.layout locals).sign).Mod)
      (E : AtomEquiv D (J.layout locals) Fin.elim0 Z.obj.as.object),
      ∀ i, Instances.ofSlots (J.binding locals) E (r i) = v i) ↔
      ∀ i j, J.key (r i) = J.key (r j) → HEq (v i) (v j) := by
  rw [← realizable_iff J r v unique hit]; constructor
  · rintro ⟨Z, E, ok⟩; exact ⟨fromIsabelle J locals Z E, fun i => (eval_ofRead _ _).trans (ok i)⟩
  · rintro ⟨M, ok⟩; obtain ⟨E, h⟩ := J.canonical_alignment locals M
    exact ⟨Isabelle.HOL.model _, E, fun i => (h _ (hit i)).trans (ok i)⟩

end Ground
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
