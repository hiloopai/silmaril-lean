module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Library
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Reducts

/-! # Checking imported equations and linked claims in a larger room -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core
open Institution.Metatheory (HolSig)
open CategoryTheory (homOfLE)
universe u

variable {F G : Fragment} {D : TypeModel} {ss k xs}

namespace Joint
variable {t} {d : Standard.Linked t ss} {A : Development.Signature}

/-- On the pinned Standard link, admission fixes the entire old
interpretation. New declarations and their obligations may still vary. -/
theorem source_iff (q : Shallow.NamedClaim d.development k)
    (f : Development.Embedding (Development.adapted d.development) A) (L : A.Model) :
    ((Development.assertion q.claim).map f.hom).holds L.val ↔ q.Holds := by
  have eq := Set.mem_singleton_iff.mp ((Set.ext_iff.mp (Development.adapted_models _) _).mp (f.reduct L).property)
  exact (f.satisfaction L _).trans ((iff_of_eq (congrArg (fun M => (Development.assertion q.claim).holds M) eq)).trans
    (Development.assertion_iff q.claim _))

end Joint

section Specialization
open Datatype.Indexed.Ground.Client
variable {E : TypeModel} {M : @Model D F} {N : @Model E G} {a : Types D E}

/-- Compose either target's equation comparison with an indexed
client, including a pair of saved bodies. The specialization may
change both the carrier and the result type. -/
theorem Branch.specialization_iff (x y : Program M N .empty a) :
    (Branch.mk a.dst x.dst y.dst).Holds N ↔ (Branch.mk a.src x.src y.src).Holds M := by
  have h := x.equation y (fun i => i.elim0)
  rw [show (Context.empty.env (fun i => i.elim0) : @Env _ _ D Fin.elim0 (Context.empty (J := E)).src) =
    (fun i => i.elim0) from funext fun i => i.elim0] at h
  exact h

end Specialization

section HOL4
open HOL4.FromLem
variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S T : HOL4.Signature O} (h : S ≤ T)
  (K : HOL4.KernelModel O)

/-- The translated sentence in the larger visible room and its original
sorted lowering are tested against the very same kernel interpretation. -/
theorem Joint.hol4_map_iff (q : HOL4.Sentence S) :
    (HOL4.room T).Sat (.mk (K.restrict T)) (q.map h) ↔ (HOL4.kernelRoom O).Sat (.mk K) q.lower :=
  ((HOL4.corridor h).sat (.mk (K.restrict T)) q).trans (HOL4.sat_lower K q).symm

theorem HOL4Batch.equation_map_iff (b : HOL4Batch D B S) (std : @HOL4.FromLem.Standard O D B K.families)
    (ok : b.Aligned K) (q : Branch b.frag) (hr : q.refs ⊆ b.imports.instances) :
    (HOL4.room T).Sat (.mk (K.restrict T)) ((q.hol4 b.globals).map h) ↔ q.Holds b.model :=
  (Joint.hol4_map_iff h K _).trans (q.hol4_iff b.globals K std b.model (fun r hit => ok r (hr hit)))

variable {d : Standard.Linked .hol ss} {q : Shallow.NamedClaim d.development k}
  (I : ClaimTable d.development.world F) (c : I.Observation q xs)

/-- Use a batch alignment or the agreements derived by the client
from the defining equations in this kernel model. -/
theorem ClaimTable.hol4_joint_iff (g : Globals B F S 0)
    (std : @HOL4.FromLem.Standard O d.development.world.types B K.families)
    (ok : ∀ r ∈ I.names.instances, Globals.AgreesAt g I.model (K.restrict S) Fin.elim0 r)
    {A : Development.Signature} (f : Development.Embedding (Development.adapted d.development) A) (L : A.Model) :
    (HOL4.room T).Sat (.mk (K.restrict T)) ((translateWith (Δ := []) g c.checked.term (fun i => i.elim0)).map h) ↔
      ((Development.assertion q.claim).map f.hom).holds L.val :=
  (Joint.hol4_map_iff h K _).trans ((I.hol4_iff c g K std
    ((Mapping.onUses_iff _ _).mpr fun r hr => ok r ((Subject.claim q).uses c.checked.decoded hr))).trans
    (Joint.source_iff q f L).symm)

end HOL4

section Isabelle
open Lem.ToHOL
variable {S T : HolSig}

/-- Standard expansion commutes with a genuine positional inclusion. -/
theorem Joint.model_reduct (h : S ≤ T) (M : HOLLight.Model.{u} T.sig) :
    (Isabelle.HOL.inst.{u}.I.map (homOfLE h)).mod.obj (Isabelle.HOL.model M) =
      Isabelle.HOL.model (Institution.Metatheory.HOL.Model.reduct h M) := rfl

theorem Joint.reduct_expand (h : S ≤ T) (M : HOLLight.Model.{u} S.sig) :
    (Isabelle.HOL.inst.{u}.I.map (homOfLE h)).mod.obj
      (Isabelle.HOL.model (Institution.Metatheory.HOL.Model.expand h M)) = Isabelle.HOL.model M := by
  rw [model_reduct, Institution.Metatheory.HOL.Model.reduct_expand]

variable {I : ImportsTable F} {J : ImportsTable G} (p : I.Placement J)
  {M : @Model D F} {N : @Model D G} (locals : List (Ty 0))

/-- Sufficient conditions for the canonical model of an independent
table to be literally the reduct, with no recompilation of its sentences. -/
theorem ImportsTable.Placement.model_reduct (ok : p.Agrees M N) (old : List (Ty 0))
    (types : (I.layout old).types = (J.layout locals).types)
    (slots : ((I.binding old).map p.map).refs <+: (J.binding locals).refs) :
    let h := (I.binding old).sign_le (J.binding locals) p.map types slots
    (Isabelle.HOL.inst.{0}.I.map (homOfLE h)).mod.obj (Isabelle.HOL.model ((J.binding locals).model N Fin.elim0)) =
      Isabelle.HOL.model ((I.binding old).model M Fin.elim0) := by
  classical
  intro h; exact (Joint.model_reduct h _).trans (congrArg Isabelle.HOL.model
    ((I.binding old).model_reduct _ p.map types slots h M N Fin.elim0 (fun r hr => ok r (List.mem_dedup.mp hr))))

variable (h : (J.layout locals).sign ≤ T) (Z : (Isabelle.HOL.inst.{u}.I.obj T).Mod)
  (R : Representation (J.binding locals) N Fin.elim0
    ((Isabelle.HOL.inst.{u}.I.map (homOfLE h)).mod.obj Z).obj.as.object)

include R in
theorem ImportsTable.Placement.equation_map_iff (ok : p.Agrees M N) (b : Branch F) (hd hr) :
    (Isabelle.HOL.inst.{u}.I.obj T).Sat Z ((p.equation locals b hd hr).map h) ↔ b.Holds M :=
  ((Isabelle.HOL.inst.I.map (homOfLE h)).sat Z _).trans (p.equation_iff ok _ _ R b hd hr)

include R in
/-- In the common model, agreement on the demanded instances is
equivalent to agreement on the initial instances plus satisfaction of
the checked equations. No agreement on the defined slots is assumed. -/
theorem ImportsTable.Placement.agrees_iff {base bs} (spec : Branch.Specifies I M base bs)
    (dom : bs.flatMap Branch.domains ⊆ locals) :
    p.Agrees M N ↔ (∀ r ∈ base, AgreesAt (N.reduct p.map) M r) ∧
      ∀ b (hb : b ∈ bs), (Isabelle.HOL.inst.{u}.I.obj T).Sat Z
        ((p.equation locals b (fun _ hx => dom (List.mem_flatMap.mpr ⟨b, hb, hx⟩))
          (fun _ hx => spec.covered (List.mem_flatMap.mpr ⟨b, hb, hx⟩))).map h) :=
  (spec.iff (N.reduct p.map)).symm.trans (and_congr_right fun _ => forall_congr' fun b =>
    forall_congr' fun _ => (p.equation_map_iff locals h Z R (p.of_reduct rfl) b _ _).symm)

variable {d : Standard.Linked .isabelle ss} {q : Shallow.NamedClaim d.development k}
  (B : ClaimTable d.development.world F) (c : B.Observation q xs)

/-- First place the decoded operation tree, then extend along a
signature morphism. All claims and equations can use the same reduct. -/
theorem ClaimTable.isabelle_joint_iff (place : B.names.Placement J) {N : @Model d.development.world.types G}
    (rep : Representation (J.binding locals) N Fin.elim0
      ((Isabelle.HOL.inst.{u}.I.map (homOfLE h)).mod.obj Z).obj.as.object)
    (ok : place.Agrees B.model N) (hd : domains c.checked.term ⊆ locals)
    {A : Development.Signature} (f : Development.Embedding (Development.adapted d.development) A) (L : A.Model) :
    (Isabelle.HOL.inst.{u}.I.obj T).Sat Z
      ((place.sentence locals c.checked.term hd ((Subject.claim q).uses c.checked.decoded)).map h) ↔
      ((Development.assertion q.claim).map f.hom).holds L.val :=
  ((Isabelle.HOL.inst.I.map (homOfLE h)).sat Z _).trans ((place.sentence_iff ok _ _ rep _ _ _).trans
    ((iff_of_eq (congrArg (· = true) (B.value q c))).trans (Joint.source_iff q f L).symm))

end Isabelle
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
