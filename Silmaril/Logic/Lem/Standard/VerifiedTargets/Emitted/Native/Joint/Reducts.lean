module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Reducts

/-! # Simultaneous reducts in the Lem, HOL4 and Isabelle/HOL institutions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint
open Core
open Institution.Metatheory (HolSig)
open CategoryTheory (homOfLE)
universe u
variable {ι : Type}

section Lem
variable {F : ι → Fragment} {G : Fragment}

/-- Arbitrary scheme-preserving maps, including identifications within one
fragment. Equality of the functions compares all pointed assignments. -/
theorem core_reducts_iff (f : ∀ i, Hom (F i) G) (M : ∀ i, Interpretation (F i)) (D : TypeModel) :
    (∃ N : Interpretation G, N.types = D ∧ ∀ i, N.reduct (f i) = M i) ↔
    (∀ i, (M i).types = D) ∧
      ∀ i j s c d, f i s c = f j s d → HEq ((M i).terms s c) ((M j).terms s d) :=
  Proofs.core_iff f M D

end Lem

section Linked
open Development (follow Contract InstallPolicy Embedding)
variable {u v : Elaboration.World} {a b : ι → Elaboration.World}
  (e : Elaboration.Extension u v) (P : InstallPolicy) (C : Contract u.frag)
  (l : ∀ i, Elaboration.Extension (a i) (b i)) (Q : ι → InstallPolicy) (B : ∀ i, Contract (a i).frag)
  (f : ∀ i, Embedding ⟨b i, follow (Q i) (l i) (B i)⟩ ⟨v, follow P e C⟩)
  (M : ∀ i, ↥(follow (Q i) (l i) (B i)).admitted)

/-- For complete checked histories, it suffices to extend the input reducts.
Ordinary definitions are reconstructed on both sides. The combined
installation and import policies can rule out an otherwise consistent table. -/
theorem linked_reducts_iff :
    (∃ N : ↥(follow P e C).admitted, ∀ i, (f i).reduct N = M i) ↔
    ∃ I : Interpretation (Imports e), restore e I ∈ (follow P e C).admitted ∧
      ∀ i, (restore e I).reduct ((includeImports (l i)).comp (f i).hom) =
        (M i).val.reduct (includeImports (l i)) :=
  Proofs.linked_iff e P C l Q B f M

end Linked

section HOL4
variable {O : HOL4.TypeOps} {S : ι → HOL4.Signature O} {T : HOL4.Signature O}

/-- A single visible signature exists precisely when all declarations
of each qualified name carry the same scheme. -/
theorem hol4_signature_iff :
    (∃ T, ∀ i, S i ≤ T) ↔
    ∀ i j q s t, (S i).lookup q = some s → (S j).lookup q = some t → s = t :=
  Proofs.hol4_signature_iff

/-- Full visible reducts at fixed type operators. Unlike ground batch
alignment, this constrains all arguments of every common scheme. -/
theorem hol4_reducts_iff (inc : ∀ i, S i ≤ T) (M : ∀ i, HOL4.Model (S i)) (H : HOL4.Families O) :
    (∃ N : HOL4.Model T, N.families = H ∧ ∀ i, N.reduct (inc i) = M i) ↔
    (∀ i, (M i).families = H) ∧
      ∀ i j q s h k, HEq ((M i).value q s h) ((M j).value q s k) :=
  Proofs.hol4_iff inc M H

end HOL4

section Isabelle
variable {S : ι → HolSig} {T : HolSig}

/-- Prefix morphisms preserve numeric positions, including the total
interpretation of type operators. The HOL axioms fix the Pure judgment. -/
theorem isabelle_reducts_iff (inc : ∀ i, S i ≤ T) (M : ∀ i, (Isabelle.HOL.inst.{u}.I.obj (S i)).Mod)
    (H : HOLLight.TypeModel.{u}) :
    (∃ N : (Isabelle.HOL.inst.{u}.I.obj T).Mod, N.obj.as.object.toTypeModel = H ∧
      ∀ i, (Isabelle.HOL.inst.{u}.I.map (homOfLE (inc i))).mod.obj N = M i) ↔
    (∀ i, (M i).obj.as.object.toTypeModel = H) ∧
      ∀ i j n s h k, HEq ((M i).obj.as.object.constant n s h) ((M j).obj.as.object.constant n s k) :=
  Proofs.isabelle_iff inc M H

end Isabelle

section Placements
open ImportsTable
variable {α : Type} {A : α → Ty 0} {F : ι → Fragment} {D : TypeModel}
  (I : ∀ i, ImportsTable (F i)) (J : ImportsTable (Ground.fragment A))
  (p : ∀ i, (I i).Placement J) (M : ∀ i, @Model D (F i))
  (unique : Set.InjOn J.key {r | r ∈ J.instances})

include unique in
/-- Independently numbered batches can be recompiled in one ground table.
Within and across tables, every repeated qualified, typed key must agree. -/
theorem placements_iff :
    (∃ N : @Model D (Ground.fragment A), ∀ i, (p i).Agrees (M i) N) ↔
    ∀ i j r s, r ∈ (I i).instances → s ∈ (I j).instances →
      (I i).key r = (I j).key s → HEq (r.eval (M i) Fin.elim0) (s.eval (M j) Fin.elim0) :=
  Proofs.placements_iff I J p M unique

include unique in
/-- Existence in any positional extension of the common table. All
the placements use one carrier identification in the same reduct. -/
theorem isabelle_placements_iff (locals : List (Ty 0)) {T : HolSig} (h : (J.layout locals).sign ≤ T) :
    (∃ Z : (Isabelle.HOL.inst.{0}.I.obj T).Mod,
      let Y := (Isabelle.HOL.inst.{0}.I.map (homOfLE h)).mod.obj Z
      ∃ E : Lem.ToHOL.AtomEquiv D (J.layout locals) Fin.elim0 Y.obj.as.object,
        ∀ i, (p i).Agrees (M i) (Ground.fromIsabelle J locals Y E)) ↔
    ∀ i j r s, r ∈ (I i).instances → s ∈ (I j).instances →
      (I i).key r = (I j).key s → HEq (r.eval (M i) Fin.elim0) (s.eval (M j) Fin.elim0) :=
  Proofs.isabelle_placements_iff I J p M unique locals h

end Placements

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint
