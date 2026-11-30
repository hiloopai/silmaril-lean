module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Thms
public import Silmaril.Logic.Institution.SetSentences.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Institution.Naturality

/-! # The admitted flat comparisons in the handled-trace institution

The target is the existing handled-trace institution with its existing
conjunctive sentence lift. The two inputs contribute one sentence each,
and the model functor is the pullback along the #6556 opcode permutations.
The trace signature requires injective requests and bijective replies.
An opcode map that merges the two requests fails that condition.
The original retained-Bit refinement room uses ordered Kleisli models.
Its handled-trace adapter compares the actual runs in shared handlers.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat

open CategoryTheory
open LambdaSSA (FiniteCFG)
open Silmaril.Elgot.ITree (TraceSignature)
open Silmaril.Logic.Institution (ClassicInstitution Inst)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
  renaming opcodeMap → opcode, mapTable → mapRetainedTable

universe w
variable {K m : Nat}

theorem admit_map (f : Bool → Bool) {g : Code K m} {t : TableRTL K m}
    (h : admit? g = some t) :
    admit? (g.mapInstr (opcode f)) = some (t.mapOpcode f) :=
  Proofs.admit_map f h

theorem ofNamed_map (f : Bool → Bool) {g : Graph K m} {t : TableRTL K m}
    (h : RetainedBitRTL.admit? g = some t) :
    ofNamed? (g.mapOp f) = (ofNamed? g).map (FiniteCFG.mapInstr (opcode f)) :=
  Proofs.ofNamed_map f h

theorem ofSource_map (f : Bool → Bool) {g : Table K m} {t : TableRTL K m}
    (h : raise? g = some t) :
    ofSource? (mapRetainedTable f g) = (ofSource? g).map (FiniteCFG.mapInstr (opcode f)) :=
  Proofs.ofSource_map f h

namespace Sentence

theorem map_id (s : Sentence) : s.map id = s :=
  Proofs.map_id s

theorem map_comp (f g : Bool → Bool) (s : Sentence) : s.map (g ∘ f) = (s.map f).map g :=
  Proofs.map_comp f g s

theorem admitted_map (f : Bool → Bool) {s : Sentence} (h : s.Admitted) : (s.map f).Admitted :=
  Proofs.admitted_map f h

theorem toNamed_map (f : Bool → Bool) (s : Sentence) (h : s.Admitted) :
    (s.map f).toNamed (s.admitted_map f h) = ((s.toNamed h).1.mapOp f, (s.toNamed h).2.mapOp f) :=
  Proofs.toNamed_map f s h _

theorem toSource_map (f : Bool → Bool) (s : Sentence) (h : s.Admitted) :
    (s.map f).toSource (s.admitted_map f h) = (s.toSource h).map f :=
  Proofs.toSource_map f s h _

theorem trace_eq_named (s : Sentence) (h : s.Admitted) (b : Bool) :
    s.trace b = RetainedBitRTL.translate (s.toNamed h).1 (s.toNamed h).2 b :=
  Proofs.trace_eq_named s h b

theorem trace_eq_source (s : Sentence) (h : s.Admitted) (b : Bool) :
    s.trace b = Source.Handled.translate (s.toSource h) b :=
  Proofs.trace_eq_source s h b

/-- Whole-tree agreement gives #6556's per-model comparison for the same
handler, even when its state type is large. -/
theorem satisfies_source (s : Sentence) (h : s.Admitted) (M : Model.{0,w} Source.Handled.signature.toSignature) :
    s.Satisfies M ↔ Source.Handled.Satisfies M (s.toSource h) :=
  Proofs.satisfies_source s h M

theorem satisfaction (s : Sentence) (h : s.Admitted) (M : Model.{0,w} Source.Handled.signature.toSignature) :
    s.Satisfies M ↔ ∀ b, TraceInstitution.Sat M (s.trace b) := by
  simp only [s.trace_eq_source h]
  exact (s.satisfies_source h M).trans (Source.Handled.satisfaction M _)

theorem trace_map (f : Equiv.Perm Bool) (s : Sentence) (h : s.Admitted) (b : Bool) :
    (s.map f).trace b = (s.trace b).translate (Source.Handled.opcodeMap f) :=
  Proofs.trace_map f s h b

theorem trace_range_map (f : Equiv.Perm Bool) (s : Sentence) (h : s.Admitted) :
    Set.range (s.map f).trace =
      (fun p => p.translate (Source.Handled.opcodeMap f)) '' Set.range s.trace :=
  Proofs.trace_range_map f s h

theorem satisfaction_reduct (f : Equiv.Perm Bool) (s : Sentence) (h : s.Admitted)
    (M : Model.{0,w} Source.Handled.signature.toSignature) :
    (s.map f).Satisfies M ↔ s.Satisfies (M.reduct (Source.Handled.opcodeMap f).hom) := by
  rw [(s.map f).satisfies_source (s.admitted_map f h), s.toSource_map f h, s.satisfies_source h]
  exact Source.Handled.satisfaction_reduct f M _

/-- Staged renaming and direct renaming give equal target sentences. -/
theorem trace_comp (f g : Equiv.Perm Bool) (s : Sentence) (h : s.Admitted) (b : Bool) :
    (s.map (g * f : Equiv.Perm Bool)).trace b =
      ((s.trace b).translate (Source.Handled.opcodeMap f)).translate (Source.Handled.opcodeMap g) := by
  rw [s.trace_map (g * f) h, Source.Handled.opcodeMap_comp, TraceInstitution.Sentence.translate_comp]

/-- The executable flat comparison decides validity over the shared
small-state handler room. -/
theorem check_iff_valid (s : Sentence) (h : s.Admitted) :
    s.check = some true ↔ ∀ M : Model.{0,0} Source.Handled.signature.toSignature, s.Satisfies M :=
  (compare_iff_valid (Proofs.read_eq _ h.1) (Proofs.read_eq _ h.2)).trans
    (forall_congr' fun M => (s.satisfaction h M).symm)

end Sentence

/-- Staged reducts are equal as models, including their initial states and
their step relations. -/
theorem reduct_comp (f g : Equiv.Perm Bool) (M : Model.{0,w} Source.Handled.signature.toSignature) :
    M.reduct (Source.Handled.opcodeMap (g * f)).hom =
      (M.reduct (Source.Handled.opcodeMap g).hom).reduct (Source.Handled.opcodeMap f).hom := by
  rw [Source.Handled.opcodeMap_comp]
  exact Model.reduct_comp _ _ M

abbrev CheckedSentence := ULift.{1} {s : Sentence // s.Admitted}

/-- Only the sentence fiber is specific to the flat fragment. Both models
and reducts are the existing trace models pulled back to opcode permutations. -/
noncomputable def comparison : ClassicInstitution.{0,0,1,1,1} (SingleObj (Equiv.Perm Bool)) where
  Sen := {
    obj _ := CheckedSentence
    map f := TypeCat.ofHom fun (s : CheckedSentence) =>
      let p : Equiv.Perm Bool := f
      ⟨⟨s.down.val.map p, s.down.val.admitted_map p s.down.property⟩⟩
    map_id _ := congrArg TypeCat.ofHom (funext fun (s : CheckedSentence) =>
      ULift.ext (Subtype.ext s.down.val.map_id))
    map_comp f g := congrArg TypeCat.ofHom (funext fun (s : CheckedSentence) =>
      ULift.ext (Subtype.ext (s.down.val.map_comp (show Equiv.Perm Bool from f)
        (show Equiv.Perm Bool from g)))) }
  Mod := Source.Handled.signatureFunctor.op ⋙ TraceInstitution.models.{0,0}
  Sat _ M s := s.down.val.Satisfies M.as
  satisfaction f M s := s.down.val.satisfaction_reduct f s.down.property M.as

noncomputable def institution : Inst.{0,0,1,1,1} :=
  ⟨_, comparison.toRoomFunctor⟩

theorem check_iff_entails (s : CheckedSentence) :
    s.down.val.check = some true ↔
      (institution.I.obj (SingleObj.star (Equiv.Perm Bool))).Entails ∅ s := by
  rw [s.down.val.check_iff_valid s.down.property]
  exact ⟨fun h M _ => h M.as, fun h M => h (.mk M) (by simp)⟩

noncomputable def traceTarget : Inst.{1,1,1,1,1} :=
  Silmaril.Logic.Institution.SetSentences.inst
    ⟨TraceSignature.{0}, TraceInstitution.institution.{0,0,0}.toRoomFunctor⟩

/-- Present both input comparisons as a conjunction in the existing trace
institution. The comorphism's model component is the identity. -/
noncomputable def toTrace : Inst.CoHom institution traceTarget where
  Φ := Source.Handled.signatureFunctor
  ρ := {
    app _ := ⟨fun (s : CheckedSentence) => Set.range s.down.val.trace, 𝟭 _,
      fun M (s : CheckedSentence) =>
        Set.forall_mem_range.trans (s.down.val.satisfaction s.down.property M.as).symm⟩
    naturality := fun {_ _} f =>
      Silmaril.Logic.Institution.Room.hom_ext
        (funext fun (s : CheckedSentence) => s.down.val.trace_range_map f s.down.property) rfl }

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat
