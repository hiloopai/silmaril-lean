module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Thms
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Targets
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
open Core Development Development.Target Library.Lists
open Lem.Standard.VerifiedTargets Lem.Standard.Denotation.Whole
open scoped Shallow
set_option maxRecDepth 40000
attribute [local irreducible] Unfoldr.project Unfoldr.value Unfold.imports

variable (isa : Bool) {other : Unfoldr.Outside} (v : Unfoldr.Supply other)

private theorem reference {w : Elaboration.World} (N : Interpretation w.frag) {s}
    (k : w.frag.Const s) (he : HEq (N.terms s k) (w.runtime s k))
    {D : TypeModel} (hd : w.types = D) : HEq (N.terms s k) (w.runtimeAt hd s k) := by
  cases hd
  exact he

private theorem names :
    (Unfoldr.value isa v).key = Unfoldr.key := by cases isa <;> lem_rfl

private theorem absent :
    (Unfoldr.project isa v).development.world.bodyAt Unfoldr.key = none := by cases isa <;> lem_rfl

private theorem free :
    (Elaboration.World.start (Unfoldr.policy isa) (types isa)).lookup Unfoldr.key = none := by
  cases isa <;> lem_rfl

private theorem final_symbol {P : InstallPolicy} {w t reg fs} (b : Elaboration.Build t reg w fs)
    {key sc} (ref : ReferenceAt P key) (k : Shallow.Value b key sc)
    (eq : k.key = key) (missing : b.world.bodyAt key = none) (old : w.lookup key = none)
    (C : Development.Contract w.frag) (N : Interpretation b.world.frag)
    (ok : N ∈ (follow P b.files.extension C).admitted) : HEq (N.terms sc k.symbol) k.apply := by
  have found := (congrArg b.world.lookup eq.symm).trans k.found
  obtain ⟨_, h⟩ := opaque_value ref b.files.extension C old found missing N ok
  exact reference N k.symbol h b.files.extension.types_eq

theorem final_value (P : InstallPolicy) (ref : ReferenceAt P Unfoldr.key)
    (C : Development.Contract (Elaboration.World.start (Unfoldr.policy isa) (types isa)).frag)
    (N : Interpretation (Unfoldr.project isa v).development.world.frag)
    (ok : N ∈ (follow P (Unfoldr.project isa v).development.files.extension C).admitted) :
    HEq (N.terms Unfoldr.scheme (Unfoldr.value isa v).symbol) (Unfoldr.value isa v).apply :=
  final_symbol (Unfoldr.project isa v).development ref (Unfoldr.value isa v)
    (names isa v) (absent isa v) (free isa) C N ok

universe u z

theorem assigned {B : Silmaril.Inst.Institution.{u, z, 0, 0, 1}}
    {c : Silmaril.Inst.Comorphism Core.institution B} (E : EquationCompiler c)
    (cover : c.ModelExpansive) {w a} (e : Elaboration.Extension w a) (C : Development.Contract w.frag)
    (same : ∀ M ∈ C.admitted, w.types = M.types) (M : (Development.Signature.mk w C).Model)
    (Q : B.Mod (c.sig a.frag) → Prop)
    (law : ∀ X, E.Solves e X → permitted freshReference e C ((c.mod _ X).reduct (includeImports e)) → Q X) :
    ∃! I : Interpretation (Imports e), permitted freshReference e C I ∧ (restore e I).reduct e.hom = M.val ∧
      ∃ X : B.Mod (c.sig a.frag), E.Solves e X ∧ (c.mod _ X).reduct (includeImports e) = I ∧ Q X := by
  obtain ⟨I, ⟨ok, old⟩, hu⟩ := fresh_assignment e C same M
  obtain ⟨X, he⟩ := (E.expands_iff freshReference e C cover I).mpr ok
  obtain ⟨hs, hi⟩ := (E.admitted_iff freshReference e C X.val).mp X.property
  exact ⟨I, ⟨ok, old, X.val, hs, he, law X.val hs hi⟩, fun J h => hu J ⟨h.1, h.2.1⟩⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
