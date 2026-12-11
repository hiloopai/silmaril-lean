module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Read

/-! # Primitive inputs for qualified signatures and their definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression
open Lem.Reconstruction.Whole (InstallReaderAt)
open Standard.Denotation.Whole (inputLaw Meaning qualifiedMeaningWith qualifiedWith_iff)
open Development (follow)
open Development.Target Standard.VerifiedTargets

variable {w v : World} {f : Extension w v} {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}
    {inc : Component (Adapter.rules t) r D} {s : Scope} {d : Surface.Decl} {p : Publication}
    {P : Profile r D}

variable (I : Development.InstallPolicy) (C : Development.Contract w.frag)

/-- The equation is unconditional on the meanings of older symbols. -/
theorem Adds.equation {k a} {u : Elaboration.Body w.frag a} (h : Adds w k a u f)
    {c : v.frag.Const a} (hc : v.lookup k = some ⟨a, c⟩)
    {N : Interpretation v.frag} (ok : N ∈ (follow I f C).admitted) :
    letI := N.types
    N.terms _ c = u.value (N.terms.reduct f.hom) :=
  letI := N.types
  (Standard.Denotation.stored I f C h.stored.1 hc h.stored.2.2 ok).trans
    (funext fun δ => Term.eval_map f.hom N.terms δ _ _)

open CrossTarget.Scheduled in
/-- A single qualified value in the final interpretation. Other jobs
in this link need not have reconstruction contracts. -/
theorem Body.agrees_at {target reg fs} {a : Build target reg w fs} (j : Site a.world) (hj : j ∈ sites a.files)
    {y : Header inc j.install.extension j.scope j.decl j.pub} (b : Body P y) (N : (Development.linked a I C).Model) :
    qualifiedMeaningWith inc P b.installation (N.val.reduct j.suffix.hom) :=
  Standard.Denotation.Whole.site_admitted j hj b.installation ((qualifiedWith_iff I _).mpr b.matches) C N

/-- Use the common source semantics with an exact-tree value callback. -/
def inputReader (read : InstallReaderAt (lawWith inc P) (some r) D) :
    InstallReaderAt (inputLaw I (qualifiedMeaningWith inc P)) (some r) D :=
  fun hr hd a => (read hr hd a).map fun ⟨h⟩ => ⟨h.elim fun j ok => ⟨j, (qualifiedWith_iff I j).mpr ok⟩⟩

namespace Specification

/-- A pending signature has no implementation in this frame. The
same interpretation survives unchanged and the qualification is frozen. -/
def meaning (inc : Component (Adapter.rules t) r D) : Meaning (contract inc) :=
  fun {_ v} {f s d p} i N =>
    ∃ b : Reservation inc f s d p, i = b.installation ∧ HEq (N.reduct f.hom) N ∧
      (Declarations.prior inc (f.rules_eq.trans b.on) s).spec s b.name.val = some (b.sig.sig.params, b.sig.qualified) ∧
      v.lookup (s.key b.name.val) = none ∧ v.familyAt (s.key b.name.val) = none

theorem valid {i : Lem.Reconstruction.Whole.Installation (contract inc) f s d p} (ok : law inc i) :
    inputLaw I (meaning inc) i := by
  obtain ⟨b, eq⟩ := ok
  exact fun J _ => ⟨b, eq, b.posted.preserves.2.2.2 (restore f J), b.frozen, b.posted.absent b.fresh⟩

/-- The two callbacks have disjoint domains even if the lowered
schemes coincide. A definition must have one written operand. -/
theorem not_value {plan} (h : contract inc f s d p plan) : ¬ contractWith inc P f s d p plan := by
  rintro ⟨x, _⟩
  obtain ⟨b⟩ := h
  exact Nat.zero_ne_one ((congrArg List.length b.noOperands).symm.trans x.count)

def inputReader (inc : Component (Adapter.rules t) r D) (fuel := 256) :
    InstallReaderAt (inputLaw I (meaning inc)) (some r) D :=
  fun hr hd a => (install inc fuel hr hd a).map fun ⟨h⟩ => ⟨h.elim fun j ok => ⟨j, valid I ok⟩⟩

end Specification

/-- Both a reservation and a dictionary-abstracted definition allocate
no primitive batch. The unique table extends this particular input. -/
theorem assignment {plan} (h : Lem.Reconstruction.Whole.Contract.union
      (Specification.contract inc) (contractWith inc P) f s d p plan)
    (M : (Development.Signature.mk w C).Model) :
    ∃! J : Interpretation (Imports f), permitted I f C J ∧ (restore f J).reduct f.hom = M.val :=
  Standard.Denotation.Whole.assignment I f C (Development.no_install_bijective I f C
    (h.elim (fun ⟨b⟩ => b.posted.preserves.1) (fun ⟨_, b, _⟩ => b.added.noBatch))) M

/-- An inhabited instance under every installation policy. -/
theorem runtime_assignment {plan} (h : Lem.Reconstruction.Whole.Contract.union
      (Specification.contract inc) (contractWith inc P) f s d p plan) :
    ∃! J : Interpretation (Imports f),
      permitted I f (Development.fixed w) J ∧ (restore f J).reduct f.hom = Development.runtime w :=
  assignment I (Development.fixed w) h ⟨Development.runtime w, rfl, fun _ h => h.elim⟩

/-- Non-vacuity on the reservation side of the union. -/
theorem Specification.input_iff (i : Lem.Reconstruction.Whole.Installation (Specification.contract inc) f s d p) :
    inputLaw I (Specification.meaning inc) i ↔ Specification.law inc i := by
  obtain ⟨J, ⟨ok, _⟩, _⟩ := runtime_assignment I (P := classes inc) (.inl i.authorized)
  exact ⟨fun h => (h J ok.2).elim fun b hb => ⟨b, hb.1⟩, Specification.valid I⟩

/-- Use the shared union of input laws for either Standard or a
supplemental policy. Each contract retains its original operands. -/
def withSignatures (read : InstallReaderAt (lawWith inc P) (some r) D) (fuel := 256) :
    InstallReaderAt (inputLaw I (Meaning.union (Specification.meaning inc)
      (qualifiedMeaningWith inc P))) (some r) D :=
  Standard.Denotation.Whole.unionReader (Specification.inputReader I inc fuel)
    (inputReader I read) (fun _ h k _ => (Specification.not_value h k).elim)

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
