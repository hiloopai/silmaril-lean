module

public import Silmaril.Formats.Parser.Lattice.Thms
public import Silmaril.Formats.Parser.Span.Defs
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

/-!
# Bounded parser families

This module gives a small, format-independent contract for parsers that run at
an indexed bound.  A run can succeed, certify rejection, report an unsupported
construct, or stop before the bound is sufficient.  Only the first two cases
carry semantic evidence.  In particular, `unsupported` and `outOfBudget` do
not imply that the intended relation is false.

The index is deliberately just a type.  A `Preorder` is needed only when a
family claims that its recognized support grows along the index.  Precision,
operational budget, and support growth are separate predicates, so a parser
family need not be monotone merely because its index is ordered.
-/

namespace Silmaril.Formats.Parser.Bounded

open CategoryTheory
open Silmaril.Formats.Parser

universe u v w

variable {S : Type u} {I : Type v} {A : Type w}

/-- The observable result of one bounded parser run. -/
inductive Outcome (A : Type w) where
  | success (value : A)
  | rejected
  | unsupported
  | outOfBudget
  deriving Repr, DecidableEq

namespace Outcome

/-- The relational support of successful runs. -/
def successRel (run : S → Outcome A) : ParseAST S A :=
  fun s a => run s = .success a

/-- Inputs for which a run gave a certified rejection. -/
def rejects (run : S → Outcome A) : S → Prop :=
  fun s => run s = .rejected

/-- Inputs for which a run stopped before producing a verdict. -/
def unfinished (run : S → Outcome A) : S → Prop :=
  fun s => run s = .outOfBudget

end Outcome

/-- A bounded parser family with one shared intended relation. -/
structure Family (S : Type u) (I : Type v) (A : Type w) where
  /-- The executable at a level. -/
  run : I → S → Outcome A
  /-- The relation all levels approximate. -/
  intended : ParseAST S A
  /-- Every reported success is semantically sound. -/
  sound : ∀ i s a, run i s = .success a → intended s a
  /-- A certified rejection has no intended parse. -/
  certifiedReject : ∀ i s, run i s = .rejected → ∀ a, ¬ intended s a

namespace Family

variable (F : Family S I A)

/-- Pointwise refinement between families with the same endpoints and levels. -/
def Refines (G : Family S I A) : Prop :=
  ∀ i s a, F.run i s = .success a → G.run i s = .success a

/-- The fixed-endpoint lattice object exposed by one level. -/
def support (i : I) : FixedAST S A :=
  FixedAST.of (Outcome.successRel (F.run i))

theorem sound_success {i : I} {s : S} {a : A}
    (h : F.run i s = .success a) : F.intended s a :=
  F.sound i s a h

theorem rejects_sound {i : I} {s : S} (h : F.run i s = .rejected) :
    ∀ a, ¬ F.intended s a :=
  F.certifiedReject i s h

/-- A level refines another level by preserving every successful AST. -/
def Precise (i j : I) : Prop :=
  ∀ s a, F.run i s = .success a → F.run j s = .success a

/-- An executable family is deterministic at each level. -/
def Deterministic : Prop :=
  ∀ i s a b, F.run i s = .success a → F.run i s = .success b → a = b

/-- Support growth is an optional property of an ordered index. -/
def SupportMonotone [LE I] : Prop :=
  ∀ ⦃i j⦄, i ≤ j → F.support i ≤ F.support j

/-- Adding an index level keeps the same intended relation and contracts. -/
def addLevel (runNew : S → Outcome A)
    (soundNew : ∀ s a, runNew s = .success a → F.intended s a)
    (rejectNew : ∀ s, runNew s = .rejected → ∀ a, ¬ F.intended s a) :
    Family S (Option I) A where
  run i := match i with
    | none => runNew
    | some j => F.run j
  intended := F.intended
  sound i s a h := match i with
    | none => soundNew s a h
    | some j => F.sound j s a h
  certifiedReject i s h := match i with
    | none => rejectNew s h
    | some j => F.certifiedReject j s h

@[simp] theorem addLevel_run_none (runNew : S → Outcome A)
    (soundNew : ∀ s a, runNew s = .success a → F.intended s a)
    (rejectNew : ∀ s, runNew s = .rejected → ∀ a, ¬ F.intended s a) (s : S) :
    (F.addLevel runNew soundNew rejectNew).run none s = runNew s := rfl

@[simp] theorem addLevel_run_some (runNew : S → Outcome A)
    (soundNew : ∀ s a, runNew s = .success a → F.intended s a)
    (rejectNew : ∀ s, runNew s = .rejected → ∀ a, ¬ F.intended s a) (i : I) (s : S) :
    (F.addLevel runNew soundNew rejectNew).run (some i) s = F.run i s := rfl

end Family

/-! ## Ordered support and categorical views -/

structure OrderedFamily (S : Type u) (I : Type v) (A : Type w) [Preorder I]
    extends Family S I A where
  support_mono : ∀ ⦃i j⦄, i ≤ j → toFamily.support i ≤ toFamily.support j

namespace OrderedFamily

variable [Preorder I] (F : OrderedFamily S I A)

instance : Coe (OrderedFamily S I A) (Family S I A) := ⟨OrderedFamily.toFamily⟩

/-- The family of supports as a functor into the fixed ParseAST lattice. -/
def supportFunctor : I ⥤ FixedAST S A where
  obj i := F.toFamily.support i
  map h := by
    apply homOfLE
    exact F.support_mono (leOfHom h)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem colimit_support :
    Limits.colimit (supportFunctor F) = ⨆ i, F.toFamily.support i :=
  FixedAST.colimit_eq_iSup (supportFunctor F)

theorem limit_support :
    Limits.limit (supportFunctor F) = ⨅ i, F.toFamily.support i :=
  FixedAST.limit_eq_iInf (supportFunctor F)

theorem sound_iSup {s : S} {a : A}
    (h : (⨆ i, F.toFamily.support i).rel s a) : F.toFamily.intended s a := by
  change (⨆ i, Outcome.successRel (F.toFamily.run i)) s a at h
  have h' : (⨆ i, Outcome.successRel (F.toFamily.run i)) s a := h
  rw [ParseAST.iSup_apply] at h'
  obtain ⟨i, hi⟩ := h'
  exact F.toFamily.sound_success hi

theorem complete_iSup
    (exhaustive : ∀ s a, F.toFamily.intended s a → ∃ i, F.toFamily.run i s = .success a) :
    (⨆ i, F.toFamily.support i) = FixedAST.of F.toFamily.intended := by
  apply le_antisymm
  · intro s a h
    change (⨆ i, Outcome.successRel (F.toFamily.run i)) s a at h
    have h' : (⨆ i, Outcome.successRel (F.toFamily.run i)) s a := h
    rw [ParseAST.iSup_apply] at h'
    obtain ⟨i, hi⟩ := h'
    exact F.toFamily.sound_success hi
  · intro s a h
    obtain ⟨i, hi⟩ := exhaustive s a h
    change (⨆ i, Outcome.successRel (F.toFamily.run i)) s a
    exact (ParseAST.iSup_apply (fun i => Outcome.successRel (F.toFamily.run i)) s a).mpr ⟨i, hi⟩

end OrderedFamily

/-! ## CST-compatible support views -/

structure CSTFamily (S A : Type u) (I : Type v) [Preorder I] where
  cst : I → ParseCST S A
  map : ∀ ⦃i j⦄, i ≤ j → ParseCST.Hom (cst i) (cst j)

namespace CSTFamily

variable {S A : Type u} {I : Type v} [Preorder I] (F : CSTFamily S A I)

/-- Erase a CST family to the same fixed-endpoint support lattice used above. -/
def supportFunctor : I ⥤ FixedAST S A where
  obj i := FixedAST.of (ParseCST.support (F.cst i))
  map h := homOfLE (ParseCST.support_mono (F.map (leOfHom h)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem support_colimit :
    Limits.colimit (supportFunctor F) = ⨆ i, FixedAST.of (ParseCST.support (F.cst i)) :=
  FixedAST.colimit_eq_iSup (supportFunctor F)

theorem support_limit :
    Limits.limit (supportFunctor F) = ⨅ i, FixedAST.of (ParseCST.support (F.cst i)) :=
  FixedAST.limit_eq_iInf (supportFunctor F)

end CSTFamily

end Silmaril.Formats.Parser.Bounded
