module

public import Silmaril.SSA.Sail.Structured.Kinds.Defs
import Silmaril.Proofs.SSA.Sail.Structured.Kinds.Correctness

/-! # Exact lookup and kind checking in the March 2017 table -/

public section

namespace Silmaril.Sail.Structured.Kinds2017

theorem names_nodup : (initialKindEnv.map Prod.fst).Nodup :=
  Proofs.Sail.Structured.Kinds2017.names_nodup

theorem signature_iff (name : String) (ks : List BaseKind) :
    signature name = some ks ↔ (name, ks) ∈ initialKindEnv :=
  Proofs.Sail.Structured.Kinds2017.signature_iff name ks

variable {α : Type} {hasKind : α → BaseKind → Prop} {classify : α → Option BaseKind}

/-- The application checker is sound and complete whenever the supplied
argument classifier is sound and complete in the given context. -/
theorem checkKind_iff (agrees : ∀ a k, classify a = some k ↔ hasKind a k)
    (name : String) (args : List α) :
    checkKind classify name args = true ↔ Kinded hasKind name args :=
  Proofs.Sail.Structured.Kinds2017.checkKind_iff agrees name args

/-- Already classified arguments need no assumption on a client checker. -/
theorem checkKind_tags_iff (name : String) (args : List BaseKind) :
    checkKind some name args = true ↔ Kinded Eq name args :=
  checkKind_iff (by simp) name args

theorem ArgsKinded.length_eq {args : List α} {ks : List BaseKind}
    (h : ArgsKinded hasKind args ks) : args.length = ks.length := by
  induction h <;> simp_all

end Silmaril.Sail.Structured.Kinds2017
