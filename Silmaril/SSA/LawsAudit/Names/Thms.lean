module

public import Silmaril.SSA.Krishnaswami.Nom.FinPerm.Thms
import Silmaril.Proofs.SSA.LawsAudit.Names.Thms

/-!
# Pure tests of names

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§1.1. The outputs of the tests carry the trivial permutation action.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Names

open Nom FinPerm

variable {𝔸 X : Type*} [DecidableEq 𝔸]

/-- A map to numbers or any other name-free data can only be constant. -/
theorem unary (f : 𝔸 → X) (hf : ∀ (π : FinPerm 𝔸) a, f (π a) = f a) (a b : 𝔸) :
    f a = f b :=
  Proofs.unary f hf a b

/-- An equivariant binary test depends only on whether its arguments coincide. -/
theorem binary (f : 𝔸 → 𝔸 → X) (hf : ∀ (π : FinPerm 𝔸) a b, f (π a) (π b) = f a b)
    {a b c d : 𝔸} (h : a = b ↔ c = d) : f a b = f c d :=
  Proofs.binary f hf h

/-- No strict ordering can compare two names equivariantly. -/
theorem no_order (r : 𝔸 → 𝔸 → Prop) (hr : ∀ (π : FinPerm 𝔸) a b, r a b → r (π a) (π b))
    (asymm : ∀ a b, r a b → ¬ r b a) (a b : 𝔸) : ¬ r a b :=
  Proofs.no_order r hr asymm a b

/-- A name cannot be a closed equivariant constant. -/
theorem no_constant [Nontrivial 𝔸] (a : 𝔸) : ¬ ∀ π : FinPerm 𝔸, π a = a :=
  Proofs.no_constant a

end SSA.LawsAudit.Names
