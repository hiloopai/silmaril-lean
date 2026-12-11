module

public import Silmaril.Logic.Isabelle.Logics.ZF.Native.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Native.Basic

/-! # Satisfaction on the native scoped membership language -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open SetTheory.Inductive (Formula)

theorem holds_translate {M : Type*} [Membership M M] (A : Algebra M)
    {k} (η : Fin k → M) (p : Formula k) :
    FOL.holds (model A) η (translate p) ↔ p.eval η :=
  Proofs.Logic.Isabelle.Logics.ZF.Native.holds_translate A η p

theorem nativeValid_iff (N : NativeModel) {k} (Γ : List (Formula k)) (p : Formula k) :
    nativeValid N (judgment Γ p) ↔ ∀ η : Fin k → N.carrier, (∀ q ∈ Γ, q.eval η) → p.eval η :=
  Proofs.Logic.Isabelle.Logics.ZF.Native.nativeValid_iff N Γ p

end Silmaril.Logic.Isabelle.Logics.ZF
