module

public import Silmaril.Logic.Isabelle.Logics.ZF.Native.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Native

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.ZF
open Silmaril.Logic.SetTheory.Inductive (Formula)

theorem holds_translate {M : Type*} [Membership M M] (A : Algebra M)
    {k} (η : Fin k → M) (p : Formula k) :
    FOL.holds (model A) η (translate p) ↔ p.eval η := by
  induction p <;> simp [translate, Formula.eval, FOL.Formula.iff, FOL.Formula.neg,
    FOL.holds, holds_mem, FOL.eval, *]
  tauto

theorem nativeValid_iff (N : NativeModel) {k} (Γ : List (Formula k)) (p : Formula k) :
    nativeValid N (judgment Γ p) ↔ ∀ η : Fin k → N.carrier, (∀ q ∈ Γ, q.eval η) → p.eval η := by
  let A := algebra (N.zf 4)
  change (∀ η : Fin k → N.carrier, (∀ q ∈ Γ.map translate, FOL.holds (model A) η q) →
      FOL.holds (model A) η (translate p)) ↔ _
  simp only [List.forall_mem_map, holds_translate]

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Native
