module

public import Silmaril.Logic.Isabelle.Logics.CTT.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Examples

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CTT.Examples

open TypeTheory.ExtensionalMLTT
universe u

/-- x : N ⊢ ⟨x,eq⟩ : Σ y : N. Eq(N,x,y). -/
def paired (w : Bool) : Judgment w :=
  .elem [.nat] (.pair (.var 0) .eq) (.sigma .nat (.id .nat (.var 1) (.var 0)))

def nativePair (x : String) : EJdg :=
  ⟨.cons .nil x .nats, .sigma .nats (.id .nats (.fv x) (.bv 0)),
    .pair (.fv x) (.refl (.fv x)), .pair (.fv x) (.refl (.fv x))⟩

theorem dependent_pair (w red : Bool) : proves w red [] (paired w) :=
  (derives_iff ..).1 (Proofs.Logic.Isabelle.Logics.CTT.dependent_pair w red)

theorem corresponds (x : String) : Native.Corresponds (paired true) (nativePair x) :=
  Proofs.Logic.Isabelle.Logics.CTT.corresponding_pair x

theorem native_pair (x : String) :
    ECtx.JEqB 1 ∅ (nativePair x).Γ (nativePair x).A (nativePair x).a (nativePair x).b :=
  Proofs.Logic.Isabelle.Logics.CTT.native_pair x

theorem pair_valid (x : String) (U : ℕ → ZFSet.{u}) : (nativePair x).ValidIn U :=
  (Native.satisfaction_iff false U (corresponds x)).1
    ((setModel_iff ..).2 (valid_of_proves (dependent_pair true false)))

theorem recursion (w red : Bool) : proves w red []
    (.eqelem [] (.recN (.succ .zero) .zero (.succ (.var 0))) (.succ .zero) .nat) :=
  (derives_iff ..).1 (Proofs.Logic.Isabelle.Logics.CTT.recursion w red)

theorem graph_rejects_zero_one (red : Bool) :
    ¬ proves true red [] (.eqelem [] .zero (.succ .zero) .nat) :=
  fun h => Native.native_zero_ne_one ((Native.numeral_equality_iff red 0 1).1 h)

/-- A binder must protect the new variable from substitution. -/
example : (Expr.lam (.app (.var 1) (.var 0))).one (.var 2) = .lam (.app (.var 3) (.var 0)) := rfl

end Silmaril.Logic.Isabelle.Logics.CTT.Examples
