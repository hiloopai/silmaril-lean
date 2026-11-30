module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.SSA.Isotope.Bridge.CaseSSA.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.Erasure.Scoped

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

universe u v w
variable {m : Type u → Type w} [Monad m] {Φ : Type v} {α : Type u} {n : Nat}

/-- An erased term depends only on the image of its in-scope variables. -/
theorem erase_term_rename (bad : m (Value α)) (raw : Primitive m Φ α)
    (a : LetCase.LocallyNameless.Tm Empty Φ n) {env env' : Env α} {ρ : Nat → Nat}
    (agree : ∀ i : Fin n, env' (ρ i.val) = env i.val) :
    term bad raw env' ((Morphism.CaseSSA.erase a).rename ρ) =
      term bad raw env (Morphism.CaseSSA.erase a) :=
  Proofs.SSA.Isotope.LambdaSSA.Erasure.erase_term_rename bad raw a agree

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
