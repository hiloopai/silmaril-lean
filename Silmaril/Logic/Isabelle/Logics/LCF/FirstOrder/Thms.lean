module

public import Silmaril.Logic.Isabelle.Logics.LCF.FirstOrder.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LCF.FirstOrder.Lower

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

variable (M : Model) {g a : Ty} {k : ℕ} (η : Fin k → (firstOrder M).carrier)

theorem eval_lower (t : Tm g a) (x : FOL.Term k) :
    FOL.eval (firstOrder M) η (lowerTm t x) = put M a (denote M t (FOL.eval (firstOrder M) η x g)) :=
  Proofs.Logic.Isabelle.Logics.LCF.Lower.eval_lower M η t x

theorem holds_lower (p : Form g) (x : FOL.Term k) :
    FOL.holds (firstOrder M) η (lower p x) ↔ holds M p (FOL.eval (firstOrder M) η x g) :=
  Proofs.Logic.Isabelle.Logics.LCF.Lower.holds_lower M η p x

theorem valid_iff (p : Form g) : sat M (judgment p) ↔ ∀ ρ, holds M p ρ :=
  Proofs.Logic.Isabelle.Logics.LCF.Lower.valid_iff M p

theorem locallySound : system.LocallySound sat := Proofs.Logic.Isabelle.Logics.LCF.Lower.locallySound

theorem Law.derives {p : Form g} (h : Law p) : system.derives [] (judgment p) :=
  Computational.fact (.law h (.var 0))

theorem mp {p q : Form g} (h : system.derives [] (judgment (.imp p q)))
    (j : system.derives [] (judgment p)) : system.derives [] (judgment q) :=
  Computational.mp h j

end Silmaril.Logic.Isabelle.Logics.LCF
