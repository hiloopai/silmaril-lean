module

public import Silmaril.Logic.Isabelle.Logics.LK0.Native.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

/-- Multiple-conclusion derivability in first-order LK0 without local Pure assumptions. -/
def proves (Γ : List FirstOrder.Judgment) {k : ℕ} : Consequence.Gentzen.Seq (Formula k) :=
  fun h e => FirstOrder.system.derives Γ (FirstOrder.seq [] h e)

end Silmaril.Logic.Isabelle.Logics.LK0
