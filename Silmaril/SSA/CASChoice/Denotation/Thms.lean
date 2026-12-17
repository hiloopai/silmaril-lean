module

public import Silmaril.SSA.CASChoice.Denotation.Defs
import Silmaril.Proofs.SSA.CASChoice.Denotation

/-! These equalities compute the source trees before running the pool. -/

public section
namespace SSA.CASChoice

open Nom RAV CASWinners
open scoped ProdAlg
variable {A X : Type} [DecidableEq A] [Infinite A]

theorem number_den : Tree.forget ((number (A := A)).den .unit) = embed (Flip.program (A := A) id) :=
  Proofs.number_den

theorem pick_den : Tree.forget ((pick (A := A)).den .unit) = embed (toss toNum) :=
  Proofs.pick_den

theorem flipCas_den : Tree.forget ((flipCas (A := A)).den .unit) = embed (Flip.program (A := A) isOne) :=
  Proofs.flipCas_den

theorem primitive_den (P : Pure A) :
    Tree.forget ((primitive P).den .unit) = embed (toss (A := A) id) :=
  Proofs.primitive_den P

/-- The two original schedulers are related by Krishnaswami's relabelling.
Together with the restriction identity this gives both directions on runs. -/
theorem related [Nominal A X] {t : Flip.Program A X} (hs : HasSupp t) :
    PRelab (incl A) ghostIncl_retBij (St.init t) (St.init (embed t)) :=
  PRelab.init hs

end SSA.CASChoice
