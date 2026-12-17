module

public import Silmaril.SSA.CASContinuation.Bind.Defs
import Silmaril.Proofs.SSA.CASContinuation.Choice

/-! Neel Krishnaswami's §6 question with the continuation installed
before scheduling. It may diverge, fault, deadlock or start new threads. -/

public section
namespace SSA.CASContinuation

open Nom RAV CASChoice CASWinners
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {D : Finset A} {K : Y → Code A X} {out : Val A → Y}

/-- Any equivariant pure observation of the winning numeral. -/
theorem choice_bind (he : ∀ (π : FinPerm A) x, π • out x = out (π • x)) (hk : Captures D K)
    (V : RA.View A) (m : Mem A) :
    Same (followed (embed (Flip.program out)) K V) m
      (followed (embed (toss (fun b => out (toNum b)))) K V) m :=
  Proofs.choice he hk V m

/-- Directly on the denotations of the Boolean source programs. -/
theorem flipCas_bind {K : Bit → Code A X} (hk : Captures D K) (V : RA.View A) (m : Mem A) :
    Same (followed (Tree.forget ((flipCas (A := A)).den .unit)) K V) m
      (followed (Tree.forget ((primitive (tested A)).den .unit)) K V) m :=
  Proofs.flipCas_bind hk V m

/-- The frozen pure signature needs no extra test for the numeric version. -/
theorem number_bind {K : Val A → Code A X} (hk : Captures D K) (V : RA.View A) (m : Mem A) :
    Same (followed (Tree.forget ((number (A := A)).den .unit)) K V) m
      (followed (Tree.forget ((pick (A := A)).den .unit)) K V) m := by
  erw [number_den (A := A), pick_den (A := A)]
  exact choice_bind (out := id) (fun _ _ => rfl) hk V m

end SSA.CASContinuation
