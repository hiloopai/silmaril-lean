module

public import Silmaril.SSA.LoopConversion.Defs

import Silmaril.Proofs.SSA.LoopConversion.Frames

/-! Factor open observations into moves beside the original part and a solo run. -/

public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X] (hw : NomSepAlg.W1 A W)
  {c d : Tree S.R X} {h v : W} {E : Env A W} {q r : E.Q} {B D N : Finset A} {x : X}

include hw

/-- A run binds no private names. Its observer can make the same moves first. -/
theorem project (t : M.ARuns E D c h q B N d v r) (hc : Confined M c h)
    (known : supp h ⊆ D) :
    B = ∅ ∧ Confined M d v ∧ M.Reaches c h d v ∧ E.Moves h D q N r ∧
      ∀ g, (∃ w, Join v g w) → ∃ w, Join h g w :=
  Proofs.project hw t hc known

/-- A concurrent exit has exactly an observer path and an autonomous exit. -/
theorem exits (hc : Confined M c h) (known : supp h ⊆ D) (hf : E.Fits h q) :
    M.AExits E D c h q B N x v r ↔ E.Moves h D q N r ∧ M.Exits c h B x v :=
  Proofs.exits hw hc known hf

/-- Finite observer reachability is independent of the private computation. -/
theorem covers (hc : Confined M c h) (known : supp h ⊆ D) :
    M.ACovers E D c h q r ↔ ∃ N, E.Moves h D q N r :=
  Proofs.covers hw hc known

/-- A single infinitely marked run exists exactly when the observer has one alone. -/
theorem infs (hc : Confined M c h) (known : supp h ⊆ D) :
    M.AInfs E D c h q ↔ E.Inf h D q :=
  Proofs.infs hw hc known

/-- Possible divergence at a specified observer state factors through idle reachability. -/
theorem divAt (hc : Confined M c h) (known : supp h ⊆ D) (hf : E.Fits h q) :
    M.ADivAt E D c h q r ↔ (∃ N, E.Moves h D q N r) ∧ M.Diverges c h :=
  Proofs.divAt hw hc known hf

end SSA.LoopConversion
