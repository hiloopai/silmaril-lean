module

public import Silmaril.SSA.SSAClosurePaths.Source.Defs

/-! # A uniform bound between CPS calls, independent of captured data -/

@[expose] public section

namespace SSA.Closure.Paths.Source

variable {M : Schema} {R : M.T}

/-- Two jumps per selected case, one letter per completed effect. -/
def cost : {Γ : Ctx M.sig} → Body M R Γ → Nat
  | _, .ret _ | _, .call _ _ | _, .abort _ => 0
  | _, .let_ _ b | _, .label _ _ b | _, .pop _ _ b | _, .letpair _ b => cost b
  | _, .eop _ _ b => cost b + 1
  | _, .case _ l r => max (cost l) (cost r) + 2

/-- Include the tag tests on the way to each block. -/
def tableCost : (s : List (M.Kind × List M.T)) →
    (∀ {k E}, At s (k, E) → Body M R (M.arg k :: E)) → Nat
  | [], _ => 0
  | _ :: s, b => max (cost (b .here)) (tableCost s (fun i => b (.there i))) + 2

/-- Both continuing and returning activations take two final transfers.
This counts actions, so it also bounds the number of graph edges. -/
def budget {Γ : Ctx M.sig} (P : Program M Γ R) :=
  max (cost P.main) (tableCost M.sites P.block) + 2

end SSA.Closure.Paths.Source
