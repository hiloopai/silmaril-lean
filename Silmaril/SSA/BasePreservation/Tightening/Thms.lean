module

public import Silmaril.SSA.BasePreservation.Expansion.Embedded.Thms
public import Silmaril.SSA.BasePreservation.Escape.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Backward.Thms
import Silmaril.Proofs.SSA.BasePreservation.Tightening.Consequences

/-!
# S2 and S7 for embedded λ_lab, with unrestricted base proofs

New results on Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/base-total-exits.md`.
-/

public section

namespace SSA.BasePreservation.Tightening
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential Expansion Escape
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {A B : sig.Ty}
  {μ ν : Mode} {E : EffAlg (model N)} {L X : LTyR (model N) Γ l} {M Y : LTyR (model N) Γ k}
  {u : Reg sig Γ l} {v : Lbl sig Γ l k} {P Q : Assn (model N) Γ} {δ : E.E Γ} {ε : Fx}
  {s : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)}

/-! ## Rechecking a refinement without losing totality -/

/-- A standard instruction's precondition determines the specification argument and
the residual heap from the whole heap. This includes read, write, free and allocation. -/
theorem agree_split {f : sig.EOp} (a : (model N).ty (sig.esrc f))
    {g g' : (model N).ty ((specs N).sp f).G} {w d w' d' h : Heap N}
    (p : w ∈ ((specs N).sp f).pre a g) (q : w' ∈ ((specs N).sp f).pre a g')
    (j : Join w d h) (j' : Join w' d' h) : g = g' ∧ d = d' :=
  Proofs.agree_split a p q j j'

/-- Erase the region grade. Keep the mode, input and exit, including the exit effects. -/
theorem regular_reg (d : Der (specs N) E (.reg μ L (embed (model N) u) P δ)) :
    On (specs N) (HeapTypicality.effects N) (fun b => Regular b ∧ NoReplace b)
      (.reg μ L (embed (model N) u) P Fx.none) :=
  Proofs.regular_reg d

/-- Erase the entry effects. Keep the mode, entry assertions and entire stoup. -/
theorem regular_lab (d : Der (specs N) E (.lab μ L (embed (model N) v) M)) :
    On (specs N) (HeapTypicality.effects N) (fun b => Regular b ∧ NoReplace b)
      (.lab μ L (embed (model N) v) (M.set .none)) :=
  Proofs.regular_lab d

/-- Pick a smaller input, arbitrary new exit and a ghost sort for freshness exclusions.
The backward check need only establish partial correctness. -/
theorem tighten_reg (d : Der (specs N) E (.reg μ L (embed (model N) u) P δ))
    (hp : Q.Entails P) (hx : Admits (specs N) B X (embed (model N) u) Q) :
    On (specs N) (HeapTypicality.effects N) (fun b => Regular b ∧ NoReplace b)
      (.reg μ X (embed (model N) u) Q Fx.none) :=
  Proofs.change_reg (Proofs.regular_reg d) (Proofs.real_embed u) hp hx

theorem tighten_lab (d : Der (specs N) E (.lab μ L (embed (model N) v) M))
    (hp : ∀ γ, Y.at γ ≤ M.at γ) (hx : Admits (specs N) B X (embed (model N) v) Y) :
    On (specs N) (HeapTypicality.effects N) (fun b => Regular b ∧ NoReplace b)
      (.lab μ X (embed (model N) v) (Y.set .none)) :=
  Proofs.tighten_lab d hp hx

/-- Combine the mode of the first proof with the exact exit and grade of the second. -/
theorem combine_reg (d : Der (specs N) E (.reg μ L (embed (model N) u) P δ))
    (hp : Q.Entails P) (p : Proven (.reg .part X (embed (model N) u) Q ε)) :
    Proven (.reg μ X (embed (model N) u) Q ε) :=
  Proofs.combine_reg d hp p

theorem combine_lab (d : Der (specs N) E (.lab μ L (embed (model N) v) M))
    (hp : ∀ γ, Y.at γ ≤ M.at γ) (p : Proven (.lab .part X (embed (model N) v) Y)) :
    Proven (.lab μ X (embed (model N) v) Y) :=
  Proofs.combine_lab d hp p

/-! ## S7 · Contract contextual β and expand contextual stoup β -/

/-- No rule restriction, in either mode. Includes value β and total fix unfolding. -/
theorem contract_reg (c : Contract (embed (model N) u) s) (d : Proven (.reg μ L (embed (model N) u) P ε)) :
    Proven (.reg μ L s P ε) ∧ Proven (.eqReg L (embed (model N) u) s P) :=
  Proofs.contract_reg c d

theorem contract_lab (c : Contract (embed (model N) v) t) (d : Proven (.lab μ L (embed (model N) v) M)) :
    Proven (.lab μ L t M) ∧ Proven (.eqLab L (embed (model N) v) t M) :=
  Proofs.contract_lab c d

/-- Only the expanded term must be supplied as embedded code. Either mode of
the syntactic expansion suffices even for a total typing. -/
theorem expand_reg (c : Extract ν s (embed (model N) u)) (d : Proven (.reg μ L s P ε)) :
    Proven (.reg μ L (embed (model N) u) P ε) ∧ Proven (.eqReg L s (embed (model N) u) P) :=
  Proofs.expand_reg c d

theorem expand_lab (c : Extract ν t (embed (model N) v)) (d : Proven (.lab μ L t M)) :
    Proven (.lab μ L (embed (model N) v) M) ∧ Proven (.eqLab L t (embed (model N) v) M) :=
  Proofs.expand_lab c d

/-! ## S2 · Escaping names and unrestricted producer typings -/

/-- On embedded code, any total typing at this exit gives a substitution-stable
nonblocking certificate. No effect or bound on allocations is required. -/
theorem producer {R : Assn (model N) (A :: Addr :: Γ)} {w : Reg sig Γ (.arr A)}
    (d : Der (specs N) E (.reg .tot (.arr A (Standard.freshExit R) .one)
      (embed (model N) w) P δ)) : Standard.Producer R (embed (model N) w) P :=
  Proofs.producer d

/-- In any obstruction obtained by the unrestricted weakening reduction,
the replacement producer must use syntax outside λ_lab. -/
theorem obstruction (o : Obstruction N) (w : Reg sig o.site.Γ (.arr o.site.A)) :
    o.site.c ≠ embed (model N) w :=
  Proofs.obstruction o w

end SSA.BasePreservation.Tightening
