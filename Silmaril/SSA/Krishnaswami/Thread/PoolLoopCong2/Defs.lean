module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolForget.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# An environment with a gate, and two systems that agree until a state (for (P4), loops)

The infinite half of the congruence of `≤` for loops replaces the rounds of the loop some at a
time.  The rounds that are replaced are run beside an environment that takes their result and
goes on with the loop; that the run with the rounds replaced makes a marked move before it leaves
them is asked of the environment, by a gate.

* `Env.gate E₀ ok`: the environment `E₀` of a pool whose results are in `Y ⊕ A`, with a flag that is
  set at the first marked move.  A result on the right is taken only when the flag is set, or at a
  state in `ok`.  `Env.Named.gate`: it has names, if `E₀` has.
* `gate_sim`: a run beside `E₀.gate ok` is a run beside `E₀`.  `gate_open`: a run beside `E₀` is a run beside
  `E₀.gate ok` from a state whose flag is set.  `gate_of_inv`: so is a run of a pool that never has a
  result on the right in its outbox.  `gate_marked`: a run beside `E₀.gate ok` from a state whose flag is not
  set to one whose flag is set has a marked move.
* `Sys.Agree U V Tk`: the steps and the moves of `U` are those of `V`, but from the states in `Tk`.
  `Agree.reach`, `Agree.sreach`, `Agree.inf`, `Agree.div`: a run of `U` is a run of `V`, or both come to
  a state in `Tk` from which `U` has the rest of the run.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## Two systems that agree until a state -/

namespace Sys

variable {St : Type*}

/-- The steps and the moves of `U` are those of `V`, but from the states in `Tk`. -/
structure Agree (U V : Sys St) (Tk : St → Prop) : Prop where
  /-- a step is a step -/
  step : ∀ u u', U.step u u' → V.step u u' ∨ Tk u
  /-- a move is the move -/
  move : ∀ u b u', U.move u b u' → V.move u b u' ∨ Tk u
  /-- a state at `⊥` is one -/
  bot : ∀ u, U.bot u → V.bot u

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

/-! ## The gate -/

/-- The environment `E₀` with a gate.  A state has a flag, which is set at the first marked move.
A result on the right is taken only when the flag is set, or at a state in `ok`. -/
def Env.gate (E₀ : Env 𝔸 W Fml (Y ⊕ A)) (ok : E₀.Q → Prop) : Env 𝔸 W Fml (Y ⊕ A) where
  Q := E₀.Q × Bool
  part x := E₀.part x.1
  move x B N l acc x' := E₀.move x.1 B N l acc x'.1 ∧ x'.2 = (x.2 || acc) ∧
    ∀ s a r o, l = MvLbl.cont s (Sum.inr a) r o → x.2 = true ∨ ok x.1

/-- The permutations act on the states of `E₀.gate ok`, and keep the flag. -/
instance Env.gateMulAction (E₀ : Env 𝔸 W Fml (Y ⊕ A)) [MulAction (FinPerm 𝔸) E₀.Q]
    (ok : E₀.Q → Prop) : MulAction (FinPerm 𝔸) (E₀.gate ok).Q where
  smul π x := (π • x.1, x.2)
  one_smul x := Prod.ext (one_smul _ x.1) rfl
  mul_smul π ρ x := Prod.ext (mul_smul π ρ x.1) rfl

end Pool

end SSA
