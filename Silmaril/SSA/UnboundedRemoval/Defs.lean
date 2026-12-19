module

public import Silmaril.SSA.HavocDerivations.Defs

/-! # Forking the local producer instead of the removed heap

Independent Silmaril work in Neel Krishnaswami's original *ssa-v2* calculus
at `80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section

namespace SSA.UnboundedRemoval

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {Γ : Ctx sig} {k : sig.LTy}

/-- Determinacy of the removed subheap at every environment.
This condition puts no bound on the number of keys. -/
abbrev PrecisePart (q : Assn (model 𝔸) Γ) : Prop :=
  ∀ γ, ((q.wk (A := .unit)).fam γ).Determinate

/-- Remove a heap satisfying `q` and ignore the unit response. -/
def remove (q : Assn (model 𝔸) Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .exhale .unit q.wk s.wk

/-- Refill the removed subheap. This prefix may block. -/
def refill (q : Assn (model 𝔸) Γ) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .inhale .unit q.wk s.wk

/-- Pass control from a unit producer to a suffix in the original context. -/
def before (c : CTm T Γ (.arr .unit) .reg) (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .slet (.lam s.wk) c

/-- The single response test for deleting a reset before removing
the same part. Neither side gets to use an extra heap or token. -/
def eraseTest (q : Assn (model 𝔸) Γ) (b : Bool) : Prop :=
  let t := remove q (.app .stoup .unit)
  D (.eqReg b (.arr .unit .emp .none) (CTm.havoc q t) t (liftA T q))

end SSA.UnboundedRemoval
