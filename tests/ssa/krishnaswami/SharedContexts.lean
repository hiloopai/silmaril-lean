module

import Silmaril.SSA.KrishnaswamiSharedContexts.Thms
import Silmaril.SSA.StandardClosedRuns.Institution.Thms
meta import Lean.Elab.Command

/-! Both versions of Neel Krishnaswami's heap example, and Silmaril's
derivation-only rule with every rule enabled. -/

namespace SSA.SharedContexts.Example

open Nom SepAlg Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private abbrev Claim (A : Type) [DecidableEq A] [Infinite A] : Prop :=
  V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem
    (regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7)

example : V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr A)) .tot → Claim A :=
  V4b3f8f5b.SC.Std.prog3_ctxEqR_order_laws

example : Claim A := V014e1d3a.SC.Std.prog3_ctxEqR_order_laws

example : Claim ℕ ∧ ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr ℕ)) .tot :=
  ⟨StandardClosedRuns.prog3_ctxEqR_order_laws, StandardClosedRuns.not_total_roInv⟩

-- Krishnaswami uses the inner flag. The permissions also suffice at the outer flag.
example (b : Bool) : Claim A :=
  V014e1d3a.SC.Std.CEq.ctxEqR_std_order_laws (R := fun _ => SSA.Ref.CRuleD16.NoDetRo)
    (fun _ h => (h.1.2.1 rfl).elim) (fun _ h => (h.1.2.2 rfl).elim)
    (fun _ h => (h.2 rfl).elim) (V014e1d3a.SC.Std.prog3_eq_noRo b)

private noncomputable abbrev P := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅

example : (SSA.Std.statePart (emp : Heap ℕ), Obs.obs ⊤ ∅) ∈ P.sat () := ⟨rfl, rfl⟩

-- The *same* derivation can be used with the larger set of permissions.
open Silmaril.SSA.SeparationInstitution StandardClosedRuns

local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

example (b : Bool) : Claim ℕ ∧ Native.Valid (Institution.regions (poolEqRuns ℕ))
    (Native.contract P.sat (prog3, exit7) lty7.at) := by
  have d : RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) (fun _ _ => True)
      (.eqReg b lty7 prog3 exit7 P) :=
    (V014e1d3a.SC.Std.prog3_eq_noRo b).mono (fun _ _ _ => trivial)
  exact ⟨StandardClosedRuns.CEq.ctxEqR_std_order_laws d, Institution.region_iff.mpr (semOrder d)⟩

end SSA.SharedContexts.Example

-- Exports resolve to the original constants. The two new theorems have distinct owners.
open Lean in
run_cmd do
  let env ← getEnv
  let owner (n m : Name) : Elab.Command.CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong owner for {n}"
  for n in [``SSA.V014e1d3a.SC.Std.CEq.ctxEqR_std_order, ``SSA.V014e1d3a.SC.Std.prog3_ctxEqR_order,
      ``SSA.V014e1d3a.SC.Std.CEq.ctxEqR_std_order_laws, ``SSA.V4b3f8f5b.SC.Std.prog3_ctxEqR_order_laws] do
    owner n `Silmaril.SSA.KrishnaswamiClosedRuns.Std.EqPoolHolesRuns.Thms
  owner ``SSA.StandardClosedRuns.prog3_ctxEqR_order_laws
    `Silmaril.SSA.KrishnaswamiSharedContexts.Std.EqPoolHolesRuns.Thms
  owner ``SSA.StandardClosedRuns.CEq.ctxEqR_std_order_laws `Silmaril.SSA.KrishnaswamiSharedContexts.Thms
