module

public import Silmaril.SSA.BaseRuleRepair.Binder.Defs
import Silmaril.Proofs.SSA.BaseRuleRepair.Binder

/-!
# A record equation that cannot be applied at a fresh variable

New comparison for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
We compare the original allocation contract with that of `BaseStructure.Weakening`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref BaseStructure BaseStructure.Weakening

variable (N : Type) [DecidableEq N] [Infinite N]

local notation "D" => Der (Weakening.specs N) (HeapTypicality.effects N)
local notation "V" => (Ty.base Std.SBase.val)
local notation "B" => (Ty.base Std.SBase.loc)

/-- Even with both label typings, the pointwise proof step of §1.9
can fail in the full calculus with a valid, imprecise allocation contract. -/
theorem pointwise_failure :
    let L : LTyR (Std.model N) [] (.arr V) := LTyR.arr (I := Std.model N) V .top .one
    let K : LTyR (Std.model N) [] (.arr B) := LTyR.arr (I := Std.model N) B .emp .none
    let t := suspend N (forward (code N))
    let u := suspend N (RTm.specTm .emp (result N))
    D (.lab .part L t K) ∧ D (.lab .part L u K) ∧ D (.eqLab L t u K) ∧
      ¬ D (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) .emp) :=
  Proofs.pointwise_failure N

/-- Adding a unit witness preserves the label premise. The jump equation
under the location and witness binders is still impossible. -/
theorem witness_failure :
    let L := LTyR.arr (I := Std.model N) (Γ := []) V .top .one
    let t := suspend N (forward (code N))
    let u := suspend N (RTm.specTm .emp (result N))
    D (.eqLab (L.wk (A := .unit)) t.wk u.wk (LTyR.arr (I := Std.model N) B .emp .none)) ∧
      ¬ D (.eqReg ((L.wk (A := B)).wk (A := .unit))
        (.app t.wk.wk (.var (.s .z))) (.app u.wk.wk (.var (.s .z))) .emp) :=
  Proofs.witness_failure N

/-- Under the original standard contract the same jumps are provably equal. -/
theorem pointwise_standard :
    let L := LTyR.arr (I := Std.model N) (Γ := []) V .top .one
    let t := suspend N (forward (code N))
    let u := suspend N (RTm.specTm .emp (result N))
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) .emp) :=
  Proofs.pointwise_standard N

end SSA.BaseRuleRepair
