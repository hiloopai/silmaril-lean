module

public import Silmaril.SSA.Krishnaswami.Model.Twice.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.Twice

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Twice.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

attribute [local instance] instNominalPUnitTwice

/-- `twiceRest` is injective in the value, if `acquire` and `release` have a result. -/
theorem twiceRest_injective {acq rel rd flt : S.Act} (bA : S.R acq) (bR : S.R rel)
    {x y : S.R rd} (h : twiceRest acq rel rd flt x = twiceRest acq rel rd flt y) : x = y :=
  proof_twiceRest_injective bA bR h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- `twiceRest` is equivariant, for a permutation that fixes the four actions. -/
theorem smul_twiceRest (π : FinPerm 𝔸) {acq rel rd flt : S.Act} (hacq : π • acq = acq)
    (hrel : π • rel = rel) (hrd : π • rd = rd) (hflt : π • flt = flt) (x : S.R rd) :
    π • twiceRest acq rel rd flt x =
      twiceRest acq rel rd flt (π • (x : S.Ret rd.kind) : S.Ret rd.kind) :=
  proof_smul_twiceRest π hacq hrel hrd hflt x

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A support of the four actions supports the thread. -/
theorem supports_twice {acq rel rd flt : S.Act} {s : Set 𝔸} (hacq : Supports s acq)
    (hrel : Supports s rel) (hrd : Supports s rd) (hflt : Supports s flt) :
    Supports s (twice acq rel rd flt) :=
  proof_supports_twice hacq hrel hrd hflt

/-! ## It faults -/

/-- The thread faults, if the lock gives the same state twice. -/
theorem twice_faults {acq rel rd flt : S.Act} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (twice acq rel rd flt)) {w w₁ : W} {bA : S.R acq}
    {bR : S.R rel} {v : S.R rd} {OA : Set (Res 𝔸 (S.Ret acq.kind × W))}
    {OD : Set (Res 𝔸 (S.Ret rd.kind × W))} {OR : Set (Res 𝔸 (S.Ret rel.kind × W))}
    (hA : M.step acq w = some OA) (hAm : Res.mk ∅ (bA, w₁) ∈ OA)
    (hD : M.step rd w₁ = some OD) (hDm : Res.mk ∅ (v, w₁) ∈ OD)
    (hR : M.step rel w₁ = some OR) (hRm : Res.mk ∅ (bR, w) ∈ OR) (hF : M.step flt w = none) :
    M.Faults (twice acq rel rd flt) w :=
  proof_twice_faults hs hA hAm hD hDm hR hRm hF

/-- The thread faults in the machine with the locks, from a state in which its lock is free and
`read` returns a value: both acquisitions leave the state as it is. -/
theorem Locks.twice_faults {ι : Type u} [DecidableEq ι] (ℒ : M.Locks ι)
    {acq rel rd flt : S.Act} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (twice acq rel rd flt)) {i : ι} {bA : S.R acq} {bR : S.R rel}
    (hopA : ℒ.op acq = some (.acq i)) (hopR : ℒ.op rel = some (.rel i)) (hokA : ℒ.ok acq bA)
    (hokR : ℒ.ok rel bR) (hopD : ℒ.op rd = none) (hopF : ℒ.op flt = none) {p : W}
    {v : S.R rd} {OD : Set (Res 𝔸 (S.Ret rd.kind × W))} (hD : M.step rd p = some OD)
    (hDm : Res.mk ∅ (v, p) ∈ OD) (hF : M.step flt p = none) {F : Finset ι} (hi : i ∈ F) :
    (lockMachine ℒ).Faults (twice acq rel rd flt) (p, (Free.some F : Free ι)) :=
  Locks.proof_twice_faults ℒ hs hopA hopR hokA hokR hopD hopF hD hDm hF hi

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- A state of the rule of `par` with locks: the part of the thread is `emp`, and one lock is
free and has a heap of what it guards. -/
theorem Locks.single_mem {ι : Type u} [DecidableEq ι] (ℒ : M.Locks ι) {i : ι} {p : W}
    (hp : p ∈ ℒ.R i) :
    (p, (Free.some {i} : Free ι)) ∈ star (up ι ({emp} : Set W)) (LockInv ℒ) := by
  refine ⟨(emp, Free.none), (p, Free.some {i}), ⟨rfl, rfl⟩, ⟨{i}, p, emp, rfl, ?_, join_emp p⟩,
    lock_join_none.2 ⟨join_comm (join_emp p), rfl⟩⟩
  exact BigStar.cons (R := ℒ.R) (i := i) (Finset.notMem_empty i) hp BigStar.nil (join_emp p)

end Machine

end SSA
