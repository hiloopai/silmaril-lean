module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Assn.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageAlloc.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-! ## The parts -/

variable (T) in
/-- The part of the calculus with the heap `l ↦ x`: no cell, no token, no obligation. -/
noncomputable def ptE (l : 𝔸) (x : Val 𝔸) : LPart 𝔸 (StW 𝔸 Fam) T.Fml :=
  (((Heap.single l x, (emp : FMap 𝔸 (ACell Fam))), emp), Obs.none)

theorem smul_ptE (π : FinPerm 𝔸) (l : 𝔸) (x : Val 𝔸) :
    π • ptE T l x = ptE T (π l) (π • x) := by
  simp only [ptE, Prod.smul_mk, Heap.smul_single]
  rfl

/-! ## `alloc_at` -/

variable (T app) in
/-- **The specification of `alloc_at(w)`**: from nothing, the whole token `at_1(x, Q)` at the new
location `x`; the step puts `Q(w)`.  The side condition is that the family is precise at each
value. -/
noncomputable def allocAtSpec
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    Ref.OpSpec T (.inr Op.allocAt : sig.EOp) where
  G := .unit
  Ann := Fam
  side Q := ∀ u : Val 𝔸, Precise T.sem (app Q u)
  pre _ _ _ := {emp}
  post Q _ _ x := atE T 1 x Q
  take _ _ _ _ := {emp}
  put Q v _ _ := famE T app Q v
  side_smul π Q h u := by
    have h1 := Precise.smul T.sem_smul π (h (π⁻¹ • u))
    rwa [← happ, smul_inv_smul] at h1
  pre_smul π _ _ _ p hp := by
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  post_smul π _ _ _ _ _ hp := atE_smul π hp
  take_smul π _ _ _ _ p hp := by
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  put_smul π _ _ _ _ _ hp := famE_smul happ π hp

/-! ## `unshare` -/

variable (T app) in
/-- **The specification of `unshare(l)`**: the whole token `at_1(l, Q)` becomes the heap
`l ↦ x`, for the value `x` the step returns; the step takes `Q(x)` and puts nothing. -/
noncomputable def unshareSpec
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    Ref.OpSpec T (.inr Op.unshare : sig.EOp) where
  G := .unit
  Ann := Fam
  side _ := True
  pre Q l _ := atE T 1 l Q
  post _ l _ x := {ptE T l x}
  take Q _ _ x := famE T app Q x
  put _ _ _ _ := {emp}
  side_smul _ _ _ := trivial
  pre_smul π _ _ _ _ hp := atE_smul π hp
  post_smul π _ l _ x p hp := by
    obtain rfl : p = ptE T l x := hp
    exact smul_ptE π l x
  take_smul π _ _ _ _ _ hp := famE_smul happ π hp
  put_smul π _ _ _ _ p hp := by
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π

end RAV.Atomic

end SSA.Designated
