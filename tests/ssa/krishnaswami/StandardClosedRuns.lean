module

import Silmaril.SSA.StandardClosedRuns.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Standard SC clients at Neel Krishnaswami's 990f4482 grammar.
G1 and the allocation and label equations are from his calculus. -/

namespace SSA.StandardClosedRuns.Example

open Nom SepAlg Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- This heap contains an existing live cell, not owned by the tested program.
example (l : ℕ) :
    let w := Heap.single l (Val.num 42)
    (model ℕ).Mt.withSched.outPlus (run (St.init ((prog3 (𝔸 := ℕ)).den ()).forget)) w =
      some {some (some (Res.mk ∅ (Val.num 7, w)))} :=
  prog3_outPlus _

-- The same G1 fork/join that obstructs total invariance has a derived outer equation.
-- Neither the validity of this equation nor its use in contexts requires total invariance.
example : V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model ℕ).Mt T.sem (regTy post pre) ∅
    (regFill parallel) (regFill serial) ∧ ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot :=
  ⟨region equation, not_total_roInv⟩

-- A Boolean name selects the direction of the pair. Inputs, resources and
-- exit assertions are unchanged by the link into the native vocabulary.
private noncomputable def pairName (reverse : Bool) :=
  if reverse then (serial, parallel) else (parallel, serial)

private theorem linked :
    (Native.room (Institution.regions (poolEqRuns ℕ)) (Native.codeLink pairName)).Entails ∅
      (Native.contract pre.sat false post.at) :=
  (Native.implemented_iff _ _ _ _ _).mpr (Institution.region_iff.mpr (semOrder equation))

-- Recover the equation by satisfaction at the link. No derivability premise
-- is needed when the client already has the institutional contract.
example {X : Type} [Nominal ℕ X]
    {Φ : Pool.Fill ℕ (model ℕ).sig T.Fml (regHoles (model ℕ) Γ K) → T.Tr X}
    {Q : Finset ℕ → Set (X × Part ℕ (Heap ℕ) T.Fml)} {D : Finset ℕ} {h g w : Heap ℕ}
    (test : V4b3f8f5b.SC.Pool.HoledRuns (model ℕ).Mt T.sem (regTy post pre)
      Φ Q (fun _ => ∅) D (SSA.Std.statePart h)) (frame : Join h g w) :
    Agreement (model ℕ).Mt.withSched (run (St.init (Φ (regFill parallel)).forget))
      (run (St.init (Φ (regFill serial)).forget)) w := by
  have native := (Native.implemented_iff _ _ _ _ _).mp linked
  have eq : CEqRegRuns (poolEqRuns ℕ) post parallel serial pre := Institution.region_iff.mp native
  exact observe (V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 not_blocked SSA.Std.localActD16 eq) test frame

section Label

open RunEffects.Judgment

variable {Δ : Ctx SSA.Std.sigD16} {ξ : Comp Δ} {k : SSA.Std.sigD16.LTy}
  (L : LTyR T.parts Δ k)

private abbrev project : CTm T Δ ξ k (.lab k) := .fst (.pair .stoup .stoup)

private theorem project_eq (b : Bool) : Der (.eqLab b L (project (ξ := ξ)) .stoup L) :=
  let t : Der (.lab .part L (CTm.stoup (ξ := ξ)) L) := .stoup trivial .part
  .andBeta1 trivial (.fst trivial .part (.pair trivial .part t t)) t

example : Native.Valid (Institution.labels (poolEqRuns ℕ))
    (Native.contract (fun g => L.at g.1 g.2) (project (ξ := ξ), .stoup) (fun g => L.at g.1)) :=
  Institution.label_iff.mpr (semOrder (project_eq L false))

example (b : Bool) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model ℕ).Mt T.sem (Label.ty L L) ∅
      (Label.fill (project (ξ := ξ))) (Label.fill (CTm.stoup (ξ := ξ))) :=
  label (project_eq L b)

end Label
end SSA.StandardClosedRuns.Example

open Lean in
run_cmd do
  let env ← getEnv
  let author := `SSA.V4b3f8f5b
  for n in [`Ref.validRegRuns_hasRuns, `SC.PoolEqAtRuns.equivR, `SC.PoolEqAtRuns.ctxEqRuns,
      `SC.CEqRegRuns.ctxEqRuns, `Ref.CDerOn.ctxEqR_order] do
    let some idx := env.getModuleIdxFor? (author ++ n) | throwError "Missing {n}"
    unless env.header.moduleNames[idx.toNat]! ==
        `Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms do
      throwError "Unexpected owner of {n}"
  for (n, dependency) in [
      (author ++ `Ref.CDerOn.ctxEqR_order, author ++ `SC.EqSemRuns.SatOrder),
      (author ++ `Ref.CDerOn.ctxEqR_order, author ++ `SC.EqSemRuns.DetSoundOrder),
      (author ++ `Ref.CDerOn.ctxEqR_order, author ++ `Ref.SafeRel.RoInvAtR),
      (`SSA.StandardClosedRuns.semOrder, author ++ `Ref.CJudg.SemOrder),
      (`SSA.StandardClosedRuns.region, author ++ `SC.Pool.Fill.CtxEqRuns),
      (`SSA.StandardClosedRuns.label, author ++ `SC.Pool.Fill.CtxEqRuns),
      (`SSA.StandardClosedRuns.observe, author ++ `SC.Pool.HoledRuns)] do
    let some info := env.find? n | throwError "Missing {n}"
    unless info.getUsedConstantsAsSet.contains dependency do throwError "Missing {dependency} in {n}"
