module

import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackOk.Thms
import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdStep.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdThrLem.Defs

/-! Independent comparisons of three editions of Neel Krishnaswami's
SC forward obligations. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V30ccd958.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Ve2a996fe.SC.Pool (LzSt BkGh FwdHyp)
open scoped ProdAlg

universe u

variable {𝔸 W Fml Y Z Zr : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸} {F : E.Q → Prop}

/-- The final theorem discharges the intermediate six-premise statement. -/
theorem intermediate : SSA.V0ec8184a.SC.Pool.FwdHeapInv (Z := Z) (Zr := Zr) M sem E own G F :=
  fun _ hV hEq hSupp _ _ => fwdHeapInv E own G F hV hEq hSupp

/-- The earliest obligation does not assume ownership equivariance.
Supply it explicitly to obtain that edition from the final theorem. -/
theorem earliestOfEquivariant
    (hEq : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding) :
    SSA.V15c66f83.SC.Pool.FwdHeapInv (Z := Z) (Zr := Zr) M sem E own G F :=
  fun hV hSupp _ => fwdHeapInv E own G F hV hEq hSupp

variable {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (SSA.SC.Pool.LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (SSA.Ve2a996fe.SC.Pool.Env.lazyOf M sem E G Rs F).Q}

/-- Under the forward laws, replacing the heap field amounts to
adding the real product invariant to the earlier relation. -/
theorem productIff (H : FwdHyp M sem E fz own G Rs F τz d Jr) :
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ↔
    SSA.Ve2a996fe.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l ∧
      BigJoin (r.2.2.1.part ((SSA.SC.Pool.Env.liberal M sem E F).part r.2.2.2.2))
        r.2.2.1.slots r.2.2.2.1 := by
  constructor
  · intro h
    exact ⟨⟨h.fixG, h.names, h.restOut, h.gKnown, h.st, h.env, h.round, h.proph, h.every,
      h.rest, h.tbl, h.restTbl, h.dirty, h.dirtyTh, FwdAt.heapRel H h, h.phase, h.libFree,
      h.tkFree, h.gFree, h.knownL, h.knownR, h.fitL, h.fitR⟩, h.prodR⟩
  · rintro ⟨h, prod⟩
    exact ⟨h.fixG, h.names, h.restOut, h.gKnown, h.st, h.env, h.round, h.proph, h.every,
      h.rest, h.tbl, h.restTbl, h.dirty, h.dirtyTh, prod, h.phase, h.libFree,
      h.tkFree, h.gFree, h.knownL, h.knownR, h.fitL, h.fitR⟩

/-- The product-based step proof has a different obligation from the earlier proof. -/
theorem productStep : SSA.V0ec8184a.SC.Pool.FwdStepOk M sem E fz own G Rs F τz d Jr := by
  have step := SSA.V0ec8184a.SC.Pool.fwdStepOk (M := M) (sem := sem) E fz own G Rs F τz d Jr
  fail_if_success have _ : SSA.Ve2a996fe.SC.Pool.FwdStepOk M sem E fz own G Rs F τz d Jr := step
  exact step

/-- A strengthened rest case still supplies the old case. Its proof no
longer uses fit of the successor pool. -/
theorem earlierRest {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z}
    {g g' z : Part 𝔸 W Fml} {x' : LzSt 𝔸 S W Fml Y (SSA.SC.Pool.LibSt 𝔸 S W Fml Y E.Q)}
    {label : MvLbl 𝔸 W Fml Z}
    (newCase : BackInvRestAt M sem E own G F gh D σ g z x B N label σ' g' x') :
    SSA.Ve2a996fe.SC.Pool.BackInvRestAt M sem E own G F gh D σ g z x B N label σ' g' x' :=
  fun inv σD xD fit before after move _ => newCase inv σD xD fit before after move

end SSA.V30ccd958.SC.Pool.Clients
