module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdThr.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThr.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdMoveThrOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hBase : FwdThrBaseOk M sem E fz own G Rs F τz d Jr)
    (hFork : FwdThrForkOk M sem E fz own G Rs F τz d Jr)
    (hNew : FwdThrNewlockOk M sem E fz own G Rs F τz d Jr)
    (hStop : FwdThrStopOk M sem E fz own G Rs F τz d Jr)
    (hJoin : FwdThrJoinOk M sem E fz own G Rs F τz d Jr)
    (hDet : FwdThrDetachOk M sem E fz own G Rs F τz d Jr)
    (hAcq : FwdThrAcquireOk M sem E fz own G Rs F τz d Jr)
    (hRel : FwdThrReleaseOk M sem E fz own G Rs F τz d Jr)
    (hDes : FwdThrDestroyOk M sem E fz own G Rs F τz d Jr) :
    FwdMoveThrOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl hb hacc hMv hF hB htk hJ ho hkp ho'
  have go : ∀ P : MvLbl 𝔸 W Fml Zr → Prop, FwdThrAtOk M sem E fz own G Rs F τz d Jr P → P lb →
      FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l :=
    fun P h hP => h H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB
      htk hJ ho hkp ho'
  cases hl with
  | quiet => exact go _ hBase rfl
  | node l₁ =>
    cases l₁ with
    | fork a Q => exact go _ hFork ⟨a, Q, rfl⟩
    | stop a p => exact go _ hStop ⟨a, p, rfl⟩
    | join a p => exact go _ hJoin ⟨a, p, rfl⟩
    | detach a => exact go _ hDet ⟨a, rfl⟩
    | newlock ℓ R r => exact go _ hNew ⟨ℓ, R, r, rfl⟩
    | acquire ℓ r => exact go _ hAcq ⟨ℓ, r, rfl⟩
    | release ℓ r => exact go _ hRel ⟨ℓ, r, rfl⟩
    | destroy ℓ r => exact go _ hDes ⟨ℓ, r, rfl⟩
  | cont _ _ _ h => exact h.elim

end

end SSA.V15c66f83.SC.Pool
