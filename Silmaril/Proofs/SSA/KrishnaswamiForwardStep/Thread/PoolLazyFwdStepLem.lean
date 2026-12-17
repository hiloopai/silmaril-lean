module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepLem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepLem.lean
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

theorem proof_fwdStepOk_of_cases {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hRet : FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsRet)
    (hAct : FwdStepCase M sem E fz own G Rs F τz d Jr TreeIsAct)
    (hFork : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .fork))
    (hStop : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .stop))
    (hJoin : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .join))
    (hDetach : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .detach))
    (hNew : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .newlock))
    (hAcq : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .acquire))
    (hRel : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .release))
    (hDes : FwdStepCase M sem E fz own G Rs F τz d Jr (TreeIsOp .destroy)) :
    FwdStepOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x r r' l hat hstep hck hsafe hout
  cases hstep with
  | @mk D σr σr' q t B N z hF hs hd =>
    have hs0 := hs
    cases hs0 with
    | base ht _ _ _ _ =>
      exact hAct H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, _, rfl⟩ hck hsafe hout
    | fork ht _ _ _ _ _ _ _ _ =>
      exact hFork H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | stop ht _ _ _ =>
      exact hStop H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | stopRest ht _ _ _ _ =>
      exact hStop H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | ret ht =>
      exact hRet H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, rfl⟩ hck hsafe hout
    | join ht _ =>
      exact hJoin H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | detach ht _ =>
      exact hDetach H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe
        hout
    | newlock ht _ =>
      exact hNew H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | acquire ht _ =>
      exact hAcq H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | release ht _ =>
      exact hRel H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout
    | destroy ht _ =>
      exact hDes H θ pre gh x D σr _ q t _ _ z _ _ l hat hF hs hd ht ⟨_, _, rfl⟩ hck hsafe hout

end

end SSA.V15c66f83.SC.Pool
