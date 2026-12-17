module

import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.Thms

/-!
Independent clients of Neel Krishnaswami’s forward simulation at 96c4f21a.
See `docs/ssa/ssa-v2/krishnaswami-forward-names.md` and `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.V96c4f21a.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

universe u

section Moves

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
  (own : W → Finset 𝔸) (G : Finset 𝔸)
  (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
  (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)

example : FwdStartOk M sem E own G Rs F τz d :=
  fwdStartOk E own G Rs F τz d

example : FwdStepOk M sem E fz own G Rs F τz d Jr :=
  fwdStepOk E fz own G Rs F τz d Jr

example : FwdMoveContOk M sem E fz own G Rs F τz d Jr :=
  fwdMoveContOk E fz own G Rs F τz d Jr

/-- Insert both proofs into Krishnaswami's nine-way split. -/
theorem remainingSeven
    (hNewlock : FwdThrNewlockOk M sem E fz own G Rs F τz d Jr)
    (hStop : FwdThrStopOk M sem E fz own G Rs F τz d Jr)
    (hJoin : FwdThrJoinOk M sem E fz own G Rs F τz d Jr)
    (hDetach : FwdThrDetachOk M sem E fz own G Rs F τz d Jr)
    (hAcquire : FwdThrAcquireOk M sem E fz own G Rs F τz d Jr)
    (hRelease : FwdThrReleaseOk M sem E fz own G Rs F τz d Jr)
    (hDestroy : FwdThrDestroyOk M sem E fz own G Rs F τz d Jr)
    : FwdMoveThrOk M sem E fz own G Rs F τz d Jr := by
  have hb : FwdThrBaseOk M sem E fz own G Rs F τz d Jr :=
    fwdThrBaseOk E fz own G Rs F τz d Jr
  have hf : FwdThrForkOk M sem E fz own G Rs F τz d Jr :=
    fwdThrForkOk E fz own G Rs F τz d Jr
  fail_if_success exact fwdMoveThrOk_of hb hf
  exact fwdMoveThrOk_of hb hf hNewlock hStop hJoin hDetach hAcquire hRelease hDestroy

/-- The product-changing and node hypotheses are separate. -/
theorem environment
    (hQ : FeeAfterQuietOk M sem E fz own G Rs F τz d Jr)
    (hN : FeeAfterNodeOk M sem E fz own G Rs F τz d Jr) :
    FwdEnvERestOk M sem E fz own G Rs F τz d Jr := by
  fail_if_success exact fwdEnvERestOk E fz own G Rs F τz d Jr hQ
  fail_if_success exact fwdEnvERestOk E fz own G Rs F τz d Jr hN hQ
  exact fwdEnvERestOk E fz own G Rs F τz d Jr hQ hN

/-- The unchanged-free case alone cannot be passed as the aggregate. -/
theorem oldThreads
    (hM : FwdEnvOldMakeOk M sem E fz own G Rs F τz d Jr)
    (hA : FwdEnvOldAfterOk M sem E fz own G Rs F τz d Jr) :
    FwdEnvOldOk M sem E fz own G Rs F τz d Jr := by
  fail_if_success exact fwdEnvOldOk E fz own G Rs F τz d Jr hA
  fail_if_success exact fwdEnvOldOk E fz own G Rs F τz d Jr hM
  exact fwdEnvOldOk E fz own G Rs F τz d Jr hM hA

end Moves

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

example {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Y ⊕ A' → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hK : S4KeepOk M sem E fz own G Rs F Jr J J' sd c c' τ) :
    FwdRunOk M sem E fz own G Rs F Jr J J' sd c c' τ := by
  fail_if_success exact fwdRunOk_of
  exact fwdRunOk_of hK

end SSA.V96c4f21a.SC.Pool.Examples
