module

import Silmaril.SSA.KrishnaswamiSplitTransitions.Thms

/-! Independent Silmaril client of Neel Krishnaswami’s guarded S3 rules. -/
universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool
open _root_.SSA.SC.Pool (LibSt)
open Nom SepAlg
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

/-- The round step is proved. The fifteen premises here suffice for matching moves. -/
theorem conditionalTransitions
    (makeOld : FwdEnvOldMakeOk M sem E fz own G Rs F τz d Jr)
    (afterOld : FwdEnvOldAfterOk M sem E fz own G Rs F τz d Jr)
    (afterQuiet : FeeAfterQuietOk M sem E fz own G Rs F τz d Jr)
    (afterNode : FeeAfterNodeOk M sem E fz own G Rs F τz d Jr)
    (joinOut : FtjOutOk M sem E fz own G Rs F τz d Jr)
    (joinBind : FtjBindOk M sem E fz own G Rs F τz d Jr)
    (acqCopy : FtaCopyOk M sem E fz own G Rs F τz d Jr)
    (acqOut : FtaOutOk M sem E fz own G Rs F τz d Jr)
    (acqBind : FtaBindOk M sem E fz own G Rs F τz d Jr)
    (relCopy : FtrCopyDirtyOk M sem E fz own G Rs F τz d Jr)
    (relOut : FtrOutOk M sem E fz own G Rs F τz d Jr)
    (relFlush : FtrFlushOk M sem E fz own G Rs F τz d Jr)
    (relToken : FtrPrivTkOk M sem E fz own G Rs F τz d Jr)
    (desOut : FtyOutOk M sem E fz own G Rs F τz d Jr)
    (desBind : FtyBindOk M sem E fz own G Rs F τz d Jr) :
    FwdStepOk M sem E fz own G Rs F τz d Jr ∧ FwdMoveOk M sem E fz own G Rs F τz d Jr := by
  refine ⟨fwdStepOk E fz own G Rs F τz d Jr, fwdMoveOk_of ?_ ?_ (fwdMoveContOk E fz own G Rs F τz d Jr)⟩
  · exact fwdMoveEnvOk_of E fz own G Rs F τz d Jr
      (fwdEnvOldOk E fz own G Rs F τz d Jr makeOld afterOld)
      (fwdEnvERestOk E fz own G Rs F τz d Jr afterQuiet afterNode)
  · exact fwdMoveThrOk_of (fwdThrBaseOk E fz own G Rs F τz d Jr)
      (fwdThrForkOk E fz own G Rs F τz d Jr) (fwdThrNewlockOk E fz own G Rs F τz d Jr)
      (fwdThrStopOk E fz own G Rs F τz d Jr) (fwdThrJoinOk E fz own G Rs F τz d Jr joinOut joinBind)
      (fwdThrDetachOk E fz own G Rs F τz d Jr) (fwdThrAcquireOk E fz own G Rs F τz d Jr acqCopy acqOut acqBind)
      (fwdThrReleaseOk E fz own G Rs F τz d Jr relCopy relOut relFlush relToken)
      (fwdThrDestroyOk E fz own G Rs F τz d Jr desOut desBind)

/-- Two states discussed in older environment objections violate fields of
the weak predicate already. This proves neither environment obligation. -/
theorem excludesTwoOverlaps
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint l.2.1.pool.dom x.env.free ∧
      Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.priv := by
  refine ⟨?_, h.privTk⟩
  apply Disjoint.mono_left _ h.keyFree
  intro a ha
  simp only [Finset.mem_union, ha, true_or]

end SSA.Vf590ad4c.SC.Pool
