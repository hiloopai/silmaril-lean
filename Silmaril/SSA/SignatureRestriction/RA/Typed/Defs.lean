module

public import Silmaril.SSA.SignatureRestriction.RA.Overlay.Thms
public import Silmaril.SSA.SignatureRestriction.RA.Consequences.Thms
public import Silmaril.SSA.SignatureRestriction.SC.Thms

/-! RA machines at a designated signature and at its restriction. -/

@[expose] public section

namespace SSA.SignatureRestriction.Viewed

open Nom Designated.Ref

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  {h : Sig.Hom s t} {I : Designated.Ref.Model 𝔸 C W}
  (p : SignatureTransport.Restriction h I B)

/-- The genuine overlay over the designated SC reduct. Both memories and their erasure stay fixed. -/
noncomputable def restricted (R : RAV.Over I.Mt Mem) : RAV.Over p.model.Mt Mem :=
  overlay (actionReplies h I p.flip p.loc) R (threadMachine h I p.flip p.loc)

/-- Identify nominal exit carriers only. Use the original scheduler on each signature. -/
def ScheduledAt (T : ThrModel I.toInterpretation (h.thr N))
    (M : Machine 𝔸 (I.sig.withView 𝔸) Mem) {X Y : NomCat.{0,0} 𝔸} (e : X = Y)
    (c : (p.thread T).Tr X) (d : T.Tr Y) : Prop :=
  Agrees (M.restrict (actions h I p.flip p.loc).withView) M
    (St.init (Tree.forget (show (p.thread T).Tr Y from e ▸ c))) (St.init (Tree.forget d))

end SSA.SignatureRestriction.Viewed
