module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Defs
public import Silmaril.Semantics.ITreeInterpret.Defs

/-! # The pending-aware tagged request as a generic fold handler -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic

open Silmaril.Elgot.ITree
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Answer bit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.BitQuery (queryBit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
  renaming Trace → TaggedTrace, request → taggedRequest
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree (Events)

def replyBits : value Answer → Bool × Bool
  | .inl b => (false, queryBit b)
  | .inr b => (true, queryBit b)

/-- Reuse the canonical tagged request. Mapping successful replies keeps the
pending opcode and query as an incomplete outcome without adding an exchange. -/
def taggedHandler : Interpret.Handler Events TaggedTrace
  | _, .ask (op, q) => replyBits <$> taggedRequest op (bit q)

end Silmaril.Isotope.Bridge.RetainedBitRTL.Flat.Monadic
