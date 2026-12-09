module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.ReadFrom.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainReadFromReceipt

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Skeleton Core Core.Dynamics Preexec PreexecCat WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}
  {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
  {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}

/-- The supplied selector identifies the captured source Event of the checked
`rf_inv` application. The two occurrences are active in the sampled model. -/
theorem Sample.readFromSelector_sound (s : Sample k pm r cat deps n)
    (w : Choices (ids (preexec a l tid)).length) (read : Vertex (preexec a l tid))
    {sourceId : Nat} (h : s.readFromSelector w read = some sourceId) :
    k.upstreamId (w.rf read) = some sourceId ∧
    ∃ readId dst src obs,
      k.upstreamId read = some readId ∧
      s.execution.source readId = some dst ∧ s.execution.source sourceId = some src ∧
      s.execution.readout readId "rf-inv" = some obs ∧
      dst.read = true ∧ src.read = false ∧
      Projected.truth s.execution dst.guardValue = some true ∧
      Projected.truth s.execution src.guardValue = some true ∧
      Projected.fieldOk s.execution dst "rf-inv" obs = true ∧ obs.value = src.event :=
  Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainReadFromReceipt.sound s w read h

/-- The same installed source ID is obtained from the local codec round trip.
No local script satisfaction or upstream/local model equality is assumed. -/
theorem Sample.readFromSelector_decode_encode (s : Sample k pm r cat deps n)
    (w : Choices (ids (preexec a l tid)).length) (read : Vertex (preexec a l tid))
    {sourceId : Nat} (h : s.readFromSelector w read = some sourceId) :
    k.upstreamId ((WitnessSmt.decode (encode w) (encode_inRange w)).rf read) = some sourceId := by
  rw [decode_encode]
  exact (s.readFromSelector_sound w read h).1

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
