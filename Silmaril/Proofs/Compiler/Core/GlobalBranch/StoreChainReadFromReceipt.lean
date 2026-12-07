module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.ReadFrom.Defs

public section
namespace Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainReadFromReceipt

open Silmaril.Cerberus Core Core.Dynamics Bmc.Preexec Bmc.PreexecCat Bmc.WitnessSmt
open Bmc.GlobalScalarInit Bmc.GlobalScalarInit.TypedBranch Bmc.GlobalScalarInit.TypedBranch.Skeleton
open Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
open Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
open Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}
  {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
  {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}

theorem sound (s : Sample k pm r cat deps n)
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
      Projected.fieldOk s.execution dst "rf-inv" obs = true ∧ obs.value = src.event := by
  unfold Sample.readFromSelector at h
  cases hd : k.upstreamId read with
  | none => simp [hd] at h
  | some readId =>
    cases hs : k.upstreamId (w.rf read) with
    | none => simp [hd, hs] at h
    | some sid =>
      cases ht : s.execution.source readId with
      | none => simp [hd, hs, ht] at h
      | some dst =>
        cases hw : s.execution.source sid with
        | none => simp [hd, hs, hw] at h
        | some src =>
          cases ho : s.execution.readout readId "rf-inv" with
          | none => simp [hd, hs, ht, hw, ho] at h
          | some obs =>
            simp only [Option.bind_eq_bind, hd, hs, ht, hw, ho, Option.bind_some] at h
            split at h
            next good =>
              have e := Option.some.inj h
              subst sourceId
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at good
              rcases good with ⟨⟨⟨⟨⟨hr, hn⟩, hdg⟩, hsg⟩, hf⟩, hv⟩
              exact ⟨rfl, readId, dst, src, obs, rfl, ht, hw, ho, hr, hn, hdg, hsg, hf, hv⟩
            next => contradiction

end Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainReadFromReceipt
