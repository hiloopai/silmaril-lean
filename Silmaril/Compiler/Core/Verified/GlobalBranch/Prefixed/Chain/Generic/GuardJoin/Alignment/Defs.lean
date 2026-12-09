module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics WitnessSmt.RankedReplay Producer
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}

/-- Every reader leaf UID is assigned and denotes only that ranked
occurrence. Successful lookup by itself does not exclude aliasing. -/
abbrev UniqueUIDs (a : Ranked.Projection q slot) (u : Inputs) : Prop :=
  ∀ r : Rank a.rows.length, (a.path r).1 = .reader →
    ∃ k, u.uid (a.path r).2 = some k ∧
      ∀ s : Rank a.rows.length, (a.path s).1 = .reader → u.uid (a.path s).2 = some k → s = r

def checkUIDs (a : Ranked.Projection q slot) (u : Inputs) : Option (PLift (UniqueUIDs a u)) :=
  if h : (∀ r : Rank a.rows.length, (a.path r).1 = .reader → (u.uid (a.path r).2).isSome) ∧
      (∀ r s : Rank a.rows.length, (a.path r).1 = .reader → (a.path s).1 = .reader →
        u.uid (a.path r).2 = u.uid (a.path s).2 → s = r) then
    some ⟨by
      intro r rr
      cases hk : u.uid (a.path r).2 with
      | none => simpa [hk] using h.1 r rr
      | some k => exact ⟨k,rfl,fun s sr hs => h.2 r s rr sr (hk.trans hs.symm)⟩⟩
  else none

abbrev guardId (a : Ranked.Projection q slot) := rankId a.guardRank
abbrev yesId (a : Ranked.Projection q slot) := rankId a.yesRank
abbrev noId (a : Ranked.Projection q slot) := rankId a.noRank
abbrev resultId (a : Ranked.Projection q slot) := rankId a.resultRank

def Cut (a : Ranked.Projection q slot) (s : Continuation.Scope) (n : Nat) : Prop :=
  let r := q.body.spine.reader
  let root := q.body.spine.readerPath
  ∃ f g y z t, ReaderFrame.split r.source = some f ∧
    s.leaf (root ++ r.guardPath) = some g ∧ s.leaf (root ++ r.yesPath) = some y ∧
    s.leaf (root ++ r.noPath) = some z ∧ s.leaf (root ++ r.resultPath) = some t ∧
    ReaderFrame.Admitted s n root f (Ranked.taken q.body.spine a.initValue) g y z t

def checkCut (a : Ranked.Projection q slot) (s : Continuation.Scope) (n : Nat)
    (structuralOnly : Bool := false) : Option (PLift (Cut a s n)) := do
  let r := q.body.spine.reader
  let root := q.body.spine.readerPath
  let ⟨f,hf⟩ ← (ReaderFrame.split r.source).attach
  let ⟨g,hg⟩ ← (s.leaf (root ++ r.guardPath)).attach
  let ⟨y,hy⟩ ← (s.leaf (root ++ r.yesPath)).attach
  let ⟨z,hz⟩ ← (s.leaf (root ++ r.noPath)).attach
  let ⟨t,ht⟩ ← (s.leaf (root ++ r.resultPath)).attach
  let ⟨h⟩ ← ReaderFrame.Admitted.check s n root f (Ranked.taken q.body.spine a.initValue) g y z t structuralOnly
  return ⟨⟨f,g,y,z,t,hf,hg,hy,hz,ht,h⟩⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
