module

public import Silmaril.Process.MaurerITree.Defs
public import Silmaril.Process.MaurerITree.Example
public import Silmaril.Process.ITreeTrace.Thms
import Silmaril.Proofs.Process.MaurerITree.Transfer
import Silmaril.Proofs.Process.MaurerITree.Example

@[expose] public section

namespace Silmaril.Process.MaurerITree

open TypedSyscall (Signature Kernel Completion)
open Silmaril.Semantics
open ITreeTrace (Flatten Sequential)

variable {left right : Signature} {S T L R : Type}
  {kl : Kernel left S L} {kr : Kernel right T R}

/-- Project either kind of left completion, including a process exit. -/
theorem sumKernel_frame_left {req : left.Request} {s : S} {t : T} {l : L}
    {done : Completion ((SumSig left right).Response (.inl req)) (S × T)}
    (h : sumKernel kl kr (.inl req) (s, t) (.inl l) done) :
    mapStore Prod.snd done = mapStore (fun _ : S => t) (mapStore Prod.fst done) :=
  Proofs.Process.MaurerITree.sumKernel_frame_left h

theorem sumKernel_frame_right {req : right.Request} {s : S} {t : T} {r : R}
    {done : Completion ((SumSig left right).Response (.inr req)) (S × T)}
    (h : sumKernel kl kr (.inr req) (s, t) (.inr r) done) :
    mapStore Prod.fst done = mapStore (fun _ : T => s) (mapStore Prod.snd done) :=
  Proofs.Process.MaurerITree.sumKernel_frame_right h

variable {M M' B Ops Tests Label Tid A Obs : Type} {os : Signature}

/-- Reindexing preserves the reply and transports the entire logical store. -/
theorem reindex_step (machine : Machine M B Ops Tests) (e : M ≃ M')
    (req : (signature Ops Tests).Request) (s : Maurer.State M B) :
    (machine.reindex e).step req (storeEquiv e B s) =
      ((machine.step req s).1, storeEquiv e B (machine.step req s).2) :=
  Proofs.Process.MaurerITree.reindex_step machine e req s

/-- Reindexing keeps every label and the endpoint for any pool and schedule.
In particular the OS store and its projected observations are unchanged. -/
theorem reindex_flatten [DecidableEq Tid] (machine : Machine M B Ops Tests) (e : M ≃ M')
    (osKernel : Kernel os T Label) {observe : Tid → (Unit ⊕ Label) → Obs}
    {schedule : List Tid} {pool : ITreeTrace.Pool (Service Ops Tests os) Tid A}
    {before after : Maurer.State M B × T} {trace : List Obs}
    {stop : ITreeTrace.End (Service Ops Tests os) Tid A} :
    Flatten (sumKernel machine.kernel osKernel) observe schedule pool before trace stop after ↔
      Flatten (sumKernel (machine.reindex e).kernel osKernel) observe schedule pool
        ((storeEquiv e B).prodCongr (Equiv.refl T) before) trace stop
        ((storeEquiv e B).prodCongr (Equiv.refl T) after) :=
  Proofs.Process.MaurerITree.reindex_flatten machine e osKernel

theorem reindex_sequential (machine : Machine M B Ops Tests) (e : M ≃ M')
    (osKernel : Kernel os T Label) {fuel : Nat} {prog : ITreeTrace.Program (Service Ops Tests os) A}
    {before after : Maurer.State M B × T} {trace : List (Unit ⊕ Label)}
    {stop : ITreeTrace.End (Service Ops Tests os) Unit A} :
    Sequential (sumKernel machine.kernel osKernel) fuel prog before trace stop after ↔
      Sequential (sumKernel (machine.reindex e).kernel osKernel) fuel prog
        ((storeEquiv e B).prodCongr (Equiv.refl T) before) trace stop
        ((storeEquiv e B).prodCongr (Equiv.refl T) after) :=
  reindex_flatten machine e osKernel

/-- Return, exit, and incomplete observations keep the same OS trace after
reindexing. This applies in particular to the AbstractIO kernel. -/
theorem reindex_observes [DecidableEq Tid] (machine : Machine M B Ops Tests) (e : M ≃ M')
    (osKernel : Kernel os T Label) {schedule : List Tid}
    {pool : ITreeTrace.Pool (Service Ops Tests os) Tid A} {before after : Maurer.State M B × T}
    {trace : List Label} {stop : ITreeTrace.End (Service Ops Tests os) Tid A} :
    Observes (sumKernel machine.kernel osKernel) schedule pool before trace stop after ↔
      Observes (sumKernel (machine.reindex e).kernel osKernel) schedule pool
        (storeEquiv e B before.1, before.2) trace stop (storeEquiv e B after.1, after.2) :=
  exists_congr fun _ => and_congr (reindex_flatten machine e osKernel) Iff.rfl

namespace Example

theorem run :
    Sequential (sumKernel machine.kernel AbstractIO.kernel) 3 (lower code)
      ((fun _ => false), before) [.inl (), .inl (), .inr observation]
      (.returned (fun _ => ())) ((fun _ => true), after) :=
  Proofs.Process.MaurerITree.example_run

theorem output : after.files 0 = some [65] := rfl

theorem observes :
    Observes (sumKernel machine.kernel AbstractIO.kernel) (List.replicate 3 ())
      (ITreeTrace.singleton (lower code)) ((fun _ => false), before) [observation]
      (.returned (fun _ => ())) ((fun _ => true), after) :=
  ⟨[.inl (), .inl (), .inr observation], run, rfl⟩

end Example

end Silmaril.Process.MaurerITree
