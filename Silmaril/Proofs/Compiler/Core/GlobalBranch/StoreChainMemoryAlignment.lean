module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Memory.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Thms
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics Producer Preexec WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

theorem memoryAlignmentProof (g : Checked a l tid) (u : Inputs) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : MemoryCut a u n o) :
    o.raw.deps.addr = (source a l tid).deps.addr ∧ o.raw.deps.data = (source a l tid).deps.data ∧
    o.projected.deps.addr = (preexec a l tid).addr ∧ o.projected.deps.data = (preexec a l tid).data := by
  obtain ⟨_,origin⟩ := run_origin g u _ o h
  obtain ⟨f,hf,c,clean⟩ := cut
  let env := Taint.globals [p.global.name]
  have cleanGlobal : env p.global.name.key = some [] := Taint.globals_singleton p.global.name
  have all : Taint.walkWith o.taintScope u.pureExpand _ [] env q.source = some o.taint := origin.taintReplay
  obtain ⟨tail,ht,_,_,_,data,addr⟩ := taint_fold_deps q.body.spine o.taintScope u.pureExpand (n+6) [] _ o.taint all
  simp only [List.nil_append,ReaderFrame.split_eq _ _ hf] at ht
  obtain ⟨ta,td⟩ := ReaderFrame.memory_frame o.taintScope u.pureExpand n _ env f _ c clean tail ht
  obtain ⟨_,_,_,_,_,_,raw⟩ := origin.rawInput
  have ra : o.raw.deps.addr = [] := by simpa only [raw,readerInput] using (addr cleanGlobal).trans ta
  have rd : o.raw.deps.data = [] := by simpa only [raw,readerInput] using data.trans td
  obtain ⟨_,as,ds,_,_,ha,hd,_,_,_,_,_,deps⟩ :=
    (ActionMap.project_eq_some_iff _ _ _ _ _ _ _).mp o.projectedBy
  rw [ra] at ha
  rw [rd] at hd
  change some [] = some as at ha
  change some [] = some ds at hd
  cases Option.some.inj ha
  cases Option.some.inj hd
  exact ⟨ra,rd,by simp [deps]; rfl,by simp [deps]; rfl⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
