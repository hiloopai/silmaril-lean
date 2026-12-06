module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.StrongSequence (parentRows embed)

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {source : Body} {raw : EE} {budget : Nat} {rows : List SourceRow}

theorem typedScanProof (c : Spine p loc marker ci source raw budget rows) : sites budget [] source = some rows := by
  cases c with
  | ending e => exact (congrArg (sites 128 []) e.source_eq).symm.trans e.reader.sites_eq
  | store _ _ _ _ _ _ _ _ _ h _ _ => exact h

theorem rawScanProof (c : Spine p loc marker ci source raw budget rows) : sites budget [] raw = some rows := by
  cases c with
  | ending e => exact e.rawScan
  | store _ _ _ _ _ _ _ _ _ _ h _ => exact h

theorem eraseProof (c : Spine p loc marker ci source raw budget rows) : erase budget source = some raw := by
  induction c with
  | ending e => exact (congrArg (erase 128) e.source_eq).symm.trans e.erased.erased
  | store _ _ _ _ _ left _ _ _ _ _ _ ih => simp [erase,left,ih]

theorem savesProof (c : Spine p loc marker ci source raw budget rows) : saves raw = saves c.readerRaw := by
  induction c with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ noLabels _ _ _ ih => simp [saves,noLabels,Spine.readerRaw,ih]

theorem budgetProof (c : Spine p loc marker ci source raw budget rows) : budget = 128 + c.stores.length := by
  induction c with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [Spine.stores,ih,Nat.add_assoc]

theorem inventoryProof (c : Spine p loc marker ci source raw budget rows) :
    rows = c.stores.map (fun (path,_) => (path,.pos,.store .na)) ++
      (ReaderRows c.reader).map (fun r => (c.readerPath ++ r.1,r.2)) := by
  induction c with
  | ending e =>
    change ReaderRows e.reader = (ReaderRows e.reader).map (fun r => (r.1,r.2))
    simp
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [parentRows,Spine.stores,Spine.reader,Spine.readerPath,List.map_cons,List.map_map]
    conv => lhs; rw [ih]
    simp only [List.map_append,List.map_map]
    rfl

theorem lastProof (c : Spine p loc marker ci source raw budget rows) (old : Int) :
    c.last old = (c.stores.getLast?.map Prod.snd).getD old := by
  induction c generalizing old with
  | ending _ => rfl
  | store _ _ value _ _ _ _ _ _ _ _ tail ih =>
    simp only [Spine.stores,Spine.last,ih]
    cases h : tail.stores with
    | nil => rfl
    | cons x xs => simp [List.getLast?_cons,List.getLast?_map]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
