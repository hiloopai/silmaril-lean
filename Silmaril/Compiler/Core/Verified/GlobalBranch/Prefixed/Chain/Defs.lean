module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.StrongSequence (parentRows compareRows)

abbrev storeSite : SourceRow := ([0],.pos,.store .na)

structure Ending (p : TypedProfile.FileProjection) (loc : Loc) (marker : Option Nat)
    (ci : Sym) (source : Body) where
  reader : Reader
  source_eq : reader.source = source
  selected : selectSuffix p loc marker ci source = some ⟨reader,source_eq⟩
  erased : Erased (⟨p,reader⟩ : ReaderContext)
  checked : CheckedReader erased
  rawScan : sites 128 [] erased.body = some (ReaderRows reader)

/-- A checked right spine, indexed by its exact typed and erased syntax,
scan budget, and path inventory. Each added binder consumes one unit of
checker fuel and increases the erasure/scan budget by one. -/
inductive Spine (p : TypedProfile.FileProjection) (loc : Loc) (marker : Option Nat) (ci : Sym) :
    Body → EE → Nat → List SourceRow → Type where
  | ending {source : Body} (e : Ending p loc marker ci source) :
    Spine p loc marker ci source e.erased.body 128 (ReaderRows e.reader)
  | store {lhs rhs : Body} {rawL rawR : EE} {budget : Nat} {rows : List SourceRow}
      (ann : List Annot) (pat : Pattern Sym) (value : Int)
      (discard : discardUnit pat = true) (operand : storeValue p.global.name lhs = some value)
      (leftErased : erase budget lhs = some rawL)
      (leftTyped : sites budget [] lhs = some [storeSite])
      (leftRaw : sites budget [] rawL = some [storeSite])
      (noLabels : saves rawL = [])
      (sourceScan : sites (budget+1) [] (.mk ann (.sseq pat lhs rhs) : Body) = some (parentRows [storeSite] rows))
      (rawScan : sites (budget+1) [] (.mk ann (.sseq pat rawL rawR) : EE) = some (parentRows [storeSite] rows))
      (tail : Spine p loc marker ci rhs rawR budget rows) :
    Spine p loc marker ci (.mk ann (.sseq pat lhs rhs)) (.mk ann (.sseq pat rawL rawR)) (budget+1)
      (parentRows [storeSite] rows)

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {source : Body} {raw : EE} {budget : Nat} {rows : List SourceRow}

def Spine.stores : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    Spine p loc marker ci source raw budget rows → List (CoreAdapter.Path × Int)
  | _, _, _, _, .ending _ => []
  | _, _, _, _, .store _ _ value _ _ _ _ _ _ _ _ tail =>
    ([0,0],value) :: tail.stores.map (fun (path,z) => (1 :: path,z))

def Spine.reader : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    Spine p loc marker ci source raw budget rows → Reader
  | _, _, _, _, .ending e => e.reader
  | _, _, _, _, .store _ _ _ _ _ _ _ _ _ _ _ tail => tail.reader

def Spine.readerPath : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    Spine p loc marker ci source raw budget rows → CoreAdapter.Path
  | _, _, _, _, .ending _ => []
  | _, _, _, _, .store _ _ _ _ _ _ _ _ _ _ _ tail => 1 :: tail.readerPath

def Spine.readerRaw : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    Spine p loc marker ci source raw budget rows → EE
  | _, _, _, _, .ending e => e.erased.body
  | _, _, _, _, .store _ _ _ _ _ _ _ _ _ _ _ tail => tail.readerRaw

def Spine.readerErased : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    (chain : Spine p loc marker ci source raw budget rows) → Erased (⟨p,chain.reader⟩ : ReaderContext)
  | _, _, _, _, .ending e => e.erased
  | _, _, _, _, .store _ _ _ _ _ _ _ _ _ _ _ tail => tail.readerErased

def Spine.readerChecked : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    (chain : Spine p loc marker ci source raw budget rows) → CheckedReader chain.readerErased
  | _, _, _, _, .ending e => e.checked
  | _, _, _, _, .store _ _ _ _ _ _ _ _ _ _ _ tail => tail.readerChecked

def Spine.last : {source : Body} → {raw : EE} → {budget : Nat} → {rows : List SourceRow} →
    Spine p loc marker ci source raw budget rows → Int → Int
  | _, _, _, _, .ending _, old => old
  | _, _, _, _, .store _ _ value _ _ _ _ _ _ _ _ tail, _ => tail.last value

def Spine.result (c : Spine p loc marker ci source raw budget rows) (old : Int) : Int :=
  (if c.last old == c.reader.compare then c.reader.yes else c.reader.no).literal

structure Candidate (p : TypedProfile.FileProjection) (loc : Loc) (marker : Option Nat) (ci : Sym) (source : Body) where
  raw : EE
  budget : Nat
  rows : List SourceRow
  spine : Spine p loc marker ci source raw budget rows

def checkEnding (p : TypedProfile.FileProjection) (loc : Loc) (marker : Option Nat) (ci : Sym)
    (source : Body) : Option (Ending p loc marker ci source) := do
  match hr : selectSuffix p loc marker ci source with
  | none => none
  | some r =>
    match he : erase 128 source with
    | none => none
    | some raw =>
      letI : Decidable (sites 128 [] raw = some (ReaderRows r.val)) := compareRows _ _
      if hs : sites 128 [] raw = some (ReaderRows r.val) then do
        let e : Erased (⟨p,r.val⟩ : ReaderContext) := ⟨raw,(congrArg (erase 128) r.property).trans he,
          hs.trans r.val.sites_eq.symm⟩
        let checked ← checkReader e
        some ⟨r.val,r.property,hr,e,checked,hs⟩
      else none

def checkBody (p : TypedProfile.FileProjection) (loc : Loc) (marker : Option Nat) (ci : Sym)
    (fuel : Nat) (source : Body) : Option (Candidate p loc marker ci source) :=
  match checkEnding p loc marker ci source with
  | some e => some ⟨e.erased.body,128,ReaderRows e.reader,.ending e⟩
  | none => match fuel, source with
    | fuel+1, .mk ann (.sseq pat lhs rhs) => do
      if hd : discardUnit pat = true then
        let tail ← checkBody p loc marker ci fuel rhs
        match hv : storeValue p.global.name lhs, he : erase tail.budget lhs with
        | some v, some rawL =>
          match hl : saves rawL with
          | [] =>
            let src : Body := .mk ann (.sseq pat lhs rhs)
            let raw : EE := .mk ann (.sseq pat rawL tail.raw)
            let rows := parentRows [storeSite] tail.rows
            letI : Decidable (sites tail.budget [] lhs = some [storeSite]) := compareRows _ _
            letI : Decidable (sites tail.budget [] rawL = some [storeSite]) := compareRows _ _
            letI : Decidable (sites (tail.budget+1) [] src = some rows) := compareRows _ _
            letI : Decidable (sites (tail.budget+1) [] raw = some rows) := compareRows _ _
            if hs : sites tail.budget [] lhs = some [storeSite] ∧ sites tail.budget [] rawL = some [storeSite] ∧
                sites (tail.budget+1) [] src = some rows ∧ sites (tail.budget+1) [] raw = some rows then
              some ⟨raw,tail.budget+1,rows,.store ann pat v hd hv he hs.1 hs.2.1 hl hs.2.2.1 hs.2.2.2 tail.spine⟩
            else none
          | _ :: _ => none
        | _, _ => none
      else none
    | _, _ => none
termination_by fuel

structure Selected (p : TypedProfile.FileProjection) (fuel : Nat) where
  loc : Loc
  marker : Option Nat
  source : Body
  declaration : p.file.funs.lookup p.reader = some (.procedure loc marker (.loaded .integer) [] source)
  converter : Sym
  checkedConverter : integerConverter p.file p.converter = some converter
  body : Candidate p loc marker converter source
  bounded : body.spine.stores.length ≤ fuel
  unique : (body.rows.map Prod.fst).Nodup

def check (p : TypedProfile.FileProjection) (fuel : Nat) : Option (Selected p fuel) := do
  if !BodyRead.signature p.file p.reader then none else
    match hd : p.file.funs.lookup p.reader, hc : integerConverter p.file p.converter with
    | some (.procedure loc marker (.loaded .integer) [] source), some ci =>
      let body ← checkBody p loc marker ci fuel source
      if h : body.spine.stores.length ≤ fuel ∧ (body.rows.map Prod.fst).Nodup then
        some ⟨loc,marker,source,hd,ci,hc,body,h.1,h.2⟩
      else none
    | _, _ => none

def Selected.stack {fuel : Nat} (q : Selected p fuel) : List Frame :=
  [.procedureReturn (Map.ofList (saves q.body.raw).reverse)]

def Selected.entry {fuel : Nat} (q : Selected p fuel) (base : Env) (id addr : Int) (m : Mem.Concrete.State) : State :=
  ⟨.effectExpr q.body.raw (slotEnv p base id addr),q.stack,m⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain
