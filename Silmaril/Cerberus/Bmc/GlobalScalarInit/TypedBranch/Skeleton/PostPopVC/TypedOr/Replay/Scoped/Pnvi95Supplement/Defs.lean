module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement

open Silmaril.Logic.Smt

def namedPointer : SE := .list [pnviSort,.list [.atom "uf",.atom "x5f3530395f353131213732",.list [],pnviSort],.list []]
def baseAddress : SE := .list [pnviAddrSort,.list [.atom "uf",.atom "x626173655f616464725f3121313338",.list [],pnviAddrSort],.list []]
def constructed : SE := pnviAllocatedTerm (intLitTerm "1") baseAddress
def eventAddress : SE := .list [pnviAddrSort,
  .list [.atom "uf",.atom "x6164647221313539",.list [eventSort],pnviAddrSort],.list [eventCtor "0"]]
def pivot : SE := pnviGetAddrTerm Pnvi94.aliasTerm

def input172 := eqTerm pnviSort namedPointer constructed
def input173 := eqTerm pnviSort Pnvi94.aliasTerm namedPointer

def compares (p : SE) := eqTerm pnviAddrSort eventAddress (pnviGetAddrTerm p)
def step103 := eqTerm boolSort (compares constructed) (compares namedPointer)
def step104 := eqTerm boolSort (compares namedPointer) (compares Pnvi94.aliasTerm)
def step97 := eqTerm intSort (pnviIndexTerm eventAddress) (pnviIndexTerm pivot)
def step95 := pnviIndexBound "le" eventAddress pivot

def mergeSources (a b : List Asserted.Source) : List Asserted.Source := (a ++ b).eraseDups

/-- Source accounting for the *supplement*, not for the native replay.
103 and 104 are the only explicitly supplied substitutions on this path. -/
def sources97 (r : Result) : Option (List Asserted.Source) := do
  let e102 ← r.table.lookup 102
  let e105 ← r.table.lookup 105
  let e106 ← r.table.lookup 106
  let s101 := mergeSources e102.sources [.slot 172]
  let s100 := mergeSources s101 [.slot 173]
  let s99 := mergeSources s100 e105.sources
  return mergeSources s99 e106.sources

def sources95 (r : Result) : Option (List Asserted.Source) := do
  let e96 ← r.table.lookup 96
  return mergeSources e96.sources (← sources97 r)

def wireSections (bytes : ByteArray) : Option (SE × List SE × List SE) := do
  guard (bytes.size ≤ 65536 && wireBytes bytes)
  let some [.list [.atom "typed-or-scoped-replay-v1", g,
    .list (.atom "terms" :: ts), .list (.atom "nodes" :: rs)]] := readForms bytes.data.toList | none
  return (g,ts,rs)

/-- The full diagnostic wire is attribution only. Bind its terms and prefix
exactly, and require its appended rows in the native serialized order. -/
def wiring (p : LinkedPacket) (checkedWire full : ByteArray) : Bool := Id.run do
  let some (g,ts,rs) := wireSections checkedWire | return false
  let some (g',ts',rs') := wireSections full | return false
  if g != g' || ts != ts' || rs != rs'.take rs.length then return false
  let some (_,rows,_) := decode p full | return false
  match rows.drop rs.length with
  | [⟨103,8099,.splitProp []⟩,⟨101,8098,.mp 102 103⟩,⟨104,8101,.splitProp []⟩,
     ⟨100,8100,.mp 101 104⟩,⟨99,8102,.core (.transTwo 100 105)⟩,⟨98,8103,.splitProp [99]⟩,
     ⟨97,8090,.core (.transTwo 98 106)⟩,⟨95,8087,.splitProp [96,97]⟩] => return true
  | _ => return false

def paths (r : Result) : Bool :=
  [(633,[631,632]),(634,[294,631]),(1336,[1334,1335]),(8098,[1334,1338]),(8099,[1336,8098]),
   (8100,[1334,8080]),(8101,[8098,8100]),(8102,[1334,8093]),(8103,[1488,8095])].all
    (fun (n,cs) => Guard13.childrenAt r.terms n cs)

def absent (r : Result) : Bool :=
  [103,101,104,100,99,98,97,95].all (fun n => (r.table.lookup n).isNone)

structure Attached (r : Result) (checkedWire full sidecar : ByteArray) where
  earlier : Pnvi94.Linked r checkedWire sidecar
  exactWire : wiring r.packet checkedWire full = true
  exactPaths : paths r = true
  notNative : absent r = true
  slot172 : Asserted.sourceRef r.packet (.slot 172) = some 633
  slot173 : Asserted.sourceRef r.packet (.slot 173) = some 634
  input633 : meaning r.packet.nodes 633 = some input172
  input634 : meaning r.packet.nodes 634 = some input173
  row102 : r.table.lookup 102 = some ⟨1336,[],[.slot 406]⟩
  term102 : meaning r.terms 1336 = some (compares constructed)
  term103 : meaning r.terms 8099 = some step103
  term104 : meaning r.terms 8101 = some step104
  term101 : meaning r.terms 8098 = some (compares namedPointer)
  term100 : meaning r.terms 8100 = some (compares Pnvi94.aliasTerm)
  term105 : meaning r.terms 8094 = some (pnviAddressEtaTerm pivot)
  term99 : meaning r.terms 8102 = some (eqTerm pnviAddrSort eventAddress (pnviAddrTerm (pnviIndexTerm pivot)))
  term98 : meaning r.terms 8103 = some (eqTerm intSort (pnviIndexTerm eventAddress) (pnviIndexTerm (pnviAddrTerm (pnviIndexTerm pivot))))
  term106 : meaning r.terms 8097 = some (eqTerm intSort (pnviIndexTerm (pnviAddrTerm (pnviIndexTerm pivot))) (pnviIndexTerm pivot))
  term97 : meaning r.terms 8090 = some step97
  term96 : meaning r.terms 8092 = some (pnviIndexTriangleClause eventAddress pivot)
  term95 : meaning r.terms 8087 = some step95

def attach (r : Result) (checkedWire full sidecar : ByteArray) : Option (Attached r checkedWire full sidecar) := do
  let earlier ← Pnvi94.link r checkedWire sidecar
  if h : wiring r.packet checkedWire full = true ∧ paths r = true ∧ absent r = true ∧
      Asserted.sourceRef r.packet (.slot 172) = some 633 ∧ Asserted.sourceRef r.packet (.slot 173) = some 634 ∧
      meaning r.packet.nodes 633 = some input172 ∧ meaning r.packet.nodes 634 = some input173 ∧
      r.table.lookup 102 = some ⟨1336,[],[.slot 406]⟩ ∧
      meaning r.terms 1336 = some (compares constructed) ∧ meaning r.terms 8099 = some step103 ∧
      meaning r.terms 8101 = some step104 ∧ meaning r.terms 8098 = some (compares namedPointer) ∧
      meaning r.terms 8100 = some (compares Pnvi94.aliasTerm) ∧
      meaning r.terms 8094 = some (pnviAddressEtaTerm pivot) ∧
      meaning r.terms 8102 = some (eqTerm pnviAddrSort eventAddress (pnviAddrTerm (pnviIndexTerm pivot))) ∧
      meaning r.terms 8103 = some (eqTerm intSort (pnviIndexTerm eventAddress) (pnviIndexTerm (pnviAddrTerm (pnviIndexTerm pivot)))) ∧
      meaning r.terms 8097 = some (eqTerm intSort (pnviIndexTerm (pnviAddrTerm (pnviIndexTerm pivot))) (pnviIndexTerm pivot)) ∧
      meaning r.terms 8090 = some step97 ∧ meaning r.terms 8092 = some (pnviIndexTriangleClause eventAddress pivot) ∧
      meaning r.terms 8087 = some step95 then
    let ⟨w,p,u,s₁,s₂,i₁,i₂,e,a,b,c,d,f,g,j,k,l,m,n,o⟩ := h
    some ⟨earlier,w,p,u,s₁,s₂,i₁,i₂,e,a,b,c,d,f,g,j,k,l,m,n,o⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement
