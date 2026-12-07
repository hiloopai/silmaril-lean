module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi130.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement

open Silmaril.Logic.Smt

def named : SE := .list [pnviSort,.list [.atom "uf",.atom "x5f3530395f353131213732",.list [],pnviSort],.list []]
def aliasPtr : SE := Scoped.Pnvi94.aliasTerm
def base : SE := .list [pnviAddrSort,.list [.atom "uf",.atom "x626173655f616464725f3121313338",.list [],pnviAddrSort],.list []]
def constructed := pnviAllocatedTerm (intLitTerm "1") base
def upper : SE := .list [pnviAddrSort,
  .list [.atom "uf",.atom "x616464725f6d617821313538",.list [eventSort],pnviAddrSort],.list [eventCtor "0"]]
def installedSum := intBinTerm "add" (pnviIndexTerm (pnviGetAddrTerm constructed)) (intLitTerm "3")
def installed := eqTerm pnviAddrSort upper (pnviAddrTerm installedSum)
def bound (ptr : SE) := eqTerm pnviAddrSort upper (pnviAddrTerm (pnviIndexOffset (pnviGetAddrTerm ptr)))
def step127 := eqTerm boolSort installed (bound named)
def step128 := eqTerm boolSort (bound named) (bound aliasPtr)
def input172 := eqTerm pnviSort named constructed
def input173 := eqTerm pnviSort aliasPtr named

/-- Diagnostic-only interpretation of the exact installed ordered addition `index + 3`.
The ordinary checker is unchanged; this does not install a replay rule. -/
def diagnostic (m : Model) : Model :=
  { m with integer := fun t => if t == installedSum then m.pnviAddress base + 3 else m.integer t }

def sections (w : ByteArray) : Option (SE × SE × List SE) := do
  guard (w.size ≤ 65536 && wireBytes w)
  let some [.list [_,g,terms,.list (.atom "nodes" :: rows)]] := readForms w.data.toList | none
  return (g,terms,rows)

def offset := pnviIndexOffset (pnviGetAddrTerm aliasPtr)
def step123 := eqTerm intSort (pnviIndexTerm upper) (pnviIndexTerm (pnviAddrTerm offset))
def step129 := eqTerm intSort (pnviIndexTerm (pnviAddrTerm offset)) offset
def step122 := eqTerm intSort (pnviIndexTerm upper) offset

def eventAddress : SE := .list [pnviAddrSort,
  .list [.atom "uf",.atom "x6164647221313539",.list [eventSort],pnviAddrSort],.list [eventCtor "1"]]
def compares (p : SE) := eqTerm pnviAddrSort eventAddress (pnviGetAddrTerm p)
def step115 := eqTerm boolSort (compares named) (compares aliasPtr)
def pivot := pnviGetAddrTerm aliasPtr
def rebuilt := pnviAddrTerm (pnviIndexTerm pivot)
def step112 := eqTerm pnviAddrSort eventAddress rebuilt
def step111 := eqTerm intSort (pnviIndexTerm eventAddress) (pnviIndexTerm rebuilt)
def step110 := eqTerm intSort (pnviIndexTerm eventAddress) (pnviIndexTerm pivot)
def step118 := pnviIndexBound "le" eventAddress pivot
def step120 := pnviIndexOffsetGE upper pivot
def step116 := pnviIndexBound "le" eventAddress upper

def supplementalRows : List Nat := [127,128,125,124,123,122,115,113,112,111,110,118,120,116]

def suffix (p : LinkedPacket) (prefixWire full : ByteArray) : Bool := Id.run do
  let some (g,t,rs) := sections prefixWire | return false
  let some (g',t',rs') := sections full | return false
  let some (_,rows,_) := Scoped.decode p full | return false
  let .list (.atom "terms" :: terms) := t | return false
  return g == g' && t == t' && rs == rs'.take rs.length &&
    terms.contains (.list [.atom "pnvi-index-offset",.atom "8117",.atom "145",.atom "1356"]) &&
    terms.contains (.list [.atom "pnvi-address-ctor",.atom "8118",.atom "1358",.atom "8117"]) &&
    (match rows.drop rs.length with
    | [⟨127,8120,.splitProp []⟩,⟨128,8122,.splitProp []⟩,
       ⟨125,8119,.mp 126 127⟩,⟨124,8121,.mp 125 128⟩,
       ⟨123,8123,.splitProp [124]⟩,⟨122,8110,.core (.transTwo 123 129)⟩,
       ⟨115,8125,.splitProp []⟩,⟨113,8124,.mp 114 115⟩,⟨112,8126,.core (.transTwo 113 105)⟩,
       ⟨111,8127,.splitProp [112]⟩,⟨110,8098,.core (.transTwo 111 106)⟩,
       ⟨118,8101,.splitProp [119,110]⟩,⟨120,8106,.splitProp [121,122]⟩,
       ⟨116,8062,.splitProp [117,118,120]⟩] => true
    | _ => false)

structure Attached (r : Scoped.Result) (prefixWire full sidecar : ByteArray) where
  native : Scoped.Pnvi130.Linked r prefixWire sidecar
  exactSuffix : suffix r.packet prefixWire full = true
  absent : supplementalRows.all (fun n => (r.table.lookup n).isNone) = true
  row114 : r.table.lookup 114 = some ⟨1339,[],[.slot 407]⟩
  row126 : r.table.lookup 126 = some ⟨1354,[],[.slot 412]⟩
  slot172 : Asserted.sourceRef r.packet (.slot 172) = some 633
  slot173 : Asserted.sourceRef r.packet (.slot 173) = some 634
  slot407 : Asserted.sourceRef r.packet (.slot 407) = some 1339
  slot412 : Asserted.sourceRef r.packet (.slot 412) = some 1354
  tree172 : meaning r.packet.nodes 633 = some input172
  tree173 : meaning r.packet.nodes 634 = some input173
  term126 : meaning r.terms 1354 = some installed
  term127 : meaning r.terms 8120 = some step127
  term128 : meaning r.terms 8122 = some step128
  term125 : meaning r.terms 8119 = some (bound named)
  term124 : meaning r.terms 8121 = some (bound aliasPtr)
  term123 : meaning r.terms 8123 = some step123
  term129 : meaning r.terms 8116 = some step129
  term122 : meaning r.terms 8110 = some step122
  term114 : meaning r.terms 1339 = some (compares named)
  term115 : meaning r.terms 8125 = some step115
  term113 : meaning r.terms 8124 = some (compares aliasPtr)
  term112 : meaning r.terms 8126 = some step112
  term111 : meaning r.terms 8127 = some step111
  term110 : meaning r.terms 8098 = some step110
  term105 : meaning r.terms 8094 = some (pnviAddressEtaTerm pivot)
  term106 : meaning r.terms 8097 = some (eqTerm intSort (pnviIndexTerm rebuilt) (pnviIndexTerm pivot))
  term118 : meaning r.terms 8101 = some step118
  term120 : meaning r.terms 8106 = some step120
  term116 : meaning r.terms 8062 = some step116
  term119 : meaning r.terms 8109 = some (pnviIndexTriangleClause eventAddress pivot)
  term121 : meaning r.terms 8112 = some (pnviOffsetTriangleGEClause upper pivot)
  term117 : meaning r.terms 8108 = some (pnviOffsetOrderClause eventAddress pivot upper)

def attach (r : Scoped.Result) (prefixWire full sidecar : ByteArray) :
    Option (Attached r prefixWire full sidecar) := do
  let l ← Scoped.Pnvi130.link r prefixWire sidecar
  if h : suffix r.packet prefixWire full = true ∧
      supplementalRows.all (fun n => (r.table.lookup n).isNone) = true ∧
      r.table.lookup 114 = some ⟨1339,[],[.slot 407]⟩ ∧ r.table.lookup 126 = some ⟨1354,[],[.slot 412]⟩ ∧
      Asserted.sourceRef r.packet (.slot 172) = some 633 ∧ Asserted.sourceRef r.packet (.slot 173) = some 634 ∧
      Asserted.sourceRef r.packet (.slot 407) = some 1339 ∧ Asserted.sourceRef r.packet (.slot 412) = some 1354 ∧
      meaning r.packet.nodes 633 = some input172 ∧ meaning r.packet.nodes 634 = some input173 ∧
      meaning r.terms 1354 = some installed ∧ meaning r.terms 8120 = some step127 ∧
      meaning r.terms 8122 = some step128 ∧ meaning r.terms 8119 = some (bound named) ∧
      meaning r.terms 8121 = some (bound aliasPtr) ∧ meaning r.terms 8123 = some step123 ∧
      meaning r.terms 8116 = some step129 ∧ meaning r.terms 8110 = some step122 ∧
      meaning r.terms 1339 = some (compares named) ∧ meaning r.terms 8125 = some step115 ∧
      meaning r.terms 8124 = some (compares aliasPtr) ∧ meaning r.terms 8126 = some step112 ∧
      meaning r.terms 8127 = some step111 ∧ meaning r.terms 8098 = some step110 ∧
      meaning r.terms 8094 = some (pnviAddressEtaTerm pivot) ∧
      meaning r.terms 8097 = some (eqTerm intSort (pnviIndexTerm rebuilt) (pnviIndexTerm pivot)) ∧
      meaning r.terms 8101 = some step118 ∧ meaning r.terms 8106 = some step120 ∧ meaning r.terms 8062 = some step116 ∧
      meaning r.terms 8109 = some (pnviIndexTriangleClause eventAddress pivot) ∧
      meaning r.terms 8112 = some (pnviOffsetTriangleGEClause upper pivot) ∧
      meaning r.terms 8108 = some (pnviOffsetOrderClause eventAddress pivot upper) then
    let ⟨wire,absent,r114,r126,s172,s173,s407,s412,i172,i173,t126,t127,t128,t125,t124,t123,t129,t122,
      t114,t115,t113,t112,t111,t110,t105,t106,t118,t120,t116,t119,t121,t117⟩ := h
    some ⟨l,wire,absent,r114,r126,s172,s173,s407,s412,i172,i173,t126,t127,t128,t125,t124,t123,t129,t122,
      t114,t115,t113,t112,t111,t110,t105,t106,t118,t120,t116,t119,t121,t117⟩
  else none

def sources123 (r : Scoped.Result) : Option (List Asserted.Source) := do
  return ((← r.table.lookup 126).sources ++ [Asserted.Source.slot 172,Asserted.Source.slot 173]).eraseDups

def sources122 (r : Scoped.Result) : Option (List Asserted.Source) := do
  return ((← sources123 r) ++ (← r.table.lookup 129).sources).eraseDups

def sources110 (r : Result) : Option (List Asserted.Source) := do
  let a ← r.table.lookup 114
  let b ← r.table.lookup 105
  let c ← r.table.lookup 106
  return (a.sources ++ [Asserted.Source.slot 173] ++ b.sources ++ c.sources).eraseDups

def sources118 (r : Result) : Option (List Asserted.Source) := do
  return ((← r.table.lookup 119).sources ++ (← sources110 r)).eraseDups

def sources120 (r : Result) : Option (List Asserted.Source) := do
  return ((← r.table.lookup 121).sources ++ (← sources122 r)).eraseDups

def sources116 (r : Result) : Option (List Asserted.Source) := do
  return ((← r.table.lookup 117).sources ++ (← sources118 r) ++ (← sources120 r)).eraseDups

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement
