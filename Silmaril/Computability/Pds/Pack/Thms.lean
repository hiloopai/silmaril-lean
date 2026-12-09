module

public import Silmaril.Computability.Pds.Pack.Defs
public import Silmaril.Computability.Pds.Wire.Thms
public import Silmaril.Computability.Pds.Grammar.Thms
public import Silmaril.Computability.Pds.Raw.Thms
import Silmaril.Proofs.Computability.Pds.Pack

/-!
# Raw query packing on a machine: the theorems

* `pack_run` — on **arbitrary** bits whose declaration and letter fields parse, one exact run to
  the rule list's entry: the unread bits on the input stack, the echo consumed, every counter
  empty, `stateStore` of the declarations and `letterStore` of the letters on the record stacks.
* `pack_encQuery`, `pack_rawQuery` — the same from `Encode.encQuery`'s own bits, and from any bit
  string `Raw.rawQuery` decodes; the bits left are exactly the encoding of the remaining fields.
* `pack_rawFrame` — against #7936's specification: when `Raw.rawFrame` packs a frame, the records
  the machine wrote are that frame's first and fourth regions.
* `pack_reject` — bits whose declaration or letter field does not parse (odd, truncated,
  malformed) halt in `reject` within `3 * |bits| + 3` transitions.
* `write_run` — the reusable length-prefixed record writer: any list whose element tokens split
  into `store`.
* `rules_phase` — the second tranche, from the first one's exit: #7500's rule list (nested
  target and replacement-word lists on counters `c1`, `c2`) runs to the edge list's entry and
  the plain token writer `tok_run` lays down `ruleRegion`, the frame's rule region, with the
  declarations and letters untouched; `rules_reject` rejects a malformed rule list inside it.
* `pack3_run`, `pack3_encQuery`, `pack3_rawQuery`, `pack3_rawFrame`, `pack3_reject` — the two
  tranches composed, from raw bits.
* `edges_phase` — the third tranche, from the second one's exit: the edge list's count read and
  its echo dropped, each whole edge run by #7500's kernels, its echo written onto scratch by
  `tok_run`, moved reversed onto an accumulator with its separator (`xfer_run`), and the
  accumulator moved once more onto the edge stack — `Store.edgeStore` of the edges **as read**,
  obligation order and duplicates included — at the final-state field's entry. `edges_reject`
  rejects a malformed edge list within `4 * |bits| + 4`.
* `pack4_run`, `pack4_encQuery`, `pack4_rawQuery`, `pack4_rawFrame`, `pack4_reject` — all three
  tranches composed, from raw bits.
* `pack_full_run` — **the whole syntax**: whenever `rawQuery bs = some q`, one exact run from
  the initial configuration on `bs` to the syntax-success label `ok`, with every region of the
  prepared frame on its record stack (`recsAll q`), the input exhausted and echo, counters,
  scratch and accumulator empty.
  No validity premise, and none is checked: a syntactically complete but semantically invalid
  query reaches `ok` too.
* `pack_full_reject` — whenever `rawQuery bs = none` (odd or truncated bits, a malformed field,
  trailing bits after a complete query) the packer halts in `reject` within `4 * |bits| + 7`.
* `assemble_run`, `pack_assemble` — **physical assembly**: from syntax success, every region
  moved onto one frame stack in `frameOf`'s order with its marks, to the handoff label `hand`
  with `Store.queryFrame` on the frame stack and every other stack empty; from raw bits in
  `fullCost q + asmCost (recsAll q)` transitions, at most `5 * |bits| + 24`, with a frame of at
  most `(|bits| + 12) / 2` symbols (`pack_assemble_le`).
* `pack_full_rawFrame` — under `rawFrame`'s own validity premise, the frame it packs is
  `frameOf (recsAll q) trailer`: exactly the regions the machine wrote, in `queryFrame`'s
  layout.

The grammar's runs come from #7500's field theorems for `gHalt` and `gStay`, carried to the
packer by the wiring's `runs_running` and `runs_halted`.
-/

public section

namespace Silmaril.Computability.Pds.Pack

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Wire
open Turing

/-! ## The wiring -/

/-- The packer runs the grammar's statement at every grammar label. -/
theorem embeds_gHalt : Embeds (fun l => ∃ q, l = PLbl.q q) gHalt packProgram :=
  Proofs.Computability.Pds.Pack.embeds_gHalt

theorem embeds_gStay : Embeds (fun l => ∃ q, l = PLbl.q q) gStay packProgram :=
  Proofs.Computability.Pds.Pack.embeds_gStay

/-- #7500's declaration list is valid at the packer's labels, for either grammar side. -/
theorem fPStates_valid (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l) :
    Valid M fPStates :=
  Proofs.Computability.Pds.Pack.fPStates_valid M hM

theorem fPLetters_valid (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l) :
    Valid M fPLetters :=
  Proofs.Computability.Pds.Pack.fPLetters_valid M hM

theorem packer_initList (bs : List Bool) :
    Turing.initList packer bs = pcfg .start packEntry bs [] noCtr noRec :=
  Proofs.Computability.Pds.Pack.packer_initList bs

/-! ## The record writer -/

/-- **The length-prefixed record writer.** From the echo of `encNat n ++ body` to `store` on
the record stack `d`, in order, above whatever `d` held, at the next field's entry, with the
echo consumed — for any element tokens `body` that split into `store`. -/
theorem write_run (d : Dst) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (n : Nat) (body : List Tok) (store : List WSym) (hbody : splitToks body = store) :
    RunsTo packProgram (writeCost (encNat n ++ body).length n)
      (pcfg .start (.cv d) bs (tokensBits (encNat n ++ body)).reverse cs E)
      (pcfg .start (spCont d) bs [] cs (Function.update E d (store ++ E d))) :=
  Proofs.Computability.Pds.Pack.write_run d bs cs E n body store hbody

/-- The declarations: #7500's field, then the writer. -/
theorem states_phase {bs bs₁ : List Bool} {xs : List (Nat ⊕ Nat)}
    (h : decListB specState bs = some (xs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costStateB xs + writeCost (encListWith encState xs).length xs.length)
      (pcfg .start packEntry bs [] noCtr E)
      (pcfg .start (.q (.lst .letters .l1)) bs₁ [] noCtr
        (Function.update E .decl (stateStore xs ++ E .decl))) :=
  Proofs.Computability.Pds.Pack.states_phase h E

/-- The letters: #7500's field, then the writer. -/
theorem letters_phase {bs bs₁ : List Bool} {cs : List Nat}
    (h : decListB specNum bs = some (cs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costNum cs + writeCost (encListWith encNat cs).length cs.length)
      (pcfg .start (.q (.lst .letters .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .rules .l1)) bs₁ [] noCtr
        (Function.update E .letr (letterStore cs ++ E .letr))) :=
  Proofs.Computability.Pds.Pack.letters_phase h E

/-! ## The tranche, end to end -/

/-- **From raw bits to declaration and letter records.** Exactly `packCost` transitions, ending
at the grammar's rule-list entry with the unread bits retained. -/
theorem pack_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    (h : specHead bs = some ((xs, cs), rest)) :
    RunsTo packProgram (packCost xs cs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) rest [] noCtr (recs xs cs)) :=
  Proofs.Computability.Pds.Pack.pack_run h

/-- The two fields, read off canonical tokens. -/
theorem specHead_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (ts : List Tok) :
    specHead (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++ ts)))
      = some ((xs, cs), tokensBits ts) :=
  Proofs.Computability.Pds.Pack.specHead_tokens xs cs ts

/-- **On `Encode.encQuery`'s own bits**: the records of the query's declarations and letters,
and the bits of every later field left unread. -/
theorem pack_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters)
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) :=
  Proofs.Computability.Pds.Pack.pack_encQuery q

/-- A bit string `rawQuery` accepts is the canonical encoding of the query it returns. -/
theorem rawQuery_bits {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    bs = tokensBits (encQuery q) :=
  Proofs.Computability.Pds.Pack.rawQuery_bits h

/-- **On any raw string `rawQuery` decodes.** -/
theorem pack_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) :=
  Proofs.Computability.Pds.Pack.pack_rawQuery h

/-- **Against #7936's specification.** Whenever `rawFrame` packs a frame, the machine run from
the same bits writes exactly that frame's declaration region and its letter region. -/
theorem pack_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
          (recs q.states q.letters)) ∧
      frame = recs q.states q.letters .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: ((encListWith encRule q.system.rules).map WSym.tok ++ WSym.ssep
          :: (recs q.states q.letters .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) :=
  Proofs.Computability.Pds.Pack.pack_rawFrame h

/-- **Linear**: at most three transitions per bit the two fields occupy, plus two. -/
theorem packCost_le (xs : List (Nat ⊕ Nat)) (cs : List Nat) :
    packCost xs cs
      ≤ 3 * (tokensBits (encListWith encState xs ++ encListWith encNat cs)).length + 2 :=
  Proofs.Computability.Pds.Pack.packCost_le xs cs

/-- **Malformed, odd and truncated fields reject.** If the declaration or the letter field does
not parse, the packer halts in `reject` within `3 * |bits| + 3` transitions — inside the field,
by #7500's own rejection run. -/
theorem pack_reject {bs : List Bool} (h : specHead bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 3 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.pack_reject h

/-! ## The rule region -/

/-- #7500's rule list — rules, their targets on `c1`, the replacement words on `c2` — valid at
the packer's labels. -/
theorem fPRules_valid (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l) :
    Valid M fPRules :=
  Proofs.Computability.Pds.Pack.fPRules_valid M hM

/-- **The plain token writer**: a token string's echo, back on `d` in order, no separators. -/
theorem tok_run (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) (ts : List Tok) :
    RunsTo packProgram (ts.length + 1) (pcfg .start self bs (tokensBits ts).reverse cs E)
      (pcfg .start cont bs [] cs (Function.update E d (ts.map WSym.tok ++ E d))) :=
  Proofs.Computability.Pds.Pack.tok_run d self cont hM bs cs E ts

/-- What the rule list echoes is the canonical rule encoding's bits. -/
theorem fPRules_enc (rs : List RuleTuple) :
    fPRules.enc rs = tokensBits (encListWith encRule (rs.map toRule)) :=
  Proofs.Computability.Pds.Pack.fPRules_enc rs

/-- **The rule region, from the first tranche's exit.** Exactly `ruleCost rs` transitions from
the rule list's entry to the edge list's entry: the rule region on its stack above whatever it
held, every other record stack untouched, the unread bits retained, echo and counters empty. -/
theorem rules_phase {bs rest : List Bool} {rs : List RuleTuple}
    (h : specRules bs = some (rs, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (ruleCost rs) (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .edges .l1)) rest [] noCtr
        (Function.update E .rule (ruleRegion (rs.map toRule) ++ E .rule))) :=
  Proofs.Computability.Pds.Pack.rules_phase h E

/-- **A malformed, odd or truncated rule list rejects** inside it, within `2 * |bits| + 2`,
with the records written so far intact. -/
theorem rules_reject {bs : List Bool} (h : specRules bs = none) (E : Dst → List WSym) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
      j ≤ 2 * bs.length + 2 ∧
        RunsTo packProgram j (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
          (phlt .reject bs' o' cs' E) :=
  Proofs.Computability.Pds.Pack.rules_reject h E

theorem ruleCost_le (rs : List RuleTuple) :
    ruleCost rs ≤ 3 * (tokensBits (encListWith encRule (rs.map toRule))).length + 1 :=
  Proofs.Computability.Pds.Pack.ruleCost_le rs

/-- The rule list, read off canonical tokens. -/
theorem specRules_tokens (rules : List (Rule Nat Nat)) (ts : List Tok) :
    specRules (tokensBits (encListWith encRule rules ++ ts))
      = some (rules.map ruleTuple, tokensBits ts) :=
  Proofs.Computability.Pds.Pack.specRules_tokens rules ts

theorem toRule_ruleTuple (rules : List (Rule Nat Nat)) :
    (rules.map ruleTuple).map toRule = rules :=
  Proofs.Computability.Pds.Pack.toRule_ruleTuple rules

/-! ## Declarations, letters and rules, end to end -/

/-- **From raw bits to the edge list's entry.** -/
theorem pack3_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} (h : specHead3 bs = some (((xs, cs), rs), rest)) :
    RunsTo packProgram (packCost xs cs + ruleCost rs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) rest [] noCtr (recs3 xs cs (rs.map toRule))) :=
  Proofs.Computability.Pds.Pack.pack3_run h

/-- **On `Encode.encQuery`'s own bits**: the query's declarations, letters and rules written,
the bits of its edges, finals, queried state and stack word unread. -/
theorem pack3_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
        (recs3 q.states q.letters q.rules)) :=
  Proofs.Computability.Pds.Pack.pack3_encQuery q

theorem pack3_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
        (recs3 q.states q.letters q.rules)) :=
  Proofs.Computability.Pds.Pack.pack3_rawQuery h

/-- **Against #7936's specification**: the machine's three record stacks are exactly the
frame's declaration, rule and letter regions. -/
theorem pack3_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
        (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
          (recs3 q.states q.letters q.rules)) ∧
      frame = recs3 q.states q.letters q.rules .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: (recs3 q.states q.letters q.rules .rule ++ WSym.ssep
          :: (recs3 q.states q.letters q.rules .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) :=
  Proofs.Computability.Pds.Pack.pack3_rawFrame h

/-- **Malformed declarations, letters or rules reject**, within `3 * |bits| + 4`. -/
theorem pack3_reject {bs : List Bool} (h : specHead3 bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.pack3_reject h

/-! ## The edge region -/

/-- One whole edge — source, letter and counted obligation list — valid at the packer's
labels, exiting to the per-edge writer. -/
theorem fPEdge_valid (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l) :
    Valid M fPEdge :=
  Proofs.Computability.Pds.Pack.fPEdge_valid M hM

theorem fPEdge_enc (e : EdgeTuple) : fPEdge.enc e = tokensBits (encEdge (toEdge e)) :=
  Proofs.Computability.Pds.Pack.fPEdge_enc e

/-- **The record transfer**: a stack of tokens and separators moved onto another, reversed,
one symbol a transition. -/
theorem xfer_run (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (hsd : src ≠ dst) (bs o : List Bool)
    (cs : Ctr → List Unit) (xs : List WSym) (E : Dst → List WSym) (hp : ∀ x ∈ xs, Plain x)
    (hE : E src = xs) :
    RunsTo packProgram xs.length (pcfg .start self bs o cs E)
      (pcfg .start self bs o cs
        (Function.update (Function.update E src []) dst (xs.reverse ++ E dst))) :=
  Proofs.Computability.Pds.Pack.xfer_run src dst self fin hM hsd bs o cs xs E hp hE

/-- **The edge region, from the rule tranche's exit.** Exactly `edgesCost es` transitions from
the edge list's entry to the final-state field's entry: `edgeStore` of the edges as read on the
edge stack above whatever it held, every other record stack untouched (the scratch and the
accumulator empty again), the unread bits retained, echo and counters empty. -/
theorem edges_phase {bs rest : List Bool} {es : List EdgeTuple}
    (h : specEdges bs = some (es, rest)) (E : Dst → List WSym) (hT : E .tmp = [])
    (hA : E .acc = []) :
    RunsTo packProgram (edgesCost es) (pcfg .start (.q (.lst .edges .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .final .l1)) rest [] noCtr
        (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge))) :=
  Proofs.Computability.Pds.Pack.edges_phase h E hT hA

/-- **A malformed, odd or truncated edge list rejects**: a count that does not parse at once,
an edge that does not parse inside #7500's run of it — within `4 * |bits| + 4`. -/
theorem edges_reject {bs : List Bool} (h : specEdges bs = none) (E : Dst → List WSym)
    (hT : E .tmp = []) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start (.q (.lst .edges .l1)) bs [] noCtr E)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.edges_reject h E hT

/-- **Linear**: at most four transitions per bit of the edge list. -/
theorem edgesCost_le (es : List EdgeTuple) :
    edgesCost es ≤ 4 * (tokensBits (encListWith encEdge (es.map toEdge))).length :=
  Proofs.Computability.Pds.Pack.edgesCost_le es

/-- The edge list, read off canonical tokens. -/
theorem specEdges_tokens (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) (ts : List Tok) :
    specEdges (tokensBits (encListWith encEdge edges ++ ts))
      = some (edges.map edgeTuple, tokensBits ts) :=
  Proofs.Computability.Pds.Pack.specEdges_tokens edges ts

theorem toEdge_edgeTuple (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edges.map edgeTuple).map toEdge = edges :=
  Proofs.Computability.Pds.Pack.toEdge_edgeTuple edges

/-! ## Declarations, letters, rules and edges, end to end -/

theorem pack4_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    RunsTo packProgram (packCost xs cs + ruleCost rs + edgesCost es)
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .final .l1)) rest [] noCtr
        (recs4 xs cs (rs.map toRule) (es.map toEdge))) :=
  Proofs.Computability.Pds.Pack.pack4_run h

/-- **On `Encode.encQuery`'s own bits**: declarations, letters, rules and edges written, the
bits of the finals, the queried state and the stack word unread. -/
theorem pack4_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
        + edgesCost (q.edges.map edgeTuple))
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .final .l1)) (tokensBits (finalTailToks q)) [] noCtr
        (recs4 q.states q.letters q.rules q.edges)) :=
  Proofs.Computability.Pds.Pack.pack4_encQuery q

theorem pack4_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
        + edgesCost (q.edges.map edgeTuple))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .final .l1)) (tokensBits (finalTailToks q)) [] noCtr
        (recs4 q.states q.letters q.rules q.edges)) :=
  Proofs.Computability.Pds.Pack.pack4_rawQuery h

/-- **Against #7936's specification**: the machine's four record stacks are exactly the frame's
declaration, edge, rule and letter regions. -/
theorem pack4_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
          + edgesCost (q.edges.map edgeTuple))
        (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .final .l1)) (tokensBits (finalTailToks q)) [] noCtr
          (recs4 q.states q.letters q.rules q.edges)) ∧
      frame = recs4 q.states q.letters q.rules q.edges .decl ++ WSym.ssep
        :: (recs4 q.states q.letters q.rules q.edges .edge ++ WSym.ssep
          :: (recs4 q.states q.letters q.rules q.edges .rule ++ WSym.ssep
            :: (recs4 q.states q.letters q.rules q.edges .letr ++ WSym.ssep :: (WSym.vmark
              :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
                :: (stateStore [q.queryState] ++ WSym.ssep
                  :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) :=
  Proofs.Computability.Pds.Pack.pack4_rawFrame h

/-- **Malformed declarations, letters, rules or edges reject**, within `4 * |bits| + 7`. -/
theorem pack4_reject {bs : List Bool} (h : specHead4 bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 7 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.pack4_reject h

/-! ## Finals, queried state, stack word: the whole syntax -/

/-- **The last tranche**, from the final-state field's entry: the final-state records, the
queried state's record and the stack word written, the complete-input check passed. -/
theorem tail_run {bs : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat} {w : List Nat}
    (h : specTail bs = some ((fs, (x, w)), [])) (E : Dst → List WSym) :
    RunsTo packProgram (tailCost fs x w) (pcfg .start (.q (.lst .final .l1)) bs [] noCtr E)
      (pcfg .start .ok [] [] noCtr
        (Function.update (Function.update (Function.update E .fin (stateStore fs ++ E .fin))
          .root (stateStore [x] ++ E .root)) .word (wordSyms w ++ E .word))) :=
  Proofs.Computability.Pds.Pack.tail_run h E

/-- **The last tranche rejects** an unreadable final-state list, queried state or stack word,
and bits left over after the word, within `3 * |bits| + 4`. -/
theorem tail_reject {bs : List Bool} (h : ∀ t, specTail bs ≠ some (t, []))
    (E : Dst → List WSym) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start (.q (.lst .final .l1)) bs [] noCtr E)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.tail_reject h E

/-- **A complete read is a string `rawQuery` accepts**, and denotes the query it returns. -/
theorem specAll_rawQuery {bs : List Bool} {t} (h : specAll bs = some (t, [])) :
    rawQuery bs = some (queryOf t) :=
  Proofs.Computability.Pds.Pack.specAll_rawQuery h

/-- **From raw bits to syntax success.** Whenever `rawQuery bs = some q`: exactly `fullCost q`
transitions from the packer's initial configuration on `bs` to the label `ok`, with every region
of the prepared frame on its record stack, the input exhausted, and echo, counters, scratch and
accumulator empty. There is no validity premise: validity is a later phase. -/
theorem pack_full_run {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (fullCost q) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start .ok [] [] noCtr (recsAll q)) :=
  Proofs.Computability.Pds.Pack.pack_full_run h

/-- From `Turing.initList`, the bundled machine's own start. -/
theorem packer_full_run {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (fullCost q) (Turing.initList packer bs)
      (pcfg .start .ok [] [] noCtr (recsAll q)) := by
  rw [packer_initList]; exact pack_full_run h

/-- **Bounded rejection on arbitrary bits.** Whenever `rawQuery bs = none` — odd or truncated
bits, a malformed field, a missing field, or bits left over after a complete query — the packer
halts in `reject` within `4 * |bits| + 7` transitions. -/
theorem pack_full_reject {bs : List Bool} (h : rawQuery bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 7 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') :=
  Proofs.Computability.Pds.Pack.pack_full_reject h

/-- **Against #7936's frame, under its validity premise**: when `rawFrame` packs a frame, the
machine reaches syntax success and that frame is `frameOf` the regions it wrote. Without the
premise the machine still reaches `ok`; `rawFrame` does not produce a frame. -/
theorem pack_full_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (fullCost q) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start .ok [] [] noCtr (recsAll q)) ∧
      frame = frameOf (recsAll q) trailer :=
  Proofs.Computability.Pds.Pack.pack_full_rawFrame h

/-- `frameOf` of the packer's regions **is** `Store.queryFrame` of the query. -/
theorem frameOf_recsAll (q : Query) (trailer : List WSym) :
    frameOf (recsAll q) trailer = queryFrame q.states q.system q.automaton q.letters
      q.queryState q.stack trailer := rfl

/-! ## Physical assembly -/

/-- **One region onto the frame**: to scratch reversed, then back reversed onto the frame, so
its order survives. -/
theorem move_run (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (d : Dst)
    (hr : regionD d = true) (hm : m d = false) (hp : ∀ x ∈ R d, Plain x) :
    RunsTo packProgram (2 * (R d).length + 1) (pcfg .start (.a1 d) [] [] noCtr (asmState R F m))
      (pcfg .start (.a2 d) [] [] noCtr (asmState R (R d ++ F) (Function.update m d true))) :=
  Proofs.Computability.Pds.Pack.move_run R F m d hr hm hp

/-- **The assembly, for any regions of plain symbols**: from syntax success to the handoff,
with `frameOf R F` on the frame stack. -/
theorem asm_run (R : Dst → List WSym) (hp : ∀ d, regionD d = true → ∀ x ∈ R d, Plain x)
    (F : List WSym) (s : St) :
    RunsTo packProgram (asmCost R)
      (pcfg s (.n .asm0) [] [] noCtr (asmState R F (fun _ => false)))
      (pcfg .start .hand [] [] noCtr (asmState R (frameOf R F) (fun _ => true))) :=
  Proofs.Computability.Pds.Pack.asm_run R hp F s

/-- **The assembly of a query's regions**, any trailer already on the frame stack: the handoff,
with `Store.queryFrame` on the frame stack and every other stack empty. -/
theorem assemble_run (q : Query) (trailer : List WSym) (s : St) :
    RunsTo packProgram (asmCost (recsAll q))
      (pcfg s (.n .asm0) [] [] noCtr (Function.update (recsAll q) .frame trailer))
      (pcfg .start .hand [] [] noCtr (handE (queryFrame q.states q.system q.automaton q.letters
        q.queryState q.stack trailer))) :=
  Proofs.Computability.Pds.Pack.assemble_run q trailer s

/-! ## The normalization -/

/-- **The normalization, from syntax success to the assembly**: the declaration records
deduplicated keeping first occurrences, each edge's obligation records likewise with its count
rewritten, every scratch stack empty again — `recsAll (normStream q)`. -/
theorem norm_run (q : Query) (s : St) :
    ∃ j, j ≤ normBound q.states.length (stateStore q.states).length q.edges.length
        (edgeStore q.edges).length ∧
      RunsTo packProgram j (pcfg s .ok [] [] noCtr (recsAll q))
        (pcfg .reject (.n .asm0) [] [] noCtr (recsAll (normStream q))) :=
  Proofs.Computability.Pds.Pack.norm_run q s

/-- **On a valid query the machine's normalization is `Normalize.normQuery`.** -/
theorem normStream_eq_normQuery {q : Query} (hv : Checker.valid q = true) :
    normStream q = Normalize.normQuery q :=
  Proofs.Computability.Pds.Pack.normStream_eq_normQuery hv

/-- **From raw bits to the assembled, normalized frame.** Whenever `rawQuery bs = some q`: a
bounded run from the initial configuration on `bs` through the syntax, the normalization and the
assembly to the handoff, `Store.queryFrame` of `normStream q` on the frame stack and every other
stack — input, echo, counters, scratch, every record stack — empty. No validity premise:
validity is not checked here. -/
theorem pack_assemble {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    ∃ j, j ≤ assembleBound q ∧
      RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start .hand [] [] noCtr (handE (queryFrame (normStream q).states q.system
          (normStream q).automaton q.letters q.queryState q.stack []))) :=
  Proofs.Computability.Pds.Pack.pack_assemble h

/-- From `Turing.initList`, the bundled machine's own start. -/
theorem packer_assemble {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    ∃ j, j ≤ assembleBound q ∧
      RunsTo packProgram j (Turing.initList packer bs)
        (pcfg .start .hand [] [] noCtr (handE (queryFrame (normStream q).states q.system
          (normStream q).automaton q.letters q.queryState q.stack []))) := by
  rw [packer_initList]; exact pack_assemble h

/-- **The handoff halts in `accept`**, the frame in place. -/
theorem pack_assemble_accept {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    ∃ j, j ≤ assembleBound q + 1 ∧
      RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
        (phlt .accept [] [] noCtr (handE (queryFrame (normStream q).states q.system
          (normStream q).automaton q.letters q.queryState q.stack []))) :=
  Proofs.Computability.Pds.Pack.pack_assemble_accept h

/-- The normalized frame is no longer than the original one. -/
theorem queryFrame_norm_le (q : Query) :
    (queryFrame (normStream q).states q.system (normStream q).automaton q.letters q.queryState
        q.stack []).length
      ≤ (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack []).length :=
  Proofs.Computability.Pds.Pack.queryFrame_norm_le q

/-- **Cubic in the raw input** — the normalization's scans are quadratic in a region — and the
original frame at most half the input. -/
theorem pack_assemble_le {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    assembleBound q ≤ 50 * (bs.length + 1) ^ 3 ∧
      2 * (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack []).length
        ≤ bs.length + 12 :=
  Proofs.Computability.Pds.Pack.pack_assemble_le h

end Silmaril.Computability.Pds.Pack

end
