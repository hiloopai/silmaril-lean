module

public import Silmaril.Computability.Pds.Store.Defs
import Silmaril.Proofs.Computability.Pds.Store
import Silmaril.Proofs.Computability.Pds.Store.Mask
import Silmaril.Proofs.Computability.Pds.Store.Slot
import Silmaril.Proofs.Computability.Pds.Store.Seq
import Silmaril.Proofs.Computability.Pds.Store.Base
import Silmaril.Proofs.Computability.Pds.Store.Cands
import Silmaril.Proofs.Computability.Pds.Store.Rules
import Silmaril.Proofs.Computability.Pds.Store.Iter
import Silmaril.Proofs.Computability.Pds.Store.Fuel
import Silmaril.Proofs.Computability.Pds.Store.Accept
import Silmaril.Proofs.Computability.Pds.Store.Couple
import Silmaril.Proofs.Computability.Pds.Store.Query

public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Cost
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## The reusable layer

Three loop shapes, proved once each, that any machine over these stacks can call: move a stack
onto another (reversing it), move it onto **two**, drop one, and move one separator-terminated
record. Each symbol is one transition, and one more ends the loop — so a loop costs exactly what
the stack it drains holds. -/

/-- **Moving a stack onto another**, reversing it: `|xs| + 1` transitions, and the state's
update at the end is the caller's. -/
theorem xfer_run {src dst : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer src dst self cont upd) (hne : src ≠ dst) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont (upd { w with sym := none })
          (Function.update (Function.update s src []) dst (xs.reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.xfer_run hL hne

/-- **The same, onto two stacks** — which is how a record is appended to the store while the key
is kept. -/
theorem xfer2_run {src d1 d2 : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer2 src d1 d2 self cont upd) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont (upd { w with sym := none })
          (Function.update (Function.update (Function.update s src []) d1
            (xs.reverse ++ s d1)) d2 (xs.reverse ++ s d2))) :=
  Proofs.Computability.Pds.Store.xfer2_run hL h1 h2 h12

/-- **Dropping a stack.** -/
theorem drain_run {src : WStk} {self cont : WLbl}
    (hL : wProgram self = drain src self cont) :
    ∀ (xs : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont { sym := none, eq := w.eq, hit := w.hit } (Function.update s src [])) :=
  Proofs.Computability.Pds.Store.drain_run hL

/-- **Moving one record**, up to its separator, which is dropped. -/
theorem scanRec_run (ks kc st sb : List WSym) (eqf hit : Bool) :
    ∀ (c : List Tok) (rest cb : List WSym) (sym : Option WSym),
      RunsTo wProgram (c.length + 1)
        (wcfg .next ⟨sym, eqf, hit⟩
          (wsk ks kc st sb (c.map WSym.tok ++ WSym.sep :: rest) cb))
        (wcfg .cp2 ⟨some .sep, eqf, hit⟩
          (wsk ks kc st sb rest ((c.map WSym.tok).reverse ++ cb))) :=
  Proofs.Computability.Pds.Store.scanRec_run ks kc st sb eqf hit

/-- **One record, moved aside**, separator and all: `|record| + 1` transitions. This is how the
generation scan keeps the table it reads **frozen** — every record it passes is put back. -/
theorem moveRec_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = moveRec src dst self cont done) (hne : src ≠ dst) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          ((recSyms ts).reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.moveRec_run hL hne

/-- **One record, moved aside and copied**: the copy gets the record's symbols without its
separator — the tail a generated record is built from, at one transition per symbol. -/
theorem moveRec2_run {src d1 d2 : WStk} {self cont done : WLbl}
    (hL : wProgram self = moveRec2 src d1 d2 self cont done) (h1 : src ≠ d1) (h2 : src ≠ d2)
    (h12 : d1 ≠ d2) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update (Function.update s src rest) d1
          ((recSyms ts).reverse ++ s d1)) d2 ((ts.map WSym.tok).reverse ++ s d2))) :=
  Proofs.Computability.Pds.Store.moveRec2_run hL h1 h2 h12

/-! ## The operations, on records

The calling convention: the key on `key`, the store on `str`, and the three backup stacks
empty. Every operation leaves them empty again, which is what lets them compose. -/

/-- **The lookup.** The answer is the key's membership in the store, and the store and the key
come back **exactly** as they were — within `findBound` transitions, a polynomial in the
storage the operation was handed. -/
theorem find_run (r : List Tok) (rs : List (List Tok)) (cd cb : List WSym) :
    ∃ (j : Nat) (e : Bool) (sy : Option WSym),
      j ≤ findBound (storeSyms rs).length r.length rs.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (keySyms r) [] (storeSyms rs) [] cd cb))
        (wcfg .ans ⟨sy, e, decide (r ∈ rs)⟩ (wsk (keySyms r) [] (storeSyms rs) [] cd cb)) :=
  Proofs.Computability.Pds.Store.find_run r rs cd cb

/-- **Append-if-absent.** The store the machine leaves denotes `insertRec`'s list: the table is
**changed**, and it is on the machine's output stack for the next operation to read. -/
theorem insert_run (r : List Tok) (rs : List (List Tok)) (cd cb : List WSym) :
    ∃ (j : Nat) (e : Bool) (sy : Option WSym),
      j ≤ insertBound (storeSyms rs).length r.length rs.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (keySyms r) [] (storeSyms rs) [] cd cb))
        (wcfg .loop ⟨sy, e, decide (r ∈ rs)⟩
          (wsk (keySyms r) [] (storeSyms (insertRec r rs)) [] cd cb)) :=
  Proofs.Computability.Pds.Store.insert_run r rs cd cb

/-- **The candidate loop**: one append-if-absent per candidate record, each reading the table the
last one left. It stops at the end of the candidate stack, or at a **store separator** — which
is how a fold keeps its remaining sequence below the candidates, framed by every operation that
frames that stack. -/
theorem union_run (W : Nat) {tl after : List WSym} (hm : StopMark tl after) :
    ∀ (cs rs : List (List Tok)) (ky : List WSym) (w : WSt), (∀ r ∈ rs, r.length ≤ W) →
      (∀ c ∈ cs, c.length ≤ W) → ky.length ≤ W →
      ∃ (j : Nat) (w' : WSt), j ≤ unionBound W rs.length cs.length ∧
        RunsTo wProgram j
          (wcfg .loop w (wsk ky [] (storeSyms rs) [] (storeSyms cs ++ tl) []))
          (wcfg .over w' (wsk [] [] (storeSyms (insertAllRec cs rs)) [] after [])) :=
  Proofs.Computability.Pds.Store.union_run W hm

/-! ## Generating candidates from a frozen table

The expensive half of a saturation round is reading the table. The generation scan reads it
**once**, left to right: every record whose head matches is given a new head and emitted, every
other record is passed over, and the table is put back exactly — so the snapshot the scan read
is still the snapshot when it finishes, and what it produced is on its own stack. There is no
product and no subset enumeration anywhere: the work and the intermediate output are linear in
the table the scan was handed. -/

/-- **The generation operation.** -/
theorem gen_run (W : Nat) (k p : List Tok) (rs : List (List Tok)) (cd cb : List WSym)
    (hK : k.length ≤ W) (hP : p.length ≤ W) (hW : ∀ r ∈ rs, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ genBound W k.length p.length rs.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms k) [] (storeSyms rs) [] cd cb [] [] (keySyms p).reverse []))
        (wcfg .gmv w' (wska (keySyms k) [] (storeSyms rs) [] cd cb
          (storeSyms (genRecs k p rs).reverse) [] (keySyms p).reverse [])) :=
  Proofs.Computability.Pds.Store.gen_run W k p rs cd cb hK hP hW

/-- **The handover**: the generated records are moved twice, so their symbols keep their order,
and the new head is dropped — the candidate loop is entered with nothing but the table and the
candidates. -/
theorem genMove_run (ky st cd ou np : List WSym) (w : WSt)
    (hcd : ∀ x ∈ cd.head?, x ≠ WSym.gmark) :
    ∃ (w' : WSt),
      RunsTo wProgram (1 + (ou.length + 1) + (ou.length + 1) + (np.length + 1))
        (wcfg .gmv w (wska ky [] st [] cd [] ou [] np []))
        (wcfg .loop w' (wsk ky [] st [] (ou ++ cd) [])) :=
  Proofs.Computability.Pds.Store.genMove_run ky st cd ou np w hcd

/-- **One machine round**: generate from the frozen table, hand the candidates over, and union
them in — duplicates suppressed by `insert`. -/
theorem round_run (W : Nat) (k p : List Tok) (rs : List (List Tok))
    (hK : k.length ≤ W) (hP : p.length ≤ W) (hW : ∀ r ∈ rs, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ roundBound W k.length p.length rs.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms k) [] (storeSyms rs) [] [] [] [] [] (keySyms p).reverse []))
        (wcfg .over w'
          (wsk [] [] (storeSyms (insertAllRec (genRecs k p rs).reverse rs)) [] [] [])) :=
  Proofs.Computability.Pds.Store.round_run W k p rs hK hP hW

/-! ## The operations, on edges

A record **is** an edge's encoding, and that encoding is injective, so the lookup is edge
membership and the append is `insertEdge`. -/

theorem encEdge_inj {e e' : Edge (Nat ⊕ Nat) Nat} (h : encEdge e = encEdge e') : e = e' :=
  Proofs.Computability.Pds.Store.encEdge_inj h

theorem mem_map_encEdge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    (encEdge e ∈ es.map encEdge) ↔ e ∈ es :=
  Proofs.Computability.Pds.Store.mem_map_encEdge e es

/-- **The lookup, on edges.** -/
theorem find_edge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (cd cb : List WSym) :
    ∃ (j : Nat) (b : Bool) (sy : Option WSym),
      j ≤ findBound (edgeStore es).length (encEdge e).length es.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] cd cb))
        (wcfg .ans ⟨sy, b, decide (e ∈ es)⟩ (wsk (edgeKey e) [] (edgeStore es) [] cd cb)) :=
  Proofs.Computability.Pds.Store.find_edge e es cd cb

/-- **Append-if-absent, on edges.** -/
theorem insert_edge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (cd cb : List WSym) :
    ∃ (j : Nat) (b : Bool) (sy : Option WSym),
      j ≤ insertBound (edgeStore es).length (encEdge e).length es.length ∧
      RunsTo wProgram j
        (wcfg .cmp wStart (wsk (edgeKey e) [] (edgeStore es) [] cd cb))
        (wcfg .loop ⟨sy, b, decide (e ∈ es)⟩
          (wsk (edgeKey e) [] (edgeStore (insertEdge e es)) [] cd cb)) :=
  Proofs.Computability.Pds.Store.insert_edge e es cd cb

/-- **The candidate loop, on edges.** -/
theorem union_edges (W : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat))
    (hes : ∀ x ∈ es, (encEdge x).length ≤ W) (hcs : ∀ x ∈ cs, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ unionBound W es.length cs.length ∧
      RunsTo wProgram j
        (wcfg .loop wStart (wsk [] [] (edgeStore es) [] (edgeStore cs) []))
        (wcfg .over w' (wsk [] [] (edgeStore (insertAll cs es)) [] [] [])) :=
  Proofs.Computability.Pds.Store.union_edges W cs es hes hcs

/-! ## The generation step is the round's own subroutine

A record's head is its edge's source and letter, so matching it **is** `Obligation.edgesFrom` —
the charged core's `edgesFromC` (`Cost.edgesFromC_value_edges`) — and replacing it is the
rehead a rule's conclusion performs. For a rule with one target whose replacement word is one
letter, that is `Saturation.satCandidates` itself. -/

/-- Matching an edge record's head decides the edge's source and letter. -/
theorem edgeHead_prefix (q : Nat ⊕ Nat) (γ : Nat) (e : Edge (Nat ⊕ Nat) Nat) :
    ((edgeHead q γ).isPrefixOf (encEdge e)) = (e.source == q && e.letter == γ) :=
  Proofs.Computability.Pds.Store.edgeHead_prefix q γ e

/-- **The generation step is `edgesFrom` with a rehead.** -/
theorem genRecs_edges (q : Nat ⊕ Nat) (γ : Nat) (src pop : Nat)
    (es : List (Edge (Nat ⊕ Nat) Nat)) :
    genRecs (edgeHead q γ) (edgeHead (Sum.inl src) pop) (es.map encEdge)
      = (genEdges q γ src pop es).map encEdge :=
  Proofs.Computability.Pds.Store.genRecs_edges q γ src pop es

/-- The lead sets of a one-letter word are the obligation lists of the edges reading it. -/
theorem leadSets_single (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat) (γ : Nat) :
    leadSets A q [γ] = (Obligation.edgesFrom A q γ).map Edge.targets :=
  Proofs.Computability.Pds.Store.leadSets_single A q γ

/-- **The round's candidates for a one-target, one-letter rule.** -/
theorem satCandidates_single (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) :
    satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A
      = (Obligation.edgesFrom A (Sum.inl loc) γ).map
          fun e => ⟨Sum.inl src, pop, canon states e.targets⟩ :=
  Proofs.Computability.Pds.Store.satCandidates_single states src pop loc γ A

/-- **What the machine generates is the round's candidate list**, for the rules the step covers,
on a table of canonical obligation lists — which [the validator](../Clause/Thms.lean) decides. -/
theorem genEdges_satCandidates (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets) :
    genEdges (Sum.inl loc) γ src pop A.edges
      = satCandidates states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A :=
  Proofs.Computability.Pds.Store.genEdges_satCandidates states src pop loc γ A hcanon

/-- **One machine round for a one-target, one-letter rule.** The snapshot stays frozen while the
candidates are produced; then they are inserted, duplicates suppressed, and the table the machine
halts with has exactly `Saturation.satStep`'s members. -/
theorem round_edges (W : Nat) (states : List (Nat ⊕ Nat)) (src pop loc γ : Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hcanon : ∀ e ∈ A.edges, e.targets = canon states e.targets)
    (hW : ∀ e ∈ A.edges, (encEdge e).length ≤ W)
    (hK : (edgeHead (Sum.inl loc) γ).length ≤ W)
    (hP : (edgeHead (Sum.inl src) pop).length ≤ W) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ roundBound W (edgeHead (Sum.inl loc) γ).length
        (edgeHead (Sum.inl src) pop).length A.edges.length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart
          (wska (keySyms (edgeHead (Sum.inl loc) γ)) [] (edgeStore A.edges) [] [] [] [] []
            (keySyms (edgeHead (Sum.inl src) pop)).reverse []))
        (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (satStep states ⟨[⟨src, pop, [⟨loc, [γ]⟩]⟩]⟩ A).edges) :=
  Proofs.Computability.Pds.Store.round_edges W states src pop loc γ A hcanon hW hK hP

/-! ## The binary join of two stores of alternatives

The step both `Obligation.joinAll` (a rule's targets) and the suffix DP's layer expansion are
built from: the canonical union of every pair of alternatives, deduplicated into an
accumulator.

A canonical obligation set is `states.filter (· ∈ T)` — one bit per declaration, duplicates
included — so it is a **fixed-width mask**, the union is the bitwise or, canonicalization is
free, and `insert`'s record equality is mask equality. The join is therefore one lockstep pass
per pair, and the accumulator is deduplicated by the operation that is already proved. -/

/-- **One record, moved aside with its separator dropped**, over an arbitrary stack function:
the join's outer loop reads the first store's alternatives with it. -/
theorem scanRecG_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = scanRec src dst self cont done) (hne : src ≠ dst) :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          ((ts.map WSym.tok).reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.scanRecG_run hL hne

/-- **One pair of alternatives**: two transitions a bit, the union's record written to the
candidate stack, and the alternative in hand put back for the next pair. -/
theorem pair_run (st sb cb jA : List WSym) (a b : List Bool) (hlen : a.length = b.length)
    (cnd P rest : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt), j ≤ pairCost a.length ∧
      RunsTo wProgram j
        (wcfg .ji0 w (wska (maskSyms a) [] st sb cnd cb jA [] (maskSyms b ++ WSym.sep :: rest)
          P))
        (wcfg .ji0 w' (wska (maskSyms a) [] st sb (recSyms (maskToks (orMask a b)) ++ cnd) cb
          jA [] rest (WSym.sep :: ((maskSyms b).reverse ++ P)))) :=
  Proofs.Computability.Pds.Store.pair_run st sb cb jA a b hlen cnd P rest w

/-- **The binary join.** Both stores of alternatives are consumed, every scratch stack comes
back empty, and the candidate stack holds one record per pair — so what the candidate loop is
handed is the accumulator and those records and nothing else. -/
theorem join_run (W : Nat) (as bs : List (List Bool)) (ha : ∀ a ∈ as, a.length = W)
    (hb : ∀ b ∈ bs, b.length = W) (st sb cb cnd : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt), j ≤ joinBound W as.length bs.length ∧
      RunsTo wProgram j
        (wcfg .jo1 w (wska [] [] st sb cnd cb (storeSyms (as.map maskToks)) []
          (storeSyms (bs.map maskToks)) []))
        (wcfg .loop w' (wska [] [] st sb
          (storeSyms ((joinPairs as bs).reverse.map maskToks) ++ cnd) cb [] [] [] [])) :=
  Proofs.Computability.Pds.Store.join_run W as bs ha hb st sb cb cnd w

/-- **One fold step**: the join, then the candidate loop that deduplicates its `NA * NB` records
into the accumulator. -/
theorem joinStep_run (W : Nat) (as bs : List (List Bool)) (acc : List (List Tok))
    (ha : ∀ a ∈ as, a.length = W) (hb : ∀ b ∈ bs, b.length = W)
    (hacc : ∀ r ∈ acc, r.length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ joinStepBound W as.length bs.length acc.length ∧
      RunsTo wProgram j
        (wcfg .jo1 wStart (wska [] [] (storeSyms acc) [] [] [] (storeSyms (as.map maskToks)) []
          (storeSyms (bs.map maskToks)) []))
        (wcfg .over w' (wsk [] [] (storeSyms
          (insertAllRec ((joinPairs as bs).reverse.map maskToks) acc)) [] [] [])) :=
  Proofs.Computability.Pds.Store.joinStep_run W as bs acc ha hb hacc

/-! ### Masks are canonical sets -/

theorem maskFor_length (states T : List (Nat ⊕ Nat)) :
    (maskFor states T).length = states.length :=
  Proofs.Computability.Pds.Store.maskFor_length states T

theorem toMask_maskToks (m : List Bool) : toMask (maskToks m) = m :=
  Proofs.Computability.Pds.Store.toMask_maskToks m

/-- **The or of two masks is the mask of the union.** -/
theorem orMask_maskFor (states T U : List (Nat ⊕ Nat)) :
    orMask (maskFor states T) (maskFor states U) = maskFor states (T ++ U) :=
  Proofs.Computability.Pds.Store.orMask_maskFor states T U

/-- **A mask denotes the canonical set of the declarations whose bit is set.** -/
theorem maskOf_maskFor (states T : List (Nat ⊕ Nat)) :
    maskOf states (maskFor states T) = canon states T :=
  Proofs.Computability.Pds.Store.maskOf_maskFor states T

theorem mem_joinPairs (as bs : List (List Bool)) (m : List Bool) :
    m ∈ joinPairs as bs ↔ ∃ a ∈ as, ∃ b ∈ bs, m = orMask a b :=
  Proofs.Computability.Pds.Store.mem_joinPairs as bs m

theorem joinPairs_length (as bs : List (List Bool)) :
    (joinPairs as bs).length = as.length * bs.length :=
  Proofs.Computability.Pds.Store.joinPairs_length as bs

/-- **The join is `Obligation.joinStep`, member for member**: the machine enumerates the masks
of exactly the canonical unions the fold step calls for. -/
theorem joinStep_masks (states : List (Nat ⊕ Nat)) (accSets optSets : List (List (Nat ⊕ Nat)))
    (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinStep states accSets optSets ↔
      ∃ m ∈ joinPairs (accSets.map (maskFor states)) (optSets.map (maskFor states)),
        T = maskOf states m :=
  Proofs.Computability.Pds.Store.joinStep_masks states accSets optSets T

/-- **The accumulator's cap.** A deduplicated store of masks denotes a deduplicated list of
canonical sets, so `Obligation.length_le_two_pow` applies: however many pairs the join
enumerated, what a fold carries to its next step is at most `2 ^ states.length` records. -/
theorem join_length_le_two_pow (states : List (Nat ⊕ Nat)) (l : List (List Tok))
    (hnodup : l.Nodup) (hmask : ∀ r ∈ l, ∃ T, r = maskToks (maskFor states T)) :
    l.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.join_length_le_two_pow states l hnodup hmask

theorem insertAllRec_mem (cs rs : List (List Tok)) (x : List Tok) :
    x ∈ insertAllRec cs rs ↔ (x ∈ cs ∨ x ∈ rs) :=
  Proofs.Computability.Pds.Store.insertAllRec_mem cs rs x

theorem insertAllRec_nodup (cs : List (List Tok)) {rs : List (List Tok)} (h : rs.Nodup) :
    (insertAllRec cs rs).Nodup :=
  Proofs.Computability.Pds.Store.insertAllRec_nodup cs h

/-- **One fold step of the canonical join, on the machine.** The two stores of alternatives are
the masks of two lists of canonical sets; what the machine halts with denotes
`Obligation.joinStep` member for member, is duplicate-free, and has at most `2 ^ states.length`
records however many pairs were enumerated on the way. -/
theorem joinStep_machine (states : List (Nat ⊕ Nat))
    (accSets optSets : List (List (Nat ⊕ Nat))) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Tok)),
      j ≤ joinStepBound states.length accSets.length optSets.length 0 ∧
      RunsTo wProgram j
        (wcfg .jo1 wStart (wska [] [] [] [] [] []
          (storeSyms ((accSets.map (maskFor states)).map maskToks)) []
          (storeSyms ((optSets.map (maskFor states)).map maskToks)) []))
        (wcfg .over w' (wsk [] [] (storeSyms res) [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinStep states accSets optSets
        ↔ ∃ r ∈ res, T = maskOf states (toMask r)) ∧
      res.Nodup ∧ res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.joinStep_machine states accSets optSets

/-! ## The fold: `Obligation.joinAll`, as one machine loop

The binary step above, repeated by the machine itself. The option stores ride on the candidate
stack as a **framed sequence** (`seqSyms`): each store's records, then a store separator — so an
empty store is one separator, which is how "no choices" is told from "one choice, the empty
obligation set". The loop head (`.over`) takes the next store off that sequence, moves the
accumulator into the join's first operand, runs the binary step, and comes back to itself with
the **deduplicated** output as the new accumulator. It halts when the sequence is actually spent.

The option stores are **supplied**. Nothing here computes them: that is the obligation DP's
job, and this is the fold both it and a rule's target list need. -/

/-- Append-if-absent on masks, as the candidate loop performs it. -/
theorem insertAllMask_mem (cs ms : List (List Bool)) (x : List Bool) :
    x ∈ insertAllMask cs ms ↔ (x ∈ cs ∨ x ∈ ms) :=
  Proofs.Computability.Pds.Store.insertAllMask_mem cs ms x

theorem insertAllMask_nodup (cs : List (List Bool)) {ms : List (List Bool)} (h : ms.Nodup) :
    (insertAllMask cs ms).Nodup :=
  Proofs.Computability.Pds.Store.insertAllMask_nodup cs h

/-- **The cap, on masks.** A duplicate-free list of canonical masks has at most
`2 ^ states.length` entries — the invariant every fold step preserves, since each step
deduplicates before the next one reads it. -/
theorem maskList_length_le_two_pow (states : List (Nat ⊕ Nat)) (ms : List (List Bool))
    (hnodup : ms.Nodup) (hm : ∀ m ∈ ms, ∃ T, m = maskFor states T) :
    ms.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.maskList_length_le_two_pow states ms hnodup hm

/-- **One fold step against `Obligation.joinStep`, for arbitrary operands.** Stated for any mask
lists denoting the two operands — which is what the fold's induction needs, since its
accumulator is whatever the previous step left. -/
theorem joinStep_masks_gen (states : List (Nat ⊕ Nat)) (D optSets : List (List (Nat ⊕ Nat)))
    (as bs : List (List Bool))
    (hA : ∀ T, T ∈ D ↔ ∃ a ∈ as, T = maskOf states a)
    (hAm : ∀ a ∈ as, ∃ T, a = maskFor states T)
    (hB : ∀ T, T ∈ optSets ↔ ∃ b ∈ bs, T = maskOf states b)
    (hBm : ∀ b ∈ bs, ∃ T, b = maskFor states T) (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinStep states D optSets ↔ ∃ m ∈ joinPairs as bs, T = maskOf states m :=
  Proofs.Computability.Pds.Store.joinStep_masks_gen states D optSets as bs hA hAm hB hBm T

/-- **One iteration of the fold**, `.over` to `.over`: the accumulator moved into the first
operand, the next option store taken off the sequence, the binary step run, and its deduplicated
candidates left as the accumulator with the unconsumed sequence still framed below them. -/
theorem foldStep_run (W : Nat) (accM optM : List (List Bool)) (rest : List WSym)
    (hacc : ∀ a ∈ accM, a.length = W) (hopt : ∀ b ∈ optM, b.length = W) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ joinStepBound W accM.length optM.length 0
        + 2 * (accM.length * (W + 1)) + 2 * (optM.length * (W + 1)) + 6 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (storeSyms (optM.map maskToks) ++ WSym.ssep :: rest) [] [] [] [] []))
        (wcfg .over w' (wska [] [] (storeSyms
          (insertAllRec ((joinPairs accM optM).reverse.map maskToks) [])) [] rest [] [] [] []
          [])) :=
  Proofs.Computability.Pds.Store.foldStep_run W accM optM rest hacc hopt w

/-- **The fold, from any accumulator.** One iteration per option store, halting on the end of
the sequence; the result denotes `Obligation.joinAll` exactly, is duplicate-free, is still a
list of canonical masks, and obeys the cap — at **every** step, since the step's output is the
next step's accumulator. -/
theorem fold_run (states : List (Nat ⊕ Nat)) (NB : Nat) {tl after : List WSym}
    (hend : SeqEnd tl after)
    (optStores : List (List (List Bool))) (accM : List (List Bool))
    (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hopts : ∀ opts ∈ optStores, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ optStores.length * foldStepBound states.length NB + 1 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks)) ++ tl) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) [] after [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.fold_run states NB hend optStores accM D w hmask hnodup hden
    hopts

/-- **`Obligation.joinAll` on the machine.** The fold starts from the **singleton zero mask** —
the one empty obligation set, which is `Obligation.joinStart` — reads the framed sequence of
supplied option stores, and halts with the joined sets' masks on the store stack: exactly
`Obligation.joinAll`'s members, duplicate-free, within the cap, inside `joinAllBound`
transitions. -/
theorem joinAll_machine (states : List (Nat ⊕ Nat)) (NB : Nat)
    (optStores : List (List (List Bool)))
    (hm : ∀ opts ∈ optStores, ∀ b ∈ opts, ∃ T, b = maskFor states T)
    (hNB : ∀ opts ∈ optStores, opts.length ≤ NB) (w : WSt) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ joinAllBound states.length NB optStores.length ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks))) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) [] [] [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) (Obligation.joinStart states)
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.joinAll_machine states NB optStores hm hNB w

/-- **Single exponential in the declarations.** When the supplied option stores already obey the
canonical cap — as the deduplicated output of a previous fold or layer does — the fold's whole
charge is `optStores.length` iterations of a bound single-exponential in `states.length`. -/
theorem joinAllBound_cap {W NB : Nat} (M : Nat) (h : NB ≤ 2 ^ W) :
    joinAllBound W NB M ≤ joinAllBound W (2 ^ W) M :=
  Proofs.Computability.Pds.Store.joinAllBound_cap M h

/-- **Peak serialized work, one iteration.** What a step holds at once: the capped accumulator,
the option store it was handed, and the pairs it enumerates — one record each. Nothing
multiplies across iterations, because what the next step reads is the deduplicated
accumulator. -/
theorem foldStep_work_le (states : List (Nat ⊕ Nat)) (NB : Nat) (accM optM : List (List Bool))
    (hacc : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hopt : ∀ b ∈ optM, ∃ T, b = maskFor states T) (hNB : optM.length ≤ NB) :
    (storeSyms (accM.map maskToks)).length ≤ 2 ^ states.length * (states.length + 1) ∧
      (storeSyms (optM.map maskToks)).length ≤ NB * (states.length + 1) ∧
      (storeSyms ((joinPairs accM optM).map maskToks)).length
        ≤ 2 ^ states.length * NB * (states.length + 1) :=
  Proofs.Computability.Pds.Store.foldStep_work_le states NB accM optM hacc hnodup hopt hNB

/-! ## A frozen keyed layer, gathered into the fold's sequence

The fold's operands stop being supplied: they are **read out of a frozen layer by the machine**,
selected by an obligation mask. A layer is one option store per declared state, in declaration
order (`layerSyms`), so a gathered selection is a fragment of the layer in the very framing the
fold consumes.

The key is a **position**, and three facts make that an honest key:

* `tableLookup_map` — a table built over the declaration list answers every declared state with
  its own entry, **however often that state is declared**, because an entry is a function of its
  key. Two positions declaring the same state therefore hold the same store.
* `tableLookup_not_mem` — off the declared domain there is no position, and
  `Obligation.tableLookup` answers `[]`: the **empty store**, which is "no choices". A present
  state with no alternatives serializes to that same empty store (one separator); a state whose
  single choice is the *empty obligation set* serializes to a store with one **all-clear mask**
  record. The two are different serializations, and the examples run both.
* `selectStores_map` — the positions a mask selects are exactly the declarations it denotes.

The gather leaves the layer **exactly as it found it**, in front of the sequence marker
(`SeqEnd.mark`) the fold stops at, so the next edge can be gathered from the same layer. -/

theorem tableLookup_map (g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat) (hq : q ∈ states) :
    Obligation.tableLookup (states.map fun p => (p, g p)) q = g q :=
  Proofs.Computability.Pds.Store.tableLookup_map g states q hq

theorem tableLookup_not_mem (g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat) (hq : q ∉ states) :
    Obligation.tableLookup (states.map fun p => (p, g p)) q = [] :=
  Proofs.Computability.Pds.Store.tableLookup_not_mem g states q hq

theorem selectStores_map (g : (Nat ⊕ Nat) → List (List Bool)) (states : List (Nat ⊕ Nat))
    (bits : List Bool) (hlen : bits.length = states.length) :
    selectStores bits (states.map g) = (maskOf states bits).map g :=
  Proofs.Computability.Pds.Store.selectStores_map g states bits hlen

theorem selectStores_mem (bits : List Bool) (stores : List (List (List Bool)))
    (x : List (List Bool)) (h : x ∈ selectStores bits stores) : x ∈ stores :=
  Proofs.Computability.Pds.Store.selectStores_mem bits stores x h

/-- The accumulator a fold starts from, serialized — what the gather writes, to the **mask's own
width**. A zero-width declaration list gives the one-record store, not the empty store. -/
theorem zeroStore_syms (states : List (Nat ⊕ Nat)) :
    storeSyms [maskToks (maskFor states [])]
      = List.replicate states.length (WSym.tok Tok.u) ++ [WSym.sep] :=
  Proofs.Computability.Pds.Store.zeroStore_syms states

/-- **The gather's pass.** One transition per mask bit and one per layer symbol: the layer ends
up reversed on the backup, the selected stores reversed on the output, and the fold's starting
accumulator written one clear bit at a time. -/
theorem gather_run (bits : List Bool) (stores : List (List (List Bool)))
    (st cb ob rest : List WSym) (w : WSt) (hlen : bits.length = stores.length) :
    ∃ (w' : WSt), w'.eq = w.eq ∧
      RunsTo wProgram ((layerSyms stores).length + bits.length + 1)
        (wcfg .sl1 w (wska (maskSyms bits) [] st [] (layerSyms stores ++ rest) cb [] ob [] []))
        (wcfg .sl3 w' (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ st) [] rest
          ((layerSyms stores).reverse ++ cb) []
          ((layerSyms (selectStores bits stores)).reverse ++ ob) [] [])) :=
  Proofs.Computability.Pds.Store.gather_run bits stores st cb ob rest w hlen

/-- **The gather, end to end**: the layer read, put back exactly, and the selected stores laid
in front of the sequence marker — which is the fold's entry. -/
theorem gather_whole (stores : List (List (List Bool))) (bits : List Bool) (rest : List WSym)
    (w : WSt) (hlen : bits.length = stores.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ gatherBound (layerSyms stores).length bits.length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] [] [] [] []))
        (wcfg .over w' (wska [] [] (List.replicate bits.length (WSym.tok Tok.u) ++ [WSym.sep])
          [] (layerSyms (selectStores bits stores) ++ markOf w :: (layerSyms stores ++ rest))
          [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.gather_whole stores bits rest w hlen

/-- **The gathered stores denote the table's entries** for the states the mask denotes: the
fold's operand list, against `Obligation.tableLookup`. -/
theorem select_layerStores_denote (states : List (Nat ⊕ Nat))
    (tab : Obligation.Table (Nat ⊕ Nat)) (bits : List Bool)
    (hlen : bits.length = states.length)
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T) :
    (selectStores bits (layerStores states tab)).map (fun ms => ms.map (maskOf states))
      = (maskOf states bits).map (Obligation.tableLookup tab) :=
  Proofs.Computability.Pds.Store.select_layerStores_denote states tab bits hlen hcanon

/-- **Gather and fold, as one machine program.** The obligation mask selects stores out of the
frozen layer, the machine lays them in front of the marker, and the fold consumes them — with
the **layer left exactly as it was**. What the machine halts with denotes
`Obligation.joinAll states (tableLookup tab) (maskOf states bits) (joinStart states)` member for
member, is duplicate-free and obeys the canonical cap. No option sequence is computed outside
the machine. -/
theorem gatherJoin_machine (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (bits : List Bool) (rest : List WSym) (w : WSt)
    (hlen : bits.length = states.length) (heq : w.eq = true)
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T)
    (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length
            (layerSyms (layerStores states tab)).length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states (Obligation.tableLookup tab) (maskOf states bits)
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.gatherJoin_machine states tab NB bits rest w hlen heq hcanon
    hNB

/-- **One edge's obligations.** With the mask the edge's canonical target set, the machine
computes exactly the fold a suffix layer's entry is the deduplicated union of, over the edges
out of a state. -/
theorem edge_targets_machine (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (targets : List (Nat ⊕ Nat)) (rest : List WSym) (w : WSt)
    (hcan : targets = Saturation.canon states targets) (heq : w.eq = true)
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T)
    (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length
            (layerSyms (layerStores states tab)).length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms (maskFor states targets)) [] [] []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms (layerStores states tab) ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states (Obligation.tableLookup tab) targets
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.edge_targets_machine states tab NB targets rest w hcan heq
    hcanon hNB

/-- **The suffix layer's entry**, as `Obligation.layer` defines it: the deduplicated union, over
the edges out of a declared state, of exactly the fold above. -/
theorem layer_entry_eq (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (q : Nat ⊕ Nat) (hq : q ∈ states) :
    Obligation.tableLookup (Obligation.layer states A tab γ) q
      = ((Obligation.edgesFrom A q γ).flatMap fun e =>
          Obligation.joinAll states (Obligation.tableLookup tab) e.targets
            (Obligation.joinStart states)).dedup :=
  Proofs.Computability.Pds.Store.layer_entry_eq states A tab γ q hq

/-- So what the machine computes for one edge lands in that entry. -/
theorem layer_entry_mem (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (q : Nat ⊕ Nat) (hq : q ∈ states)
    (e : Edge (Nat ⊕ Nat) Nat) (he : e ∈ Obligation.edgesFrom A q γ)
    (T : List (Nat ⊕ Nat))
    (hT : T ∈ Obligation.joinAll states (Obligation.tableLookup tab) e.targets
      (Obligation.joinStart states)) :
    T ∈ Obligation.tableLookup (Obligation.layer states A tab γ) q :=
  Proofs.Computability.Pds.Store.layer_entry_mem states A tab γ q hq e he T hT

/-! ### The gather's storage and its charge -/

/-- The serialized layer: one store per declaration, each at most `NB` masks of `W` bits. -/
theorem layerSyms_length_le (W NB : Nat) (stores : List (List (List Bool)))
    (h : ∀ ms ∈ stores, ms.length ≤ NB ∧ ∀ m ∈ ms, m.length ≤ W) :
    (layerSyms stores).length ≤ stores.length * (NB * (W + 1) + 1) :=
  Proofs.Computability.Pds.Store.layerSyms_length_le W NB stores h

theorem layerStores_length_le (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    (layerSyms (layerStores states tab)).length
      ≤ states.length * (NB * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.layerStores_length_le states tab NB hNB

theorem gatherJoinBound_mono {W NB NB' M M' S S' : Nat} (hNB : NB ≤ NB') (hM : M ≤ M')
    (hS : S ≤ S') : gatherJoinBound W NB M S ≤ gatherJoinBound W NB' M' S' :=
  Proofs.Computability.Pds.Store.gatherJoinBound_mono hNB hM hS

/-- **Single exponential in the declarations.** With the table's entries inside the canonical
cap — which is what every fold and every layer leaves — a gather and its fold are charged a
bound single-exponential in the declaration count: the layer is at most
`W * (2 ^ W * (W + 1) + 1)` symbols and the fold runs at most `W` iterations. -/
theorem gatherJoinBound_cap {W NB M S : Nat} (hNB : NB ≤ 2 ^ W) (hM : M ≤ W)
    (hS : S ≤ W * (2 ^ W * (W + 1) + 1)) :
    gatherJoinBound W NB M S ≤ gatherJoinBound W (2 ^ W) W (W * (2 ^ W * (W + 1) + 1)) :=
  Proofs.Computability.Pds.Store.gatherJoinBound_cap hNB hM hS

/-! ## A whole suffix-layer entry, as one machine run

The last operand supplied by hand goes too. A declared state's **entry** in the next layer is
the deduplicated union, over its outgoing edges, of each edge's gathered-and-folded
obligations — and that is one run of this machine over a frozen layer, which it leaves exactly
as it found it.

The index is `edgeMasks`, one fixed-width mask per outgoing edge: **by definition**
`Obligation.edgesFrom`'s canonical target sets. It is an index, not a precomputed join — the
machine still looks every target up in the layer, joins the alternatives and deduplicates. How
it will be built at runtime from the frozen saturation edge table is set out at `edgeMasks` in
[the definitions](Defs.lean): the generation scan already finds exactly the records whose head
is a given source and letter, and a per-declaration pass over a match's obligation tail would
write the mask. That pass is **not built here**.

The loop's shape, and why it is the per-state routine a whole layer needs:

| phase | labels | what it does |
| --- | --- | --- |
| prepare | `q0`–`q10` | park the layer, take the next edge mask, put the accumulator into the frame the gather rides above |
| gather and fold | `sl0`–`sl5`, `f1`–`f4`, the join | #7562's gather and #7560's fold, ending at the **continuation mark** |
| merge | `m1`–`m10` | rebuild the frame, and put the accumulator on top as the candidates |
| deduplicate | `loop`–`over` | the candidate loop folds the fold's output and the accumulator together |
| close | `x1`, `x2` | the masks spent: the layer goes back and the machine halts |

`.over` reads which mark ended a sequence: `esep` halts, `kmark` goes to the merge, `qmark`
goes back to the loop head. Which one a gather writes rides in the state's comparison flag
(`markOf`), which the gather preserves — so one gather serves the standalone run and the
loop. -/

/-- Moving a framed sequence aside, stopping at the sequence mark. -/
theorem scanSeq_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = scanSeq src dst self cont) (hne : src ≠ dst)
    (xs : List WSym) (hxs : ∀ x ∈ xs, x ≠ WSym.esep) (rest : List WSym) (w : WSt)
    (s : WStk → List WSym) (hs : s src = xs ++ WSym.esep :: rest) :
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update s src rest) dst (xs.reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.scanSeq_run hL hne xs hxs rest w s hs

/-- Taking one record off a framed store, stopping at the store mark. -/
theorem scanRecS_run {src dst : WStk} {self cont done : WLbl}
    (hL : wProgram self = scanRecS src dst self cont done) (hne : src ≠ dst)
    (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym)
    (hs : s src = ts.map WSym.tok ++ WSym.sep :: rest) :
    ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update s src rest) dst
        ((ts.map WSym.tok).reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.scanRecS_run hL hne ts rest w s hs

theorem layerSyms_no_esep (stores : List (List (List Bool))) :
    ∀ x ∈ layerSyms stores, x ≠ WSym.esep :=
  Proofs.Computability.Pds.Store.layerSyms_no_esep stores

/-- **The fold that continues**: with the continuation mark, the machine goes on to the merge
phase with its output on the store stack instead of halting. -/
theorem fold_run_cont (states : List (Nat ⊕ Nat)) (NB : Nat) (rest : List WSym)
    (optStores : List (List (List Bool))) (accM : List (List Bool))
    (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hopts : ∀ opts ∈ optStores, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ optStores.length * foldStepBound states.length NB + 1 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (seqSyms (optStores.map (fun opts => opts.map maskToks)) ++ WSym.kmark :: rest)
          [] [] [] [] []))
        (wcfg .m1 w' (wska [] [] (storeSyms (res.map maskToks)) [] rest [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (optStores.map (fun ms => ms.map (maskOf states))) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.fold_run_cont states NB rest optStores accM D w hmask hnodup
    hden hopts

/-! ### The input invariant is membership-based

A layer run reads a layer through two predicates only: `LayerOK` (canonical masks, boundedly
many) and `LayerDen` (position by position, the declaration's own alternatives — **in any
order**). Nothing reads it as a particular list, so a layer that differs from `Obligation.layer`
in order feeds straight back in: `layer_machine` re-establishes exactly these two for its
output. -/

/-- A table's own layer denotes it, when its entries are canonical. -/
theorem layerStores_den (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (hcanon : ∀ q, ∀ T ∈ Obligation.tableLookup tab q, T = Saturation.canon states T) :
    LayerDen states (layerStores states tab) (Obligation.tableLookup tab) :=
  Proofs.Computability.Pds.Store.layerStores_den states tab hcanon

theorem layerStores_ok (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat))
    (NB : Nat) (hNB : ∀ q, (Obligation.tableLookup tab q).length ≤ NB) :
    LayerOK states (layerStores states tab) NB :=
  Proofs.Computability.Pds.Store.layerStores_ok states tab NB hNB

/-- **`joinAll`'s membership depends on its operands only through theirs** — the lemma that
makes a membership-based layer invariant enough. -/
theorem joinAll_mem_congr (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (ks : List (Nat ⊕ Nat))
    (ls : List (List (List (Nat ⊕ Nat))))
    (hall : List.Forall₂ (fun q l => ∀ T, T ∈ ent q ↔ T ∈ l) ks ls)
    (acc acc' : List (List (Nat ⊕ Nat))) (hacc : ∀ T, T ∈ acc ↔ T ∈ acc') (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinAll states ent ks acc ↔ T ∈ Obligation.joinAll states id ls acc' :=
  Proofs.Computability.Pds.Store.joinAll_mem_congr states ent ks ls hall acc acc' hacc T

/-- A layer's denotation transfers to any entry assignment with the same members at the
declared states. -/
theorem layerDen_congr (states : List (Nat ⊕ Nat))
    (f g : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (qs : List (Nat ⊕ Nat))
    (out : List (List (List Bool))) (hfg : ∀ q ∈ qs, ∀ T, T ∈ f q ↔ T ∈ g q)
    (hall : List.Forall₂ (fun q ms => ∀ T, T ∈ f q ↔ ∃ b ∈ ms, T = maskOf states b) qs out) :
    List.Forall₂ (fun q ms => ∀ T, T ∈ g q ↔ ∃ b ∈ ms, T = maskOf states b) qs out :=
  Proofs.Computability.Pds.Store.layerDen_congr states f g qs out hfg hall

/-- **Gather and fold, continuing**: the gather and fold of the previous slices over **any**
denoting layer, arriving at the merge phase with the fold's output on the store stack and the
layer back on the candidate stack. -/
theorem gatherJoin_cont (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB : Nat) (bits : List Bool)
    (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hlen : bits.length = states.length) (heq : w.eq = false) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length (layerSyms stores).length ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] [] [] [] []))
        (wcfg .m1 w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (maskOf states bits)
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.gatherJoin_cont states stores ent NB bits rest w hlenS hok
    hden hlen heq

/-- **One iteration of the per-state loop**, over any denoting layer. -/
theorem entryStep_run (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB : Nat)
    (m : List Bool) (ms ACC : List (List Bool)) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (hm : m.length = states.length)
    (hACC : ∀ a ∈ ACC, ∃ T, a = maskFor states T) (hACCnd : ACC.Nodup) :
    ∃ (j : Nat) (w' : WSt) (out : List (List Bool)),
      j ≤ entryStepBound states.length NB (layerSyms stores).length
            (storeSyms ((m :: ms).map maskToks)).length
            (storeSyms (ACC.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] (storeSyms (ACC.map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms ((m :: ms).map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] []))
        (wcfg .q0 w' (wska [] [] (storeSyms ((insertAllMask ACC out).map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (maskOf states m)
          (Obligation.joinStart states) ↔ ∃ x ∈ out, T = maskOf states x) ∧
      out.Nodup ∧ (∀ x ∈ out, ∃ T, x = maskFor states T) ∧
      out.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.entryStep_run states stores ent NB m ms ACC tl w hlenS hok
    hden hm hACC hACCnd

/-- **One whole entry, halting**: one gather-and-fold per edge mask, each deduplicated into the
accumulator; the layer goes back and the machine halts with the entry on the store stack.
Membership is an equivalence, so the entry's **order is free**. -/
theorem entry_run (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB K : Nat)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (tl : List WSym)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.dmark)
    (masks ACC : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmasks : ∀ m ∈ masks, m.length = states.length) (hK : masks.length ≤ K)
    (hACC : ∀ a ∈ ACC, ∃ T, a = maskFor states T) (hnd : ACC.Nodup)
    (hdenD : ∀ T, T ∈ D ↔ ∃ a ∈ ACC, T = maskOf states a) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ masks.length * entryStepBound states.length NB (layerSyms stores).length
            (K * (states.length + 1)) (2 ^ states.length * (states.length + 1))
          + (2 * (layerSyms stores).length + 5) ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] (storeSyms (ACC.map maskToks)) []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms (masks.map maskToks) ++ WSym.ssep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ tl) [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x) ↔ (T ∈ D ∨ ∃ m ∈ masks,
          T ∈ Obligation.joinAll states ent (maskOf states m)
            (Obligation.joinStart states))) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.entry_run states stores ent NB K hlenS hok hden tl htl masks
    ACC D w hmasks hK hACC hnd hdenD

/-- **A whole layer entry**: `Obligation.layer`'s own summand for a declared state, by
`layer_entry_eq` — the deduplicated union over its outgoing edges of each edge's
gathered-and-folded obligations. -/
theorem layer_entry_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (q : Nat ⊕ Nat) (NB K : Nat) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (htl : ∀ x ∈ tl.head?, x ≠ WSym.dmark)
    (hcan : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets = Saturation.canon states e.targets)
    (hK : (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ entryBound states.length NB (layerSyms stores).length K ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] [] []
          (layerSyms stores ++ WSym.esep
            :: (storeSyms ((edgeMasks states A q γ).map maskToks) ++ WSym.ssep :: tl))
          [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ tl) [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x)
        ↔ ∃ e ∈ Obligation.edgesFrom A q γ,
            T ∈ Obligation.joinAll states ent e.targets (Obligation.joinStart states)) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.layer_entry_machine states A stores ent γ q NB K tl w hlenS
    hok hden htl hcan hK

/-- And against `Obligation.layer` itself, for the layer a table gives. -/
theorem layer_entry_table (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (q : Nat ⊕ Nat) (NB K : Nat)
    (tl : List WSym) (w : WSt) (hq : q ∈ states)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.dmark)
    (hcan : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets = Saturation.canon states e.targets)
    (hcanon : ∀ p, ∀ T ∈ Obligation.tableLookup tab p, T = Saturation.canon states T)
    (hNB : ∀ p, (Obligation.tableLookup tab p).length ≤ NB)
    (hK : (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ entryBound states.length NB (layerSyms (layerStores states tab)).length K ∧
      RunsTo wProgram j
        (wcfg .q0 w (wska [] [] [] []
          (layerSyms (layerStores states tab) ++ WSym.esep
            :: (storeSyms ((edgeMasks states A q γ).map maskToks) ++ WSym.ssep :: tl))
          [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms (layerStores states tab) ++ tl) [] [] [] [] [])) ∧
      (∀ T, (∃ x ∈ res, T = maskOf states x)
        ↔ T ∈ Obligation.tableLookup (Obligation.layer states A tab γ) q) ∧
      res.Nodup ∧ (∀ x ∈ res, ∃ T, x = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.layer_entry_table states A tab γ q NB K tl w hq htl hcan
    hcanon hNB hK

/-! ## A whole one-letter layer, as one machine run

The per-state loop, driven by the machine over every declaration. The frozen previous layer stays
parked on a backup between declarations; the mark after each declaration's masks (`dmark`) is
what hands control back to the driver; and each finished entry is emitted into the layer being
built, which rides at the bottom of the candidate stack **reversed**, so one pass at the end lays
it on the store stack in declaration order.

| phase | labels | what it does |
| --- | --- | --- |
| start | `y0` | park the frozen layer the whole assembly reads |
| look | `d5` | another declaration, or the end of the sequence |
| set up | `d6`, `d7` | mark the layer's end, put it back on top, and run the per-state loop |
| per state | `q0`…`x1` | that declaration's whole entry (one gather and fold per outgoing edge) |
| emit | `d0`…`d4` | park the masks still to read, emit the entry, put the masks back |
| finish | `z0`, `x2`, `x3` | the layer being built becomes the store, the frozen layer goes back |

Nothing is dispatched from Lean: `layer_machine` is a single `RunsTo` from `y0` to the halt. -/

theorem maskSeqSyms_cons (ms : List (List Bool)) (rest : List (List (List Bool))) :
    maskSeqSyms (ms :: rest)
      = storeSyms (ms.map maskToks) ++ WSym.ssep :: WSym.dmark :: maskSeqSyms rest :=
  Proofs.Computability.Pds.Store.maskSeqSyms_cons ms rest

/-- **The driver's loop**, from the look that finds the next declaration: one entry per
remaining declaration, emitted into the layer being built. -/
theorem layer_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NB K SQ : Nat)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (qs : List (Nat ⊕ Nat)) (outrev tl : List WSym) (w : WSt)
    (hcan : ∀ q ∈ qs, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ qs, (Obligation.edgesFrom A q γ).length ≤ K)
    (hSQ : (maskSeqSyms (qs.map (fun q => edgeMasks states A q γ))).length ≤ SQ)
    (hout : ∀ x ∈ outrev, x ≠ WSym.esep) :
    ∃ (j : Nat) (w' : WSt) (res : List (List (List Bool))),
      j ≤ qs.length * layerStepBound states.length NB (layerSyms stores).length SQ K
          + (outrev.length + qs.length * (2 ^ states.length * (states.length + 1) + 1)
            + 2) ∧
      RunsTo wProgram j
        (wcfg .d5 w (wska [] [] [] (layerSyms stores).reverse
          (maskSeqSyms (qs.map (fun q => edgeMasks states A q γ)) ++ WSym.esep
            :: (outrev ++ WSym.esep :: tl)) [] [] [] [] []))
        (wcfg .x2d w' (wska [] [] (outrev.reverse ++ layerSyms res)
          (layerSyms stores).reverse tl [] [] [] [] [])) ∧
      List.Forall₂ (fun q ms => ∀ T, (∃ b ∈ ms, T = maskOf states b)
          ↔ ∃ e ∈ Obligation.edgesFrom A q γ,
              T ∈ Obligation.joinAll states ent e.targets (Obligation.joinStart states))
        qs res ∧
      (∀ ms ∈ res, ms.Nodup ∧ (∀ b ∈ ms, ∃ T, b = maskFor states T)
        ∧ ms.length ≤ 2 ^ states.length) :=
  Proofs.Computability.Pds.Store.layer_run states A stores ent γ NB K SQ hlenS hok hden qs
    outrev tl w hcan hK hSQ hout

/-- **The whole layer.** One serialized entry per declaration — **including empty slots** — in
declaration order, in the same representation the run reads: the output satisfies the very
`LayerDen`/`LayerOK` invariants the input does, with `2 ^ states.length` as its bound, so
another application can read it with no sorting and no re-encoding. The frozen previous layer is
returned untouched. -/
theorem layer_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NB K SQ : Nat) (tl : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)
    (hSQ : (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))).length ≤ SQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ layerBound states.length NB (layerSyms stores).length SQ K states.length ∧
      RunsTo wProgram j
        (wcfg .y0 w (wska [] [] [] []
          (layerSyms stores ++ WSym.esep
            :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
              ++ WSym.esep :: WSym.esep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) [] (layerSyms stores ++ tl) [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.layer_machine states A stores ent γ NB K SQ tl w hlenS hok
    hden hcan hK hSQ htl

/-- **And against `Obligation.layer`.** Every position's entry has exactly the members that
layer's table gives that declaration — pointwise, in any order — which is both the statement
and, as `LayerDen`, the input invariant of the next letter's run. -/
theorem layer_table (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat) (NB K SQ : Nat) (tl : List WSym) (w : WSt)
    (hcanon : ∀ p, ∀ T ∈ Obligation.tableLookup tab p, T = Saturation.canon states T)
    (hNB : ∀ p, (Obligation.tableLookup tab p).length ≤ NB)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)
    (hSQ : (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))).length ≤ SQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ layerBound states.length NB (layerSyms (layerStores states tab)).length SQ K
            states.length ∧
      RunsTo wProgram j
        (wcfg .y0 w (wska [] [] [] []
          (layerSyms (layerStores states tab) ++ WSym.esep
            :: (maskSeqSyms (states.map (fun q => edgeMasks states A q γ))
              ++ WSym.esep :: WSym.esep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (layerSyms (layerStores states tab) ++ tl) [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.layer states A tab γ)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.layer_table states A tab γ NB K SQ tl w hcanon hNB hcan hK
    hSQ htl

theorem entryStepBound_mono {W NB SL SM SM' SA SA' : Nat} (hM : SM ≤ SM') (hA : SA ≤ SA') :
    entryStepBound W NB SL SM SA ≤ entryStepBound W NB SL SM' SA' :=
  Proofs.Computability.Pds.Store.entryStepBound_mono hM hA

/-! ## From an encoded edge's obligation tail to a mask

The layer runs above read **masks**, and until now they were supplied. This is the converter
that writes one, on the machine, from the data a round actually holds: the declaration list and
an edge's obligation tail, both in `Encode`'s token encoding.

| phase | labels | what it does |
| --- | --- | --- |
| split | `s0`–`s2` | drop the tail's unary count, write a record separator after every terminator, and lay the records down as the store a lookup reads |
| write | `c0`–`c8` | one bit per declaration: the declaration goes on the key, the store's own append-if-absent answers, the bit is written, and an absent declaration's appended record is taken straight back off |

The lookup's exit reads a mark (`bmark`) and comes back to the bit writer instead of entering
the candidate loop, so **the lookup itself is reused**, not re-implemented. Tagged indexes are
distinct records (`encState_injective`), and duplicate declarations are read one position at a
time, so they get equal bits.

```
splitBound NT ST        = NT + 2*ST + 4
bitBound ST KQ NT       = insertBound (ST + KQ + 1) KQ (NT + 1) + 4*KQ + 10
maskBound W ST KQ NT    = W * bitBound ST KQ NT + (W + 4)
tailMaskBound W NT ST KQ = splitBound NT ST + maskBound W ST KQ NT
```

Polynomial in the encoded sizes: the target count `NT`, the split store's symbol count `ST`, the
longest declaration encoding `KQ` and the declaration count `W`. Under this topic's store cap —
a canonical store holds at most `2 ^ W` records — one mask therefore costs a single exponential
in the declaration count, since `ST` and `NT` are bounded by the stored edge's own size. -/

/-- The declarations, and an edge's targets, as the store of records a lookup reads. -/
theorem stateStore_cons (x : Nat ⊕ Nat) (xs : List (Nat ⊕ Nat)) :
    stateStore (x :: xs) = (encState x).map WSym.tok ++ WSym.sep :: stateStore xs :=
  Proofs.Computability.Pds.Store.stateStore_cons x xs

theorem stateStore_length (xs : List (Nat ⊕ Nat)) :
    (stateStore xs).length = (xs.flatMap encState).length + xs.length :=
  Proofs.Computability.Pds.Store.stateStore_length xs

/-- **What the splitting pass writes**, on an encoded state list: exactly that store. -/
theorem splitToks_states (xs : List (Nat ⊕ Nat)) :
    splitToks (xs.flatMap encState) = stateStore xs :=
  Proofs.Computability.Pds.Store.splitToks_states xs

/-- **Tagged indexes are different records.** A control location and an auxiliary state with the
same index never answer each other's lookups. -/
theorem encState_injective : Function.Injective encState :=
  Proofs.Computability.Pds.Store.encState_injective

theorem mem_stateStore (q : Nat ⊕ Nat) (targets : List (Nat ⊕ Nat)) :
    (encState q ∈ targets.map encState) ↔ q ∈ targets :=
  Proofs.Computability.Pds.Store.mem_stateStore q targets

/-- **One declaration's bit**: the store machine's own append-if-absent answers, and the target
store comes back exactly — an absent declaration's appended record is taken straight off. -/
theorem bit_run (targets : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat))
    (tl cb : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ insertBound ((stateStore targets).length + (encState q).length + 1)
            (encState q).length (targets.length + 1) + 4 * (encState q).length + 10 ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore targets) []
          (stateStore (q :: qs) ++ WSym.ssep :: tl) cb [] [] [] []))
        (wcfg .c0 w' (wska [] [] (stateStore targets) []
          (stateStore qs ++ WSym.ssep :: tl)
          (bitSym (decide (q ∈ targets)) :: cb) [] [] [] [])) :=
  Proofs.Computability.Pds.Store.bit_run targets q qs tl cb w

/-- **The mask, written**: one bit per declaration, in declaration order, then the record laid
down — with the target store restored exactly. -/
theorem mask_run (states targets : List (Nat ⊕ Nat)) (KQ : Nat) (tl : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.tmark ∧ x ≠ WSym.nmark ∧ x ≠ WSym.jmark
      ∧ x ≠ WSym.amark ∧ x ≠ WSym.ymark ∧ x ≠ WSym.zmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore targets).length KQ targets.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore targets) []
          (stateStore states ++ WSym.ssep :: tl) [] [] [] [] []))
        (whlt w' (wska [] [] (stateStore targets) [] tl []
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) :=
  Proofs.Computability.Pds.Store.mask_run states targets KQ tl w hKQ htl

/-- **From an edge's obligation tail to its mask, as one machine run.** The tail is exactly what
`Encode.encEdge` puts after the head the generation scan matches (`Thms.edgeHead_prefix` **is**
`Obligation.edgesFrom`), and what comes out is exactly `maskFor states targets` — the element
`edgeMasks` holds for that edge, written by the machine rather than supplied. -/
theorem tailMask_machine (states targets : List (Nat ⊕ Nat)) (KQ : Nat) (tl : List WSym)
    (w : WSt) (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.tmark ∧ x ≠ WSym.nmark ∧ x ≠ WSym.jmark
      ∧ x ≠ WSym.amark ∧ x ≠ WSym.ymark ∧ x ≠ WSym.zmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tailMaskBound states.length targets.length (stateStore targets).length KQ ∧
      RunsTo wProgram j
        (wcfg .s0 w (wska [] [] [] [] (stateStore states ++ WSym.ssep :: tl) [] [] []
          (tailSyms targets ++ [WSym.sep]) []))
        (whlt w' (wska [] [] (stateStore targets) [] tl []
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) :=
  Proofs.Computability.Pds.Store.tailMask_machine states targets KQ tl w hKQ htl

/-! ## One declaration's slot of edge masks, from the frozen store

The converter above writes **one** mask. This drives it over the frozen edge store: the
generation scan matches the complete head `edgeHead q γ` — which **is** `Obligation.edgesFrom`
(`edgeHead_prefix`) — and leaves the matching records' obligation tails; the slot builder then
converts them one at a time and files the masks into one serialized slot.

**No precomputed masks.** The run's input is the encoded edge store, the declaration records and
the head to match; its output is `storeSyms ((edgeMasks states A q γ).map maskToks)` — the exact
symbols a layer entry run reads for that declaration. Nothing is dispatched from Lean: it is a
single `RunsTo` from the generation scan's entry to the halt.

| phase | labels | what it does |
| --- | --- | --- |
| match | `gcmp`…`gfstr` | the generation scan of the round, with **no new head**, so each match contributes its tail |
| frame | `u0`–`u9` | the key dropped, the frozen table and the matched tails laid in a protected frame on the candidate stack, the declaration records back on top, an empty slot marked |
| convert | `t0`–`t8`, `s0`–`c8` | per tail: the declaration records **duplicated** (the conversion consumes a copy, the frame keeps the original), the tail handed to the splitter, the mask written |
| file | `t9`–`t12` | the splitter's store dropped, the mask filed into the slot |
| close | `e0`–`e6` | the slot becomes the store, the declarations go back above the frozen table |

The unconsumed tails, the frozen table and the slot all ride in the frame **across** each
conversion, because the lookup the writer reuses frames every other stack.

```
slotStepBound W NT ST SM SS KQ = tailMaskBound W NT SS KQ + 3*SM + 2*ST + 2*(W+2) + SS + 14
slotBound W NT ST SM SS KQ WG N SL STL M K
  = genBound WG K 0 N + 1 + (K + 2*SM + 2*SL + 2*STL + 10)
    + M * slotStepBound W NT ST SM SS KQ + (3*SM + 2*(M*(W+2)) + 9)
```

`genBound WG K 0 N` charges the **whole** table — the records the scan passes over as well as
the ones it matches — and the rest is linear in the serialized frame per matching tail. Under
this topic's store cap the slot is single exponential in the declaration count, and the table is
scanned **once**. -/

/-- **What the generation scan selects with no new head**: the obligation tail of every edge out
of `q` reading `γ`, in `Obligation.edgesFrom`'s own order. -/
theorem genRecs_tails (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat) (γ : Nat) :
    genRecs (edgeHead q γ) [] (A.edges.map encEdge)
      = (Obligation.edgesFrom A q γ).map (fun e => encListWith encState e.targets) :=
  Proofs.Computability.Pds.Store.genRecs_tails A q γ

/-- The declaration records, duplicated in one pass: one copy for the frame, one for the mask
writer to consume. -/
theorem scanStore2_run {src d1 d2 : WStk} {self cont : WLbl}
    (hL : wProgram self = scanStore2 src d1 d2 self cont) (hne1 : src ≠ d1) (hne2 : src ≠ d2)
    (hne3 : d1 ≠ d2) (xs : List WSym) (hxs : ∀ x ∈ xs, x ≠ WSym.ssep) (rest : List WSym)
    (w : WSt) (s : WStk → List WSym) (hs : s src = xs ++ WSym.ssep :: rest) :
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update (Function.update s src rest) d1
        (xs.reverse ++ s d1)) d2 (xs.reverse ++ s d2))) :=
  Proofs.Computability.Pds.Store.scanStore2_run hL hne1 hne2 hne3 xs hxs rest w s hs

/-- **One tail, converted and filed**: the declaration records duplicated, the tail handed to
the splitter, the mask written and filed into the slot — the frame ready for the next tail. -/
theorem slotStep_run (states tgt : List (Nat ⊕ Nat)) (KQ : Nat) (ts : List (List Tok))
    (accSyms frame : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotStepBound states.length tgt.length (encListWith encState tgt).length
            (stateStore states).length (stateStore tgt).length KQ ∧
      RunsTo wProgram j
        (wcfg .t0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep
            :: (storeSyms (encListWith encState tgt :: ts) ++ WSym.dmark :: frame))
          (WSym.esep :: accSyms) [] [] [] []))
        (wcfg .t0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame))
          (WSym.esep :: (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms)) [] []
          [] [])) :=
  Proofs.Computability.Pds.Store.slotStep_run states tgt KQ ts accSyms frame w hKQ

/-- **The loop**: one conversion per matching tail, the masks filed newest-first, and the slot
made the store when the tails are spent. Whatever sits below the accumulator — the driver's exit
mark, if there is one — is left where it is: the pass that empties the accumulator stops at the
mark and puts it back. -/
theorem slot_loop (states : List (Nat ⊕ Nat)) (KQ NT ST SS : Nat) (ctl : List WSym)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hctl : ∀ x ∈ ctl.head?, x = WSym.smark)
    (tgts : List (List (Nat ⊕ Nat))) (accSyms frame : List WSym) (w : WSt)
    (hsz : ∀ T ∈ tgts, T.length ≤ NT ∧ (encListWith encState T).length ≤ ST
      ∧ (stateStore T).length ≤ SS)
    (hacc : ∀ x ∈ accSyms, x ≠ WSym.smark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tgts.length * slotStepBound states.length NT ST (stateStore states).length SS KQ
          + (3 * (stateStore states).length
            + 2 * (accSyms.length + tgts.length * (states.length + 2)) + 8) ∧
      RunsTo wProgram j
        (wcfg .t0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep
            :: (storeSyms (tgts.map (fun T => encListWith encState T))
              ++ WSym.dmark :: frame)) (WSym.esep :: (accSyms ++ ctl)) [] [] [] []))
        (wcfg .e6 w' (wska [] []
          (storeSyms ((tgts.reverse.map (maskFor states)).map maskToks) ++ accSyms) []
          (stateStore states ++ WSym.ssep :: frame) ctl [] [] [] [])) :=
  Proofs.Computability.Pds.Store.slot_loop states KQ NT ST SS ctl hKQ hctl tgts accSyms frame
    w hsz hacc

/-- **One declaration's slot, as one machine run over the frozen store.** The slot the machine
halts with is exactly the symbols a layer entry run reads for that declaration — produced from
the encoded store, the declaration records and the head, with **no mask supplied** — and the
frozen store and the declaration records come back, framed on the candidate stack. -/
theorem slot_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q : Nat ⊕ Nat) (γ : Nat) (W KQ NT ST SS : Nat) (tl : List WSym)
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart (wska (keySyms (edgeHead q γ)) [] (edgeStore A.edges) []
          (WSym.gmark :: (stateStore states ++ WSym.ssep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ tl)) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.slot_machine states A q γ W KQ NT ST SS tl hK hW hKQ hsz

/-- **The same run, as a continuation.** With the driver's mark below the accumulator the exit
hands control to the per-declaration driver instead of halting — and the mark survives, because
the pass that empties the accumulator is a `scanUntil` that stops at it and puts it back. The
bound covers the run **and** its exit transition. -/
theorem slot_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q : Nat ⊕ Nat) (γ : Nat) (W KQ NT ST SS : Nat) (tl ctl : List WSym)
    (hctl : ∀ x ∈ ctl.head?, x = WSym.smark)
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j + 1 ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart (wska (keySyms (edgeHead q γ)) [] (edgeStore A.edges) []
          (WSym.gmark :: (stateStore states ++ WSym.ssep :: tl)) ctl [] [] [] []))
        (wcfg .e6 w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ tl)) ctl [] [] [] [])) :=
  Proofs.Computability.Pds.Store.slot_cont states A q γ W KQ NT ST SS tl ctl hctl hK hW hKQ hsz

/-! ## The whole one-letter mask sequence, driven over the declaration records

The last Lean-built input goes. The driver is handed the frozen encoded edge store, the
declaration records twice — the copy it hands back and the copy its loop reads — and the encoded
letter. Each turn of the loop takes the **next declaration record** off the frame, builds that
declaration's head at runtime from the record and a copy of the letter (which is exactly
`edgeHead`, so #7555's matching semantics apply unchanged), runs the slot builder with the
driver's own exit mark, and files the slot the run comes back with. Nothing is dispatched from
Lean: not the heads, not the masks, not the loop.

The frame on the candidate stack carries, in this order below the declaration records the slot
run frames: the frozen table, the records still to come, the letter, and the sequence being
accumulated newest-first — so the last pass lays it down in **declaration order**. -/

/-- **A pass down to a mark**: `xfer` that stops at the mark and pushes it back, so a mark at the
bottom of a stack survives the pass that empties the rest of it. This is what carries a
continuation across a run that drains the stack it rides on. -/
theorem scanUntil_run {m : WSym} {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = scanUntil m src dst self cont) (hne : src ≠ dst)
    (xs ys : List WSym) (w : WSt) (s : WStk → List WSym) (hs : s src = xs ++ ys)
    (hx : ∀ x ∈ xs, x ≠ m) (hy : ∀ y ∈ ys.head?, y = m) :
    RunsTo wProgram (xs.length + 1) (wcfg self w s)
      (wcfg cont { w with sym := ys.head? }
        (Function.update (Function.update s src ys) dst (xs.reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.scanUntil_run hL hne xs ys w s hs hx hy

/-- **One declaration, from the driver's look to the driver's look.** The frame is dismantled a
part at a time, the slot the last run produced is filed into the accumulator — with its store
mark and the driver's — this declaration's head is assembled, and the slot builder is run; its
exit comes back to the driver with the new slot on the store stack and the records still to come
where the next look reads them. -/
theorem seqIter_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (W KQ NT ST SS : Nat) (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat))
    (acc accOut sl om tail : List WSym) (w : WSt)
    (hom : (om = [] ∧ sl = [] ∧ accOut = acc)
      ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)))
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length
          + (2 * (stateStore states).length + 2 * (edgeStore A.edges).length
            + 2 * (stateStore qs).length + 3 * (encNat γ).length + 2 * (encState q).length
            + sl.length + 19) ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] sl []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore (q :: qs) ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: tail))))) [] om
          [] [] []))
        (wcfg .p0 w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore qs ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail))))) []
          [WSym.smark] [] [] [])) :=
  Proofs.Computability.Pds.Store.seqIter_run states A γ W KQ NT ST SS q qs acc accOut sl om
    tail w hom hK hW hKQ hsz

/-- **The whole sequence, as one machine run.** One slot per declaration, in declaration order,
including the **empty slots** of declarations with no outgoing edge — which is how a declaration
that leads nowhere is told from one that leads to the empty obligation set. The frozen store and
the declaration records come back, framed on the candidate stack, so the next letter can be run
on them.

The output is **exactly** the sequence a layer run reads: `maskSeqSyms` of every declaration's
`edgeMasks`, the expression `layer_machine`'s input is stated in. No mask is supplied: every mask
in it is written by the converter from a record of the store the machine was handed.

This is the **halting** exit: the look the finished sequence is read at finds nothing below it
in the frame. With the producer's exit mark there instead, the same look hands the sequence to
the layer run in this machine — `letter_machine` below. -/
theorem maskSeq_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hrest : ∀ x ∈ rest.head?, x ≠ WSym.lmark ∧ x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ seqBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep :: rest)))) [] []
          [] [] []))
        (whlt w' (wska [] [] (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.maskSeq_machine states A γ NT ST SS KQ WG STL ME SLM SQ rest
    w hW hKQ hq hSQ hrest

/-! ### The charge

Polynomial in the serialized inputs: one slot run per declaration — charged at the largest head
and the most matching tails any declaration has — the driver's own passes over the frame, and the
finish. Nothing in the bound enumerates anything the machine was not handed; under the store cap
the slot count is single-exponential in the declaration count, which is where the only
exponential in this file comes from, and no reachability or complexity-class claim is made. -/

theorem seqBound_def (W NT ST SM SS KQ WG N SL STL M LT SLM SQ : Nat) :
    seqBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ
      = W * seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM
        + seqFinishBound SM SL LT SLM SQ + seqHaltBound SM SL := rfl

/-! ## A whole letter, end to end, in one machine

The producer's true finish is **routed into the layer run**, in the same `FinTM2`. The look the
finished sequence is read at (`.rx`) reads the frame: with the producer's exit mark below the
frozen previous layer, the sequence is handed over instead of halting.

The handoff is `2 * SP + 2 * SQ + SL + SM + 11` transitions of this machine, counted in the
bound — the previous layer taken off the frame, the table and the declaration records put below
the marks the layer run reads, the sequence moved across in **two** passes (which is what
preserves its order), and the previous layer laid back on top. Nothing is moved from outside.

What goes in: the declaration records (twice — the copy handed back and the copy the loop reads),
the encoded letter, the frozen encoded edge store, and the previous serialized layer. **No edge
masks.** What comes out: the next layer, serialized in the same representation, with `LayerOK`
and `LayerDen` re-established, and the frozen edge store and the declaration records back in the
frame. The pending word rides in `rest`, which no label of either run reads — that is the input
convention a word driver, or the eventual query reader, is to use.

The per-letter semantics and the canonical caps are the layer run's own (`layer_machine`,
`layer_table`), reused rather than reproved. -/

/-- **The handoff**, on its own: the exact transfer, and the exact configuration it ends in,
which is `layer_machine`'s entry. The **delimiter** it leaves below the spent layer is what the
layer run's own look reads: the plain sequence mark halts there, and the word driver's mark —
parked by the producer's look when the frame carried it — runs the next letter. -/
theorem handoffPass_run (sms tbl prev rest seq np : List WSym) (delim : WSym) (w : WSt)
    (hprev : ∀ x ∈ prev, x ≠ WSym.esep)
    (hnp : (np = [] ∧ delim = WSym.esep) ∨ (np = [WSym.wmark] ∧ delim = WSym.wmark)) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * prev.length + 2 * seq.length + tbl.length + sms.length + 10 ∧
      RunsTo wProgram j
        (wcfg .v0 w (wska [] tbl.reverse seq sms.reverse
          (prev ++ WSym.esep :: rest) [] [] [] np []))
        (wcfg .y0 w' (wska [] [] [] []
          (prev ++ WSym.esep :: (seq ++ WSym.esep :: WSym.esep :: delim
            :: (sms ++ WSym.ssep :: (tbl ++ rest)))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.handoffPass_run sms tbl prev rest seq np delim w hprev hnp

/-- **One letter, end to end.** From the declaration records, the encoded letter, the frozen edge
store and the previous serialized layer — with no supplied edge masks — to the next layer, in one
`RunsTo`, with the frozen edge data reusable in the frame it comes back in. -/
theorem letter_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NT ST SS KQ WG STL ME SLM SQ NB K : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ letterBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ (layerSyms stores).length NB K ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
                :: WSym.lmark :: (layerSyms stores ++ WSym.esep :: rest))))) [] []
          [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (layerSyms stores ++ WSym.esep
            :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.letter_machine states A stores ent γ NT ST SS KQ WG STL ME
    SLM SQ NB K rest w hW hKQ hq hSQ hlenS hok hden hcan hK

/-- **And against `Obligation.layer` itself.** Every declaration's entry in the layer the machine
leaves has exactly the members `Obligation.layer states A tab γ` gives it, pointwise — which is
`LayerDen`, the input invariant of the next letter's run, so the output needs no sorting and no
re-encoding to be fed back in. -/
theorem letter_table (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ NB K : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hcanon : ∀ p, ∀ T ∈ Obligation.tableLookup tab p, T = Saturation.canon states T)
    (hNB : ∀ p, (Obligation.tableLookup tab p).length ≤ NB)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ letterBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ (layerSyms (layerStores states tab)).length NB K ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
                :: WSym.lmark
                  :: (layerSyms (layerStores states tab) ++ WSym.esep :: rest))))) [] []
          [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (layerSyms (layerStores states tab) ++ WSym.esep
            :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.layer states A tab γ)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.letter_table states A tab γ NT ST SS KQ WG STL ME SLM SQ NB K
    rest w hW hKQ hq hSQ hcanon hNB hcan hK

/-- **The charge, split.** The producer, the handoff and the layer run, each counted. The only
exponential is the one the canonical cap already carries inside `layerBound`. -/
theorem letterBound_def (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K : Nat) :
    letterBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K
      = W * seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM
        + seqFinishBound SM SL LT SLM SQ + seqHandoffBound SM SL SP SQ
        + layerBound W NB SP SQ K W := rfl

/-! ## The replacement word, as one machine run

The word driver closes the circle. One letter run per letter of a **framed encoded word**: the
layer the letter run computed becomes the next run's previous layer, the spent one is discarded
— so the machine holds one layer at a time, not one per letter — the declaration records the
letter run consumes are duplicated from the copy it hands back, the next letter is taken off the
word, and the frozen edge store and the outer frame are carried through and handed back.

The loop point is the driver's own first label, and the letter run reaches it through two
**true continuations**: the producer's look hands the sequence to the layer run, and the layer
run's own look hands the layer to the word driver. Nothing is dispatched from Lean, and no
intermediate layer is precomputed or moved from outside.

`Obligation.leadTable` reads the word right to left — `leadTable (γ :: w) = layer (leadTable w) γ`
— and the machine consumes the framed word front to back, so the framed word is the replacement
word **last letter first**. That is the dynamic program's own reading order, and the convention a
query reader hands a suffix over in. Turning a canonically encoded word around on the frame is a
record-wise double pass (`moveRec` to a scratch stack, then `xfer` back, per record): it is
**not** built here, and `letterStore` names the convention it would produce. -/

/-- **A letter as a continuation**: the same letter run, with the word driver's mark in the
frame, ending at the driver's own first label with the new layer on the store stack and the spent
one parked. -/
theorem letter_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NT ST SS KQ WG STL ME SLM SQ NB K : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ letterBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ (layerSyms stores).length NB K ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
                :: WSym.wmark :: (layerSyms stores ++ WSym.esep :: rest))))) [] []
          [] [] []))
        (wcfg .g0 w' (wska [] [] (layerSyms out) (layerSyms stores).reverse
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.letter_cont states A stores ent γ NT ST SS KQ WG STL ME SLM
    SQ NB K rest w hW hKQ hq hSQ hlenS hok hden hcan hK

/-- **One letter of the word**: the frame rebuilt for the next letter run — the spent layer
discarded, the declaration records duplicated, the layer in hand moved into the frame in **two**
passes so its order survives, the next letter taken off the word and the letters still to come
put back. -/
theorem wordStep_run (sms tbl prev sp wrest outer : List WSym) (γ : Nat) (w : WSt)
    (hsms : ∀ x ∈ sms, x ≠ WSym.ssep) (htbl : ∀ x ∈ tbl, x ≠ WSym.esep)
    (hwrest : ∀ x ∈ wrest, x ≠ WSym.ssep) :
    ∃ (w' : WSt),
      RunsTo wProgram
        (sp.length + 3 * sms.length + 2 * tbl.length + 2 * (encNat γ).length
          + 2 * wrest.length + 2 * prev.length + 18)
        (wcfg .g0 w (wska [] [] prev sp
          (sms ++ WSym.ssep :: (tbl ++ WSym.esep
            :: (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer))) [] [] [] [] []))
        (wcfg .p0 w' (wska [] [] [] []
          (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: (sms ++ WSym.ssep
            :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep :: WSym.wmark
              :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)))))) [] []
          [] [] [])) :=
  Proofs.Computability.Pds.Store.wordStep_run sms tbl prev sp wrest outer γ w hsms htbl hwrest

/-- **The dynamic program's order.** Consuming the letters in frame order applies the layers in
that order, which is `leadTable` of the **reversed** list. -/
theorem leadTable_foldl (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (cs : List Nat) :
    Obligation.leadTable states A cs.reverse
      = cs.foldl (fun t γ => Obligation.layer states A t γ) (Obligation.baseTable states) :=
  Proofs.Computability.Pds.Store.leadTable_foldl states A cs

/-- **The whole word, as one machine run, base-parametric.** From the declaration records, the
frozen encoded edge store, a given serialized base layer and the framed encoded word — with no
edge masks and no precomputed intermediate layer — to the layer the whole consumed list leads
to, with the frozen edge store and the outer frame handed back. -/
theorem word_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (cs : List Nat)
    (stores : List (List (List Bool))) (tab : Obligation.Table (Nat ⊕ Nat))
    (outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup tab))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore cs).length ≤ SW)
    (hcs : ∀ γ ∈ cs, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ wordBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW cs.length ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore cs ++ WSym.ssep :: outer))) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup
        (cs.foldl (fun t γ => Obligation.layer states A t γ) tab)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.word_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW
    cs stores tab outer w houter hW hKQ hlenS hok hndS hden hSPs hSPcap hSW hcs

/-- **And against `Obligation.leadTable`.** With the word framed last letter first and a base
layer that denotes `Obligation.baseTable`, every declaration's entry in the layer the machine
halts with has exactly the obligation sets the dynamic program gives that declaration for the
whole word — pointwise, in any order, which is `LayerDen`, with the canonical cap and
duplicate-freedom re-established. -/
theorem word_leadTable (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (stores : List (List (List Bool))) (outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup (Obligation.baseTable states)))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ wordBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW word.length ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore word.reverse ++ WSym.ssep :: outer))) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.leadTable states A word)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.word_leadTable states A NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW word stores outer w houter hW hKQ hlenS hok hndS hden hSPs hSPcap hSW hcs

/-- **The charge, split.** One letter run per letter, each charged at the widest serialized layer
and the longest encoded letter the word has, plus the per-letter frame rebuild; then the finish.
The only exponential is the one the canonical store cap already carries inside `layerBound`. -/
theorem wordBound_def (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN : Nat) :
    wordBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN
      = LEN * wordStepBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW
        + wordFinishBound SM SL SP := rfl

/-! ## The base layer, built on the machine

The dynamic program's starting table is `Obligation.baseTable`: reading nothing, a declared state
leads to itself. As a layer of masks, declaration `q`'s entry is the single mask with **every**
position holding that same tagged state set — so a declaration list that repeats a state has all
of its positions set, not just the one being read, and the auxiliary state of an index is kept
apart from the control state of the same index.

The builder writes it from the declaration records alone, with the **same mask writer** the edge
masks use: the writer's return is parameterized by the mark the frame carries, so the base builder
puts its own mark there and the writer comes back to the base builder's filing. Nothing of the
slot builder is duplicated, and no mask is supplied.

The run ends at the word driver's own first label, so base formation and the word driver compose
with no transport between them. -/

/-- One store per declaration. -/
theorem baseStores_length (states : List (Nat ⊕ Nat)) :
    (baseStores states).length = states.length :=
  Proofs.Computability.Pds.Store.baseStores_length states

/-- Each a single canonical mask, well inside the canonical cap. -/
theorem baseStores_ok (states : List (Nat ⊕ Nat)) :
    LayerOK states (baseStores states) (2 ^ states.length) :=
  Proofs.Computability.Pds.Store.baseStores_ok states

theorem baseStores_nodup (states : List (Nat ⊕ Nat)) :
    ∀ ms ∈ baseStores states, ms.Nodup :=
  Proofs.Computability.Pds.Store.baseStores_nodup states

/-- **And it denotes `Obligation.baseTable`**, at every declaration — which is the word driver's
input invariant, so the built layer is a legal base for it with no sorting and no re-encoding. -/
theorem baseStores_den (states : List (Nat ⊕ Nat)) :
    LayerDen states (baseStores states)
      (Obligation.tableLookup (Obligation.baseTable states)) :=
  Proofs.Computability.Pds.Store.baseStores_den states

/-- **The serialized size**: `W + 2` symbols a declaration — one record of one `W`-bit mask, its
terminator and the store's mark. -/
theorem baseStores_size (states : List (Nat ⊕ Nat)) :
    (layerSyms (baseStores states)).length = states.length * (states.length + 2) :=
  Proofs.Computability.Pds.Store.baseStores_size states

/-- **One declaration's mask.** The records are duplicated — the writer consumes a copy — the next
declaration is read and laid down as a one-element obligation set where the writer reads a tail,
and the mask it writes becomes one whole store of the layer being built. -/
theorem baseStep_run (states : List (Nat ⊕ Nat)) (KQ : Nat) (q : Nat ⊕ Nat)
    (qs : List (Nat ⊕ Nat)) (acc rest : List WSym) (w : WSt)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) (hq : (encState q).length ≤ KQ)
    (hqs : (stateStore qs).length ≤ (stateStore states).length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ baseStepBound states.length (stateStore states).length KQ ∧
      RunsTo wProgram j
        (wcfg .b0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore (q :: qs) ++ WSym.ssep :: rest))
          acc [] [] [] []))
        (wcfg .b0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest))
          ((layerSyms [[maskFor states [q]]]).reverse ++ acc) [] [] [] [])) :=
  Proofs.Computability.Pds.Store.baseStep_run states KQ q qs acc rest w hKQ hq hqs

/-- **The whole base layer, as one machine run.** From the declaration records alone — twice: the
copy every mask is written against and the copy the loop reads — to the serialized base layer on
the store stack, with the records handed back. Quadratic in the serialized declarations: one
lookup per declaration per declaration, and nothing else. -/
theorem base_machine (states : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ baseBound states.length (stateStore states).length KQ ∧
      RunsTo wProgram j
        (wcfg .b0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep :: rest))
          [] [] [] [] []))
        (wcfg .g0 w' (wska [] [] (layerSyms (baseStores states)) []
          (stateStore states ++ WSym.ssep :: rest) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.base_machine states KQ rest w hKQ

/-- **The charge.** One writer run per declaration — each a lookup per declaration — the frame
taken apart and put back, and the symbols the mask adds to the layer; then the records handed back
and the layer laid down. -/
theorem baseBound_def (W SM KQ : Nat) :
    baseBound W SM KQ = W * (baseStepBound W SM KQ + (W + 2)) + (3 * SM + 6) := rfl

/-! ## Startup and the word, in one run -/

/-- **The whole startup-to-answer run, base-parametric.** The declaration records (twice), the
frozen encoded edge store and the framed word go in; **no base layer and no edge masks are
supplied**; the layer the consumed list leads to comes out, with the frozen edge store and the
outer frame handed back. -/
theorem baseWord_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (cs : List Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (outer : List WSym) (w : WSt)
    (hbase : Obligation.baseTable states = tab)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore cs).length ≤ SW)
    (hcs : ∀ γ ∈ cs, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ baseBound states.length (stateStore states).length KQ
          + wordBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW cs.length ∧
      RunsTo wProgram j
        (wcfg .b0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep :: (letterStore cs ++ WSym.ssep :: outer))))
          [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup
        (cs.foldl (fun t γ => Obligation.layer states A t γ) tab)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.baseWord_machine states A NT ST SS KQ WG STL ME SLM SQ K LT
    SP SW cs tab outer w hbase houter hW hKQ hSPcap hSW hcs

/-- **And against `Obligation.leadTable`.** From the declaration records, the frozen encoded edge
store and the framed word to the layer the dynamic program gives that word, at every
declaration — with nothing but encoded data in the input. -/
theorem baseWord_leadTable (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ baseBound states.length (stateStore states).length KQ
          + wordBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW word.length ∧
      RunsTo wProgram j
        (wcfg .b0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (letterStore word.reverse ++ WSym.ssep :: outer)))) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.leadTable states A word)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.baseWord_leadTable states A NT ST SS KQ WG STL ME SLM SQ K LT
    SP SW word outer w houter hW hKQ hSPcap hSW hcs

/-! ## The canonical word, turned around on the machine

`Encode` writes a replacement word as `encListWith encNat`: a unary count, then one
self-delimiting unary letter after another (`wordSyms`). The dynamic program reads the word right
to left and the word driver consumes its frame front to back, so the startup has to turn the
**letters** around while keeping **each letter's own token order** — a unary letter read backwards
is a different letter.

The pass digs the frame down to the word, **skips the count prefix** (this input is already
validated, so nothing here re-checks it), then per letter moves the letter aside — which reverses
its tokens — and writes it back above the letters already turned around, terminator first, which
restores them. Two order-preserving passes lay the result back on the frame exactly where the base
builder's frame wants it, the frame is rebuilt, and the run continues at the **true `baseWord`
entry**. The trailer below the word is never read.

**The word is framed on its own**, as a region terminated by the store mark: that is the handoff
this offers to a rule reader — an encoded rule's replacement word, sliced out and framed, is
exactly this input. Slicing it out of an encoded rule record is **not** part of this pass. -/

/-- **One letter moved aside**: one transition a token, its terminator included, and the letter's
own token order reversed — which the write-back restores. -/
theorem moveNum_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = moveNum src dst self cont) (hne : src ≠ dst) (n : Nat)
    (rest : List WSym) (w : WSt) (s : WStk → List WSym)
    (hs : s src = (encNat n).map WSym.tok ++ rest) :
    ∃ (w' : WSt), RunsTo wProgram (n + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update s src rest) dst
        (((encNat n).map WSym.tok).reverse ++ s dst))) :=
  Proofs.Computability.Pds.Store.moveNum_run hL hne n rest w s hs

/-- **The letters, turned around**: the accumulator holds the letters already turned around,
newest on top — which is the order `letterStore` of the reversed word reads. -/
theorem wordPrep_loop (LT : Nat) (kb sb ob : List WSym) (ws : List Nat)
    (acc rest : List WSym) (w : WSt) (hLT : ∀ γ ∈ ws, (encNat γ).length ≤ LT) :
    ∃ (j : Nat) (w' : WSt), j ≤ ws.length * (2 * LT + 3) + 1 ∧
      RunsTo wProgram j
        (wcfg .k4 w (wska [] kb [] sb
          ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest) [] [] ob [] acc))
        (wcfg .k8 w' (wska [] kb [] sb (WSym.ssep :: rest) [] [] ob []
          (letterStore ws.reverse ++ acc))) :=
  Proofs.Computability.Pds.Store.wordPrep_loop LT kb sb ob ws acc rest w hLT

/-- **The whole preparation**, ending at the base builder's first label: the canonical word in,
`letterStore word.reverse` in its place, the declaration records and the frozen table put back,
and the trailer untouched. -/
theorem wordPrep_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (word : List Nat) (LT : Nat) (outer : List WSym) (w : WSt)
    (hLT : ∀ γ ∈ word, (encNat γ).length ≤ LT) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ wordPrepBound (stateStore states).length (edgeStore A.edges).length LT
            (letterStore word.reverse).length word.length ∧
      RunsTo wProgram j
        (wcfg .k0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer))))
          [] [] [] [] []))
        (wcfg .b0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (letterStore word.reverse ++ WSym.ssep :: outer)))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.wordPrep_run states A word LT outer w hLT

/-- **The whole startup-to-answer run, from a canonically encoded word.** `Encode`'s own word, the
declaration records (twice) and the frozen encoded edge store go in, with an untouched trailer
below; **no reverse, no base layer and no masks are supplied**; and what the machine halts with
denotes `Obligation.leadTable` at every declaration, with the canonical cap and
duplicate-freedom. -/
theorem canonWord_leadTable (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hLT : ∀ γ ∈ word, (encNat γ).length ≤ LT)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ wordPrepBound (stateStore states).length (edgeStore A.edges).length LT
            (letterStore word.reverse).length word.length
          + (baseBound states.length (stateStore states).length KQ
            + wordBound states.length NT ST (stateStore states).length SS KQ WG
                (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
                (2 ^ states.length) K SW word.length) ∧
      RunsTo wProgram j
        (wcfg .k0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer))))
          [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.leadTable states A word)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.canonWord_leadTable states A NT ST SS KQ WG STL ME SLM SQ K
    LT SP SW word outer w houter hW hKQ hSPcap hSW hLT hcs

/-- **The charge.** The frame dug down to the word and rebuilt, the count skipped, `2 * LT + 3`
transitions a letter — the look that finds another included — and the two order-preserving passes
that lay the turned-around word back down. -/
theorem wordPrepBound_def (SM SL LT SW N : Nat) :
    wordPrepBound SM SL LT SW N = 4 * SM + 2 * SL + N * (2 * LT + 3) + N + 2 * SW + 13 := rfl

/-! ## One rule's step: a replacement word sliced out of a canonical record

A canonical `encRule` record is four unary numbers — the rule's source, the symbol it pops, how
many targets it has and the first target's location — and then that target's replacement word as
`encListWith encNat`. The word carries **no mark** saying where it ends: what says so is its own
unary count. So the slice takes the count as a **counter** and moves one letter per unit of it,
which is why nothing here needs the word framed in advance.

What the slice leaves is the word framed exactly as the word startup reads it, with the rule's
head and **everything after the word** — the rest of its targets and the rest of the rule store —
kept below, where no later pass reads them. The run ends at the word startup's own first label, so
rule slicing, word preparation, base formation and the dynamic program are one run. -/

/-- **One letter per unit of the count**: the counter and the letters run in lockstep. -/
theorem ruleWord_loop (ky sb kb ob pb st : List WSym) (ls : List Nat)
    (acc cnt rest : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt), j ≤ ls.length + ((ls.flatMap encNat).map WSym.tok).length + 1 ∧
      RunsTo wProgram j
        (wcfg .n9 w (wska ky kb st sb ((ls.flatMap encNat).map WSym.tok ++ rest)
          (List.replicate ls.length (WSym.tok Tok.u)) cnt ob acc pb))
        (wcfg .n11 w' (wska ky kb st sb rest []
          (List.replicate ls.length (WSym.tok Tok.u) ++ cnt) ob
          (((ls.flatMap encNat).map WSym.tok).reverse ++ acc) pb)) :=
  Proofs.Computability.Pds.Store.ruleWord_loop ky sb kb ob pb st ls acc cnt rest w

/-- **The slice**, ending at the word startup's first label: the head kept whole and put back
below the word, and the remainder of the record and of the rule store untouched. -/
theorem ruleSlice_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop ntg loc : Nat) (push : List Nat) (tail : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleSliceBound (stateStore states).length (edgeStore A.edges).length
            (ruleHeadSyms source pop ntg loc).length push.length
            ((push.flatMap encNat).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .n0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (ruleHeadSyms source pop ntg loc ++ (wordSyms push ++ tail)))))
          [] [] [] [] []))
        (wcfg .k0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (wordSyms push ++ WSym.ssep
                :: (ruleHeadSyms source pop ntg loc ++ tail))))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.ruleSlice_run states A source pop ntg loc push tail w

/-- **From a raw rule record to the suffix table its first target's word leads to.** The record,
the declaration records and the frozen edge store go in — no externally prepared word, base layer,
masks or intermediate table — and what the machine halts with denotes `Obligation.leadTable` for
that word at every declaration, with the rule's head and the remainder handed back. -/
theorem rule_leadTable (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (source pop ntg loc : Nat)
    (push : List Nat) (tail : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore push.reverse).length ≤ SW)
    (hLT : ∀ γ ∈ push, (encNat γ).length ≤ LT)
    (hcs : ∀ γ ∈ push, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ ruleSliceBound (stateStore states).length (edgeStore A.edges).length
            (ruleHeadSyms source pop ntg loc).length push.length
            ((push.flatMap encNat).map WSym.tok).length
          + (wordPrepBound (stateStore states).length (edgeStore A.edges).length LT
              (letterStore push.reverse).length push.length
            + (baseBound states.length (stateStore states).length KQ
              + wordBound states.length NT ST (stateStore states).length SS KQ WG
                  (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
                  (2 ^ states.length) K SW push.length)) ∧
      RunsTo wProgram j
        (wcfg .n0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (ruleHeadSyms source pop ntg loc ++ (wordSyms push ++ tail)))))
          [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ (ruleHeadSyms source pop ntg loc ++ tail)))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.leadTable states A push)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.rule_leadTable states A NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW source pop ntg loc push tail w hW hKQ hSPcap hSW hLT hcs

/-- **The slice's charge.** The frame dug down to the record and rebuilt, the head moved aside and
back, one letter per unit of the count, and the word framed again. -/
theorem ruleSliceBound_def (SM SL HD N LS : Nat) :
    ruleSliceBound SM SL HD N LS = 4 * SM + 2 * SL + 2 * HD + 2 * LS + 3 * N + 18 := rfl

/-! ## One target's gather and join, on the machine

The suffix table a target's replacement word leads to is on the store stack and the target's
**location** is on the frame. This turns that location into the one-element obligation set the
mask writer reads, writes its mask with the **same writer** every other mask in this file comes
from — the writer's return is parameterized by the mark the frame carries, so nothing is
duplicated — makes that mask the key a **keyed gather** selects the location's entry of the table
with, and lets the gather's own fold join it into the accumulator, deduplicated to the canonical
cap. **No mask and no entry is supplied.**

The run ends at `.m1`, the merge the per-state loop already uses, with the **residual frame**
exactly `layerSyms stores ++ rest`: that is the re-entrant point a per-target loop comes back
to. -/

/-- **One target's gather and join.** What the gather's fold leaves denotes exactly the semantic
fold of that location's entry into the identity accumulator: `joinAll` over `canon states [inl
loc]` — every declaration holding that location — started from `Obligation.joinStart`. -/
theorem targetJoin_cont (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB KQ : Nat) (loc : Nat)
    (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hloc : (encNat loc).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ targetJoinBound states.length (stateStore states).length KQ NB
            (layerSyms stores).length (encNat loc).length ∧
      RunsTo wProgram j
        (wcfg .j0 w (wska [] [] (layerSyms stores) []
          ((encNat loc).map WSym.tok ++ (stateStore states ++ WSym.ssep :: rest))
          [] [] [] [] []))
        (wcfg .m1 w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (Saturation.canon states [Sum.inl loc])
          (Obligation.joinStart states) ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.targetJoin_cont states stores ent NB KQ loc rest w hlenS hok
    hden hKQ hloc

/-- **Zero targets return the identity.** A rule with no targets folds nothing, so the
accumulator is `Obligation.joinStart` — and that denotes exactly the singleton containing the
canonical **empty** obligation set. -/
theorem zeroTargets_fold (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    Obligation.joinAll states ent [] (Obligation.joinStart states)
      = Obligation.joinStart states := rfl

theorem joinStart_mem (states : List (Nat ⊕ Nat)) (T : List (Nat ⊕ Nat)) :
    T ∈ Obligation.joinStart states ↔ T = Saturation.canon states [] := by
  rw [Obligation.joinStart, List.mem_singleton]

/-- And its serialized form is the one mask the gather's fold starts from. -/
theorem joinStart_den (states : List (Nat ⊕ Nat)) :
    ∀ T, T ∈ Obligation.joinStart states
      ↔ ∃ a ∈ [maskFor states []], T = maskOf states a :=
  Proofs.Computability.Pds.Store.joinStart_den states

/-- **The charge**: the writer, the gather and its fold, and the transfers between them. -/
theorem targetJoinBound_def (W SM KQ NB SPT LOC : Nat) :
    targetJoinBound W SM KQ NB SPT LOC
      = tailMaskBound W 1 (KQ + 2) KQ + gatherJoinBound W NB W SPT
        + (2 * SM + 2 * SPT + 2 * LOC + 2 * W + KQ + 18) := rfl

/-! ## The per-rule fold, from a carried accumulator

The machine's fold already takes **any** accumulator: `fold_run` starts from the masks on the
store stack and folds a framed sequence of option stores into them, so the fold input a rule's
targets are joined into is the accumulator carried from the targets already done — not
`Obligation.joinStart`. Restated in per-rule terms: -/

/-- **One rule's targets, folded from a carried accumulator.** The accumulator's masks are on the
store stack and the targets' entries are the framed sequence; what the fold leaves denotes exactly
`Obligation.joinAll` of those entries **into the carried accumulator's denotation**, with the
canonical cap and duplicate-freedom. -/
theorem targetFold_cont (states : List (Nat ⊕ Nat)) (NB : Nat) {tl after : List WSym}
    (hend : SeqEnd tl after) (entries : List (List (List Bool))) (accM : List (List Bool))
    (D : List (List (Nat ⊕ Nat))) (w : WSt)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hopts : ∀ opts ∈ entries, (∀ b ∈ opts, ∃ T, b = maskFor states T) ∧ opts.length ≤ NB) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ entries.length * foldStepBound states.length NB + 1 ∧
      RunsTo wProgram j
        (wcfg .over w (wska [] [] (storeSyms (accM.map maskToks)) []
          (seqSyms (entries.map (fun opts => opts.map maskToks)) ++ tl) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) [] after [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states id
          (entries.map (fun ms => ms.map (maskOf states))) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.fold_run states NB hend entries accM D w hmask hnodup hden
    hopts

/-! ### The three distinctions the loop turns on

Stated against `Obligation.joinAll` itself — the semantics of a rule, not of the machine. -/

/-- **Zero targets return the carried accumulator**, not `joinStart`. -/
theorem joinAll_nil_targets (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (acc : List (List (Nat ⊕ Nat))) :
    Obligation.joinAll states ent [] acc = acc :=
  Proofs.Computability.Pds.Store.joinAll_nil_targets states ent acc

/-- **Off the declared domain: the identity.** A target entering a location no declaration holds
contributes nothing — `canon states [q]` is empty there — so the carried accumulator comes
through unchanged. -/
theorem offDomain_identity (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (q : Nat ⊕ Nat)
    (acc : List (List (Nat ⊕ Nat))) (h : q ∉ states) :
    Obligation.joinAll states ent (Saturation.canon states [q]) acc = acc :=
  Proofs.Computability.Pds.Store.offDomain_identity states ent q acc h

/-- **A declared target with an empty suffix entry annihilates.** There is nothing to conjoin
with, so no obligation set survives — which is **not** the identity, and is exactly the case the
previous theorem does not cover. -/
theorem emptyEntry_annihilates (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (q : Nat ⊕ Nat)
    (acc : List (List (Nat ⊕ Nat))) (hq : q ∈ states) (hent : ent q = []) :
    Obligation.joinAll states ent (Saturation.canon states [q]) acc = [] :=
  Proofs.Computability.Pds.Store.emptyEntry_annihilates states ent q acc hq hent

/-- And once annihilated, the fold stays annihilated — the order of the remaining targets cannot
revive it. -/
theorem joinAll_from_nil (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (ts : List (Nat ⊕ Nat)) :
    Obligation.joinAll states ent ts [] = [] :=
  Proofs.Computability.Pds.Store.joinAll_from_nil states ent ts

/-! ## The two routing changes, and one rule target end to end

Two program changes stood between the pieces above and a per-rule producer, and both are made
here — each as a **dispatch that leaves the old run exactly as it was**:

* **The gather's initialization.** `.sl0`/`.sl1` *write* the accumulator a fold starts from, one
  clear bit per declaration — the identity, which is right for a rule's first target and wrong
  for every later one, since an accumulator already in hand would be unioned with `{∅}` and
  denote `D ∪ {∅}`. The initialization is now dispatched on a flag the caller leaves on the
  head's backup: absent, the identity is written as before, at the same cost; present, the store
  stack keeps what it was handed and the accumulator is **lifted off the frame** instead.
* **The word driver's finish.** The finish's last look is now a dispatch too: with no mark on the
  frame the driver halts exactly as before, and with the rule continuation's mark it routes the
  suffix table it computed into the target step. The mark is written by the rule slice, which
  writes it only when the caller asks — so the slice's own run is unchanged as well.

What those buy is one `RunsTo` from a raw rule record and a carried accumulator to the joined
accumulator, through the real word and target pipeline. -/

/-- **The dynamic program, up to its finish's dispatch.** The same run as `word_machine`, stopped
one look earlier: the layer the word leads to is on the store stack, and the declaration records,
the frozen table and the frame are in hand — which is where the finish either halts or routes. -/
theorem word_pre_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (cs : List Nat)
    (stores : List (List (List Bool))) (tab : Obligation.Table (Nat ⊕ Nat))
    (outer : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup tab))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore cs).length ≤ SW)
    (hcs : ∀ γ ∈ cs, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ cs.length * wordStepBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW
          + wordPreBound (stateStore states).length (edgeStore A.edges).length SP ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore cs ++ WSym.ssep :: outer))) [] [] [] [] []))
        (wcfg .g18 w' (wska [] (stateStore states).reverse (layerSyms out)
          (stateStore states).reverse outer [] [] (edgeStore A.edges).reverse [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup
        (cs.foldl (fun t γ => Obligation.layer states A t γ) tab)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) :=
  Proofs.Computability.Pds.Store.word_pre_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW cs stores tab outer w hW hKQ hlenS hok hndS hden hSPs hSPcap hSW hcs

/-- **The finish, continued.** With the rule continuation's mark on the frame the driver does not
halt: the records and the frozen table are still in hand, the suffix table is still on the store
stack, and the route takes over. -/
theorem wordFinish_cont (sms tbl prev outer : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (sms.length + 2)
        (wcfg .g18 w (wska [] sms.reverse prev sms.reverse (WSym.rmark :: outer) [] []
          tbl.reverse [] []))
        (wcfg .rt0 w' (wska [] [] prev sms.reverse outer [] [] tbl.reverse [] [])) :=
  Proofs.Computability.Pds.Store.wordFinish_cont sms tbl prev outer w

/-- **A rule's head never opens with a mark**, so a rule's own halting run is unchanged by the
finish's dispatch: the first symbol below the frame's mark is a token of the source's unary
number. -/
theorem ruleHead_no_rmark (source pop ntg loc : Nat) (tail : List WSym) :
    ∀ x ∈ (ruleHeadSyms source pop ntg loc ++ tail).head?,
      x ≠ WSym.rmark ∧ x ≠ WSym.zmark :=
  Proofs.Computability.Pds.Store.ruleHead_no_rmark source pop ntg loc tail

/-- **The slice, with the continuation asked for**: the same slice, with the **carried
accumulator** moved off the store stack into the frame and the continuation's mark written above
it — which is where the route finds it, and why the accumulator never rides on a stack the word
driver uses. -/
theorem ruleSlice_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop ntg loc : Nat) (push : List Nat) (tail acc : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleSliceBound (stateStore states).length (edgeStore A.edges).length
            (ruleHeadSyms source pop ntg loc).length push.length
            ((push.flatMap encNat).map WSym.tok).length + (2 * acc.length + 3) ∧
      RunsTo wProgram j
        (wcfg .n0 w (wska [] [] acc []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (ruleHeadSyms source pop ntg loc ++ (wordSyms push ++ tail)))))
          [] [] [] [] [WSym.rmark]))
        (wcfg .k0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (wordSyms push ++ WSym.ssep
                :: (WSym.rmark :: (acc ++ WSym.ssep
                  :: (ruleHeadSyms source pop ntg loc ++ tail)))))))
          [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.ruleSlice_cont states A source pop ntg loc push tail acc w

/-- **The route from the finish into the target step.** The carried accumulator is taken off the
frame first, then the rule's head number by number — this target's **location** is the last of the
four — and then the frame is rebuilt from the bottom: the head and the frozen table kept, the
declaration records **duplicated** (the mask writer consumes a copy, the other stays in the
residual frame), the spent table's own end mark written for the loop to drop it, and the
accumulator laid where the gather's pass finds it. -/
theorem route_run (sms tbl acc tail prev : List WSym) (source pop ntg loc : Nat) (w : WSt)
    (hacc : ∀ x ∈ acc, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ targetRouteBound sms.length tbl.length
            ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).length
            ((encNat loc).map WSym.tok).length acc.length ∧
      RunsTo wProgram j
        (wcfg .rt0 w (wska [] [] prev sms.reverse
          (acc ++ WSym.ssep :: (ruleHeadSyms source pop ntg loc ++ tail)) [] [] tbl.reverse
          [] []))
        (wcfg .j0 w' (wska [] [] prev []
          ((encNat loc).map WSym.tok ++ (sms ++ WSym.ssep :: (acc ++ WSym.ssep :: WSym.esep
            :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
              :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))))
          [] [] [] [] [WSym.amark])) :=
  Proofs.Computability.Pds.Store.route_run sms tbl acc tail prev source pop ntg loc w hacc

/-- **One target's gather and join, from a carried accumulator.** The same step as
`targetJoin_cont` — the location turned into a one-element obligation set, its mask written by the
same writer, that mask made the gather's key — with the writer's return mark the carried
accumulator's, so its return sets the carry flag, and the accumulator lifted off the frame. The
fold hands over to the **loop** instead of halting. -/
theorem targetJoin_acc (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB KQ : Nat) (loc : Nat)
    (accM : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hloc : (encNat loc).length ≤ KQ)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hDden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ targetJoinAccBound states.length (stateStore states).length KQ NB
            (layerSyms stores).length (encNat loc).length
            (storeSyms (accM.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .j0 w (wska [] [] (layerSyms stores) []
          ((encNat loc).map WSym.tok ++ (stateStore states ++ WSym.ssep
            :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)))
          [] [] [] [] [WSym.amark]))
        (wcfg .lpz w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (Saturation.canon states [Sum.inl loc]) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.targetJoin_acc states stores ent NB KQ loc accM D rest w hlenS
    hok hden hKQ hloc hmask hnodup hDden

/-- **One rule target, from the raw record to the joined accumulator — the loop's body.** The
input is a rule record's head and one target, the declaration records, the frozen encoded edge
store, and a **carried accumulator on the store stack** whose masks denote `D`. Nothing else: no
prepared word, no base layer, no intermediate table, no mask, no target entry, and no iteration
dispatched from Lean.

The accumulator stays on the store stack until the **slice** writes it into the frame, which is
the one pass where that stack is free — and that is what lets an iteration own the store stack for
its own suffix table. The run ends at the loop's head, with the spent table dropped. -/
theorem ruleTarget_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (source pop ntg loc : Nat)
    (push : List Nat) (accM : List (List Bool)) (D : List (List (Nat ⊕ Nat)))
    (tail : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore push.reverse).length ≤ SW)
    (hLT : ∀ γ ∈ push, (encNat γ).length ≤ LT)
    (hloc : (encNat loc).length ≤ KQ)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hDden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a)
    (hcs : ∀ γ ∈ push, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ (ruleSliceBound (stateStore states).length (edgeStore A.edges).length
              (ruleHeadSyms source pop ntg loc).length push.length
              ((push.flatMap encNat).map WSym.tok).length
            + (2 * (storeSyms (accM.map maskToks)).length + 3))
          + (wordPrepBound (stateStore states).length (edgeStore A.edges).length LT
              (letterStore push.reverse).length push.length
            + (baseBound states.length (stateStore states).length KQ
              + ((push.length * wordStepBound states.length NT ST (stateStore states).length SS
                    KQ WG (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT
                    SLM SQ SP (2 ^ states.length) K SW
                  + wordPreBound (stateStore states).length (edgeStore A.edges).length SP)
                + (((stateStore states).length + 2)
                  + (targetRouteBound (stateStore states).length (edgeStore A.edges).length
                        ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).length
                        ((encNat loc).map WSym.tok).length
                        (storeSyms (accM.map maskToks)).length
                    + (targetJoinAccBound states.length (stateStore states).length KQ
                        (2 ^ states.length) SP (encNat loc).length
                        (storeSyms (accM.map maskToks)).length
                      + (2 * SP + 2))))))) ∧
      RunsTo wProgram j
        (wcfg .n0 w (wska [] [] (storeSyms (accM.map maskToks)) []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (ruleHeadSyms source pop ntg loc ++ (wordSyms push ++ tail)))))
          [] [] [] [] [WSym.rmark]))
        (wcfg .lp0 w' (wska [] [] (storeSyms (res.map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))
          [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states
          (Obligation.tableLookup (Obligation.leadTable states A push))
          (Saturation.canon states [Sum.inl loc]) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.ruleTarget_cont states A NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW source pop ntg loc push accM D tail w hW hKQ hSPcap hSW hLT hloc hmask hnodup hDden hcs

/-- **One turn of the loop's own frame work**: the count read, one unit taken for this target,
and the rule step's entry frame built — the declaration records duplicated, the frozen table
marked for the word startup, and this target's location and word where the step reads them. The
carried accumulator is untouched. -/
theorem targetIter_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop n loc : Nat) (push : List Nat) (rest st : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ targetLoopStepBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .lp0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ ((encNat (n + 1)).map WSym.tok
                ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest))))))
          [] [] [] [] []))
        (wcfg .n0 w' (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (ruleHeadSyms source pop n loc ++ (wordSyms push ++ rest)))))
          [] [] [] [] [WSym.rmark])) :=
  Proofs.Computability.Pds.Store.targetIter_run states A source pop n loc push rest st w

/-- **The count spent, end to end**: the dig and the halt — the record back exactly as it went
in, its count exhausted, and the accumulator still on the store stack. The halt is dispatched on
the head of what follows the record: the halt mark, or the end of the frame, halts the loop as
it did, and anything else there asks for the fold's candidate records instead. -/
theorem targetHalt_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (trailer st : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x = WSym.hmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ targetLoopHaltBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .lp0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ ((encNat 0).map WSym.tok ++ trailer)))) [] [] [] [] []))
        (whlt w' (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ ((encNat 0).map WSym.tok ++ trailer)))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.targetHalt_run states A source pop trailer st w htr

/-- **The counted target loop.** One iteration per unit of the record's own target count, with
the accumulator carried from one target to the next on the store stack; the count spent ends the
loop at the dispatch its halt reads. The invariant is stated for an **arbitrary** carried
accumulator and an arbitrary suffix of the target list, which is what makes it an induction — and
what the semantics below is an instance of. -/
theorem targets_loop (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS NTG : Nat) (source pop : Nat)
    (trailer : List WSym)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hnd : states.Nodup) (hLOCKQ : LOC ≤ KQ) :
    ∀ (ts : List (Target Nat Nat)) (accM : List (List Bool)) (D : List (List (Nat ⊕ Nat)))
      (w : WSt),
      ts.length ≤ NTG →
      (∀ a ∈ accM, ∃ T, a = maskFor states T) → accM.Nodup →
      (∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a) →
      (∀ tg ∈ ts, (Sum.inl tg.location : Nat ⊕ Nat) ∈ states
        ∧ (encNat tg.location).length ≤ LOC
        ∧ tg.push.length ≤ LEN
        ∧ ((tg.push.flatMap encNat).map WSym.tok).length ≤ LS
        ∧ (letterStore tg.push.reverse).length ≤ SW
        ∧ (∀ γ ∈ tg.push, (encNat γ).length ≤ LT
          ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
              ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
                  ≤ STL
              ∧ (Obligation.edgesFrom A q γ).length ≤ ME
              ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
              ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
                  ∧ (encListWith encState e.targets).length ≤ ST
                  ∧ (stateStore e.targets).length ≤ SS))
          ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
          ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
              e.targets = Saturation.canon states e.targets)
          ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K))) →
      ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
        j ≤ targetLoopBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW LEN
              (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1) + LOC)
              (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1))
              LOC LS (2 ^ states.length * (states.length + 1)) ts.length
            - targetLoopHaltBound (stateStore states).length (edgeStore A.edges).length
                (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1))
            + targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
                (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1)) ∧
        RunsTo wProgram j
          (wcfg .lp0 w (wska [] [] (storeSyms (accM.map maskToks)) []
            (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
              :: ((encNat source ++ encNat pop).map WSym.tok
                ++ ((encNat ts.length).map WSym.tok
                  ++ ((ts.flatMap encTarget).map WSym.tok ++ trailer)))))
            [] [] [] [] []))
          (wcfg .lhd w' (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse
            (storeSyms (res.map maskToks)) (stateStore states).reverse trailer [] []
            (edgeStore A.edges).reverse [] [])) ∧
        (∀ T, T ∈ Obligation.joinAll states
            (fun tg => Obligation.leadSetsDp states A (Sum.inl tg.location) tg.push) ts D
          ↔ ∃ m ∈ res, T = maskOf states m) ∧
        res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
        res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.targets_loop states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW
    LEN LOC LS NTG source pop trailer hW hKQ hSPcap hnd hLOCKQ

/-- **One whole rule, from its canonical record to its obligation masks.** The input is
`(encRule r).map tok` — source, popped symbol, target count, then the targets, each a location and
a counted replacement word — the declaration records, the frozen encoded edge store, the
serialized identity accumulator, and whatever follows the record. One iteration runs per unit of
the record's **own** count, each computing its target's suffix table from the raw edge records and
folding that target's entry into the accumulator carried from the targets before it.

What the machine halts with denotes `Obligation.ruleSets states A r` member for member — the
per-rule fold `Saturation.satCandidates` draws its obligation sets from, **before** any edge is
serialized — duplicate-free, canonical and inside the `2 ^ |states|` cap, with the record handed
back, its count exhausted, and the trailer untouched. -/
theorem ruleSets_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS : Nat) (r : Rule Nat Nat)
    (trailer : List WSym) (w : WSt)
    (hW : ∀ rec ∈ A.edges.map encEdge, rec.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hnd : states.Nodup) (hLOCKQ : LOC ≤ KQ)
    (htr : ∀ x ∈ trailer.head?, x = WSym.hmark)
    (hts : ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ states
      ∧ (encNat tg.location).length ≤ LOC
      ∧ tg.push.length ≤ LEN
      ∧ ((tg.push.flatMap encNat).map WSym.tok).length ≤ LS
      ∧ (letterStore tg.push.reverse).length ≤ SW
      ∧ (∀ γ ∈ tg.push, (encNat γ).length ≤ LT
        ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
            ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
            ∧ (Obligation.edgesFrom A q γ).length ≤ ME
            ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
            ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
                ∧ (encListWith encState e.targets).length ≤ ST
                ∧ (stateStore e.targets).length ≤ SS))
        ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
        ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
            e.targets = Saturation.canon states e.targets)
        ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K))) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ targetLoopBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW LEN
            (((encNat r.source ++ encNat r.pop).map WSym.tok).length
              + (r.targets.length + 1) + LOC)
            (((encNat r.source ++ encNat r.pop).map WSym.tok).length + (r.targets.length + 1))
            LOC LS (2 ^ states.length * (states.length + 1)) r.targets.length ∧
      RunsTo wProgram j
        (wcfg .lp0 w (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encRule r).map WSym.tok ++ trailer))) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms (res.map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat r.source ++ encNat r.pop).map WSym.tok
              ++ ((encNat 0).map WSym.tok ++ trailer)))) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.ruleSets states A r ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.ruleSets_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW LEN LOC LS r trailer w hW hKQ hSPcap hnd hLOCKQ htr hts

/-- **And those are the rule's slice of the round's candidates.** Each obligation set the
machine's masks denote gives the edge `⟨inl r.source, r.pop, T⟩` that `Saturation.satCandidates`
proposes for this rule: serializing those edge records is all that is left. -/
theorem ruleSets_mem_satCandidates (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat) (hr : r ∈ sys.rules)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r' ∈ sys.rules, ∀ tg ∈ r'.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (T : List (Nat ⊕ Nat)) (hT : T ∈ Obligation.ruleSets states A r) :
    (⟨Sum.inl r.source, r.pop, T⟩ : Edge (Nat ⊕ Nat) Nat)
      ∈ Saturation.satCandidates states sys A :=
  Proofs.Computability.Pds.Store.ruleSets_mem_satCandidates states sys A r hr hstates hroots T hT

/-- **A declared state, declared once, canonicalizes to itself** — which is what makes the
machine's target step and the rule semantics agree target for target: the step folds the entry of
**every position** the location's mask selects, and a duplicate-free declaration list has exactly
one. -/
theorem canon_singleton_of_mem (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat)
    (hq : q ∈ states) (hnd : states.Nodup) : Saturation.canon states [q] = [q] :=
  Proofs.Computability.Pds.Store.canon_singleton_of_mem states q hq hnd

/-- **One target's fold, against the rule semantics**: the machine's step folds the location's
entry into the accumulator once, which is exactly `Obligation.joinAll`'s own step for that
target. -/
theorem joinAll_canon_singleton (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (q : Nat ⊕ Nat)
    (acc : List (List (Nat ⊕ Nat))) (hq : q ∈ states) (hnd : states.Nodup) :
    Obligation.joinAll states ent (Saturation.canon states [q]) acc
      = Obligation.joinStep states acc (ent q) :=
  Proofs.Computability.Pds.Store.joinAll_canon_singleton states ent q acc hq hnd

/-- **A rule record splits exactly as the loop reads it.** -/
theorem encRule_map_tok (r : Rule Nat Nat) :
    (encRule r).map WSym.tok
      = (encNat r.source ++ encNat r.pop).map WSym.tok
          ++ ((encNat r.targets.length).map WSym.tok
            ++ (r.targets.flatMap encTarget).map WSym.tok) :=
  Proofs.Computability.Pds.Store.encRule_map_tok r

/-- **The gather's pass with the carry flag set**: the same pass over the layer, at the same cost,
leaving the store stack alone. -/
theorem gather_acc_run (bits : List Bool) (stores : List (List (List Bool)))
    (st cb ob rest : List WSym) (w : WSt) (hlen : bits.length = stores.length) :
    ∃ (w' : WSt), w'.eq = w.eq ∧
      RunsTo wProgram ((layerSyms stores).length + bits.length + 1)
        (wcfg .sl1 w (wska (maskSyms bits) [] st [] (layerSyms stores ++ rest) cb [] ob
          [] [WSym.amark]))
        (wcfg .ac0 w' (wska [] [] st [] rest ((layerSyms stores).reverse ++ cb) []
          ((layerSyms (selectStores bits stores)).reverse ++ ob) [] [])) :=
  Proofs.Computability.Pds.Store.gather_acc_run bits stores st cb ob rest w hlen

/-- **The gather and the fold, from a carried accumulator.** The mask selects the stores out of a
frozen layer and the fold joins them into the accumulator **the frame carried** — with no identity
added — so what the machine halts with denotes `Obligation.joinAll states ent (maskOf states bits)
D`, where `D` is what the carried masks denote. The layer is left exactly as it was. -/
theorem gatherJoin_acc (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (NB : Nat) (bits : List Bool)
    (accM : List (List Bool)) (D : List (List (Nat ⊕ Nat))) (rest : List WSym) (w : WSt)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent) (hlen : bits.length = states.length)
    (hmask : ∀ a ∈ accM, ∃ T, a = maskFor states T) (hnodup : accM.Nodup)
    (hDden : ∀ T, T ∈ D ↔ ∃ a ∈ accM, T = maskOf states a) :
    ∃ (j : Nat) (w' : WSt) (res : List (List Bool)),
      j ≤ gatherJoinBound states.length NB states.length (layerSyms stores).length
            + (2 * (storeSyms (accM.map maskToks)).length + 2) ∧
      RunsTo wProgram j
        (wcfg .sl0 w (wska (maskSyms bits) [] [] []
          (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
          [] [] [] [] [WSym.amark]))
        (wcfg .lpz w' (wska [] [] (storeSyms (res.map maskToks)) []
          (layerSyms stores ++ rest) [] [] [] [] [])) ∧
      (∀ T, T ∈ Obligation.joinAll states ent (maskOf states bits) D
        ↔ ∃ m ∈ res, T = maskOf states m) ∧
      res.Nodup ∧ (∀ m ∈ res, ∃ T, m = maskFor states T) ∧
      res.length ≤ 2 ^ states.length :=
  Proofs.Computability.Pds.Store.gatherJoin_acc states stores ent NB bits accM D rest w hlenS
    hok hden hlen hmask hnodup hDden

/-- **The charges.** The word spent up to the dispatch; the route, which is the head moved aside
and the frame rebuilt; and the target step with the accumulator lifted off the frame. -/
theorem wordPreBound_def (SM SL SP : Nat) : wordPreBound SM SL SP = SP + SM + SL + 4 := rfl

theorem targetRouteBound_def (SM SL HD LOC SA : Nat) :
    targetRouteBound SM SL HD LOC SA = 2 * HD + 2 * LOC + 2 * SA + 3 * SM + SL + 17 := rfl

theorem targetJoinAccBound_def (W SM KQ NB SPT LOC SA : Nat) :
    targetJoinAccBound W SM KQ NB SPT LOC SA
      = targetJoinBound W SM KQ NB SPT LOC + (2 * SA + 3) := rfl

/-! ### The charges the loop adds

```
ruleSliceAccBound SM SL HD N LS SA = ruleSliceBound SM SL HD N LS + (2*SA + 3)
targetLoopStepBound SM SL HD2      = 4*SM + 2*SL + 2*HD2 + 12
targetLoopHaltBound SM SL HD2      = 2*SM + 2*SL + 2*HD2 + 9
targetIterBound …                  = the loop's frame work, the slice with the accumulator,
                                     the word turned around, the base layer, the dynamic
                                     program to its dispatch, the route, the target step,
                                     and the spent table dropped
targetLoopBound … NTG              = NTG * targetIterBound … + targetLoopHaltBound …
```
-/

theorem ruleSliceAccBound_def (SM SL HD N LS SA : Nat) :
    ruleSliceAccBound SM SL HD N LS SA = ruleSliceBound SM SL HD N LS + (2 * SA + 3) := rfl

theorem targetLoopStepBound_def (SM SL HD2 : Nat) :
    targetLoopStepBound SM SL HD2 = 4 * SM + 2 * SL + 2 * HD2 + 12 := rfl

theorem targetLoopHaltBound_def (SM SL HD2 : Nat) :
    targetLoopHaltBound SM SL HD2 = 2 * SM + 2 * SL + 2 * HD2 + 10 := rfl

theorem targetLoopDigBound_def (SM SL HD2 : Nat) :
    targetLoopDigBound SM SL HD2 = SM + SL + HD2 + 3 := rfl

theorem targetLoopBound_def (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN HD HD2
    LOC LS SA NTG : Nat) :
    targetLoopBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN HD HD2 LOC LS SA NTG
      = NTG * targetIterBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN HD HD2
            LOC LS SA
        + targetLoopHaltBound SM SL HD2 := rfl

/-! ### What the per-rule producer does not do

`ruleSets_machine` is **one rule's** obligation sets, from its own canonical record. What is still
not built, named rather than claimed:

1. **Candidate-edge serialization.** Each obligation set the machine's masks denote is the
   obligation list of the edge `⟨inl r.source, r.pop, T⟩` the round proposes
   (`ruleSets_mem_satCandidates`), and `satStep_run` already consumes a serialized candidate store
   — what is missing is the pass that writes the masks out as `encEdge` records, with the decoded
   tagged targets in canonical order.
2. **The rule list.** One rule per run; a round is this run per rule of the system, with the
   candidates accumulated — the same shape as this loop, one level up.
3. **The round, the capped iteration and acceptance**, as before.

The loop's semantics is proved against `Obligation.ruleSets` — the rule semantics itself, not a
parallel specification — and needs the declaration list to be duplicate-free and every target's
location declared, which is exactly what `Obligation.mem_satCandidatesDp_iff` assumes of a system.
No general saturation, no fixed point, no reachability and no complexity-class claim. -/

/-! ### What this does not do, and the shortest path on from here

Every input of `canonWord_leadTable` is encoded data the machine was handed: the declaration
records, the frozen edge store, and `Encode`'s own word. Nothing Lean-computed is supplied — no
reverse, no base layer, no mask, no intermediate layer. What is still **not** built, in the order
that seems shortest:

1. **A rule reader.** The word must arrive framed on its own. Slicing it out of an encoded rule
   record — `encRule`'s source, popped symbol and replacement word — is a record-wise pass of the
   shape `moveRec` already has; the handoff above is what it would feed.
2. **Several targets per rule.** `canonWord_leadTable` gives the per-rule suffix table; a rule's
   candidate edges then come from folding its targets' entries, which is the machine fold
   (`joinAll_machine`) over the layer this run leaves. That turns `satCandidates` for general
   rules into machine output, where today only one-target one-letter rules are covered
   (`genRecs`).
3. **One full round.** Those candidates are what the existing union loop consumes
   (`satStep_run`), so a general round is the two above plus the loop that already exists.
4. **Finite capped iteration.** The table is a set of edges over a fixed state and letter space,
   so the number of rounds that can change anything is bounded by `candidateEdges`' length. What
   is missing is the **stability test** — the store already lays its records down separated, so
   comparing the record count before and after a round is one pass — and a bounded repeat driven
   by a unary counter on a spare stack.
5. **Final acceptance.** `Checker.valid_reach_iff` reduces a valid query to a tabulated acceptance
   check on the fixed point; on the machine that is one more scan of the fixed-point table against
   the query's encoded configuration.

None of 1–5 is claimed here: this file stops at one letter-by-letter dynamic program per word. No
saturation loop, no fixed point, no reachability checker and no complexity-class claim. -/

/-! ## Candidate-edge serialization

The target loop leaves a rule's obligation sets as **masks**. What a round consumes is a store of
encoded edge records — `satStep_run`'s candidate list. The serializer writes the one into the
other, on the same machine and from the same frame: the rule's source and the symbol it pops are
still in the record, the declaration records are still in the frame, and each mask says which
declarations its edge's obligation list holds.

The loop's halt is dispatched on a mark at the head of what follows the record: absent, the loop
halts exactly as before; present, the masks are written out. One record a mask — the source tagged
as a control state, the popped symbol, the target list's own unary count, and the selected
declarations in declaration order, which is `Encode.encEdge` of the edge the round proposes.

```
candSetupBound SM SL PF = SM + SL + 3*PF + 5
candStepBound SM W PF   = 4*SM + 4*W + 2*PF + 11
candFinishBound PF SC   = PF + SC + 4
candBound SM SL W PF SC NB = candSetupBound + NB * candStepBound + candFinishBound
```
-/

/-- **One mask, walked against the declaration records.** One transition a bit and one a
declaration symbol: the records come back on the copy exactly as they were, the selected ones go
out in declaration order, and the count holds one unit per selected position — which is
`maskOf states bits`, the declarations the mask denotes. Nothing is precomputed. -/
theorem csWalk_run :
    ∀ (states : List (Nat ⊕ Nat)) (bits : List Bool)
      (kb st sb cb ou ob np pb rest : List WSym) (w : WSt),
      bits.length = states.length →
      ∃ (w' : WSt), RunsTo wProgram ((stateStore states).length + bits.length + 1)
        (wcfg .ce1 w (wska (maskSyms bits) kb st sb (stateStore states ++ rest) cb ou ob np pb))
        (wcfg .ce3 w' (wska [] kb st sb rest ((stateStore states).reverse ++ cb) ou
          ((((maskOf states bits).flatMap encState).map WSym.tok).reverse ++ ob)
          (List.replicate (maskOf states bits).length (WSym.tok Tok.u) ++ np) pb)) :=
  Proofs.Computability.Pds.Store.csWalk_run

/-- **What one record is**: the prefix — the source tagged as a control state and the symbol the
rule pops — the target list's own unary count, the selected declarations' encodings, and the
record separator. Which is `Encode.encEdge` of the edge the round proposes, serialized as the
candidate store's records are. -/
theorem candRec_syms (source pop : Nat) (T : List (Nat ⊕ Nat)) :
    recSyms (encEdge ⟨Sum.inl source, pop, T⟩)
      = candPrefix source pop ++ (List.replicate T.length (WSym.tok Tok.u)
          ++ WSym.tok Tok.s :: ((T.flatMap encState).map WSym.tok ++ [WSym.sep])) :=
  Proofs.Computability.Pds.Store.candRec_syms source pop T

/-- **One mask, one record**: the mask taken off the store and laid out in declaration order,
walked against the declaration records — which come back exactly as they were — and the record
written to the output. The prefix is kept for the next mask. -/
theorem candRec_run (states : List (Nat ⊕ Nat)) (source pop : Nat) (m : List Bool)
    (strRest ou rest : List WSym) (w : WSt) (hlen : m.length = states.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ candStepBound (stateStore states).length states.length
            (candPrefix source pop).length ∧
      RunsTo wProgram j
        (wcfg .cs0 w (wska [] (candPrefix source pop) (maskSyms m ++ WSym.sep :: strRest) []
          (stateStore states ++ WSym.ssep :: rest) [] ou [] [] []))
        (wcfg .cs0 w' (wska [] (candPrefix source pop) strRest []
          (stateStore states ++ WSym.ssep :: rest) []
          ((recSyms (encEdge ⟨Sum.inl source, pop, maskOf states m⟩)).reverse ++ ou)
          [] [] [])) :=
  Proofs.Computability.Pds.Store.candRec_run states source pop m strRest ou rest w hlen

/-- **From the fold's masks to the candidate store.** No target list and no record is supplied:
the count is taken by counting the positions a mask selects as it is walked against the
declaration records, and those records are the frame's own. The declaration records, the frozen
table, the rule's head and what follows it all come back, and the run ends at the rule-list
driver's own dispatch. -/
theorem candSyms_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (ms : List (List Bool)) (trailer : List WSym) (w : WSt)
    (hms : ∀ m ∈ ms, m.length = states.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ candBound (stateStore states).length (edgeStore A.edges).length states.length
            (candPrefix source pop).length
            (edgeStore (candEdges states source pop ms)).length ms.length ∧
      RunsTo wProgram j
        (wcfg .cq0 w (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse
          (storeSyms (ms.map maskToks)) (stateStore states).reverse
          (WSym.tok Tok.s :: trailer) [] [] (edgeStore A.edges).reverse [] []))
        (wcfg .dr0 w' (wska [] [] (edgeStore (candEdges states source pop ms)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ (WSym.tok Tok.s :: trailer)))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.candSyms_run states A source pop ms trailer w hms

/-- The records' edges, by membership. -/
theorem mem_candEdges (states : List (Nat ⊕ Nat)) (source pop : Nat) (ms : List (List Bool))
    (e : Edge (Nat ⊕ Nat) Nat) :
    e ∈ candEdges states source pop ms
      ↔ ∃ m ∈ ms, e = ⟨Sum.inl source, pop, maskOf states m⟩ :=
  Proofs.Computability.Pds.Store.mem_candEdges states source pop ms e

/-- **One rule, from its canonical record to its candidate edge records.** The input is the
record, the declaration records, the frozen encoded edge store, the serialized identity
accumulator, and anything but the halt mark at the head of what follows the record. The machine runs
the target loop — one iteration per unit of the record's **own** count — and then writes one
`Encode.encEdge` record per mask of the fold's output: the source tagged as a control state, the
symbol it pops, the target list's own count, and the declarations the mask selects, in declaration
order.

What it ends with — at the rule-list driver's dispatch, what follows the record untouched — is
exactly the rule's slice of the round's candidates: the edges whose obligation lists are
`Obligation.ruleSets states A r`, serialized as a candidate store on the store stack, with the
record, the declaration records and the frozen table still framed. -/
theorem ruleCandidates_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS : Nat) (r : Rule Nat Nat)
    (trailer : List WSym) (w : WSt)
    (hne : trailer ≠ []) (htr : ∀ y ∈ trailer.head?, y ≠ WSym.hmark)
    (hW : ∀ rec ∈ A.edges.map encEdge, rec.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hnd : states.Nodup) (hLOCKQ : LOC ≤ KQ)
    (hts : ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ states
      ∧ (encNat tg.location).length ≤ LOC
      ∧ tg.push.length ≤ LEN
      ∧ ((tg.push.flatMap encNat).map WSym.tok).length ≤ LS
      ∧ (letterStore tg.push.reverse).length ≤ SW
      ∧ (∀ γ ∈ tg.push, (encNat γ).length ≤ LT
        ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
            ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
            ∧ (Obligation.edgesFrom A q γ).length ≤ ME
            ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
            ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
                ∧ (encListWith encState e.targets).length ≤ ST
                ∧ (stateStore e.targets).length ≤ SS))
        ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
        ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
            e.targets = Saturation.canon states e.targets)
        ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K))) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ (targetLoopBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW LEN
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1) + LOC)
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1))
              LOC LS (2 ^ states.length * (states.length + 1)) r.targets.length
            - targetLoopHaltBound (stateStore states).length (edgeStore A.edges).length
                (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                  + (r.targets.length + 1))
            + targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
                (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                  + (r.targets.length + 1)))
          + (1 + candBound (stateStore states).length (edgeStore A.edges).length states.length
              (candPrefix r.source r.pop).length (edgeStore cands).length
              (2 ^ states.length)) ∧
      RunsTo wProgram j
        (wcfg .lp0 w (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encRule r).map WSym.tok ++ trailer))) [] [] [] [] []))
        (wcfg .dr0 w' (wska [] [] (edgeStore cands) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat r.source ++ encNat r.pop).map WSym.tok
              ++ (WSym.tok Tok.s :: trailer)))) [] [] [] [] [])) ∧
      (∀ e, e ∈ cands ↔ ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) ∧
      cands.length ≤ 2 ^ states.length ∧
      (∀ e ∈ cands, e.source = Sum.inl r.source ∧ e.letter = r.pop
        ∧ ∃ T, e.targets = Saturation.canon states T) :=
  Proofs.Computability.Pds.Store.ruleCandidates_machine states A NT ST SS KQ WG STL ME SLM SQ K
    LT SP SW LEN LOC LS r trailer w hne htr hW hKQ hSPcap hnd hLOCKQ hts

/-- **And those records are the round's candidates for this rule.** For the system whose only
rule is this one, the serialized records are exactly `Saturation.satCandidates`' edges — member
for member, with nothing left to compute but the union `satStep_run` already performs. -/
theorem candEdges_satCandidates (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (r : Rule Nat Nat) (cands : List (Edge (Nat ⊕ Nat) Nat))
    (hcands : ∀ e, e ∈ cands ↔ ∃ T ∈ Obligation.ruleSets states A r,
      e = ⟨Sum.inl r.source, r.pop, T⟩)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (e : Edge (Nat ⊕ Nat) Nat) :
    e ∈ cands ↔ e ∈ Saturation.satCandidates states ⟨[r]⟩ A :=
  Proofs.Computability.Pds.Store.candEdges_satCandidates states A r cands hcands hstates hroots e

theorem candSetupBound_def (SM SL PF : Nat) :
    candSetupBound SM SL PF = SM + SL + 3 * PF + 5 := rfl

theorem candStepBound_def (SM W PF : Nat) :
    candStepBound SM W PF = 4 * SM + 4 * W + 2 * PF + 11 := rfl

theorem candFinishBound_def (PF SC : Nat) : candFinishBound PF SC = PF + SC + 4 := rfl

theorem candBound_def (SM SL W PF SC NB : Nat) :
    candBound SM SL W PF SC NB
      = candSetupBound SM SL PF + NB * candStepBound SM W PF + candFinishBound PF SC := rfl

/-! ## The counted rule list, driven

A system is a counted list of rules, canonically encoded: the count, then the rules' own records,
with **nothing** between one rule's bytes and the next. The driver runs each of them in turn,
against the same frozen edge store, and keeps the records they propose in an accumulator the
frame carries.

Four things make a turn work without Lean's help.

| What is needed | How the machine gets it |
| --- | --- |
| where a rule's bytes end | the rule's **own** target count, spent by its own loop |
| where the accumulator is | the driver's mark, between the rules still to run and the records |
| what a rule's fold starts from | one clear bit a declaration record, written as they go back |
| the rule list, after a round | a second copy the entry writes below everything it touches |

The identity accumulator is the third of these: `Obligation.joinStart`'s serialization is written
by the same pass that hands the declaration records back, so no rule is given its starting point
from outside. The fourth is why a round can be followed by another one: the driver consumes its
working copy of the list and leaves the kept one, canonically encoded, in the frame. -/

/-- **The driver's entry.** The declaration records and the frozen table are parked; the rules
are moved aside **twice** — one copy for the driver to consume, one written back below everything
the driver touches, with the list's own count kept above it; and the working count is put back
below the mark that says what to do when the list is spent. Nothing in the kept copy is
Lean-computed: it is the input's own bytes, moved. -/
theorem driverSetup_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (n : Nat) (rsy : List WSym) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hrsy : ∀ x ∈ rsy, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            rsy.length n ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: mk :: trailer))))
          [] [] [] [] []))
        (wcfg .dv4 w' (wska [] [] [] (stateStore states).reverse
          ((encNat n).map WSym.tok ++ (WSym.ssep :: mk
            :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: trailer))))
          rsy.reverse [] (edgeStore A.edges).reverse [] [])) :=
  Proofs.Computability.Pds.Store.driverSetup_run states A n rsy mk trailer w hrsy

/-- **The dig**: from the serializer's own exit back to the count, with the rule just run dropped
from the record store and the rules still to run moved aside. -/
theorem driverDig_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (st rsy rest : List WSym) (w : WSt)
    (hrsy : ∀ x ∈ rsy, x ≠ WSym.pmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ (stateStore states).length + (edgeStore A.edges).length + rsy.length
            + ((encNat source ++ encNat pop).map WSym.tok).length + 5 ∧
      RunsTo wProgram j
        (wcfg .dr0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ (WSym.tok Tok.s :: (rsy ++ WSym.pmark :: rest))))) [] [] [] [] []))
        (wcfg .dv4 w' (wska [] [] st (stateStore states).reverse rest rsy.reverse []
          (edgeStore A.edges).reverse [] [])) :=
  Proofs.Computability.Pds.Store.driverDig_run states A source pop st rsy rest w hrsy

/-- **One turn.** One unit of the list's count is read, the records the rule just produced are
prepended to the accumulator, the frame is rebuilt — and the next rule's identity accumulator is
written on the store stack as the declaration records go back. -/
theorem driverTurn_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (m : Nat) (st acc rsy tail : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * m + 2 * st.length + rsy.length + (edgeStore A.edges).length
            + (stateStore states).length + 12 ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat (m + 1)).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
          (edgeStore A.edges).reverse [] []))
        (wcfg .lp0 w' (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (rsy ++ WSym.pmark
              :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail)))))) [] [] [] []
          [])) :=
  Proofs.Computability.Pds.Store.driverTurn_run states A m st acc rsy tail w

/-- **The list spent, dug out**: the count's terminator read without a rule being touched, the
records last written prepended, and the whole accumulator moved aside — up to the dispatch that
decides whether a round follows. The frozen snapshot and the declaration records are still
parked, which is exactly what the round's transfer reads. -/
theorem driverFinishDig_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (st acc tail : List WSym) (w : WSt) (hacc : ∀ x ∈ st ++ acc, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListDigBound st.length (st ++ acc).length ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
          (edgeStore A.edges).reverse [] []))
        (wcfg .dfm w' (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
          (edgeStore A.edges).reverse (st ++ acc).reverse [])) :=
  Proofs.Computability.Pds.Store.driverFinishDig_run states A st acc tail w hacc

/-- **The list spent, end to end**, when no round follows: the accumulator laid on the store
stack and the frame handed back. -/
theorem driverFinish_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (st acc tail : List WSym) (w : WSt) (hacc : ∀ x ∈ st ++ acc, x ≠ WSym.ssep)
    (htl : ∀ y ∈ tail.head?, y ≠ WSym.xmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListFinishBound (stateStore states).length (edgeStore A.edges).length
            (st ++ acc).length st.length ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
          (edgeStore A.edges).reverse [] []))
        (whlt w' (wska [] [] (st ++ acc) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: tail))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.driverFinish_run states A st acc tail w hacc htl

/-- **The driver's hypothesis is the serializer's conclusion.** `ruleRuns` is exactly what
`ruleCandidates_machine` proves of one rule, charged at `RB` and sized at `SC`: this is how a
caller discharges it for every rule of a system, from caps it already keeps. -/
theorem ruleRuns_of_fits (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS RB SC : Nat) (r : Rule Nat Nat)
    (hW : ∀ rec ∈ A.edges.map encEdge, rec.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hnd : states.Nodup) (hLOCKQ : LOC ≤ KQ)
    (hfit : ruleFits states A NT ST SS KQ WG STL ME SLM SQ K LT SW LEN LOC LS r)
    (hSC : ∀ cs : List (Edge (Nat ⊕ Nat) Nat),
      (∀ e, e ∈ cs ↔ ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) → (edgeStore cs).length ≤ SC)
    (hRB : (targetLoopBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW LEN
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1) + LOC)
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1))
              LOC LS (2 ^ states.length * (states.length + 1)) r.targets.length
            - targetLoopHaltBound (stateStore states).length (edgeStore A.edges).length
                (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                  + (r.targets.length + 1))
            + targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
                (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                  + (r.targets.length + 1)))
          + (1 + candBound (stateStore states).length (edgeStore A.edges).length states.length
              (candPrefix r.source r.pop).length SC (2 ^ states.length)) ≤ RB) :
    ruleRuns states A RB SC r :=
  Proofs.Computability.Pds.Store.ruleRuns_of_fits states A NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW LEN LOC LS RB SC r hW hKQ hSPcap hnd hLOCKQ hfit hSC hRB

/-- The round's candidates, by membership. -/
theorem mem_satCandidates_iff (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (e : Edge (Nat ⊕ Nat) Nat) :
    (∃ r ∈ sys.rules, ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩)
      ↔ e ∈ Saturation.satCandidates states sys A :=
  Proofs.Computability.Pds.Store.mem_satCandidates_iff states sys A hstates hroots e

/-- **The counted rule-list driver.** The input is the declaration records, one frozen encoded
edge store, and the canonically encoded counted rule list, with a mark at the head of what follows
it and a trailer below that. Each rule is run in turn, against that same frozen table, from an
identity accumulator the machine writes itself; the records each rule's serializer produces are
prepended to an accumulator the frame carries; and the list's count — not a separator between
rules — says when to stop.

What it halts with is the system's candidate store on the store stack: every edge the round
proposes for every rule, and nothing else. The rule list comes back **canonically encoded** in the
frame — the driver consumes its working copy and keeps the one its entry wrote — so a further
round needs no fresh copy. -/
theorem ruleList_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD : Nat) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hmk : mk ≠ WSym.xmark)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length
          + ruleListBound (stateStore states).length (edgeStore A.edges).length
              ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
              (sys.rules.length * SC) RB sys.rules.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: mk :: trailer)))) [] [] [] [] []))
        (whlt w' (wska [] [] (edgeStore cands) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: mk
              :: ((encListWith encRule sys.rules).map WSym.tok
                ++ WSym.ssep :: trailer)))) [] [] [] [] [])) ∧
      (∀ e, e ∈ cands ↔ ∃ r ∈ sys.rules, ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) ∧
      (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T) :=
  Proofs.Computability.Pds.Store.ruleList_machine states A sys RB SC HD mk trailer w hmk hrule
    hHD

/-- **And that store is the round's candidate set**: the records the driver leaves are exactly
`Saturation.satCandidates states sys A`, member for member, with canonical obligation lists. -/
theorem satCandidates_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD : Nat) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hmk : mk ≠ WSym.xmark)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length
          + ruleListBound (stateStore states).length (edgeStore A.edges).length
              ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
              (sys.rules.length * SC) RB sys.rules.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: mk :: trailer)))) [] [] [] [] []))
        (whlt w' (wska [] [] (edgeStore cands) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: mk
              :: ((encListWith encRule sys.rules).map WSym.tok
                ++ WSym.ssep :: trailer)))) [] [] [] [] [])) ∧
      (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A) ∧
      (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T) :=
  Proofs.Computability.Pds.Store.satCandidates_machine states A sys RB SC HD mk trailer w hmk
    hrule hHD hstates hroots

/-! ## One whole saturation round

The driver's finish is routed through a transfer into the union loop that already exists: the
candidate records go onto the candidate stack **in order**, record for record and token for token,
and the edge snapshot — frozen for the whole of candidate generation, in the frame where no rule's
run can reach it — is laid on the store stack, where it becomes the round's **mutable** table. The
declarations, the kept rule list and the trailer ride below the union loop's own stop mark, so
they survive the round. -/

/-- **The round's transfer.** From the dispatch the spent list reaches to the union loop's entry.
-/
theorem roundTransfer_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (cst cp trailer : List WSym) (w : WSt) (hcp : ∀ x ∈ cp, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ roundTransferBound (stateStore states).length (edgeStore A.edges).length
            cst.length cp.length ∧
      RunsTo wProgram j
        (wcfg .dfm w (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse
          (WSym.xmark :: (cp ++ WSym.ssep :: trailer)) [] []
          (edgeStore A.edges).reverse cst.reverse []))
        (wcfg .loop w' (wska [] [] (edgeStore A.edges) []
          (cst ++ WSym.ssep :: WSym.imark :: (stateStore states ++ WSym.ssep
            :: (cp ++ WSym.ssep :: WSym.xmark :: trailer))) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.roundTransfer_run states A cst cp trailer w hcp

/-- **The union loop with everything below the stop mark preserved**: `union_edges` with a
trailer, which is what a round needs. -/
theorem union_edges_tail (W : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat)) (rest : List WSym)
    (w : WSt) (hes : ∀ x ∈ es, (encEdge x).length ≤ W)
    (hcs : ∀ x ∈ cs, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ unionBound W es.length cs.length ∧
      RunsTo wProgram j
        (wcfg .loop w (wsk [] [] (edgeStore es) [] (edgeStore cs ++ WSym.ssep :: rest) []))
        (wcfg .over w' (wsk [] [] (edgeStore (insertAll cs es)) [] rest [])) :=
  Proofs.Computability.Pds.Store.union_edges_tail W cs es rest w hes hcs

/-- **One whole saturation round, on one machine.** The input is the declaration records, the
encoded **edge snapshot**, and the canonically encoded counted rule list with the round's mark at
the head of what follows it. The driver generates the round's candidates against that snapshot —
frozen for the whole of generation, in the frame, where no rule's run reaches it — the transfer
lays them on the candidate stack in order and the snapshot on the store stack, and the union loop
inserts them one record at a time.

What the run ends with is a **duplicate-free** edge store denoting exactly
`Saturation.satStep states sys A`, member for member, with the declarations, the rule list (still
canonically encoded) and the trailer in the frame — the shape the next round's entry reads, one
region transfer away.

This is one round. It is **not** a fixed point, a saturation, a reachability result or a
complexity-class claim. -/
theorem satRound_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD W : Nat) (trailer : List WSym) (w : WSt)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hes : ∀ x ∈ A.edges, (encEdge x).length ≤ W)
    (hcs : ∀ r ∈ sys.rules, ∀ T ∈ Obligation.ruleSets states A r,
      (encEdge ⟨Sum.inl r.source, r.pop, T⟩).length ≤ W)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (es cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satRoundBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
            (sys.rules.length * SC) RB sys.rules.length
            ((encListWith encRule sys.rules).map WSym.tok).length W A.edges.length
            cands.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: WSym.xmark :: trailer)))) [] [] [] [] []))
        (wcfg .over w' (wsk [] [] (edgeStore es) []
          (WSym.imark :: (stateStore states ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ WSym.ssep :: WSym.xmark :: trailer))) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys A).edges) ∧
      (A.edges.Nodup → es.Nodup) ∧
      (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A) ∧
      es = insertAll cands A.edges :=
  Proofs.Computability.Pds.Store.satRound_machine states A sys RB SC HD W trailer w hrule hHD
    hes hcs hstates hroots

/-- **What the round does with the driver's store**: inserting the records into the frozen table
gives `Saturation.satStep`'s edge set, member for member. -/
theorem driver_insertAll_satStep (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (cands : List (Edge (Nat ⊕ Nat) Nat))
    (hc : ∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A)
    (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll cands A.edges ↔ x ∈ (Saturation.satStep states sys A).edges :=
  Proofs.Computability.Pds.Store.driver_insertAll_satStep states sys A cands hc x

theorem ruleListSetupBound_def (SM SL RS CT : Nat) :
    ruleListSetupBound SM SL RS CT = SM + SL + 2 * RS + 4 * CT + 16 := rfl

theorem ruleListStepBound_def (SM SL RS CT SC HD : Nat) :
    ruleListStepBound SM SL RS CT SC HD
      = 2 * SM + 2 * SL + 2 * RS + 2 * CT + 2 * SC + HD + 17 := rfl

theorem ruleListDigBound_def (SC AC : Nat) : ruleListDigBound SC AC = 2 * SC + AC + 5 := rfl

theorem ruleListHaltBound_def (SM SL AC : Nat) :
    ruleListHaltBound SM SL AC = AC + SM + SL + 10 := rfl

theorem ruleListFinishBound_def (SM SL AC SC : Nat) :
    ruleListFinishBound SM SL AC SC = ruleListDigBound SC AC + ruleListHaltBound SM SL AC :=
  rfl

theorem ruleListLoopBound_def (SM SL RS CT SC HD AC RB K : Nat) :
    ruleListLoopBound SM SL RS CT SC HD AC RB K
      = K * (ruleListStepBound SM SL RS CT SC HD + RB) + ruleListDigBound SC AC := rfl

theorem ruleListBound_def (SM SL RS CT SC HD AC RB K : Nat) :
    ruleListBound SM SL RS CT SC HD AC RB K
      = ruleListLoopBound SM SL RS CT SC HD AC RB K + ruleListHaltBound SM SL AC := rfl

theorem roundTransferBound_def (SM SL AC CP : Nat) :
    roundTransferBound SM SL AC CP = 2 * CP + SM + SL + AC + 15 := rfl

theorem satRoundBound_def (SM SL RS CT SC HD AC RB K CP W NE NC : Nat) :
    satRoundBound SM SL RS CT SC HD AC RB K CP W NE NC
      = ruleListSetupBound SM SL RS CT + ruleListLoopBound SM SL RS CT SC HD AC RB K
        + roundTransferBound SM SL AC CP + unionBound W NE NC := rfl

/-! ## The bounded iteration

A round leaves its table on the store stack and, in the frame, the declaration records, the
system's own canonically encoded rule list, the round's mark, the carried count and the trailer —
the next round's entry with only the table region missing. The iteration's turn closes that gap:
it moves the round's table **into** the frame in order, keeps the one encoded rule list, and reads
one unit of the carried count to decide whether another round follows.

The count is supplied **encoded**, as data on the frame. Generating it from the raw input is a
different obligation and is not discharged here. -/

/-- **Another round**: the round's table moved from the store stack into the frame in order, the
rule list and the declarations handed back, and the count one unit shorter — the round entry
again, with the store stack empty. -/
theorem iterStep_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (m : Nat)
    (tbl trailer : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ iterDigBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length
          + iterStepBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length tbl.length ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat (m + 1)).map WSym.tok) trailer) []))
        (wcfg .dv0 w' (wska [] [] [] []
          (iterEntry states sys tbl ((encNat m).map WSym.tok) trailer) [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.iterStep_run states sys m tbl trailer w

/-- **The count spent**: the frame handed back exactly as it came, and the machine halts with the
last round's table on the store stack. -/
theorem iterStop_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (tbl trailer : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ iterDigBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length
          + iterStopBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) :=
  Proofs.Computability.Pds.Store.iterStop_run states sys tbl trailer w htr

/-- **One round's run, from the round theorem**: how a caller discharges `roundRuns` for a table,
with the round's charge and the table's record bound supplied as caps for the candidate lists the
round can produce. -/
theorem roundRuns_of_satRound (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (B : Automaton (Nat ⊕ Nat) Nat) (RB SC HD W RD TB : Nat) (trailer : List WSym)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states B RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hesW : ∀ x ∈ B.edges, (encEdge x).length ≤ W)
    (hcs : ∀ r ∈ sys.rules, ∀ T ∈ Obligation.ruleSets states B r,
      (encEdge ⟨Sum.inl r.source, r.pop, T⟩).length ≤ W)
    (hstates : ∀ e ∈ B.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hnd : B.edges.Nodup)
    (hRD : ∀ cs : List (Edge (Nat ⊕ Nat) Nat),
      (∀ e, e ∈ cs ↔ e ∈ Saturation.satCandidates states sys B) →
      satRoundBound (stateStore states).length (edgeStore B.edges).length
          ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
          (sys.rules.length * SC) RB sys.rules.length
          ((encListWith encRule sys.rules).map WSym.tok).length W B.edges.length cs.length
        ≤ RD)
    (hTB : ∀ cs : List (Edge (Nat ⊕ Nat) Nat),
      (∀ e, e ∈ cs ↔ e ∈ Saturation.satCandidates states sys B) →
      (edgeStore (insertAll cs B.edges)).length ≤ TB) :
    roundRuns states sys RD TB trailer B :=
  Proofs.Computability.Pds.Store.roundRuns_of_satRound states sys B RB SC HD W RD TB trailer
    hrule hHD hesW hcs hstates hroots hnd hRD hTB

/-- **The bounded iteration.** For an arbitrary carried count, the machine runs exactly that many
rounds — each against the table the previous one left, read from the frame as its own snapshot —
and halts with the last round's table on the store stack and the frame, the one encoded rule list
and the trailer handed back exactly as they came. What it leaves denotes
`Saturation.saturate states sys A k`, member for member, duplicate-free and inside the uniform
record bound `TB`.

`RD` is one round's charge and `TB` the bound on the intermediate tables; both are uniform over
the rounds, which is what `roundRuns` being assumed for every table the iteration reaches
means. -/
theorem satIter_machine (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (RD TB k : Nat) (trailer : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satIterBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length TB RD k ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys ((encNat k).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A k).edges) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB :=
  Proofs.Computability.Pds.Store.satIter_machine states sys A RD TB k trailer w htr P hruns
    hclosed
    hA hnd hTB

/-- **And a sufficient count needs no stability test.** If the rounds have stopped changing the
table by round `k` — which is what a fixed sufficient bound buys — then what the machine leaves
holds every edge of **every** later round: another round adds nothing.

This is a conditional statement about `Saturation.saturate`. It assumes the stability; it does not
decide it, and it is not a reachability or acceptance claim. -/
theorem satIter_fixed (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (k : Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (hes : ∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A k).edges)
    (hstable : ∀ x ∈ (Saturation.satStep states sys (Saturation.saturate states sys A k)).edges,
      x ∈ (Saturation.saturate states sys A k).edges) :
    ∀ (n : Nat) (x : Edge (Nat ⊕ Nat) Nat),
      x ∈ (Saturation.saturate states sys A (k + n)).edges → x ∈ es :=
  Proofs.Computability.Pds.Store.satIter_fixed states sys A k es hes hstable

/-- **At the finite-universe bound, what the machine leaves is the fixed point.** The edge
universe over the declared states and the system's letters is finite, and
`Saturation.satClosed_saturate_of_le` says every round at or past
`|states| · (|letters| · 2 ^ |states|)` is saturated for the system. Carry that many rounds and
the table the machine halts with denotes a `Saturation.SatClosed` automaton, member for member —
no stability test needed, which is what a valid fixed bound buys.

This bounds **rounds**. It is not a time bound, not a reachability claim and not a
complexity-class claim: the fuel is still supplied encoded, and the work inside a round is charged
separately by `RD`. -/
theorem satIter_satClosed (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (RD TB K : Nat)
    (trailer : List WSym) (w : WSt) (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hK : states.length * (letters.length * 2 ^ states.length) ≤ K) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satIterBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length TB RD K ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys ((encNat K).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A K).edges) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A K) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB :=
  Proofs.Computability.Pds.Store.satIter_satClosed states letters sys A RD TB K trailer w htr P
    hruns hclosed hA hnd hTB huniv hsource hpop hroots hK

theorem iterDigBound_def (SM CP : Nat) : iterDigBound SM CP = SM + CP + 4 := rfl

theorem iterStepBound_def (SM CP TB : Nat) :
    iterStepBound SM CP TB = SM + CP + 2 * TB + 7 := rfl

theorem iterStopBound_def (SM CP : Nat) : iterStopBound SM CP = SM + CP + 5 := rfl

theorem satIterBound_def (SM CP TB RD K : Nat) :
    satIterBound SM CP TB RD K
      = K * (iterDigBound SM CP + iterStepBound SM CP TB + RD + 1)
        + (iterDigBound SM CP + iterStopBound SM CP) := rfl

/-! ## The fuel, computed on the machine

The saturation loop reads its round count off the frame. This section **computes** that count on
the same machine, from the canonical data the instance already carries.

| Pass | What it reads | What it writes |
| --- | --- | --- |
| `tally` | a framed store | one `u` per record — the number, off the records |
| `dbl` | a unary number | the same number twice over |
| `tick` | a counter | one unit spent, or the exit |

Three counted loops: one doubling a declaration (`2 ^ |states|`), one copy of that a letter
(`|letters| · 2 ^ |states|`), one copy of **that** a declaration. The product is
`Saturation.satClosed_saturate_of_le`'s own round bound, so the loop that follows needs no
stability test.

**Where the letter scope comes from**, stated plainly: the letters arrive as a canonical counted
letter region — `letterStore letters`, the encoding the replacement-word machinery already uses —
between the rule list and the trailer, and the generator counts its records. That region is part
of the **prepared** query data; reading it out of a raw query is the validator's job and is not
done here. -/

/-- **The tally pass, run**: a framed store moved aside and its records counted, one `u` per
record separator. -/
theorem tally_run {src dst cnt : WStk} {self cont : WLbl}
    (hL : wProgram self = tally src dst cnt self cont) (h1 : src ≠ dst) (h2 : src ≠ cnt)
    (h3 : dst ≠ cnt) {tl after : List WSym} (hm : StopMark tl after)
    (xs : List WSym) (hxs : ∀ x ∈ xs, x ≠ WSym.ssep) (w : WSt) (s : WStk → List WSym)
    (hs : s src = xs ++ tl) :
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update (Function.update s src after)
        dst (xs.reverse ++ s dst)) cnt
        (List.replicate (xs.count WSym.sep) (WSym.tok Tok.u) ++ s cnt))) :=
  Proofs.Computability.Pds.Store.tally_run hL h1 h2 h3 hm xs hxs w s hs

/-- **The doubling pass, run**: a unary number read off one stack and written twice onto
another. -/
theorem dbl_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = dbl src dst self cont) (hne : src ≠ dst) (x : WSym) (n : Nat)
    (w : WSt) (s : WStk → List WSym) (hs : s src = List.replicate n x) :
    ∃ (w' : WSt), RunsTo wProgram (n + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update s src []) dst
        (List.replicate (2 * n) x ++ s dst))) :=
  Proofs.Computability.Pds.Store.dbl_run hL hne x n w s hs

/-- **The doubling loop**: one pass a declaration, each linear in the value it doubles, so the
loop's whole cost is three times the growth it produces plus three a turn. -/
theorem doubleLoop_run (W n : Nat) (kb sb ca cb ou ob pb : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j + 3 * n ≤ 3 * (n * 2 ^ W) + 3 * W + 1 ∧
      RunsTo wProgram j
        (wcfg .fg5 w (wska (List.replicate W (WSym.tok Tok.u)) kb
          (List.replicate n (WSym.tok Tok.u)) sb ca cb ou ob [] pb))
        (wcfg .fg8 w' (wska [] kb (List.replicate (n * 2 ^ W) (WSym.tok Tok.u)) sb ca cb ou ob
          [] pb)) :=
  Proofs.Computability.Pds.Store.doubleLoop_run W n kb sb ca cb ou ob pb w

/-- **The first multiplication**: one copy of `2 ^ |states|` per letter. -/
theorem mul1_run (L M a : Nat) (ky sb ca cb ob pb : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ L * (2 * M + 3) + 1 ∧
      RunsTo wProgram j
        (wcfg .fg8 w (wska ky (List.replicate a (WSym.tok Tok.u))
          (List.replicate M (WSym.tok Tok.u)) sb ca cb
          (List.replicate L (WSym.tok Tok.u)) ob [] pb))
        (wcfg .fg11 w' (wska ky (List.replicate (a + L * M) (WSym.tok Tok.u))
          (List.replicate M (WSym.tok Tok.u)) sb ca cb [] ob [] pb)) :=
  Proofs.Computability.Pds.Store.mul1_run L M a ky sb ca cb ob pb w

/-- **The second multiplication**: one copy of that per declaration. -/
theorem mul2_run (W M a : Nat) (sb ca cb ou ob pb : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ W * (2 * M + 3) + 1 ∧
      RunsTo wProgram j
        (wcfg .fg14 w (wska (List.replicate W (WSym.tok Tok.u))
          (List.replicate M (WSym.tok Tok.u)) (List.replicate a (WSym.tok Tok.u)) sb ca cb ou ob
          [] pb))
        (wcfg .fg17 w' (wska [] (List.replicate M (WSym.tok Tok.u))
          (List.replicate (a + W * M) (WSym.tok Tok.u)) sb ca cb ou ob [] pb)) :=
  Proofs.Computability.Pds.Store.mul2_run W M a sb ca cb ou ob pb w

/-- **The fuel, computed.** From the prepared canonical query regions — the declaration records,
the edge snapshot, the system's counted rule list, the canonical letter records and a trailer,
with **no fuel** anywhere — to the saturation loop's own entry, with the count
`|states| · (|letters| · 2 ^ |states|)` written where that loop reads it.

Both factors are read off the records themselves; the exponential is produced by the doubling
loop. The letter records are handed back below everything the rounds touch, and the bound is in
terms of the input regions' lengths and those two counts. -/
theorem fuelGen_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (letters : List Nat) (trailer : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters trailer) [] [] [] [] []))
        (wcfg .it0 w' (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys
            ((encNat (states.length * (letters.length * 2 ^ states.length))).map WSym.tok)
            (letterStore letters ++ WSym.ssep :: trailer)) [])) :=
  Proofs.Computability.Pds.Store.fuelGen_run states sys A letters trailer w htr

/-- **One run, from the prepared canonical query regions to a saturated edge store.** The machine
counts the declarations and the letters off their own records, doubles once per declaration,
multiplies twice, writes the count where the saturation loop reads it, and runs that many rounds.

What it halts with denotes `Saturation.saturate` at the finite-universe round bound, which
`Saturation.satClosed_saturate_of_le` makes `Saturation.SatClosed` — a saturated store, member for
member, duplicate-free, with the rule list, the letter records and the trailer handed back.

This is **not** an end-to-end query decision: nothing here reads a raw query, decides acceptance,
or claims a complexity class. The time bound is explicit and exponential in the declaration count,
as the fuel itself is. -/
theorem satQuery_machine (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (RD TB : Nat)
    (trailer : List WSym) (w : WSt) (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B →
      roundRuns states sys RD TB (letterStore letters ++ WSym.ssep :: trailer) B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length
          + satIterBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length TB RD
              (states.length * (letters.length * 2 ^ states.length)) ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters trailer) [] [] [] [] []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok)
            (letterStore letters ++ WSym.ssep :: trailer)) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))).edges) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB :=
  Proofs.Computability.Pds.Store.satQuery_machine states letters sys A RD TB trailer w htr P
    hruns hclosed hA hnd hTB huniv hsource hpop hroots

theorem fuelDigBound_def (SM SL RS LS : Nat) :
    fuelDigBound SM SL RS LS = SM + SL + RS + LS + 4 := rfl

theorem fuelDoubleBound_def (W : Nat) : fuelDoubleBound W = 3 * 2 ^ W + 3 * W + 1 := rfl

theorem fuelMulBound_def (M N : Nat) : fuelMulBound M N = N * (2 * M + 3) + 1 := rfl

theorem fuelFrameBound_def (SM SL RS LS K : Nat) :
    fuelFrameBound SM SL RS LS K = SM + SL + RS + LS + K + 10 := rfl

theorem fuelGenBound_def (SM SL RS LS W L : Nat) :
    fuelGenBound SM SL RS LS W L
      = fuelDigBound SM SL RS LS + 1 + fuelDoubleBound W
        + fuelMulBound (2 ^ W) L + (2 ^ W + 1)
        + (2 * SM + 2)
        + fuelMulBound (L * 2 ^ W) W + (L * 2 ^ W + 1)
        + fuelFrameBound SM SL RS LS (W * (L * 2 ^ W)) := rfl

/-! ## The acceptance decision

After saturation, a query is decided by one question: reading the initial stack word from the
initial control state, is there an obligation set that is **entirely final**? The suffix table the
word machinery builds holds those sets, one slot per declaration, as masks
(`word_leadTable`'s `LayerDen`). This section decides that slot.

The final mask is not supplied: the **same writer** the edge machinery uses produces it from the
final-state declarations, and its return is dispatched on the acceptance mark. Then, one
declaration at a time and one set at a time: a set bit the final mask does not carry clears the
flag, a record's separator with the flag still set accepts, and the entry's own end — no sets at
all — rejects. An empty obligation set has no set bits, so it accepts.

The answer is a token on the key stack: `s` accepted, `u` rejected. -/

/-- **One set, walked against the final mask.** -/
theorem ayBits_run (finals states : List (Nat ⊕ Nat)) (m : List Bool)
    (hm : m.length = states.length) (ok : Bool) (rest fb ob st : List WSym) (w : WSt) :
    ∃ (w' : WSt), w'.eq = (ok && decide (∀ q ∈ maskOf states m, q ∈ finals)) ∧
      RunsTo wProgram states.length
        (wcfg .ay0 { sym := w.sym, eq := ok, hit := w.hit }
          (wska [] [] st [] (maskSyms m ++ WSym.sep :: rest) []
            (maskSyms (maskFor states finals) ++ fb) ob [] []))
        (wcfg .ay0 w' (wska [] [] st [] (WSym.sep :: rest) [] fb
          ((maskSyms (maskFor states finals)).reverse ++ ob) [] [])) :=
  Proofs.Computability.Pds.Store.ayBits_run finals states m hm ok rest fb ob st w

/-- **The final mask, written from the final-state declarations** — the same writer the edge
machinery uses, dispatched into the decision. -/
theorem maskY_run (states finals : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore finals).length KQ finals.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore finals) []
          (stateStore states ++ WSym.ssep :: WSym.ymark :: rest) [] [] [] [] []))
        (wcfg .ay0 { sym := some WSym.ymark, eq := true, hit := w'.hit }
          (wska [] [] (stateStore finals) [] rest []
            (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] [])) :=
  Proofs.Computability.Pds.Store.maskY_run states finals KQ rest w hKQ

/-- **The entry, decided.** One obligation set at a time: the first that is entirely final
accepts, the entry's own end rejects. -/
theorem ayLoop_run (states finals : List (Nat ⊕ Nat)) (ms : List (List Bool))
    (hms : ∀ m ∈ ms, m.length = states.length) (rest st : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ acceptBound states.length ms.length (storeSyms (ms.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .ay0 { sym := w.sym, eq := true, hit := w.hit }
          (wska [] [] st [] (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) []
            (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] []))
        (whlt w' (wska [bitSym (decide (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ finals))] []
          st [] rest [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.ayLoop_run states finals ms hms rest st w

/-- **The acceptance pass**: from canonical regions only — the final-state declarations, the
declaration records, the acceptance mark and the initial state's obligation entry — to the
answer, with the final-state declarations and the **trailer** preserved. -/
theorem accept_run (states finals : List (Nat ⊕ Nat)) (ms : List (List Bool)) (KQ : Nat)
    (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hms : ∀ m ∈ ms, m.length = states.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore finals).length KQ finals.length
          + acceptBound states.length ms.length (storeSyms (ms.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore finals) []
          (stateStore states ++ WSym.ssep :: WSym.ymark
            :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest)) [] [] [] [] []))
        (whlt w' (wska [bitSym (decide (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ finals))] []
          (stateStore finals) [] rest [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.accept_run states finals ms KQ rest w hKQ hms

/-- **A layer's slot, read off its denotation**: what `word_leadTable` proves of the whole layer,
for the one declaration the query starts from. This is the interface the acceptance pass takes —
the entry it decides is exactly that slot. -/
theorem layerDen_mem (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (out : List (List (List Bool)))
    (h : LayerDen states out ent) (q : Nat ⊕ Nat) (ms : List (List Bool))
    (hq : (q, ms) ∈ states.zip out) :
    ∀ T, T ∈ ent q ↔ ∃ b ∈ ms, T = maskOf states b :=
  Proofs.Computability.Pds.Store.layerDen_mem states ent out h q ms hq

/-- **And the answer is the repository's acceptance semantics.** Given that the entry denotes the
initial state's obligation sets — which is what a layer slot denotes — the machine's Boolean is
`Saturation.acceptsCheck A q₀ word`, which `Saturation.acceptsCheck_eq_true_iff` makes
`A.Accepts q₀ word` exactly.

Nothing is computed in Lean: the entry is the suffix table's own slot, the final mask is written
by the machine from the final-state declarations, and the answer is the token the machine halts
with. -/
theorem accepts_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (word : List Nat) (ms : List (List Bool)) (KQ : Nat)
    (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hms : ∀ m ∈ ms, m.length = states.length)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states) (hq0 : q0 ∈ states)
    (hden : ∀ T, T ∈ Obligation.leadSetsDp states A q0 word ↔ ∃ b ∈ ms, T = maskOf states b) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore A.final).length KQ A.final.length
          + acceptBound states.length ms.length (storeSyms (ms.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore A.final) []
          (stateStore states ++ WSym.ssep :: WSym.ymark
            :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest)) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          rest [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.accepts_machine states A q0 word ms KQ rest w hKQ hms hstates
    hq0 hden

theorem acceptStepBound_def (W : Nat) : acceptStepBound W = 2 * W + 2 := rfl

theorem acceptBound_def (W NM EN : Nat) :
    acceptBound W NM EN = NM * acceptStepBound W + 2 * EN + 2 * W + 10 := rfl

/-! ## The word run, coupled to the acceptance decision

`word_leadTable` leaves the **whole** suffix table on the store stack, as a serialized layer: one
store per declared state, each store the obligation sets that reading the word leads to, as masks.
The acceptance pass decides **one** slot. This section is the join.

The selection is keyed, and keyed by a record, not by an index: the same mask writer the edge
machinery uses writes the one-state mask of the canonical encoded initial control tag against the
declaration records, so `Sum.inl 1` and `Sum.inr 1` are told apart by their encodings. The
selection scan then walks the layer with that mask on the key stack, keeping the store a set bit
names and dropping the stores the clear bits name; the mask has one bit per declaration and the
layer one store per declaration, so the scan stops exactly where the layer ends.

What survives is laid where the acceptance pass reads its entry, with the final-state declarations
on the store stack, a second copy of the declaration records on the frame and the trailer
untouched below. Nothing — no index, no slot, no mask, no answer — is computed in Lean. -/

/-- **The initial state's slot, selected by its own tag.** For a duplicate-free declaration list
the mask of one declaration selects exactly one store, and it is the store the declaration list
pairs that declaration with — which is the pairing `LayerDen` speaks of, so `layerDen_mem` turns
this into the hypothesis the acceptance pass takes. -/
theorem selectStores_maskFor_single (q0 : Nat ⊕ Nat) :
    ∀ (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))),
      stores.length = states.length → states.Nodup → q0 ∈ states →
      ∃ ms, selectStores (maskFor states [q0]) stores = [ms] ∧ (q0, ms) ∈ states.zip stores :=
  Proofs.Computability.Pds.Store.selectStores_maskFor_single q0

/-- The selection never grows: a slot's records are part of the serialized layer. This is what
charges the handoff and the acceptance pass in the layer's own size. -/
theorem selSyms_length_le :
    ∀ (bits : List Bool) (stores : List (List (List Bool))),
      (selSyms bits stores).length ≤ (layerSyms stores).length :=
  Proofs.Computability.Pds.Store.selSyms_length_le

/-- **The key mask, written from the encoded initial control tag** — the mask writer of
`mask_run`, with the coupling's mark for its return instead of the acceptance mark. -/
theorem maskZ_run (states tgt : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore tgt).length KQ tgt.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore tgt) []
          (stateStore states ++ WSym.ssep :: WSym.zmark :: rest) [] [] [] [] []))
        (wcfg .kg0 w' (wska [] [] (stateStore tgt) [] rest []
          (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] [])) :=
  Proofs.Computability.Pds.Store.maskZ_run states tgt KQ rest w hKQ

/-- **The keyed selection scan.** One bit a store: the store a set bit names is kept on the output
stack **in order**, the stores the clear bits name are dropped, and what is left of the frame is
reached exactly when the mask runs out. -/
theorem kgSel_run :
    ∀ (bits : List Bool) (stores : List (List (List Bool))), bits.length = stores.length →
      ∀ (rest sel drp : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt) (drp' : List WSym),
        j ≤ coupleSelBound (layerSyms stores).length stores.length ∧
        drp'.length ≤ (layerSyms stores).length + drp.length ∧
        RunsTo wProgram j
          (wcfg .kg4 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] sel [] []
            drp))
          (wcfg .kg7 w' (wska [] [] [] [] rest [] ((selSyms bits stores).reverse ++ sel) [] []
            drp')) :=
  Proofs.Computability.Pds.Store.kgSel_run

/-- **The word run's exit, coupled to the acceptance decision.** From the configuration the word
machinery leaves at its finish — the suffix table on the store stack, the declaration records
parked, the frozen edge store in hand — with the coupling's mark, the canonical encoded initial
control tag, the final-state declarations and the trailer on the frame, the machine selects the
initial state's slot and halts with the acceptance answer, the trailer untouched.

The slot is named only by `selectStores`: which store the tag's own mask keeps. No index and no
contents are supplied. -/
theorem couple_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (word : List Nat) (stores : List (List (List Bool)))
    (slot : List (List Bool)) (KQ NB : Nat) (trailer : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hsel : selectStores (maskFor states [q0]) stores = [slot])
    (hslot : ∀ m ∈ slot, m.length = states.length) (hNB : slot.length ≤ NB)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states) (hq0 : q0 ∈ states)
    (hden : ∀ T, T ∈ Obligation.leadSetsDp states A q0 word ↔ ∃ b ∈ slot, T = maskOf states b) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ coupleBound states.length (stateStore states).length (edgeStore A.edges).length
            (stateStore [q0]).length (layerSyms stores).length (stateStore A.final).length
            KQ NB A.final.length ∧
      RunsTo wProgram j
        (wcfg .g18 w (wska [] (stateStore states).reverse (layerSyms stores)
          (stateStore states).reverse
          (WSym.zmark :: (stateStore [q0] ++ WSym.ssep
            :: (stateStore A.final ++ WSym.ssep :: trailer))) [] []
          (edgeStore A.edges).reverse [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          trailer [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.couple_run states A q0 word stores slot KQ NB trailer w hKQ
    hlenS hsel hslot hNB hstates hq0 hden

/-- **The canonical initial stack word to the acceptance answer, in one bounded run.**

The inputs are the prepared canonical regions and nothing else: the declaration records, the edge
store, the canonical word framed last letter first, the coupling's mark, the canonical encoded
initial control tag, the final-state declarations and the trailer, with the base layer on the store
stack. The machine builds the suffix table (`word_pre_machine`), selects the initial state's slot
by the tag, decides it (`accepts_machine`), and halts with `Saturation.acceptsCheck A q0 word` —
which `Saturation.acceptsCheck_eq_true_iff` makes `A.Accepts q0 word` exactly.

`hnd` is the only new assumption against the word run's own: the declaration list is
duplicate-free, which is what makes one declaration's mask select one slot. -/
theorem wordAccept_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (stores : List (List (List Bool))) (trailer : List WSym) (w : WSt)
    (hnd : states.Nodup) (hq0 : q0 ∈ states)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup (Obligation.baseTable states)))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ wordBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW word.length
          + coupleBound states.length (stateStore states).length (edgeStore A.edges).length
              (stateStore [q0]).length SP (stateStore A.final).length KQ (2 ^ states.length)
              A.final.length ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore word.reverse ++ WSym.ssep :: (WSym.zmark
              :: (stateStore [q0] ++ WSym.ssep
                :: (stateStore A.final ++ WSym.ssep :: trailer)))))) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          trailer [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.wordAccept_machine states A q0 NT ST SS KQ WG STL ME SLM SQ K LT
    SP SW word stores trailer w hnd hq0 hstates hW hKQ hlenS hok hndS hden hSPs hSPcap hSW hcs

theorem coupleSelBound_def (L NS : Nat) : coupleSelBound L NS = L + NS + 1 := rfl

theorem coupleMoveBound_def (NS SM TB TG L FN : Nat) :
    coupleMoveBound NS SM TB TG L FN
      = TB + 3 * TG + 6 * SM + 4 * L + 2 * NS + 2 * FN + coupleSelBound L NS + 26 := rfl

theorem coupleBound_def (NS SM TB TG L FN KQ NB FL : Nat) :
    coupleBound NS SM TB TG L FN KQ NB FL
      = coupleMoveBound NS SM TB TG L FN + maskBound NS TG KQ 1
        + (maskBound NS FN KQ FL + acceptBound NS NB L) := rfl

/-! ### What the coupling does not do

`wordAccept_machine` is a **query decided from prepared regions**: the word, the declarations, the
edge store, the finals and the initial control tag. The section below wires it to the saturation
exit; what is still missing after that, named:

1. **The raw-query validator handoff.** The regions are the prepared canonical ones, as everywhere
   in this topic. Reading them out of a raw query is [the validator's](../../../../docs/projects/computability/pds-validator.md) job and
   is not built.
2. **Any complexity-class statement.** The coupling's own charge is linear in the layer, the
   declarations and the tag; the word run's is polynomial in those and the word, with the single
   exponential the canonical store cap carries; the saturation before it is charged separately and
   is exponential in the declaration count. No EXPTIME claim follows.

Neither is built, and nothing claims them. -/

/-! ## The prepared query, end to end

The saturation leaves a saturated edge store on the store stack; the word-and-acceptance run takes
a canonically encoded word to the exact Boolean of `Automaton.Accepts`. This section is the join,
on the same machine.

The query's own regions ride below the generator's frame with the **query's mark** at their head:
the canonically encoded stack word, the coupling's mark, the encoded initial control tag, the
final-state declarations and the trailer. Two dispatches make the join, and neither costs a
transition, because both are nested in statements the machine already executes:

* the generator (`.fg18`/`.fg20`) takes that mark off the trailer and writes it back **above** the
  letter records, next to the count's own terminator;
* the iteration's stop (`.ith0`) reads it there and hands over to the query's transfer instead of
  halting — and with no mark, puts the symbol back and halts exactly as before.

The transfer then drops the spent rule list and the letter records, moves the saturated table into
the word driver's own edge region and lays the declaration records down twice: the word startup's
entry. Nothing that the machine should compute is supplied — no fuel, no saturated table, no base
layer, no reversed word, no slot, no mask, no answer. -/

/-- **The query's handoff**, from the stop's dispatch to the word startup's own entry. -/
theorem queryPre_run (sms rl ls tbl qt : List WSym) (w : WSt)
    (hls : ∀ x ∈ ls, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ queryMoveBound sms.length tbl.length rl.length ls.length ∧
      RunsTo wProgram j
        (wcfg .qc0 w (wska [] [] tbl sms.reverse (ls ++ WSym.ssep :: qt) rl.reverse [] [] [] []))
        (wcfg .k0 w' (wska [] [] [] []
          (sms ++ WSym.ssep :: (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: qt)))
          [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.queryPre_run sms rl ls tbl qt w hls

/-- **The count spent with a query's mark below it**: the mark is consumed and the saturated table,
the declaration records, the spent rule list and the query's regions are handed to the transfer —
one transition past the iteration's own dig. -/
theorem iterStop_cont (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (tbl trailer : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (iterDigBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length + 1)
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) (WSym.vmark :: trailer)) []))
        (wcfg .qc0 w' (wska [] [] tbl (stateStore states).reverse trailer
          ((encListWith encRule sys.rules).map WSym.tok).reverse [] [] [] [])) :=
  Proofs.Computability.Pds.Store.iterStop_cont states sys tbl trailer w

/-- **The generator, with the query's mark carried above the letter records.** The same run at the
same charge as `fuelGen_run`: the mark is lifted to where the iteration's stop can read it in one
transition. -/
theorem fuelGenQ_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (letters : List Nat) (rest : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (genFrame states sys A letters (WSym.vmark :: rest)) [] [] [] [] []))
        (wcfg .it0 w' (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys
            ((encNat (states.length * (letters.length * 2 ^ states.length))).map WSym.tok)
            (WSym.vmark :: (letterStore letters ++ WSym.ssep :: rest))) [])) :=
  Proofs.Computability.Pds.Store.fuelGenQ_run states sys A letters rest w

/-- **The rounds alone**: the iteration's loop from the carried count to the spent one, with the
stop's dispatch left to the caller — the halt, or the query's handoff. -/
theorem satIter_rounds (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (RD TB : Nat)
    (trailer : List WSym) (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩) :
    ∀ (k : Nat) (B : Automaton (Nat ⊕ Nat) Nat) (w : WSt), P B → B.edges.Nodup →
      (edgeStore B.edges).length ≤ TB →
      ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
        j ≤ satRoundsBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length TB RD k ∧
        RunsTo wProgram j
          (wcfg .it0 w (wsk [] [] (edgeStore B.edges) []
            (iterFrame states sys ((encNat k).map WSym.tok) trailer) []))
          (wcfg .it0 w' (wsk [] [] (edgeStore es) []
            (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
        (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys B k).edges) ∧
        es.Nodup ∧ (edgeStore es).length ≤ TB :=
  Proofs.Computability.Pds.Store.satIter_rounds states sys RD TB trailer P hruns hclosed

/-- **From a canonically encoded word to the acceptance answer, in one run.** The startup turns the
word around, the builder writes the base layer, the driver computes the suffix table, the coupling
selects the initial state's slot and the acceptance pass decides it. -/
theorem canonWord_accept (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (trailer : List WSym) (w : WSt)
    (hnd : states.Nodup) (hq0 : q0 ∈ states)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hLT : ∀ γ ∈ word, (encNat γ).length ≤ LT)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ wordPrepBound (stateStore states).length (edgeStore A.edges).length LT
            (letterStore word.reverse).length word.length
          + (baseBound states.length (stateStore states).length KQ
            + (wordBound states.length NT ST (stateStore states).length SS KQ WG
                (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
                (2 ^ states.length) K SW word.length
              + coupleBound states.length (stateStore states).length (edgeStore A.edges).length
                  (stateStore [q0]).length SP (stateStore A.final).length KQ
                  (2 ^ states.length) A.final.length)) ∧
      RunsTo wProgram j
        (wcfg .k0 w (wska [] [] [] [] (startFrame states A q0 word trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          trailer [] [] [] [] [])) :=
  Proofs.Computability.Pds.Store.canonWord_accept states A q0 NT ST SS KQ WG STL ME SLM SQ K LT
    SP SW word trailer w hnd hq0 hstates hW hKQ hSPcap hSW hLT hcs

/-- **The whole prepared query, as one bounded `RunsTo`.** From the canonical query regions and
nothing else — declarations, input edge store, rule list, letter enumeration, the query's mark, the
canonically encoded stack word, the coupling's mark, the encoded initial control tag, the finals
and the trailer — the machine computes the finite-universe round count, runs that many rounds,
hands the saturated table to the word startup, turns the word around, builds the base layer,
computes the suffix table, selects the initial state's slot by the tag and decides it, halting with
the exact Boolean `Saturation.acceptsCheck` gives for the **saturated** automaton.

The table the rounds leave is only *member-equal* to `Saturation.saturate`'s, and acceptance reads
the edges only through membership (`Saturation.acceptsCheck_edges_congr`), which is what makes the
answer the saturation's own. Both uniform obligations stay visible: `hruns` charges one round, and
`hword` charges the word-and-acceptance run for every table the rounds could reach —
`wordAccepts_of_caps` discharges it. -/
theorem query_machine (states : List (Nat ⊕ Nat)) (letters : List Nat) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat) (RD TB JW : Nat)
    (trailer : List WSym) (w : WSt) (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB
      (WSym.vmark :: (letterStore letters ++ WSym.ssep :: (wordSyms word ++ WSym.ssep
        :: WSym.zmark :: (stateStore [q0] ++ WSym.ssep
          :: (stateStore A.final ++ WSym.ssep :: trailer))))) B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hword : ∀ es : List (Edge (Nat ⊕ Nat) Nat),
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))).edges) → es.Nodup →
      (edgeStore es).length ≤ TB →
      wordAccepts states q0 word trailer JW ⟨es, A.final⟩) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ queryBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length (letterStore letters).length
            states.length letters.length TB RD
            (states.length * (letters.length * 2 ^ states.length)) JW ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (queryFrame states sys A letters q0 word trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck (Saturation.saturate states sys A
            (states.length * (letters.length * 2 ^ states.length))) q0 word)] []
          (stateStore A.final) [] trailer [] [] [] [] [])) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))) :=
  Proofs.Computability.Pds.Store.query_machine states letters sys A q0 word RD TB JW trailer w P
    hruns hclosed hA hnd hTB huniv hsource hpop hroots hword

/-- **The query's obligation, discharged from caps on a table.** The table the saturation leaves
is existential, so the caps the word run is charged against cannot be stated about it in advance;
this is how a caller supplies them for a given table, the same device `roundRuns_of_satRound` is
for a round. -/
theorem wordAccepts_of_caps (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (NT ST SS KQ WG STL ME SLM SQ K LT SP SW JW : Nat) (word : List Nat)
    (trailer : List WSym)
    (hnd : states.Nodup) (hq0 : q0 ∈ states)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hLT : ∀ γ ∈ word, (encNat γ).length ≤ LT)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K))
    (hJW : wordPrepBound (stateStore states).length (edgeStore A.edges).length LT
            (letterStore word.reverse).length word.length
          + (baseBound states.length (stateStore states).length KQ
            + (wordBound states.length NT ST (stateStore states).length SS KQ WG
                (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
                (2 ^ states.length) K SW word.length
              + coupleBound states.length (stateStore states).length (edgeStore A.edges).length
                  (stateStore [q0]).length SP (stateStore A.final).length KQ
                  (2 ^ states.length) A.final.length)) ≤ JW) :
    wordAccepts states q0 word trailer JW A :=
  Proofs.Computability.Pds.Store.wordAccepts_of_caps states A q0 NT ST SS KQ WG STL ME SLM SQ K
    LT SP SW JW word trailer hnd hq0 hstates hW hKQ hSPcap hSW hLT hcs hJW

/-- **And the answer decides reachability.** With the premises of the repository's own saturation
decision procedure — `Saturation.reaches_iff_acceptsCheck`, whose round bound is exactly the count
this machine computes — the token the run halts with is `s` precisely when the queried
configuration is reachable.

This is a statement about the **prepared** query: reading those regions out of a raw query is the
validator's job and is not done here, the two charges `RD` and `JW` are assumed uniformly, and
nothing about complexity classes follows. -/
theorem query_reaches (states : List (Nat ⊕ Nat)) (letters : List Nat) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (RD TB JW : Nat) (tgt : Config Nat Nat → Prop)
    (c : Config Nat Nat) (trailer : List WSym) (w : WSt) (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB
      (WSym.vmark :: (letterStore letters ++ WSym.ssep :: (wordSyms c.stack ++ WSym.ssep
        :: WSym.zmark :: (stateStore [(Sum.inl c.location : Nat ⊕ Nat)] ++ WSym.ssep
          :: (stateStore A.final ++ WSym.ssep :: trailer))))) B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hword : ∀ es : List (Edge (Nat ⊕ Nat) Nat),
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))).edges) → es.Nodup →
      (edgeStore es).length ≤ TB →
      wordAccepts states (Sum.inl c.location) c.stack trailer JW ⟨es, A.final⟩)
    (hroot : Saturation.NoRootTargets A)
    (hdenote : ∀ d, Saturation.configSet A d → tgt d)
    (hdenote' : ∀ d, tgt d → Saturation.configSet A d) :
    ∃ (j : Nat) (w' : WSt) (b : Bool),
      j ≤ queryBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length (letterStore letters).length
            states.length letters.length TB RD
            (states.length * (letters.length * 2 ^ states.length)) JW ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (queryFrame states sys A letters (Sum.inl c.location) c.stack trailer)
          [] [] [] [] []))
        (whlt w' (wska [bitSym b] [] (stateStore A.final) [] trailer [] [] [] [] [])) ∧
      (b = true ↔ sys.Reaches tgt c) :=
  Proofs.Computability.Pds.Store.query_reaches states letters sys A RD TB JW tgt c trailer w P
    hruns hclosed hA hnd hTB huniv hsource hpop hroots hword hroot hdenote hdenote'

theorem satRoundsBound_def (SM CP TB RD K : Nat) :
    satRoundsBound SM CP TB RD K
      = K * (iterDigBound SM CP + iterStepBound SM CP TB + RD + 1) := rfl

theorem queryMoveBound_def (SM TB RL LS : Nat) :
    queryMoveBound SM TB RL LS = RL + 2 * LS + 2 * TB + 3 * SM + 11 := rfl

theorem queryBound_def (SM SL RS LS W L TB RD K JW : Nat) :
    queryBound SM SL RS LS W L TB RD K JW
      = fuelGenBound SM SL RS LS W L + satRoundsBound SM RS TB RD K
        + (iterDigBound SM RS + 1) + queryMoveBound SM TB RS LS + JW := rfl

/-! ### What the prepared query does not do

`query_machine` and `query_reaches` are about a **prepared** query: canonical encoded regions, laid
out as `queryFrame` says. What is not claimed:

1. **Raw-query validation.** Reading the declarations, the rules, the letter scope, the input
   automaton, the word and the control tag out of a raw input, and checking that they are
   well-formed, is [the validator's](../../../../docs/projects/computability/pds-validator.md) job. This run assumes the prepared regions
   and nothing checks them here.
2. **Uniform bounds.** Two charges are **assumed** uniformly, as hypotheses: `RD` for one round
   (over every table the rounds reach) and `JW` for the word-and-acceptance run (over every table
   the rounds could leave). `roundRuns_of_satRound` and `wordAccepts_of_caps` discharge them for a
   *given* table from caps on that table; a closed-form bound in the query's own size — which is
   what a complexity statement would need — is not proved.
3. **Any complexity-class statement.** The count the machine writes is exponential in the
   declaration count, and so is the charge. Nothing here is an EXPTIME claim.

None of 1–3 is built, and nothing claims them. -/

/-! ### What the acceptance pass does not do

1. **The coupling to the word run** — built, in the section above. `accepts_machine` itself
   takes one slot as a mask store on the frame, with the final-state declarations on the store
   stack; `couple_run` selects that slot out of the whole serialized layer by the initial control
   tag and hands it over, and `wordAccept_machine` is the two in one run. `layerDen_mem` remains
   the interface between them.
2. **The raw-query validator handoff.** The regions are the prepared canonical ones, as
   everywhere in this topic.
3. **Any complexity-class statement.** The decision's own charge is linear in the entry and the
   declarations; the saturation that precedes it is charged separately and is exponential in the
   declaration count. Nothing here is an end-to-end query bound, and no EXPTIME claim follows.

None of 1–3 is built, and nothing claims them. -/

/-! ### What the fuel generator does not do

1. **Raw-query validator integration.** The letters arrive as a canonical counted letter region
   in the prepared frame. Reading that region — and the declarations, the rules and the snapshot —
   out of a **raw query** is [the validator's](../../../../docs/projects/computability/pds-validator.md) job, and composing the two
   machines is the handoff spelled out in the topic page. Not built.
2. **Acceptance.** `satQuery_machine` leaves a saturated store. Deciding a configuration against
   it is [`Checker.valid_reach_iff`](../../../../docs/projects/computability/pds-encoded-checker.md)'s business, and
   nothing here does it.
3. **Any complexity-class statement.** The generator's own bound is exponential in the declaration
   count, because the count it writes is; the round charge `RD` is assumed uniformly. Nothing here
   is a time bound for a query, and no EXPTIME claim follows.

None of 1–3 is built, and nothing claims them. -/

/-! ### What the iteration does not do

`satIter_machine` runs **exactly the rounds the carried count carries**, and `satIter_fixed` says
what a sufficient count buys. What is still not built, named:

1. **The count, from the raw input.** The fuel is supplied encoded, as data on the frame. A
   machine that *computes* the finite-universe round count from the system and the state list is
   not written; `satIter_satClosed` takes it as a hypothesis (`hK`) and the distinction is
   deliberate — `satIter_machine` claims only as many rounds as it is given.
2. **Deciding stability.** Comparing two tables on the machine is not built, and it is not
   needed: `satIter_satClosed` reaches `Saturation.SatClosed` at the finite-universe count, which
   is what a valid fixed sufficient bound buys. `satIter_fixed` is the general form, conditional
   on stability it does not decide.
3. **Acceptance.** The tabulated check on the fixed point is
   [`Checker.valid_reach_iff`](../../../../docs/projects/computability/pds-encoded-checker.md)'s business, and
   nothing here decides it.

None of 1–3 is built, and nothing claims them. No fixed point is computed, no full reachability
and no complexity-class claim. -/

/-! ### What the round does not do

`satRound_machine` is **one** round: one generation against a frozen snapshot, and one union into
the table that snapshot initialized. What is still not built, named:

1. **Bounded iteration.** The round's exit holds the new table on the store stack and, in the
   frame, the declarations, the canonically encoded rule list and the trailer — which is the next
   round's entry with the table region missing. Dropping the new table into that region is one
   order-preserving transfer (park the declarations, lay the table down, hand them back); the
   round counter and the transfer are not written.
2. **The stability test.** Deciding that a round changed nothing — which is what a fixed point
   needs — is not built. `insertAll_nodup` keeps the table duplicate-free, which is what such a
   test would compare.
3. **Acceptance**, as before: the tabulated check on the fixed point is
   [`Checker.valid_reach_iff`](../../../../docs/projects/computability/pds-encoded-checker.md)'s business, and
   nothing here decides it.

None of 1–3 is built, and nothing claims them. No fixed point, no full reachability and no
complexity-class claim. -/

/-! ## The simulation

The table the loop leaves is the saturation round's edge set, **member for member** — which is
all `Saturation`'s theorems use, since `Automaton.Accepts` depends on the edge list only through
membership. -/

theorem insertEdge_mem (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (x : Edge (Nat ⊕ Nat) Nat) : x ∈ insertEdge e es ↔ (x = e ∨ x ∈ es) :=
  Proofs.Computability.Pds.Store.insertEdge_mem e es x

theorem insertAll_mem (cs es : List (Edge (Nat ⊕ Nat) Nat)) (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll cs es ↔ (x ∈ cs ∨ x ∈ es) :=
  Proofs.Computability.Pds.Store.insertAll_mem cs es x

/-- **The table stays duplicate-free**, which is what makes it a set. -/
theorem insertAll_nodup (cs : List (Edge (Nat ⊕ Nat) Nat))
    {es : List (Edge (Nat ⊕ Nat) Nat)} (h : es.Nodup) : (insertAll cs es).Nodup :=
  Proofs.Computability.Pds.Store.insertAll_nodup cs h

/-- **Duplicate suppression**: the candidate list `[e, e]` leaves the same table as `[e]`,
because the second iteration finds the record the first one appended. -/
theorem insertAll_dup (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    insertAll [e, e] es = insertEdge e es :=
  Proofs.Computability.Pds.Store.insertAll_dup e es

/-- **The round, as a set equation**: inserting the round's candidates into the table gives
`Saturation.satStep`'s edges. -/
theorem insertAll_satStep (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll (satCandidates states sys A) A.edges ↔ x ∈ (satStep states sys A).edges :=
  Proofs.Computability.Pds.Store.insertAll_satStep states sys A x

/-- **The saturation round, on the machine's store.** The loop is run with the round's
candidates on the candidate stack and the automaton's edges as the table; the table it halts
with denotes exactly `satStep`'s edges, stays duplicate-free, and is reached within
`unionBound` transitions — a polynomial in the serialized storage, not in the input length,
because the store is not. -/
theorem satStep_run (W : Nat) (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hes : ∀ x ∈ A.edges, (encEdge x).length ≤ W)
    (hcs : ∀ x ∈ satCandidates states sys A, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ unionBound W A.edges.length (satCandidates states sys A).length ∧
      RunsTo wProgram j
        (wcfg .loop wStart
          (wsk [] [] (edgeStore A.edges) [] (edgeStore (satCandidates states sys A)) []))
        (wcfg .over w' (wsk [] [] (edgeStore es) [] [] [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (satStep states sys A).edges) ∧
      (A.edges.Nodup → es.Nodup) :=
  Proofs.Computability.Pds.Store.satStep_run W states sys A hes hcs

/-! ## Against the charged cost model

#7474 charges the round's union one edge at a time. The machine's table is that union, member
for member — so the operation the cost model pays for is the one the machine performs. -/

theorem insertAll_unionC (cmp : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat))
    (x : Edge (Nat ⊕ Nat) Nat) : x ∈ insertAll cs es ↔ x ∈ (unionC cmp es cs).value :=
  Proofs.Computability.Pds.Store.insertAll_unionC cmp cs es x

end Silmaril.Computability.Pds.Store
