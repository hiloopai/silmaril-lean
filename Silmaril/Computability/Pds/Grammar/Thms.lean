module

public import Silmaril.Computability.Pds.Grammar.Defs
import Silmaril.Proofs.Computability.Pds.Grammar

@[expose] public section

namespace Silmaril.Computability.Pds.Grammar

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## The compiler

[The header's](Defs.lean) four shape combinators build a `Field`; these four theorems make
each one **valid** for a machine whose program is written as the schema dictates — every
label hypothesis is `rfl` there. Validity is the whole interface: soundness, a linear cost
bound, an exact success run to the exit with the consumed bits reversed on the output stack
and the counters restored, and rejection within a linear bound. -/

section Compiler

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α β : Type}

/-- **The unary atom is valid.** -/
theorem unaryF_valid (L1 L2 cont : Λ) (h1 : M L1 = pairFirst L2)
    (h2 : M L2 = numSecond L1 cont) : Valid M (unaryF L1 cont) :=
  Proofs.Computability.Pds.Grammar.unaryF_valid L1 L2 cont h1 h2

/-- **The sequential product is valid**: the fields' costs add and the counters are
preserved. -/
theorem prodF_valid (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B)
    (hAB : A.exit = B.entry) : Valid M (prodF A B) :=
  Proofs.Computability.Pds.Grammar.prodF_valid A hA B hB hAB

/-- **The tagged branch is valid**: `l` takes the left field, `r` the right, both leaving at
the same exit. -/
theorem tagF_valid (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B)
    (T1 T2 : Λ) (hAB : A.exit = B.exit) (h1 : M T1 = pairFirst T2)
    (h2 : M T2 = tagSecond A.entry B.entry) : Valid M (tagF A B T1) :=
  Proofs.Computability.Pds.Grammar.tagF_valid A hA B hB T1 T2 hAB h1 h2

/-- **The counted list over an arbitrary compiled element is valid.** The element must return
to the loop (`E.exit = lp`) and the list's counter must be one the element does not touch
(`E.uses d = false`) — the distinctness that makes a dynamic counter-frame invariant
unnecessary. -/
theorem listF_valid (E : Field Λ α) (hV : Valid M E) (d : Ctr) (l1 l2 lp cont : Λ)
    (h1 : M l1 = pairFirst l2) (h2 : M l2 = numSecondCtr d l1 lp)
    (hp : M lp = loopCtr d E.entry cont) (hE : E.exit = lp) (hd : E.uses d = false) :
    Valid M (listF E d l1 cont) :=
  Proofs.Computability.Pds.Grammar.listF_valid E hV d l1 l2 lp cont h1 h2 hp hE hd

end Compiler

/-! ## The top level, and the complete-input policy -/

section TopLevel

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α : Type}

/-- **A complete encoding is accepted** at exactly `cost + 1` transitions, with the whole
input reversed on the output stack and every counter empty. -/
theorem top_success (F : Field Λ α) (hV : Valid M F) (hdone : M F.exit = finishStmt)
    {bs : List Bool} {a : α} (h : F.spec bs = some (a, [])) :
    runSteps M (F.cost a + 1) (cfg .start F.entry bs [] noCtr)
      = some (hlt .accept [] (F.enc a).reverse noCtr) :=
  Proofs.Computability.Pds.Grammar.top_success F hV hdone h

/-- **Observation equivalence for any compiled top-level machine**: it halts within
`2 * |bits| + 2` transitions on **every** bit string — truncated, odd and malformed
included — accepts **iff** the bits are a complete encoding, and on a complete encoding its
halted configuration and step count are exactly the ones `top_success` gives. -/
theorem top_decides (F : Field Λ α) (hV : Valid M F) (hdone : M F.exit = finishStmt)
    (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph Λ St), k ≤ 2 * bs.length + 2 ∧
      runSteps M k (cfg .start F.entry bs [] noCtr) = some c ∧ Halted M c ∧
      (accepts c = true ↔ langOf F bs = true) ∧
      (∀ a : α, F.spec bs = some (a, []) →
        c = hlt .accept [] (F.enc a).reverse noCtr ∧ k = F.cost a + 1) :=
  Proofs.Computability.Pds.Grammar.top_decides F hV hdone bs

end TopLevel

/-! ## Data lemmas -/

theorem length_encNum (m : Nat) : (encNum m).length = 2 * m + 2 :=
  Proofs.Computability.Pds.Grammar.length_encNum m

theorem specNum_sound (bs : List Bool) (m : Nat) (rest : List Bool)
    (h : specNum bs = some (m, rest)) : bs = encNum m ++ rest :=
  Proofs.Computability.Pds.Grammar.specNum_sound bs m rest h

theorem decCountB_length {α : Type} (D : List Bool → Option (α × List Bool)) (n : Nat)
    (bs : List Bool) (as : List α) (rest : List Bool)
    (h : decCountB D n bs = some (as, rest)) : as.length = n :=
  Proofs.Computability.Pds.Grammar.decCountB_length D n bs as rest h

theorem tokensBits_nil_iff (ts : List Tok) : tokensBits ts = [] ↔ ts = [] :=
  Proofs.Computability.Pds.Grammar.tokensBits_nil_iff ts

/-- **The list specification corresponds to `Encode.decListWith`** whenever the element's
does: the generic step that carries a compiled list over to the grammar. -/
theorem decListB_tokensBits {α β : Type} (S : List Bool → Option (α × List Bool))
    (D : List Tok → Option (β × List Tok)) (f : β → α)
    (hSD : ∀ ts, S (tokensBits ts) = (D ts).map fun p => (f p.1, tokensBits p.2))
    (ts : List Tok) :
    decListB S (tokensBits ts)
      = (Encode.decListWith D ts).map fun p => (p.1.map f, tokensBits p.2) :=
  Proofs.Computability.Pds.Grammar.decListB_tokensBits S D f hSD ts

theorem specNum_tokensBits (ts : List Tok) :
    specNum (tokensBits ts) = (Encode.decNat ts).map fun p => (p.1, tokensBits p.2) :=
  Proofs.Computability.Pds.Grammar.specNum_tokensBits ts

/-! ## The rule production, compiled

```
rule   = unary × unary × list target        the target list on counter c0
target = unary × list unary                 the push list on counter c1
```

the shape of `Encode.encRule`. Each validity proof is the combinator applied to its
element's, with every label hypothesis `rfl`. -/

theorem fLoc_valid : Valid ruleProgram fLoc :=
  Proofs.Computability.Pds.Grammar.fLoc_valid

theorem fPu_valid : Valid ruleProgram fPu :=
  Proofs.Computability.Pds.Grammar.fPu_valid

theorem fPush_valid : Valid ruleProgram fPush :=
  Proofs.Computability.Pds.Grammar.fPush_valid

theorem fTarget_valid : Valid ruleProgram fTarget :=
  Proofs.Computability.Pds.Grammar.fTarget_valid

/-- **A counted list over a composed element is valid**: the rule's target list, whose element
is the compiled target — itself a product containing a list on another counter. -/
theorem fTargets_valid : Valid ruleProgram fTargets :=
  Proofs.Computability.Pds.Grammar.fTargets_valid

theorem fSrc_valid : Valid ruleProgram fSrc :=
  Proofs.Computability.Pds.Grammar.fSrc_valid

theorem fPop_valid : Valid ruleProgram fPop :=
  Proofs.Computability.Pds.Grammar.fPop_valid

/-- **The rule production is valid.** -/
theorem fRule_valid : Valid ruleProgram fRule :=
  Proofs.Computability.Pds.Grammar.fRule_valid

theorem fRule_spec : fRule.spec = specRule := rfl

theorem fRule_enc : fRule.enc = encRuleB := rfl

theorem fRule_cost : fRule.cost = costRuleB := rfl

theorem fRule_entry : fRule.entry = RLbl.src1 := rfl

theorem fRule_exit : fRule.exit = RLbl.done := rfl

theorem fRule_lang (bs : List Bool) : langOf fRule bs = ruleLang bs := rfl

/-- **The accepting run**: exactly `costRuleB r + 1` transitions, the whole input reversed on
the output stack, every counter empty. -/
theorem ruleReader_success {bs : List Bool} {r : Nat × (Nat × List (Nat × List Nat))}
    (h : specRule bs = some (r, [])) :
    runSteps ruleProgram (costRuleB r + 1) (cfg .start RLbl.src1 bs [] noCtr)
      = some (hlt .accept [] (encRuleB r).reverse noCtr) :=
  Proofs.Computability.Pds.Grammar.ruleReader_success h

/-- **The rule machine decides complete rule encodings**, within `2 * |bits| + 2`
transitions on every bit string. -/
theorem ruleReader_decides (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph RLbl St), k ≤ 2 * bs.length + 2 ∧
      runSteps ruleProgram k (cfg .start RLbl.src1 bs [] noCtr) = some c ∧
      Halted ruleProgram c ∧
      (accepts c = true ↔ ruleLang bs = true) ∧
      (∀ r : Nat × (Nat × List (Nat × List Nat)), specRule bs = some (r, []) →
        c = hlt .accept [] (encRuleB r).reverse noCtr ∧ k = costRuleB r + 1) :=
  Proofs.Computability.Pds.Grammar.ruleReader_decides bs

theorem ruleReader_initList (bs : List Bool) :
    Turing.initList ruleReader bs = cfg .start RLbl.src1 bs [] noCtr :=
  Proofs.Computability.Pds.Grammar.ruleReader_initList bs

/-! ## Against the grammar's own decoders -/

/-- **The target specification is `Encode.decTarget`**, through the coding. -/
theorem specTarget_tokensBits (ts : List Tok) :
    specTarget (tokensBits ts)
      = (Encode.decTarget ts).map fun p => ((p.1.location, p.1.push), tokensBits p.2) :=
  Proofs.Computability.Pds.Grammar.specTarget_tokensBits ts

/-- **The rule specification is `Encode.decRule`**, through the coding — the target list
included, by the generic list correspondence. -/
theorem specRule_tokensBits (ts : List Tok) :
    specRule (tokensBits ts)
      = (Encode.decRule ts).map fun p =>
          ((p.1.source, (p.1.pop, p.1.targets.map fun t => (t.location, t.push))),
            tokensBits p.2) :=
  Proofs.Computability.Pds.Grammar.specRule_tokensBits ts

/-- **The machine's language, on coded token strings**: exactly the complete `Encode.decRule`
encodings. -/
theorem ruleLang_tokensBits (ts : List Tok) :
    ruleLang (tokensBits ts) = true
      ↔ ∃ r : Rule Nat Nat, Encode.decRule ts = some (r, []) :=
  Proofs.Computability.Pds.Grammar.ruleLang_tokensBits ts

/-- **Every encoded rule is accepted.** -/
theorem ruleLang_encRule (r : Rule Nat Nat) :
    ruleLang (tokensBits (Encode.encRule r)) = true :=
  Proofs.Computability.Pds.Grammar.ruleLang_encRule r

/-- **The rule machine against the grammar**: on the bits of a token string it halts within a
linear bound and accepts **iff** the tokens are a complete `Encode.decRule` encoding. -/
theorem ruleReader_tokensBits (ts : List Tok) :
    ∃ (k : Nat) (c : TM2.Cfg alph RLbl St), k ≤ 2 * (tokensBits ts).length + 2 ∧
      runSteps ruleProgram k (cfg .start RLbl.src1 (tokensBits ts) [] noCtr) = some c ∧
      Halted ruleProgram c ∧
      (accepts c = true ↔ ∃ r : Rule Nat Nat, Encode.decRule ts = some (r, [])) :=
  Proofs.Computability.Pds.Grammar.ruleReader_tokensBits ts

/-! ## The state production, compiled

The schema's tagged branch, with both branches the same compiled number — exactly
`Encode.encState`. -/

theorem fNum_valid : Valid stateProgram fNum :=
  Proofs.Computability.Pds.Grammar.fNum_valid

/-- **The tagged state production is valid.** -/
theorem fState_valid : Valid stateProgram fState :=
  Proofs.Computability.Pds.Grammar.fState_valid

theorem fState_spec : fState.spec = specState := rfl

theorem fState_enc : fState.enc = encStateB := rfl

theorem fState_cost : fState.cost = costStateB := rfl

theorem fState_entry : fState.entry = SLbl.t1 := rfl

theorem fState_lang (bs : List Bool) : langOf fState bs = stateLang bs := rfl

/-- **The state machine decides complete state encodings**, within `2 * |bits| + 2`
transitions. -/
theorem stateReader_decides (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph SLbl St), k ≤ 2 * bs.length + 2 ∧
      runSteps stateProgram k (cfg .start SLbl.t1 bs [] noCtr) = some c ∧
      Halted stateProgram c ∧
      (accepts c = true ↔ stateLang bs = true) ∧
      (∀ x : Nat ⊕ Nat, specState bs = some (x, []) →
        c = hlt .accept [] (encStateB x).reverse noCtr ∧ k = costStateB x + 1) :=
  Proofs.Computability.Pds.Grammar.stateReader_decides bs

theorem stateReader_initList (bs : List Bool) :
    Turing.initList stateReader bs = cfg .start SLbl.t1 bs [] noCtr :=
  Proofs.Computability.Pds.Grammar.stateReader_initList bs

/-- **The state specification is `Encode.decState`**, through the coding. -/
theorem specState_tokensBits (ts : List Tok) :
    specState (tokensBits ts) = (Encode.decState ts).map fun p => (p.1, tokensBits p.2) :=
  Proofs.Computability.Pds.Grammar.specState_tokensBits ts

theorem stateLang_tokensBits (ts : List Tok) :
    stateLang (tokensBits ts) = true
      ↔ ∃ x : Nat ⊕ Nat, Encode.decState ts = some (x, []) :=
  Proofs.Computability.Pds.Grammar.stateLang_tokensBits ts

/-- **Every encoded state is accepted.** -/
theorem stateLang_encState (x : Nat ⊕ Nat) :
    stateLang (tokensBits (Encode.encState x)) = true :=
  Proofs.Computability.Pds.Grammar.stateLang_encState x

/-! ## The whole query grammar, compiled

`Encode.encQuery`'s seven fields, wired into the schema: the labels are indexed by site, the
wiring is four functions (`numCont`, `tagBranch`, `lstCtr`/`lstElem`/`lstCont`), and the three
counters carry the three nesting depths. One lemma per shape-at-a-site, then one application
per field. -/

section AnyReader

variable {M : QLbl → TM2.Stmt alph QLbl St}

theorem fNumAt_valid (hM : ReadsQuery M) (i : NumSite) : Valid M (fNumAt i) :=
  Proofs.Computability.Pds.Grammar.fNumAt_valid hM i

theorem fStateAt_valid (hM : ReadsQuery M) (tg : TagSite) (i : NumSite)
    (h : tagBranch tg = QLbl.num i .p1) : Valid M (fStateAt tg i) :=
  Proofs.Computability.Pds.Grammar.fStateAt_valid hM tg i h

theorem fListAt_valid {α : Type} (hM : ReadsQuery M) (i : ListSite) (E : Field QLbl α)
    (hV : Valid M E) (helem : lstElem i = E.entry)
    (hexit : E.exit = QLbl.lst i .loop) (hd : E.uses (lstCtr i) = false) :
    Valid M (fListAt i E) :=
  Proofs.Computability.Pds.Grammar.fListAt_valid hM i E hV helem hexit hd

/-- **The whole query production is valid for any machine that reads the query** — the finish
is the only label it may differ at, which is what lets a validation stage inherit the
decoder. -/
theorem fQuery_valid_of (hM : ReadsQuery M) : Valid M fQuery :=
  Proofs.Computability.Pds.Grammar.fQuery_valid_of hM

/-- **The validation hook.** In any machine that reads the query, a complete encoding runs to
the finish label in exactly `costQueryB t` transitions, leaving the whole input reversed on the
output stack, the input stack empty and every counter empty. -/
theorem queryReader_hook (hM : ReadsQuery M) {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) :
    RunsTo M (costQueryB t) (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start QLbl.done [] bs.reverse noCtr) :=
  Proofs.Computability.Pds.Grammar.queryReader_hook hM h

end AnyReader

theorem readsQuery_self : ReadsQuery queryProgram :=
  Proofs.Computability.Pds.Grammar.readsQuery_self

theorem fQStates_valid : Valid queryProgram fQStates :=
  Proofs.Computability.Pds.Grammar.fQStates_valid readsQuery_self

theorem fQLetters_valid : Valid queryProgram fQLetters :=
  Proofs.Computability.Pds.Grammar.fQLetters_valid readsQuery_self

theorem fQTarget_valid : Valid queryProgram fQTarget :=
  Proofs.Computability.Pds.Grammar.fQTarget_valid readsQuery_self

/-- **The rule's target list**: a counted list whose element is a product that itself contains
a list, on the next counter down. -/
theorem fQTargets_valid : Valid queryProgram fQTargets :=
  Proofs.Computability.Pds.Grammar.fQTargets_valid readsQuery_self

theorem fQRule_valid : Valid queryProgram fQRule :=
  Proofs.Computability.Pds.Grammar.fQRule_valid readsQuery_self

theorem fQRules_valid : Valid queryProgram fQRules :=
  Proofs.Computability.Pds.Grammar.fQRules_valid readsQuery_self

theorem fQEdgeTargets_valid : Valid queryProgram fQEdgeTargets :=
  Proofs.Computability.Pds.Grammar.fQEdgeTargets_valid readsQuery_self

theorem fQEdge_valid : Valid queryProgram fQEdge :=
  Proofs.Computability.Pds.Grammar.fQEdge_valid readsQuery_self

theorem fQEdges_valid : Valid queryProgram fQEdges :=
  Proofs.Computability.Pds.Grammar.fQEdges_valid readsQuery_self

theorem fQFinal_valid : Valid queryProgram fQFinal :=
  Proofs.Computability.Pds.Grammar.fQFinal_valid readsQuery_self

theorem fQState_valid : Valid queryProgram fQState :=
  Proofs.Computability.Pds.Grammar.fQState_valid readsQuery_self

theorem fQStack_valid : Valid queryProgram fQStack :=
  Proofs.Computability.Pds.Grammar.fQStack_valid readsQuery_self

/-- **The whole query production is valid.** -/
theorem fQuery_valid : Valid queryProgram fQuery :=
  Proofs.Computability.Pds.Grammar.fQuery_valid

theorem fQuery_entry : fQuery.entry = QLbl.lst ListSite.states LPos.l1 := rfl

theorem fQuery_exit : fQuery.exit = QLbl.done := rfl

theorem fQuery_spec : fQuery.spec = specQuery := rfl

theorem fQuery_enc : fQuery.enc = encQueryB := rfl

theorem fQuery_cost : fQuery.cost = costQueryB := rfl

theorem fQuery_lang (bs : List Bool) : langOf fQuery bs = queryLang bs := rfl

/-! ### The correspondences compose like the shape -/

theorem agree_num : Agree specNum Encode.decNat :=
  Proofs.Computability.Pds.Grammar.agree_num

theorem agree_state : Agree specState Encode.decState :=
  Proofs.Computability.Pds.Grammar.agree_state

theorem agree_prod {α β : Type} {SA : List Bool → Option (α × List Bool)}
    {DA : List Tok → Option (α × List Tok)} {SB : List Bool → Option (β × List Bool)}
    {DB : List Tok → Option (β × List Tok)} (hA : Agree SA DA) (hB : Agree SB DB) :
    Agree (prodSpec SA SB) (prodD DA DB) :=
  Proofs.Computability.Pds.Grammar.agree_prod hA hB

theorem agree_list {α : Type} {S : List Bool → Option (α × List Bool)}
    {D : List Tok → Option (α × List Tok)} (h : Agree S D) :
    Agree (decListB S) (Encode.decListWith D) :=
  Proofs.Computability.Pds.Grammar.agree_list h

theorem agree_target : Agree fQTarget.spec decTargetD :=
  Proofs.Computability.Pds.Grammar.agree_target

theorem agree_rule : Agree fQRule.spec decRuleD :=
  Proofs.Computability.Pds.Grammar.agree_rule

theorem agree_edge : Agree fQEdge.spec decEdgeD :=
  Proofs.Computability.Pds.Grammar.agree_edge

/-- **The query specification agrees with the seven-fold token-level product.** -/
theorem agree_query : Agree specQuery decQueryD :=
  Proofs.Computability.Pds.Grammar.agree_query

/-! ### The token-level product is the grammar's own decoder -/

theorem decListWith_map {α β : Type} (D : List Tok → Option (α × List Tok))
    (D' : List Tok → Option (β × List Tok)) (g : β → α)
    (h : ∀ ts, D ts = (D' ts).map fun p => (g p.1, p.2)) (ts : List Tok) :
    Encode.decListWith D ts = (Encode.decListWith D' ts).map fun p => (p.1.map g, p.2) :=
  Proofs.Computability.Pds.Grammar.decListWith_map D D' g h ts

theorem decTarget_D (ts : List Tok) :
    Encode.decTarget ts = (decTargetD ts).map fun p => (toTarget p.1, p.2) :=
  Proofs.Computability.Pds.Grammar.decTarget_D ts

theorem decRule_D (ts : List Tok) :
    Encode.decRule ts = (decRuleD ts).map fun p => (toRule p.1, p.2) :=
  Proofs.Computability.Pds.Grammar.decRule_D ts

theorem decEdge_D (ts : List Tok) :
    Encode.decEdge ts = (decEdgeD ts).map fun p => (toEdge p.1, p.2) :=
  Proofs.Computability.Pds.Grammar.decEdge_D ts

/-- **`Encode.decQuery` is the seven-fold product plus the end-of-input check.** -/
theorem decQuery_D (ts : List Tok) :
    Encode.decQuery ts
      = match decQueryD ts with
        | some (t, []) => some (toQuery t)
        | _ => none :=
  Proofs.Computability.Pds.Grammar.decQuery_D ts

/-! ### The query machine -/

/-- **The machine's language on coded token strings is exactly `Encode.decQuery`'s domain** —
the complete-input finish is what makes this an iff, since `decQuery` also demands that
nothing is left over. -/
theorem queryLang_tokensBits (ts : List Tok) :
    queryLang (tokensBits ts) = true ↔ (Encode.decQuery ts).isSome = true :=
  Proofs.Computability.Pds.Grammar.queryLang_tokensBits ts

/-- **Exact semantic agreement with `Encode.decQuery`**: the tuple the machine reads,
translated by `toQuery`, is the query `decQuery` returns. -/
theorem specQuery_decQuery (ts : List Tok) (q : Query) :
    (∃ t : QueryTuple, specQuery (tokensBits ts) = some (t, []) ∧ toQuery t = q)
      ↔ Encode.decQuery ts = some q :=
  Proofs.Computability.Pds.Grammar.specQuery_decQuery ts q

/-- **The query machine decides complete query encodings**, within `2 * |bits| + 2`
transitions on **every** bit string — truncated, odd, malformed and trailing included. -/
theorem queryReader_decides (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph QLbl St), k ≤ 2 * bs.length + 2 ∧
      runSteps queryProgram k (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some c ∧
      Halted queryProgram c ∧
      (accepts c = true ↔ queryLang bs = true) ∧
      (∀ t : QueryTuple, specQuery bs = some (t, []) →
        c = hlt .accept [] (encQueryB t).reverse noCtr ∧ k = costQueryB t + 1) :=
  Proofs.Computability.Pds.Grammar.queryReader_decides bs

/-- **The output interface a validation machine consumes.** On acceptance the output stack
holds the **whole input, reversed**, the input stack is empty, and every counter is empty — so
a stage appended where the finish is starts with the encoding on a work stack and nothing
else. -/
theorem queryReader_output {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) :
    runSteps queryProgram (costQueryB t + 1)
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      = some (hlt .accept [] bs.reverse noCtr) :=
  Proofs.Computability.Pds.Grammar.queryReader_output h

/-- **Every encoded query is read**, in exactly `costQueryB t + 1` transitions, and the tuple
read denotes exactly that query. -/
theorem queryReader_encQuery (q : Query) :
    ∃ t : QueryTuple,
      specQuery (tokensBits (Encode.encQuery q)) = some (t, []) ∧ toQuery t = q ∧
        runSteps queryProgram (costQueryB t + 1)
            (cfg .start (QLbl.lst ListSite.states LPos.l1)
              (tokensBits (Encode.encQuery q)) [] noCtr)
          = some (hlt .accept [] (tokensBits (Encode.encQuery q)).reverse noCtr) :=
  Proofs.Computability.Pds.Grammar.queryReader_encQuery q

theorem queryLang_encQuery (q : Query) :
    queryLang (tokensBits (Encode.encQuery q)) = true :=
  Proofs.Computability.Pds.Grammar.queryLang_encQuery q

/-- **The query machine against the grammar**: on the bits of a token string it halts within a
linear bound and accepts **iff** `Encode.decQuery` succeeds. -/
theorem queryReader_tokensBits (ts : List Tok) :
    ∃ (k : Nat) (c : TM2.Cfg alph QLbl St), k ≤ 2 * (tokensBits ts).length + 2 ∧
      runSteps queryProgram k
          (cfg .start (QLbl.lst ListSite.states LPos.l1) (tokensBits ts) [] noCtr) = some c ∧
      Halted queryProgram c ∧
      (accepts c = true ↔ (Encode.decQuery ts).isSome = true) :=
  Proofs.Computability.Pds.Grammar.queryReader_tokensBits ts

theorem queryReader_initList (bs : List Bool) :
    Turing.initList queryReader bs
      = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr :=
  Proofs.Computability.Pds.Grammar.queryReader_initList bs

end Silmaril.Computability.Pds.Grammar
