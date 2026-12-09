module

public import Silmaril.Proofs.Computability.Pds.Store.Couple

/-!
# The prepared query, end to end

The fuel generator and the bounded iteration leave a **saturated** edge store on the store stack
(`satQuery_machine`). The word startup, the base builder, the word driver and the acceptance
coupling take a canonically encoded word to the exact Boolean of `Automaton.Accepts`
(`wordAccept_machine`). This module joins them on the same machine.

The query's own regions — the canonically encoded stack word, the coupling's mark, the encoded
initial control tag, the final-state declarations and the trailer — ride below the generator's
frame, untouched by the fuel pass and by every round, with the query's mark at their head. The
generator carries that mark above the letter records, the iteration's stop reads it there and hands
over instead of halting, and the handoff moves the saturated table into the word driver's edge
region and lays the declaration records down twice: the word startup's own entry.

Nothing is supplied that the machine should compute: no fuel, no saturated table, no base layer, no
reversed word, no slot, no mask and no answer.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## The handoff -/

/-- **The query's handoff.** The spent rule list and the letter records are dropped — the letter
scope is what the fuel was computed from, and the word run reads the word — the saturated table is
moved off the store stack into the word driver's own edge region, and the declaration records are
laid down twice, which is the word startup's entry. -/
theorem queryPre_run (sms rl ls tbl qt : List WSym) (w : WSt)
    (hls : ∀ x ∈ ls, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ queryMoveBound sms.length tbl.length rl.length ls.length ∧
      RunsTo wProgram j
        (wcfg .qc0 w (wska [] [] tbl sms.reverse (ls ++ WSym.ssep :: qt) rl.reverse [] [] [] []))
        (wcfg .k0 w' (wska [] [] [] []
          (sms ++ WSym.ssep :: (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: qt)))
          [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.cbk) (self := WLbl.qc0) (cont := WLbl.qc1) rfl rl.reverse w
    (wska [] [] tbl sms.reverse (ls ++ WSym.ssep :: qt) rl.reverse [] [] [] []) rfl
  simp only [wska_cbk, List.length_reverse] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.qc1)
    (cont := WLbl.qc2) rfl (by decide) ls hls qt
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl sms.reverse (ls ++ WSym.ssep :: qt) [] [] [] [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h1
  have h2 := drain_run (src := WStk.cbk) (self := WLbl.qc2) (cont := WLbl.qc3) rfl ls.reverse w1
    (wska [] [] tbl sms.reverse qt ls.reverse [] [] [] []) rfl
  simp only [wska_cbk, List.length_reverse] at h2
  have h3 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.qc3) (L' := WLbl.qc4) rfl
    { sym := none, eq := w1.eq, hit := w1.hit } (wska [] [] tbl sms.reverse qt [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h3
  have h4 := xfer_run (src := WStk.str) (dst := WStk.npre) (self := WLbl.qc4) (cont := WLbl.qc5)
    (upd := fun w => { w with sym := none }) rfl (by decide) tbl
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] tbl sms.reverse (WSym.esep :: qt) [] [] [] [] []) rfl
  simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h4
  have h5 := xfer_run (src := WStk.npre) (dst := WStk.cand) (self := WLbl.qc5) (cont := WLbl.qc6)
    (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] sms.reverse (WSym.esep :: qt) [] [] [] tbl.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse, List.length_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.qc6) (L' := WLbl.qc7) rfl
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] sms.reverse (tbl ++ WSym.esep :: qt) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer2_run (src := WStk.sbk) (d1 := WStk.cand) (d2 := WStk.kbk) (self := WLbl.qc7)
    (cont := WLbl.qc8) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) sms.reverse { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] sms.reverse (WSym.ssep :: (tbl ++ WSym.esep :: qt)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_at_kbk, wska_sbk, wska_cand, wska_kbk, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.qc8) (L' := WLbl.qc9) rfl
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] sms [] [] (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: qt)) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.kbk) (dst := WStk.sbk) (self := WLbl.qc9) (cont := WLbl.qc10)
    (upd := fun w => { w with sym := none }) rfl (by decide) sms
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] sms [] [] (WSym.ssep :: (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: qt)))
      [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_kbk, wska_sbk, List.append_nil] at h9
  have h10 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.qc10) (cont := WLbl.k0)
    (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] sms.reverse (WSym.ssep :: (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: qt)))
      [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse, List.length_reverse] at h10
  have c1 := RunsTo.trans h0 h1
  have c2 := RunsTo.trans c1 h2
  have c3 := RunsTo.trans c2 (RunsTo.one h3)
  have c4 := RunsTo.trans c3 h4
  have c5 := RunsTo.trans c4 h5
  have c6 := RunsTo.trans c5 (RunsTo.one h6)
  have c7 := RunsTo.trans c6 h7
  have c8 := RunsTo.trans c7 (RunsTo.one h8)
  have c9 := RunsTo.trans c8 h9
  refine ⟨_, _, ?_, RunsTo.trans c9 h10⟩
  simp only [queryMoveBound]
  omega

/-! ## The canonical word, to the answer

The word startup, the base builder, the word driver and the acceptance coupling, in one run: the
inputs are the declaration records twice, the frozen edge store, the canonically encoded word, the
coupling's mark, the encoded initial control tag, the final-state declarations and the trailer. -/

/-- **From a canonically encoded word to the acceptance answer.** No reversed word, no base layer,
no suffix table, no slot, no mask and no answer is supplied: the startup turns the word around, the
builder writes the base layer, the driver computes the suffix table, the coupling selects the
initial state's slot and the acceptance pass decides it. -/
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
          trailer [] [] [] [] [])) := by
  rw [startFrame]
  obtain ⟨j1, w1, hj1, h1⟩ := wordPrep_run states A word LT
    (WSym.zmark :: (stateStore [q0] ++ WSym.ssep
      :: (stateStore A.final ++ WSym.ssep :: trailer))) w hLT
  obtain ⟨j2, w2, hj2, h2⟩ := base_machine states KQ
    (edgeStore A.edges ++ WSym.esep :: (letterStore word.reverse ++ WSym.ssep :: WSym.zmark
      :: (stateStore [q0] ++ WSym.ssep :: (stateStore A.final ++ WSym.ssep :: trailer)))) w1 hKQ
  have hSPs : (layerSyms (baseStores states)).length ≤ SP := by
    have hsz := baseStores_size states
    have hmul : states.length * (states.length + 2)
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
      refine Nat.mul_le_mul_left _ ?_
      have h1 : states.length + 1 ≤ 2 ^ states.length * (states.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega
    omega
  obtain ⟨j3, w3, hj3, h3⟩ := wordAccept_machine states A q0 NT ST SS KQ WG STL ME SLM SQ K LT
    SP SW word (baseStores states) trailer w2 hnd hq0 hstates hW hKQ (baseStores_length states)
    (baseStores_ok states) (baseStores_nodup states) (baseStores_den states) hSPs hSPcap hSW hcs
  exact ⟨j1 + (j2 + j3), w3, by omega, RunsTo.trans h1 (RunsTo.trans h2 h3)⟩

/-- **And packaged as the query's own obligation.** The table the saturation leaves is
existential, so the caps the word run is charged against cannot be stated about it in advance;
`wordAccepts` is the run itself, assumed for every table the rounds could reach, and this is how a
caller discharges it — the same device `roundRuns_of_satRound` is for a round. -/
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
    wordAccepts states q0 word trailer JW A := by
  intro w
  obtain ⟨j, w', hj, hrun⟩ := canonWord_accept states A q0 NT ST SS KQ WG STL ME SLM SQ K LT SP
    SW word trailer w hnd hq0 hstates hW hKQ hSPcap hSW hLT hcs
  exact ⟨j, w', Nat.le_trans hj hJW, hrun⟩

/-! ## The prepared query, in one run -/

/-- **The whole prepared query, as one bounded `RunsTo`.** From the canonical query regions — the
declaration records, the input edge store, the system's rule list, the canonical letter
enumeration, the query's mark, the canonically encoded initial stack word, the coupling's mark, the
encoded initial control tag, the final-state declarations and the trailer — and **nothing else**,
the machine

* computes the finite-universe round count from the declaration and letter records,
* runs that many saturation rounds, each against the table the last one left,
* hands the saturated table to the word startup,
* turns the word around, builds the base layer, computes the suffix table,
* selects the initial state's slot by the control tag and decides it,

and halts with the exact Boolean `Saturation.acceptsCheck` gives for the **saturated** automaton,
with the final-state declarations and the trailer handed back.

The table the rounds leave is only *member-equal* to `Saturation.saturate`'s, and acceptance reads
the edges only through membership (`Saturation.acceptsCheck_edges_congr`, from
`Saturation.leads_edges_congr` and `Saturation.accepts_iff_exists_leads_final`), which is what
makes the answer the saturation's own.

The two uniform obligations stay visible: `hruns` charges one round at `RD` with intermediate
records inside `TB`, and `hword` charges the word-and-acceptance run at `JW` for every table the
rounds could reach — `wordAccepts_of_caps` discharges the latter. -/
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
        (states.length * (letters.length * 2 ^ states.length))) := by
  set K := states.length * (letters.length * 2 ^ states.length) with hK
  obtain ⟨qt, hqt⟩ : ∃ t, wordSyms word ++ WSym.ssep :: WSym.zmark
      :: (stateStore [q0] ++ WSym.ssep :: (stateStore A.final ++ WSym.ssep :: trailer)) = t :=
    ⟨_, rfl⟩
  rw [hqt] at hruns
  rw [queryFrame, hqt]
  -- the count, computed, and the query's mark carried above the letter records
  obtain ⟨j1, w1, hj1, h1⟩ := fuelGenQ_run states sys A letters qt w
  -- the rounds
  obtain ⟨j2, w2, es, hj2, h2, hmem, hnde, hTBe⟩ :=
    satIter_rounds states sys RD TB
      (WSym.vmark :: (letterStore letters ++ WSym.ssep :: qt)) P hruns hclosed K A w1 hA hnd hTB
  -- the stop, dispatched on the query's mark
  obtain ⟨w3, h3⟩ := iterStop_cont states sys (edgeStore es)
    (letterStore letters ++ WSym.ssep :: qt) w2
  -- the handoff
  obtain ⟨j4, w4, hj4, h4⟩ := queryPre_run (stateStore states)
    ((encListWith encRule sys.rules).map WSym.tok) (letterStore letters) (edgeStore es) qt w3
    (storeSyms_no_ssep _)
  -- the word, and the answer
  obtain ⟨j5, w5, hj5, h5⟩ := hword es hmem hnde hTBe w4
  rw [startFrame] at h5
  dsimp only at h5
  rw [hqt] at h5
  have hans : Saturation.acceptsCheck (⟨es, A.final⟩ : Automaton (Nat ⊕ Nat) Nat) q0 word
      = Saturation.acceptsCheck (Saturation.saturate states sys A K) q0 word :=
    Saturation.acceptsCheck_edges_congr (B := ⟨es, A.final⟩)
      (C := Saturation.saturate states sys A K) hmem
      (by rw [Saturation.saturate_final]) q0 word
  rw [hans] at h5
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  refine ⟨_, w5, ?_, c4,
    Saturation.satClosed_saturate_of_le hnd huniv hsource hpop hroots (le_refl _)⟩
  have hmv : queryMoveBound (stateStore states).length (edgeStore es).length
        ((encListWith encRule sys.rules).map WSym.tok).length (letterStore letters).length
      ≤ queryMoveBound (stateStore states).length TB
          ((encListWith encRule sys.rules).map WSym.tok).length
          (letterStore letters).length := by
    simp only [queryMoveBound]
    omega
  simp only [queryBound]
  omega

/-- **And the answer decides reachability.** With the premises of the repository's own saturation
decision procedure — `Saturation.reaches_iff_acceptsCheck`, whose round bound is exactly the count
this machine computes — the token the run halts with is `s` precisely when the queried
configuration is reachable.

This is a statement about the **prepared** query: reading those regions out of a raw query is the
validator's job and is not done here, and nothing about complexity classes follows. -/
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
      (b = true ↔ sys.Reaches tgt c) := by
  obtain ⟨j, w', hj, hrun, _⟩ := query_machine states letters sys A (Sum.inl c.location) c.stack
    RD TB JW trailer w P hruns hclosed hA hnd hTB huniv hsource hpop hroots hword
  refine ⟨j, w', _, hj, hrun, ?_⟩
  exact Saturation.reaches_iff_acceptsCheck (letters := letters) hnd hroot hdenote hdenote'
    huniv hsource hpop hroots (le_refl _)

end Silmaril.Proofs.Computability.Pds.Store

end
