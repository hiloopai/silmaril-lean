module

public import Silmaril.Proofs.Computability.Pds.Store.Seq

/-!
# The base layer, built on the machine

The dynamic program's starting table is `Obligation.baseTable`: reading nothing, a declared state
leads to **itself**. As a layer of masks, the entry of declaration `q` is the single mask with
every position holding that same tagged state set — so a declaration list that repeats a state
gets all of its positions set, not just the one being read, and the auxiliary state of an index is
kept apart from the control state of the same index.

This module builds that layer on the same `FinTM2`, from the declaration records alone: one mask
per declaration, written by the **same mask writer** the edge masks use (`tailMask_cont`), given
the declaration's own one-element obligation set. The writer's return is parameterized by the mark
the frame carries, so nothing of the slot builder is duplicated: the base builder puts its own
mark there and the writer comes back to the base builder's filing instead.

The run ends at the word driver's own first label, so base formation and
[the word driver](Seq.lean) compose into one `RunsTo`.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## What the base layer denotes

Pure facts about `baseStores`, with no machine in them: it has one store per declaration, each a
single canonical mask, duplicate-free, and it denotes `Obligation.baseTable` at every
declaration. -/

theorem baseStores_length (states : List (Nat ⊕ Nat)) :
    (baseStores states).length = states.length := by
  rw [baseStores, List.length_map]

theorem baseStores_ok (states : List (Nat ⊕ Nat)) :
    LayerOK states (baseStores states) (2 ^ states.length) := by
  intro ms hms
  rw [baseStores, List.mem_map] at hms
  obtain ⟨q, _, hq⟩ := hms
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [← hq, List.mem_singleton] at hb
    exact ⟨[q], hb⟩
  · rw [← hq, List.length_singleton]
    exact Nat.one_le_two_pow

theorem baseStores_nodup (states : List (Nat ⊕ Nat)) :
    ∀ ms ∈ baseStores states, ms.Nodup := by
  intro ms hms
  rw [baseStores, List.mem_map] at hms
  obtain ⟨q, _, hq⟩ := hms
  rw [← hq]
  exact List.nodup_singleton _

/-- **The base layer denotes `Obligation.baseTable`**: at every declaration, exactly the one
canonical obligation set the state itself gives — which is why a repeated declaration's positions
all carry the same entry and a tagged state is not confused with another of the same index. -/
theorem baseStores_den (states : List (Nat ⊕ Nat)) :
    LayerDen states (baseStores states)
      (Obligation.tableLookup (Obligation.baseTable states)) := by
  rw [LayerDen, baseStores]
  refine List.forall₂_map_right_iff.2 ?_
  refine List.forall₂_same.2 ?_
  intro q hq T
  rw [Obligation.baseTable,
    tableLookup_map (fun p => [Saturation.canon states [p]]) states q hq]
  constructor
  · intro hT
    rw [List.mem_singleton] at hT
    exact ⟨maskFor states [q], List.mem_singleton_self _, by rw [hT, maskOf_maskFor]⟩
  · intro hT
    obtain ⟨b, hb, hTb⟩ := hT
    rw [List.mem_singleton] at hb
    rw [hTb, hb, maskOf_maskFor, List.mem_singleton]

/-- **The serialized size**: one record of one mask per declaration, each terminated and the
store marked — `W + 2` symbols a declaration. -/
theorem baseSyms_length (states : List (Nat ⊕ Nat)) :
    ∀ (qs : List (Nat ⊕ Nat)),
      (layerSyms (qs.map fun q => [maskFor states [q]])).length
        = qs.length * (states.length + 2) := by
  intro qs
  induction qs with
  | nil =>
    rw [List.map_nil, layerSyms_nil, List.length_nil, List.length_nil, Nat.zero_mul]
  | cons q qs ih =>
    rw [List.map_cons, layerSyms_cons_length, ih, List.length_cons, Nat.succ_mul,
      show (storeSyms (([maskFor states [q]] : List (List Bool)).map maskToks)).length
          = states.length + 1 from by
        rw [List.map_cons, List.map_nil, storeSyms, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, recSyms_length, maskToks, List.length_map, maskFor,
          List.length_map]]
    omega

theorem baseStores_size (states : List (Nat ⊕ Nat)) :
    (layerSyms (baseStores states)).length = states.length * (states.length + 2) := by
  rw [baseStores, baseSyms_length states states]

/-! ## One declaration's mask

The records are duplicated — the writer consumes a copy — the next declaration is read and laid
down as a one-element obligation set where the writer reads a tail, the writer runs, and its mask
becomes one whole store of the layer being built. -/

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
          ((layerSyms [[maskFor states [q]]]).reverse ++ acc) [] [] [] [])) := by
  have hiter : ∀ (Y : List WSym), stateStore (q :: qs) ++ WSym.ssep :: Y
      = (encState q).map WSym.tok ++ WSym.sep :: stateStore qs ++ WSym.ssep :: Y := by
    intro Y
    rw [stateStore_cons]
  rw [hiter]
  -- the records, duplicated
  obtain ⟨w0, h0⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.sbk) (d2 := WStk.kbk)
    (self := WLbl.b0) (cont := WLbl.b1) rfl (by decide) (by decide) (by decide)
    (stateStore states) (storeSyms_no_ssep _)
    ((encState q).map WSym.tok ++ WSym.sep :: stateStore qs ++ WSym.ssep :: rest) w
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep
        :: ((encState q).map WSym.tok ++ WSym.sep :: stateStore qs ++ WSym.ssep :: rest))
      acc [] [] [] []) rfl
  simp only [wska_at_sbk, wska_at_kbk, wska_cand, wska_sbk, wska_kbk, List.append_nil] at h0
  -- the next declaration
  obtain ⟨w1, h1⟩ := scanRecS_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.b1)
    (cont := WLbl.b2) (done := WLbl.bz0) rfl (by decide) (encState q)
    (stateStore qs ++ WSym.ssep :: rest) w0
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      ((encState q).map WSym.tok ++ WSym.sep :: stateStore qs ++ WSym.ssep :: rest) acc []
      [] [] [])
    (by rw [wska_at_cand, List.append_assoc, List.cons_append])
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  -- the ones still to come, parked
  obtain ⟨w2, h2⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.b2)
    (cont := WLbl.b3) rfl (by decide) (stateStore qs) (storeSyms_no_ssep _) rest w1
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (stateStore qs ++ WSym.ssep :: rest) acc [] ((encState q).map WSym.tok).reverse [] []) rfl
  simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h2
  -- the one-element obligation set, where the writer reads a tail
  have h3 := step_pushc (k := WStk.npre) (x := WSym.sep) (L := WLbl.b3) (L' := WLbl.b4) rfl w2
    (wska [] (stateStore states).reverse [] (stateStore states).reverse rest acc []
      ((encState q).map WSym.tok).reverse [] (stateStore qs).reverse)
  simp only [wska_at_npre, wska_npre] at h3
  have h4 := xfer_run (src := WStk.obk) (dst := WStk.npre) (self := WLbl.b4)
    (cont := WLbl.b5) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encState q).map WSym.tok).reverse w2
    (wska [] (stateStore states).reverse [] (stateStore states).reverse rest acc []
      ((encState q).map WSym.tok).reverse [WSym.sep] (stateStore qs).reverse) rfl
  simp only [wska_at_npre, wska_obk, wska_npre, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := step_push2 (k := WStk.npre) (x := WSym.tok Tok.s) (y := WSym.tok Tok.u)
    (L := WLbl.b5) (L' := WLbl.b6) rfl { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse rest acc [] []
      ((encState q).map WSym.tok ++ [WSym.sep]) (stateStore qs).reverse)
  simp only [wska_at_npre, wska_npre] at h5
  -- and the frame: the records still to come, the copy the next mask consumes, this builder's
  -- own mark, and the copy this mask consumes
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.b6) (L' := WLbl.b7) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse rest acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep]))
      (stateStore qs).reverse)
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.b7)
    (cont := WLbl.b8) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore qs).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse (WSym.ssep :: rest)
      acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep]))
      (stateStore qs).reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.b8) (L' := WLbl.b9) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (stateStore qs ++ WSym.ssep :: rest) acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep])) [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.b9)
    (cont := WLbl.b10) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest)) acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep])) []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have h10 := step_push2 (k := WStk.cand) (x := WSym.nmark) (y := WSym.ssep) (L := WLbl.b10)
    (L' := WLbl.b11) rfl { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse
      (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest)) acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep])) [])
  simp only [wska_at_cand, wska_cand] at h10
  have h11 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.b11)
    (cont := WLbl.b12) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: WSym.nmark
        :: (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest))) acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep])) []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h11
  have h12 := step_pushc (k := WStk.cbk) (x := WSym.esep) (L := WLbl.b12) (L' := WLbl.s0) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: WSym.nmark
        :: (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest))) acc [] []
      (WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep])) [])
  simp only [wska_at_cbk, wska_cbk] at h12
  -- the mask, written by the same writer the edge masks use
  have htail : WSym.tok Tok.u :: WSym.tok Tok.s :: ((encState q).map WSym.tok ++ [WSym.sep])
      = tailSyms [q] ++ [WSym.sep] := by
    rw [tailSyms, encListWith, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [htail] at h12
  obtain ⟨j13, w13, hj13, h13⟩ := tailMask_cont states [q] KQ WSym.nmark WLbl.b13
    (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest)) acc
    { sym := none, eq := w2.eq, hit := w2.hit } hKQ
  -- the splitter's store dropped, and the mask filed as one store of the layer
  have h14 := drain_run (src := WStk.str) (self := WLbl.b13) (cont := WLbl.b14) rfl
    (stateStore [q]) w13
    (wska [] [] (stateStore [q]) []
      (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest)) acc
      (maskSyms (maskFor states [q]) ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_str] at h14
  have h15 := xfer_run (src := WStk.out) (dst := WStk.cbk) (self := WLbl.b14)
    (cont := WLbl.b15) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states [q]) ++ [WSym.sep])
    { sym := none, eq := w13.eq, hit := w13.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest)) acc
      (maskSyms (maskFor states [q]) ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_at_cbk, wska_out, wska_cbk] at h15
  have h16 := step_pushc (k := WStk.cbk) (x := WSym.ssep) (L := WLbl.b15) (L' := WLbl.b0) rfl
    { sym := none, eq := w13.eq, hit := w13.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest))
      ((maskSyms (maskFor states [q]) ++ [WSym.sep]).reverse ++ acc) [] [] [] [])
  simp only [wska_at_cbk, wska_cbk] at h16
  have hstore : storeSyms (([maskFor states [q]] : List (List Bool)).map maskToks)
      = maskSyms (maskFor states [q]) ++ [WSym.sep] := by
    rw [List.map_cons, List.map_nil, storeSyms, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, recSyms, maskSyms]
  have hfile : WSym.ssep :: ((maskSyms (maskFor states [q]) ++ [WSym.sep]).reverse ++ acc)
      = (layerSyms [[maskFor states [q]]]).reverse ++ acc := by
    rw [layerSyms_cons_reverse, layerSyms_nil, List.reverse_nil, List.nil_append, hstore]
  rw [hfile] at h16
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 (RunsTo.one h3)
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 (RunsTo.one h6)
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 (RunsTo.one h10)
  have c10 := RunsTo.trans c9 h11
  rw [htail] at c10
  have c11 := RunsTo.trans c10 (RunsTo.one h12)
  have c12 := RunsTo.trans c11 h13
  have c13 := RunsTo.trans c12 h14
  have c14 := RunsTo.trans c13 h15
  have hchain := RunsTo.trans c14 (RunsTo.one h16)
  refine ⟨_, _, ?_, hchain⟩
  -- the charge: one writer run, and the frame taken apart and put back
  have hmono : tailMaskBound states.length [q].length (stateStore [q]).length KQ
      ≤ tailMaskBound states.length 1 (KQ + 1) KQ := by
    refine tailMaskBound_mono (le_refl _) ?_
    rw [stateStore, List.map_cons, List.map_nil, storeSyms, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, recSyms_length]
    omega
  have hsq : (stateStore [q]).length ≤ KQ + 1 := by
    rw [stateStore, List.map_cons, List.map_nil, storeSyms, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, recSyms_length]
    omega
  have hml : (maskSyms (maskFor states [q]) ++ [WSym.sep]).length = states.length + 1 := by
    rw [List.length_append, maskSyms_eq, List.length_map, maskFor, List.length_map]
    rfl
  have hlq : ((encState q).map WSym.tok).length = (encState q).length := List.length_map ..
  simp only [baseStepBound, hml, hlq] at hj13 ⊢
  omega

/-! ## The declarations are spent

The spare copy of the records is dropped, the records go back in the frame, and the accumulated
layer is laid on the store stack in **declaration order** — one pass, which reverses the
newest-first accumulator. The run ends at the word driver's own first label. -/

theorem baseFinish_run (sms acc rest : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (2 * sms.length + acc.length + 4)
        (wcfg .bz0 w (wska [] sms.reverse [] sms.reverse rest acc [] [] [] []))
        (wcfg .g0 w' (wska [] [] acc.reverse [] (sms ++ WSym.ssep :: rest)
          [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.kbk) (self := WLbl.bz0) (cont := WLbl.bz1) rfl sms.reverse w
    (wska [] sms.reverse [] sms.reverse rest acc [] [] [] []) rfl
  simp only [wska_kbk, List.length_reverse] at h0
  have h1 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.bz1) (L' := WLbl.bz2) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] sms.reverse rest acc [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h1
  have h2 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.bz2)
    (cont := WLbl.bz3) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] sms.reverse (WSym.ssep :: rest) acc [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := xfer_run (src := WStk.cbk) (dst := WStk.str) (self := WLbl.bz3)
    (cont := WLbl.g0) (upd := fun w => { w with sym := none }) rfl (by decide) acc
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] [] (sms ++ WSym.ssep :: rest) acc [] [] [] []) rfl
  simp only [wska_at_str, wska_cbk, wska_str, List.append_nil] at h3
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans h0 (RunsTo.one h1)) h2) h3
  have hcount : sms.length + 1 + 1 + (sms.length + 1) + (acc.length + 1)
      = 2 * sms.length + acc.length + 4 := by omega
  exact ⟨_, hcount ▸ hchain⟩

/-! ## The whole base layer

One mask per declaration, in declaration order. The accumulator is newest-first, so the last pass
lays the layer down in order; what it denotes is `Obligation.baseTable`, at every declaration. -/

theorem base_loop (states : List (Nat ⊕ Nat)) (KQ : Nat)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) :
    ∀ (qs : List (Nat ⊕ Nat)) (acc rest : List WSym) (w : WSt),
      (∀ q ∈ qs, (encState q).length ≤ KQ) →
      (stateStore qs).length ≤ (stateStore states).length →
      ∃ (j : Nat) (w' : WSt),
        j ≤ qs.length * (baseStepBound states.length (stateStore states).length KQ
              + (states.length + 2))
            + (3 * (stateStore states).length + acc.length + 6) ∧
        RunsTo wProgram j
          (wcfg .b0 w (wska [] [] [] []
            (stateStore states ++ WSym.ssep :: (stateStore qs ++ WSym.ssep :: rest))
            acc [] [] [] []))
          (wcfg .g0 w' (wska [] []
            (acc.reverse ++ layerSyms (qs.map fun q => [maskFor states [q]])) []
            (stateStore states ++ WSym.ssep :: rest) [] [] [] [] [])) := by
  intro qs
  induction qs with
  | nil =>
    intro acc rest w _ _
    -- no declaration left: the layer in hand is the base layer
    obtain ⟨w0, h0⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.sbk) (d2 := WStk.kbk)
      (self := WLbl.b0) (cont := WLbl.b1) rfl (by decide) (by decide) (by decide)
      (stateStore states) (storeSyms_no_ssep _) (WSym.ssep :: rest) w
      (wska [] [] [] []
        (stateStore states ++ WSym.ssep
          :: (stateStore ([] : List (Nat ⊕ Nat)) ++ WSym.ssep :: rest)) acc [] [] [] [])
      (by rw [wska_at_cand]; rfl)
    simp only [wska_at_sbk, wska_at_kbk, wska_cand, wska_sbk, wska_kbk, List.append_nil] at h0
    have h1 := step_scanRecS_ssep (L := WLbl.b1) (src := WStk.cand) (dst := WStk.obk)
      (self := WLbl.b1) (cont := WLbl.b2) (done := WLbl.bz0) rfl w0
      (wska [] (stateStore states).reverse [] (stateStore states).reverse (WSym.ssep :: rest)
        acc [] [] [] []) rest (wska_at_cand ..)
    rw [wska_cand] at h1
    obtain ⟨w2, h2⟩ := baseFinish_run (stateStore states) acc rest
      { w0 with sym := some WSym.ssep }
    have hchain := RunsTo.trans (RunsTo.trans h0 (RunsTo.one h1)) h2
    have hchain' : RunsTo wProgram
        ((stateStore states).length + 1 + 1
          + (2 * (stateStore states).length + acc.length + 4))
        (wcfg .b0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep
            :: (stateStore ([] : List (Nat ⊕ Nat)) ++ WSym.ssep :: rest)) acc [] [] [] []))
        (wcfg .g0 w2 (wska [] []
          (acc.reverse ++ layerSyms (([] : List (Nat ⊕ Nat)).map fun q => [maskFor states [q]]))
          [] (stateStore states ++ WSym.ssep :: rest) [] [] [] [] [])) := by
      simpa only [List.map_nil, layerSyms_nil, List.append_nil, stateStore, List.map_nil,
        storeSyms, List.flatMap_nil, List.nil_append] using hchain
    refine ⟨_, _, ?_, hchain'⟩
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    omega
  | cons q qs ih =>
    intro acc rest w hq hqs
    have hqs' : (stateStore qs).length ≤ (stateStore states).length := by
      rw [stateStore_cons, List.length_append, List.length_cons] at hqs
      omega
    obtain ⟨j1, w1, hj1, h1⟩ := baseStep_run states KQ q qs acc rest w hKQ
      (hq q (List.mem_cons_self ..)) hqs'
    obtain ⟨j2, w2, hj2, h2⟩ := ih ((layerSyms [[maskFor states [q]]]).reverse ++ acc) rest w1
      (fun p hp => hq p (List.mem_cons_of_mem q hp)) hqs'
    have hlen : ((layerSyms [[maskFor states [q]]]).reverse ++ acc).length
        = acc.length + (states.length + 2) := by
      rw [List.length_append, List.length_reverse,
        show (layerSyms [[maskFor states [q]]]).length = states.length + 2 from by
          rw [show ([[maskFor states [q]]] : List (List (List Bool)))
              = ([q] : List (Nat ⊕ Nat)).map (fun p => [maskFor states [p]]) from rfl,
            baseSyms_length states [q], List.length_singleton]
          omega]
      omega
    rw [hlen] at hj2
    have hres : ((layerSyms [[maskFor states [q]]]).reverse ++ acc).reverse
          ++ layerSyms (qs.map fun p => [maskFor states [p]])
        = acc.reverse ++ layerSyms ((q :: qs).map fun p => [maskFor states [p]]) := by
      rw [List.map_cons, List.reverse_append, List.reverse_reverse, List.append_assoc]
      simp only [layerSyms_cons, layerSyms_nil, List.append_assoc, List.cons_append,
        List.nil_append]
    rw [hres] at h2
    refine ⟨j1 + j2, w2, ?_, RunsTo.trans h1 h2⟩
    simp only [List.length_cons, Nat.succ_mul, baseStepBound] at hj1 hj2 ⊢
    omega

/-- **The base layer, as one machine run.** From the declaration records alone — twice: the copy
every mask is written against and the copy the loop reads — to the serialized base layer on the
store stack, with the records handed back. The run ends at the word driver's own first label, so
this composes with it. -/
theorem base_machine (states : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ baseBound states.length (stateStore states).length KQ ∧
      RunsTo wProgram j
        (wcfg .b0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep :: rest))
          [] [] [] [] []))
        (wcfg .g0 w' (wska [] [] (layerSyms (baseStores states)) []
          (stateStore states ++ WSym.ssep :: rest) [] [] [] [] [])) := by
  obtain ⟨j, w', hj, h⟩ := base_loop states KQ hKQ states [] rest w hKQ (le_refl _)
  simp only [List.reverse_nil, List.nil_append] at h
  rw [← baseStores] at h
  exact ⟨j, w', by simp only [baseBound, List.length_nil] at hj ⊢; omega, h⟩

/-! ## Base formation and the word driver, in one run

The base builder's exit is the word driver's own first label, so the two compose with no transport
between them: the serialized base layer the builder leaves on the store stack is exactly what the
word driver reads, and the declaration records it hands back are exactly what the word driver
dismantles. The whole startup-to-answer run takes the **declaration records twice**, the frozen
encoded edge store and the framed word, and nothing else. -/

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
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  subst hbase
  -- the base layer, built from the declaration records
  obtain ⟨j1, w1, hj1, h1⟩ := base_machine states KQ
    (edgeStore A.edges ++ WSym.esep :: (letterStore cs ++ WSym.ssep :: outer)) w hKQ
  -- and the word, read on it
  have hSPs : (layerSyms (baseStores states)).length ≤ SP := by
    have hsz := baseStores_size states
    have hmul : states.length * (states.length + 2)
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
      refine Nat.mul_le_mul_left _ ?_
      have h1 : states.length + 1 ≤ 2 ^ states.length * (states.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega
    omega
  obtain ⟨j2, w2, out, hj2, h2, hlen, hsem, hok, hnd, hsz⟩ :=
    word_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW cs (baseStores states)
      (Obligation.baseTable states) outer w1 houter hW hKQ (baseStores_length states)
      (baseStores_ok states) (baseStores_nodup states) (baseStores_den states) hSPs hSPcap
      hSW hcs
  exact ⟨j1 + j2, w2, out, by omega, RunsTo.trans h1 h2, hlen, hsem, hok, hnd, hsz⟩

/-- **And against `Obligation.leadTable`.** The whole startup-to-answer run: from the declaration
records, the frozen encoded edge store and the framed word — **no base layer supplied** — to the
layer the dynamic program gives the word, at every declaration. The word is still framed last
letter first; turning a canonically encoded word around on the frame is the one startup pass that
is **not** built here. -/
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
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j, w', out, hj, hrun, hlen, hsem, hok, hnd, hsz⟩ :=
    baseWord_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW word.reverse
      (Obligation.baseTable states) outer w rfl houter hW hKQ hSPcap hSW
      (fun γ hγ => hcs γ (List.mem_reverse.1 hγ))
  rw [List.length_reverse] at hj
  rw [← leadTable_foldl states A word.reverse, List.reverse_reverse] at hsem
  exact ⟨j, w', out, hj, hrun, hlen, hsem, hok, hnd, hsz⟩

/-! ## The canonical word, turned around on the frame

`Encode` writes a replacement word as `encListWith encNat`: a unary count, then one
self-delimiting unary letter after another. The dynamic program reads the word right to left, and
the word driver consumes its frame front to back, so the startup has to turn the **letters**
around while keeping **each letter's own token order** — a unary letter read backwards is a
different letter.

The pass moves one letter aside (which reverses its tokens) and writes it back above the letters
already turned around (which restores them), with the record terminator written first. The count
prefix is skipped: this input is already validated, so nothing here re-checks it. -/

theorem step_moveNum_nil {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = moveNum src dst self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveNum]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_moveNum_s {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = moveNum src dst self cont) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (xs : List WSym) (h : s src = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some (WSym.tok Tok.s) }
          (Function.update (Function.update s src xs) dst (WSym.tok Tok.s :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveNum]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

theorem step_moveNum_other {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = moveNum src dst self cont) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.tok Tok.s) (xs : List WSym)
    (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, moveNum]
  have hb : ((some x == some (WSym.tok Tok.s)) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

/-- **One letter moved aside**: one transition a token, the terminator included, and the letter's
own token order reversed — which the write-back restores. -/
theorem moveNum_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = moveNum src dst self cont) (hne : src ≠ dst) :
    ∀ (n : Nat) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = (encNat n).map WSym.tok ++ rest →
      ∃ (w' : WSt), RunsTo wProgram (n + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src rest) dst
          (((encNat n).map WSym.tok).reverse ++ s dst))) := by
  intro n
  induction n with
  | zero =>
    intro rest w s hs
    have hs' : s src = WSym.tok Tok.s :: rest := by
      rw [hs, encNat, List.replicate_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    have h := step_moveNum_s hL hne w s rest hs'
    have heq : ((encNat 0).map WSym.tok).reverse ++ s dst = WSym.tok Tok.s :: s dst := by
      rw [encNat, List.replicate_zero, List.nil_append, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.nil_append]
    rw [heq]
    exact ⟨_, RunsTo.one h⟩
  | succ n ih =>
    intro rest w s hs
    have hs' : s src = WSym.tok Tok.u :: ((encNat n).map WSym.tok ++ rest) := by
      rw [hs, Proofs.Computability.Pds.Encode.encNat_succ, List.map_cons, List.cons_append]
    have h1 := step_moveNum_other hL hne w s (WSym.tok Tok.u) (by decide)
      ((encNat n).map WSym.tok ++ rest) hs'
    have hs'' : (Function.update (Function.update s src ((encNat n).map WSym.tok ++ rest)) dst
        (WSym.tok Tok.u :: s dst)) src = (encNat n).map WSym.tok ++ rest := by
      rw [Function.update_of_ne hne, Function.update_self]
    obtain ⟨w2, h2⟩ := ih rest { w with sym := some (WSym.tok Tok.u) }
      (Function.update (Function.update s src ((encNat n).map WSym.tok ++ rest)) dst
        (WSym.tok Tok.u :: s dst)) hs''
    have hd : (Function.update (Function.update s src ((encNat n).map WSym.tok ++ rest)) dst
        (WSym.tok Tok.u :: s dst)) dst = WSym.tok Tok.u :: s dst := Function.update_self ..
    rw [hd] at h2
    have heq : Function.update (Function.update (Function.update
          (Function.update s src ((encNat n).map WSym.tok ++ rest)) dst
            (WSym.tok Tok.u :: s dst)) src rest) dst
              (((encNat n).map WSym.tok).reverse ++ WSym.tok Tok.u :: s dst)
        = Function.update (Function.update s src rest) dst
            (((encNat (n + 1)).map WSym.tok).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [Proofs.Computability.Pds.Encode.encNat_succ, List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1]
        · simp [hy1, hy2]
    rw [heq] at h2
    refine ⟨w2, ?_⟩
    have := RunsTo.trans (RunsTo.one h1) h2
    exact (by omega : 1 + (n + 1) = n + 1 + 1) ▸ this

/-! ### The loop's look -/

theorem step_k4_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .k4 w s) = some (wcfg .k8 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .k4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_k4_ssep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.ssep :: xs) :
    TM2.step wProgram (wcfg .k4 w s) = some (wcfg .k8 { w with sym := some WSym.ssep } s) := by
  show some (TM2.stepAux (wProgram .k4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_k4_other (w : WSt) (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.ssep)
    (xs : List WSym) (h : s .cand = x :: xs) :
    TM2.step wProgram (wcfg .k4 w s) = some (wcfg .k5 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .k4) w s) = _
  have hb : ((some x == some WSym.ssep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

/-! ### The letters, turned around

The accumulator holds the letters already turned around, newest **on top** — which is the order
`letterStore` of the reversed word reads, so the two order-preserving passes at the end put it on
the frame as it stands. -/

theorem letterStore_reverse_cons (γ : Nat) (ws : List Nat) :
    letterStore (γ :: ws).reverse = letterStore ws.reverse ++ recSyms (encNat γ) := by
  rw [List.reverse_cons, letterStore, letterStore, List.map_append, List.map_cons,
    List.map_nil, storeSyms, List.flatMap_append, ← storeSyms, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem wordPrep_loop (LT : Nat) (kb sb ob : List WSym) :
    ∀ (ws : List Nat) (acc rest : List WSym) (w : WSt),
      (∀ γ ∈ ws, (encNat γ).length ≤ LT) →
      ∃ (j : Nat) (w' : WSt), j ≤ ws.length * (2 * LT + 3) + 1 ∧
        RunsTo wProgram j
          (wcfg .k4 w (wska [] kb [] sb
            ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest) [] [] ob [] acc))
          (wcfg .k8 w' (wska [] kb [] sb (WSym.ssep :: rest) [] [] ob []
            (letterStore ws.reverse ++ acc))) := by
  intro ws
  induction ws with
  | nil =>
    intro acc rest w _
    have h := step_k4_ssep w
      (wska [] kb [] sb (WSym.ssep :: rest) [] [] ob [] acc) rest (wska_at_cand ..)
    have hone : (([] : List Nat).flatMap encNat).map WSym.tok ++ WSym.ssep :: rest
        = WSym.ssep :: rest := by
      rw [List.flatMap_nil, List.map_nil, List.nil_append]
    rw [hone]
    have hres : letterStore (([] : List Nat).reverse) ++ acc = acc := by
      rw [List.reverse_nil, letterStore, List.map_nil, storeSyms, List.flatMap_nil,
        List.nil_append]
    rw [hres]
    exact ⟨1, _, by omega, RunsTo.one h⟩
  | cons γ ws ih =>
    intro acc rest w hLT
    have hsplit : ((γ :: ws).flatMap encNat).map WSym.tok ++ WSym.ssep :: rest
        = (encNat γ).map WSym.tok ++ ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest) := by
      rw [List.flatMap_cons, List.map_append, List.append_assoc]
    obtain ⟨x, xs, hx, hxs⟩ : ∃ x xs, (encNat γ).map WSym.tok = x :: xs ∧ x ≠ WSym.ssep := by
      cases γ with
      | zero => exact ⟨WSym.tok Tok.s, [], by rw [encNat]; rfl, by decide⟩
      | succ m => exact ⟨WSym.tok Tok.u, (encNat m).map WSym.tok, by
          rw [Proofs.Computability.Pds.Encode.encNat_succ, List.map_cons], by decide⟩
    -- another letter
    have h0 := step_k4_other w
      (wska [] kb [] sb ((encNat γ).map WSym.tok
        ++ ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest)) [] [] ob [] acc) x hxs
      (xs ++ ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest))
      (by rw [wska_at_cand, hx, List.cons_append])
    -- moved aside, and written back in order with its terminator first
    obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.k5)
      (cont := WLbl.k6) rfl (by decide) γ
      ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest)
      { w with sym := some x }
      (wska [] kb [] sb ((encNat γ).map WSym.tok
        ++ ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest)) [] [] ob [] acc) rfl
    simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h1
    have h2 := step_pushc (k := WStk.pbk) (x := WSym.sep) (L := WLbl.k6) (L' := WLbl.k7) rfl w1
      (wska [] kb [] sb ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest) [] [] ob
        ((encNat γ).map WSym.tok).reverse acc)
    simp only [wska_at_pbk, wska_pbk] at h2
    have h3 := xfer_run (src := WStk.npre) (dst := WStk.pbk) (self := WLbl.k7)
      (cont := WLbl.k4) (upd := fun w => { w with sym := none }) rfl (by decide)
      ((encNat γ).map WSym.tok).reverse w1
      (wska [] kb [] sb ((ws.flatMap encNat).map WSym.tok ++ WSym.ssep :: rest) [] [] ob
        ((encNat γ).map WSym.tok).reverse (WSym.sep :: acc)) rfl
    simp only [wska_at_pbk, wska_npre, wska_pbk, List.reverse_reverse,
      List.length_reverse] at h3
    -- and the rest of the word
    obtain ⟨j4, w4, hj4, h4⟩ := ih (((encNat γ).map WSym.tok) ++ WSym.sep :: acc) rest
      { sym := none, eq := w1.eq, hit := w1.hit }
      (fun p hp => hLT p (List.mem_cons_of_mem γ hp))
    have hres : letterStore ws.reverse ++ ((encNat γ).map WSym.tok ++ WSym.sep :: acc)
        = letterStore (γ :: ws).reverse ++ acc := by
      rw [letterStore_reverse_cons, recSyms, List.append_assoc, List.append_assoc,
        List.singleton_append]
    rw [hres] at h4
    refine ⟨1 + (γ + 1) + 1 + (((encNat γ).map WSym.tok).length + 1) + j4, w4, ?_, ?_⟩
    · have hlen : ((encNat γ).map WSym.tok).length = γ + 1 := by
        rw [List.length_map, encNat, List.length_append, List.length_replicate,
          List.length_singleton]
      have hγ : γ + 1 ≤ LT := by
        have := hLT γ (List.mem_cons_self ..)
        rw [encNat, List.length_append, List.length_replicate, List.length_singleton] at this
        omega
      rw [hlen]
      simp only [List.length_cons, Nat.succ_mul] at hj4 ⊢
      omega
    · rw [hsplit]
      exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h0) h1)
        (RunsTo.one h2)) h3) h4

/-! ## The whole startup, from a canonical word

The frame is dug down to the word, the count prefix skipped, the letters turned around, the
turned-around word laid back where the base builder's frame wants it, and the frame rebuilt — then
the base layer is built and the word driver runs. The trailer below the word (`outer`) is never
read. -/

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
              :: (letterStore word.reverse ++ WSym.ssep :: outer)))) [] [] [] [] [])) := by
  have hword : wordSyms word
      = (encNat word.length).map WSym.tok ++ (word.flatMap encNat).map WSym.tok := by
    rw [wordSyms, encListWith, List.map_append]
  -- the frame, dug down to the word
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.k0)
    (cont := WLbl.k1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (stateStore states ++ WSym.ssep
      :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer))) w
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
        :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer))))
      [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.k1)
    (cont := WLbl.k2) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer)) w0
    (wska [] [] [] (stateStore states).reverse
      (stateStore states ++ WSym.ssep
        :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer)))
      [] [] [] [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.k2)
    (cont := WLbl.k3) rfl (by decide) (edgeStore A.edges) (storeSyms_no_esep _)
    (wordSyms word ++ WSym.ssep :: outer) w1
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: outer)) [] [] []
      [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h2
  -- the count prefix, skipped: this input is already validated
  obtain ⟨w3, h3⟩ := dropNum_run (src := WStk.cand) (self := WLbl.k3) (cont := WLbl.k4) rfl
    word.length ((word.flatMap encNat).map WSym.tok ++ WSym.ssep :: outer) w2
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (wordSyms word ++ WSym.ssep :: outer) [] [] (edgeStore A.edges).reverse [] [])
    (by rw [wska_at_cand, hword, List.append_assoc])
  rw [wska_cand] at h3
  -- the letters, turned around
  obtain ⟨j4, w4, hj4, h4⟩ := wordPrep_loop LT (stateStore states).reverse
    (stateStore states).reverse (edgeStore A.edges).reverse word [] outer w3 hLT
  simp only [List.append_nil] at h4
  -- and laid back on the frame, in two order-preserving passes
  have h5 := xfer_run (src := WStk.pbk) (dst := WStk.cbk) (self := WLbl.k8)
    (cont := WLbl.k9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (letterStore word.reverse) w4
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.ssep :: outer) [] [] (edgeStore A.edges).reverse [] (letterStore word.reverse)) rfl
  simp only [wska_at_cbk, wska_pbk, wska_cbk, List.append_nil] at h5
  have h6 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.k9)
    (cont := WLbl.k10) (upd := fun w => { w with sym := none }) rfl (by decide)
    (letterStore word.reverse).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse (WSym.ssep :: outer)
      (letterStore word.reverse).reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  -- the frame, rebuilt
  have h7 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.k10) (L' := WLbl.k11) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (letterStore word.reverse ++ WSym.ssep :: outer) [] [] (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.k11)
    (cont := WLbl.k12) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.esep :: (letterStore word.reverse ++ WSym.ssep :: outer)) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h8
  have h9 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.k12) (L' := WLbl.k13) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.esep :: (letterStore word.reverse ++ WSym.ssep :: outer))
      [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h9
  have h10 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.k13)
    (cont := WLbl.k14) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (letterStore word.reverse ++ WSym.ssep :: outer))) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h10
  have h11 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.k14) (L' := WLbl.k15) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (letterStore word.reverse ++ WSym.ssep :: outer))) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h11
  have h12 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.k15)
    (cont := WLbl.b0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (letterStore word.reverse ++ WSym.ssep :: outer)))) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h12
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 (RunsTo.one h9)
  have c9 := RunsTo.trans c8 h10
  have c10 := RunsTo.trans c9 (RunsTo.one h11)
  have hchain := RunsTo.trans c10 h12
  refine ⟨_, _, ?_, hchain⟩
  simp only [wordPrepBound]
  omega

/-- **The whole startup-to-answer run, from a canonically encoded word.** The input is
`Encode`'s own word — a unary count and self-delimiting unary letters — the declaration records
(twice) and the frozen encoded edge store, with an untouched trailer below. **No reverse, no base
layer and no masks are supplied**: the machine turns the word around, builds the base layer and
runs the dynamic program, and what it leaves denotes `Obligation.leadTable` at every
declaration. -/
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
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j1, w1, hj1, h1⟩ := wordPrep_run states A word LT outer w hLT
  obtain ⟨j2, w2, out, hj2, h2, hlen, hsem, hok, hnd, hsz⟩ :=
    baseWord_leadTable states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW word outer w1 houter
      hW hKQ hSPcap hSW hcs
  exact ⟨j1 + j2, w2, out, by omega, RunsTo.trans h1 h2, hlen, hsem, hok, hnd, hsz⟩

/-! ## One rule's step: slicing a target's replacement word out of the record

A canonical `encRule` record is four unary numbers — the rule's source, the symbol it pops, how
many targets it has, and the first target's location — and then that target's replacement word as
`encListWith encNat`. The word is **not** delimited by a mark: what says where it ends is its own
unary count. So the slice takes the count as a **counter** and moves one letter per unit of it,
which is why nothing here needs the word to be framed in advance.

What the slice leaves is the word framed exactly as the word startup reads it, with the rule's
head and **everything after the word** — the rest of its targets and the rest of the rule store —
kept below it, where no later pass reads them. -/

theorem replicate_cons_append {α : Type} (x : α) : ∀ (k : Nat) (l : List α),
    List.replicate k x ++ (x :: l) = List.replicate (k + 1) x ++ l := by
  intro k
  induction k with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    rw [List.replicate_succ, List.cons_append, ih]
    simp only [List.replicate_succ, List.cons_append]

theorem step_n8 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .n8 w s)
      = some (wcfg .n9 { w with sym := (s .cbk).head? }
          (Function.update s .cbk (s .cbk).tail)) := by
  show some (TM2.stepAux (wProgram .n8) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem step_n9_nil (w : WSt) (s : WStk → List WSym) (h : s .cbk = []) :
    TM2.step wProgram (wcfg .n9 w s) = some (wcfg .n11 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .n9) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_n9_cons (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cbk = x :: xs) :
    TM2.step wProgram (wcfg .n9 w s)
      = some (wcfg .n10 { w with sym := some x }
          (Function.update (Function.update s .cbk xs) .out (WSym.tok Tok.u :: s .out))) := by
  show some (TM2.stepAux (wProgram .n9) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rw [Function.update_of_ne (by decide : WStk.out ≠ WStk.cbk)]
  rfl

/-- **One letter per unit of the count.** The counter and the letters run in lockstep: what the
loop leaves is the letters' tokens reversed — which the write-back restores — and the count's
units kept, so the word can be framed again exactly as it was encoded. -/
theorem ruleWord_loop (ky sb kb ob pb st : List WSym) :
    ∀ (ls : List Nat) (acc cnt rest : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt), j ≤ ls.length + ((ls.flatMap encNat).map WSym.tok).length + 1 ∧
        RunsTo wProgram j
          (wcfg .n9 w (wska ky kb st sb ((ls.flatMap encNat).map WSym.tok ++ rest)
            (List.replicate ls.length (WSym.tok Tok.u)) cnt ob acc pb))
          (wcfg .n11 w' (wska ky kb st sb rest []
            (List.replicate ls.length (WSym.tok Tok.u) ++ cnt) ob
            (((ls.flatMap encNat).map WSym.tok).reverse ++ acc) pb)) := by
  intro ls
  induction ls with
  | nil =>
    intro acc cnt rest w
    have h := step_n9_nil w
      (wska ky kb st sb ((([] : List Nat).flatMap encNat).map WSym.tok ++ rest)
        (List.replicate ([] : List Nat).length (WSym.tok Tok.u)) cnt ob acc pb) (by rfl)
    have hchain : RunsTo wProgram 1
        (wcfg .n9 w (wska ky kb st sb ((([] : List Nat).flatMap encNat).map WSym.tok ++ rest)
          (List.replicate ([] : List Nat).length (WSym.tok Tok.u)) cnt ob acc pb))
        (wcfg .n11 { w with sym := none } (wska ky kb st sb rest []
          (List.replicate ([] : List Nat).length (WSym.tok Tok.u) ++ cnt) ob
          (((([] : List Nat).flatMap encNat).map WSym.tok).reverse ++ acc) pb)) := by
      simpa only [List.flatMap_nil, List.map_nil, List.nil_append, List.length_nil,
        List.replicate_zero, List.reverse_nil] using RunsTo.one h
    exact ⟨1, _, by omega, hchain⟩
  | cons γ ls ih =>
    intro acc cnt rest w
    have hrep : List.replicate (γ :: ls).length (WSym.tok Tok.u)
        = WSym.tok Tok.u :: List.replicate ls.length (WSym.tok Tok.u) := by
      rw [List.length_cons, List.replicate_succ]
    have hflat : (((γ :: ls).flatMap encNat).map WSym.tok)
        = (encNat γ).map WSym.tok ++ ((ls.flatMap encNat).map WSym.tok) := by
      rw [List.flatMap_cons, List.map_append]
    have hflat2 : (((γ :: ls).flatMap encNat).map WSym.tok) ++ rest
        = (encNat γ).map WSym.tok ++ (((ls.flatMap encNat).map WSym.tok) ++ rest) := by
      rw [hflat, List.append_assoc]
    have h0 := step_n9_cons w
      (wska ky kb st sb ((encNat γ).map WSym.tok ++ ((ls.flatMap encNat).map WSym.tok ++ rest))
        (WSym.tok Tok.u :: List.replicate ls.length (WSym.tok Tok.u)) cnt ob acc pb)
      (WSym.tok Tok.u) (List.replicate ls.length (WSym.tok Tok.u)) (wska_at_cbk ..)
    simp only [wska_at_out, wska_cbk, wska_out] at h0
    obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.n10)
      (cont := WLbl.n9) rfl (by decide) γ ((ls.flatMap encNat).map WSym.tok ++ rest)
      { w with sym := some (WSym.tok Tok.u) }
      (wska ky kb st sb ((encNat γ).map WSym.tok ++ ((ls.flatMap encNat).map WSym.tok ++ rest))
        (List.replicate ls.length (WSym.tok Tok.u)) (WSym.tok Tok.u :: cnt) ob acc pb) rfl
    simp only [wska_at_npre, wska_cand, wska_npre] at h1
    obtain ⟨j2, w2, hj2, h2⟩ := ih (((encNat γ).map WSym.tok).reverse ++ acc)
      (WSym.tok Tok.u :: cnt) rest w1
    have hres : List.replicate ls.length (WSym.tok Tok.u) ++ WSym.tok Tok.u :: cnt
        = List.replicate (γ :: ls).length (WSym.tok Tok.u) ++ cnt := by
      rw [List.length_cons, ← replicate_cons_append]
    have hacc : ((ls.flatMap encNat).map WSym.tok).reverse
          ++ (((encNat γ).map WSym.tok).reverse ++ acc)
        = (((γ :: ls).flatMap encNat).map WSym.tok).reverse ++ acc := by
      rw [hflat, List.reverse_append, List.append_assoc]
    rw [hres, hacc] at h2
    refine ⟨1 + (γ + 1) + j2, w2, ?_, ?_⟩
    · have hlen : ((encNat γ).map WSym.tok).length = γ + 1 := by
        rw [List.length_map, encNat, List.length_append, List.length_replicate,
          List.length_singleton]
      simp only [hflat, List.length_append, hlen, List.length_cons] at hj2 ⊢
      omega
    · rw [hrep, hflat2]
      exact RunsTo.trans (RunsTo.trans (RunsTo.one h0) h1) h2

/-! ## The whole slice, and the suffix table it leads to -/

theorem encNat_map_tok (n : Nat) :
    (encNat n).map WSym.tok = List.replicate n (WSym.tok Tok.u) ++ [WSym.tok Tok.s] := by
  rw [encNat, List.map_append, List.map_replicate, List.map_cons, List.map_nil]

/-- **A rule's head never opens with a mark.** Its first symbol is a token of the source's unary
number, so the word driver's finish reads no continuation mark where a rule's own run puts its
head — which is why that run is unchanged. -/
theorem ruleHead_no_rmark (source pop ntg loc : Nat) (tail : List WSym) :
    ∀ x ∈ (ruleHeadSyms source pop ntg loc ++ tail).head?,
      x ≠ WSym.rmark ∧ x ≠ WSym.zmark := by
  intro x hx
  have hform : ruleHeadSyms source pop ntg loc ++ tail
      = (encNat source).map WSym.tok ++ ((encNat pop ++ encNat ntg ++ encNat loc).map WSym.tok
          ++ tail) := by
    simp only [ruleHeadSyms, List.map_append, List.append_assoc]
  rw [hform, encNat_map_tok] at hx
  cases source with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons_append, List.head?_cons,
      Option.mem_def, Option.some.injEq] at hx
    exact hx ▸ (by decide)
  | succ m =>
    simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hx
    exact hx ▸ (by decide)

/-- **One rule's step.** The frame is dug down to the record, the rule's head moved aside whole,
the first target's replacement word sliced out by its **own count** — nothing needs it framed in
advance — and the word framed exactly as the word startup reads it, with the head and everything
after the word kept below. The run ends at the word startup's own first label. -/
theorem step_n11m_nil (w : WSt) (s : WStk → List WSym) (h : s .pbk = []) :
    TM2.step wProgram (wcfg .n11m w s) = some (wcfg .n12 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .n11m) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- **The continuation's mark, asked for.** With a flag on the head's backup the slice writes the
carried accumulator into the frame and then the mark above it: that is the whole of the caller's
request, and with no flag the slice's own run is untouched. -/
theorem step_n11m_cons (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .pbk = x :: xs) :
    TM2.step wProgram (wcfg .n11m w s)
      = some (wcfg .n11a { w with sym := some x }
          (Function.update (Function.update s .pbk xs) .cand (WSym.ssep :: s .cand))) := by
  show some (TM2.stepAux (wProgram .n11m) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rw [show (Function.update s .pbk xs) .cand = s .cand from
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.pbk) xs s]
  rfl

theorem step_n11c (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .n11c w s)
      = some (wcfg .n12 w (Function.update s .cand (WSym.rmark :: s .cand))) := by
  show some (TM2.stepAux (wProgram .n11c) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem ruleSlice_gen (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop ntg loc : Nat) (push : List Nat) (tail : List WSym) (pb mk acc : List WSym)
    (hpm : (pb = [] ∧ mk = [] ∧ acc = [])
      ∨ (pb = [WSym.rmark] ∧ mk = WSym.rmark :: (acc ++ [WSym.ssep]))) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleSliceBound (stateStore states).length (edgeStore A.edges).length
            (ruleHeadSyms source pop ntg loc).length push.length
            ((push.flatMap encNat).map WSym.tok).length
          + pb.length * (2 * acc.length + 3) ∧
      RunsTo wProgram j
        (wcfg .n0 w (wska [] [] acc []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (ruleHeadSyms source pop ntg loc ++ (wordSyms push ++ tail)))))
          [] [] [] [] pb))
        (wcfg .k0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
            :: (edgeStore A.edges ++ WSym.esep
              :: (wordSyms push ++ WSym.ssep
                :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail))))))
          [] [] [] [] [])) := by
  have hhead : ruleHeadSyms source pop ntg loc ++ (wordSyms push ++ tail)
      = (encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
          ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok
            ++ (wordSyms push ++ tail)))) := by
    simp only [ruleHeadSyms, List.map_append, List.append_assoc]
  have hword : wordSyms push ++ tail
      = (encNat push.length).map WSym.tok ++ ((push.flatMap encNat).map WSym.tok ++ tail) := by
    rw [wordSyms, encListWith, List.map_append, List.append_assoc]
  rw [hhead]
  -- the frame, dug down to the record
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.n0)
    (cont := WLbl.n1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _) _ w
    (wska [] [] acc []
      (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
        :: (edgeStore A.edges ++ WSym.esep
          :: ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
            ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok
              ++ (wordSyms push ++ tail)))))))) [] [] [] [] pb) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.n1)
    (cont := WLbl.n2) rfl (by decide) (stateStore states) (storeSyms_no_ssep _) _ w0
    (wska [] [] acc (stateStore states).reverse
      (stateStore states ++ WSym.ssep
        :: (edgeStore A.edges ++ WSym.esep
          :: ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
            ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok
              ++ (wordSyms push ++ tail))))))) [] [] [] [] pb) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.n2)
    (cont := WLbl.n3) rfl (by decide) (edgeStore A.edges) (storeSyms_no_esep _) _ w1
    (wska [] (stateStore states).reverse acc (stateStore states).reverse
      (edgeStore A.edges ++ WSym.esep
        :: ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
          ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok
            ++ (wordSyms push ++ tail)))))) [] [] [] [] pb) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h2
  -- the rule's head, moved aside whole
  obtain ⟨w3, h3⟩ := moveNum_run (src := WStk.cand) (dst := WStk.key) (self := WLbl.n3)
    (cont := WLbl.n4) rfl (by decide) source _ w2
    (wska [] (stateStore states).reverse acc (stateStore states).reverse
      ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
        ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok
          ++ (wordSyms push ++ tail))))) [] [] (edgeStore A.edges).reverse [] pb) rfl
  simp only [wska_at_key, wska_cand, wska_key, List.append_nil] at h3
  obtain ⟨w4, h4⟩ := moveNum_run (src := WStk.cand) (dst := WStk.key) (self := WLbl.n4)
    (cont := WLbl.n5) rfl (by decide) pop _ w3
    (wska ((encNat source).map WSym.tok).reverse (stateStore states).reverse acc
      (stateStore states).reverse
      ((encNat pop).map WSym.tok ++ ((encNat ntg).map WSym.tok
        ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ tail)))) [] []
      (edgeStore A.edges).reverse [] pb) rfl
  simp only [wska_at_key, wska_cand, wska_key] at h4
  obtain ⟨w5, h5⟩ := moveNum_run (src := WStk.cand) (dst := WStk.key) (self := WLbl.n5)
    (cont := WLbl.n6) rfl (by decide) ntg _ w4
    (wska (((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse)
      (stateStore states).reverse acc (stateStore states).reverse
      ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ tail)))
      [] [] (edgeStore A.edges).reverse [] pb) rfl
  simp only [wska_at_key, wska_cand, wska_key] at h5
  obtain ⟨w6, h6⟩ := moveNum_run (src := WStk.cand) (dst := WStk.key) (self := WLbl.n6)
    (cont := WLbl.n7) rfl (by decide) loc _ w5
    (wska (((encNat ntg).map WSym.tok).reverse
        ++ (((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse))
      (stateStore states).reverse acc (stateStore states).reverse
      ((encNat loc).map WSym.tok ++ (wordSyms push ++ tail)) [] []
      (edgeStore A.edges).reverse [] pb) rfl
  simp only [wska_at_key, wska_cand, wska_key] at h6
  -- the word's count, taken as a counter
  obtain ⟨w7, h7⟩ := moveNum_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.n7)
    (cont := WLbl.n8) rfl (by decide) push.length _ w6
    (wska (((encNat loc).map WSym.tok).reverse
        ++ (((encNat ntg).map WSym.tok).reverse
          ++ (((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse)))
      (stateStore states).reverse acc (stateStore states).reverse
      ((encNat push.length).map WSym.tok
        ++ ((push.flatMap encNat).map WSym.tok ++ tail)) [] [] (edgeStore A.edges).reverse
      [] pb) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h7
  rw [← hword] at h7
  have hkey : (((encNat loc).map WSym.tok).reverse
        ++ (((encNat ntg).map WSym.tok).reverse
          ++ (((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse)))
      = (ruleHeadSyms source pop ntg loc).reverse := by
    simp only [ruleHeadSyms, List.map_append, List.reverse_append, List.append_assoc]
  rw [hkey] at h7
  have hcnt : ((encNat push.length).map WSym.tok).reverse
      = WSym.tok Tok.s :: List.replicate push.length (WSym.tok Tok.u) := by
    rw [encNat_map_tok, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.reverse_replicate, List.singleton_append]
  rw [hcnt] at h7
  -- its terminator dropped, and one letter per unit of it
  have h8 := step_n8 w7
    (wska (ruleHeadSyms source pop ntg loc).reverse (stateStore states).reverse acc
      (stateStore states).reverse ((push.flatMap encNat).map WSym.tok ++ tail)
      (WSym.tok Tok.s :: List.replicate push.length (WSym.tok Tok.u)) []
      (edgeStore A.edges).reverse [] pb)
  simp only [wska_at_cbk, wska_cbk, List.head?_cons, List.tail_cons] at h8
  obtain ⟨j9, w9, hj9, h9⟩ := ruleWord_loop (ruleHeadSyms source pop ntg loc).reverse
    (stateStore states).reverse (stateStore states).reverse (edgeStore A.edges).reverse pb acc push
    [] [] tail { w7 with sym := some (WSym.tok Tok.s) }
  simp only [List.append_nil] at h9
  -- the head put back below the word, and the word framed as the startup reads it
  have h10 := xfer_run (src := WStk.key) (dst := WStk.cand) (self := WLbl.n11)
    (cont := WLbl.n11m) (upd := fun w => { w with sym := none }) rfl (by decide)
    (ruleHeadSyms source pop ntg loc).reverse w9
    (wska (ruleHeadSyms source pop ntg loc).reverse (stateStore states).reverse acc
      (stateStore states).reverse tail [] (List.replicate push.length (WSym.tok Tok.u))
      (edgeStore A.edges).reverse (((push.flatMap encNat).map WSym.tok).reverse) pb) rfl
  simp only [wska_at_cand, wska_key, wska_cand, List.reverse_reverse,
    List.length_reverse] at h10
  -- the continuation's own mark, and the carried accumulator written into the frame below it
  obtain ⟨jm, wm, hjm, hm⟩ : ∃ (jm : Nat) (wm : WSt), jm ≤ pb.length * (2 * acc.length + 3) + 1 ∧
      RunsTo wProgram jm
        (wcfg .n11m { sym := none, eq := w9.eq, hit := w9.hit }
          (wska [] (stateStore states).reverse acc (stateStore states).reverse
            (ruleHeadSyms source pop ntg loc ++ tail) []
            (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
            (((push.flatMap encNat).map WSym.tok).reverse) pb))
        (wcfg .n12 wm
          (wska [] (stateStore states).reverse [] (stateStore states).reverse
            (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)) []
            (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
            (((push.flatMap encNat).map WSym.tok).reverse) [])) := by
    rcases hpm with ⟨hp, hk, ha⟩ | ⟨hp, hk⟩
    · subst hp; subst hk; subst ha
      have h := RunsTo.one (step_n11m_nil { sym := none, eq := w9.eq, hit := w9.hit }
        (wska [] (stateStore states).reverse [] (stateStore states).reverse
          (ruleHeadSyms source pop ntg loc ++ tail) []
          (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
          (((push.flatMap encNat).map WSym.tok).reverse) []) (wska_at_pbk ..))
      exact ⟨1, _, by simp, by simpa only [List.nil_append] using h⟩
    · subst hp; subst hk
      have h1 := step_n11m_cons { sym := none, eq := w9.eq, hit := w9.hit }
        (wska [] (stateStore states).reverse acc (stateStore states).reverse
          (ruleHeadSyms source pop ntg loc ++ tail) []
          (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
          (((push.flatMap encNat).map WSym.tok).reverse) [WSym.rmark]) WSym.rmark []
        (wska_at_pbk ..)
      simp only [wska_pbk, wska_at_cand, wska_cand] at h1
      have h2 := xfer_run (src := WStk.str) (dst := WStk.cbk) (self := WLbl.n11a)
        (cont := WLbl.n11b) (upd := fun w => { w with sym := none }) rfl (by decide) acc
        { sym := some WSym.rmark, eq := w9.eq, hit := w9.hit }
        (wska [] (stateStore states).reverse acc (stateStore states).reverse
          (WSym.ssep :: (ruleHeadSyms source pop ntg loc ++ tail)) []
          (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
          (((push.flatMap encNat).map WSym.tok).reverse) []) rfl
      simp only [wska_at_cbk, wska_str, wska_cbk, List.append_nil] at h2
      have h3 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.n11b)
        (cont := WLbl.n11c) (upd := fun w => { w with sym := none }) rfl (by decide)
        acc.reverse { sym := none, eq := w9.eq, hit := w9.hit }
        (wska [] (stateStore states).reverse [] (stateStore states).reverse
          (WSym.ssep :: (ruleHeadSyms source pop ntg loc ++ tail)) acc.reverse
          (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
          (((push.flatMap encNat).map WSym.tok).reverse) []) rfl
      simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
        List.length_reverse] at h3
      have h4 := step_n11c { sym := none, eq := w9.eq, hit := w9.hit }
        (wska [] (stateStore states).reverse [] (stateStore states).reverse
          (acc ++ WSym.ssep :: (ruleHeadSyms source pop ntg loc ++ tail)) []
          (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
          (((push.flatMap encNat).map WSym.tok).reverse) [])
      simp only [wska_at_cand, wska_cand] at h4
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.one h1) h2) h3)
        (RunsTo.one h4)
      refine ⟨_, _, ?_, by simpa only [List.cons_append, List.append_assoc,
        List.singleton_append, List.nil_append] using hchain⟩
      simp only [List.length_singleton]
      omega
  have h11 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.n12) (L' := WLbl.n13) rfl
    wm
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)) []
      (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
      (((push.flatMap encNat).map WSym.tok).reverse) [])
  simp only [wska_at_cand, wska_cand] at h11
  have h12 := xfer_run (src := WStk.npre) (dst := WStk.cand) (self := WLbl.n13)
    (cont := WLbl.n14) (upd := fun w => { w with sym := none }) rfl (by decide)
    (((push.flatMap encNat).map WSym.tok).reverse)
    wm
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail))) []
      (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse
      (((push.flatMap encNat).map WSym.tok).reverse) []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse,
    List.length_reverse] at h12
  have h13 := step_pushc (k := WStk.cand) (x := WSym.tok Tok.s) (L := WLbl.n14)
    (L' := WLbl.n15) rfl { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      ((push.flatMap encNat).map WSym.tok
        ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail))) []
      (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h13
  have h14 := xfer_run (src := WStk.out) (dst := WStk.cand) (self := WLbl.n15)
    (cont := WLbl.n16) (upd := fun w => { w with sym := none }) rfl (by decide)
    (List.replicate push.length (WSym.tok Tok.u))
    { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.tok Tok.s :: ((push.flatMap encNat).map WSym.tok
        ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)))) []
      (List.replicate push.length (WSym.tok Tok.u)) (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_out, wska_cand, List.length_replicate] at h14
  have hframe : (List.replicate push.length (WSym.tok Tok.u)).reverse
        ++ WSym.tok Tok.s :: ((push.flatMap encNat).map WSym.tok
          ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)))
      = wordSyms push ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)) := by
    rw [List.reverse_replicate, wordSyms, encListWith, List.map_append, encNat_map_tok,
      List.append_assoc, List.append_assoc, List.cons_append, List.nil_append]
  rw [hframe] at h14
  -- and the frame rebuilt
  have h15 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.n16) (L' := WLbl.n17) rfl
    { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (wordSyms push ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail))) [] []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h15
  have h16 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.n17)
    (cont := WLbl.n18) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.esep :: (wordSyms push ++ WSym.ssep
        :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)))) [] [] (edgeStore A.edges).reverse
      [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h16
  have h17 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.n18) (L' := WLbl.n19) rfl
    { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.esep :: (wordSyms push ++ WSym.ssep
        :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)))) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h17
  have h18 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.n19)
    (cont := WLbl.n20) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.esep :: (wordSyms push ++ WSym.ssep
        :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail))))) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h18
  have h19 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.n20) (L' := WLbl.n21) rfl
    { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] [] [] (stateStore states).reverse
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (wordSyms push ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail)))))
      [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h19
  have h20 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.n21)
    (cont := WLbl.k0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := wm.eq, hit := wm.hit }
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (wordSyms push ++ WSym.ssep :: (mk ++ (ruleHeadSyms source pop ntg loc ++ tail))))))
      [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h20
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 h6
  rw [hkey] at c5
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 h10
  have c9b := RunsTo.trans c9 hm
  have c10 := RunsTo.trans c9b (RunsTo.one h11)
  have c11 := RunsTo.trans c10 h12
  have c12 := RunsTo.trans c11 (RunsTo.one h13)
  have c13 := RunsTo.trans c12 h14
  have c14 := RunsTo.trans c13 (RunsTo.one h15)
  have c15 := RunsTo.trans c14 h16
  have c16 := RunsTo.trans c15 (RunsTo.one h17)
  have c17 := RunsTo.trans c16 h18
  have c18 := RunsTo.trans c17 (RunsTo.one h19)
  have hchain := RunsTo.trans c18 h20
  refine ⟨_, _, ?_, hchain⟩
  have hhd : (ruleHeadSyms source pop ntg loc).length
      = ((encNat source).map WSym.tok).length + ((encNat pop).map WSym.tok).length
        + ((encNat ntg).map WSym.tok).length + ((encNat loc).map WSym.tok).length := by
    rw [ruleHeadSyms, List.map_append, List.map_append, List.map_append, List.length_append,
      List.length_append, List.length_append]
  have hs : ((encNat source).map WSym.tok).length = source + 1 := by
    rw [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hp : ((encNat pop).map WSym.tok).length = pop + 1 := by
    rw [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hn : ((encNat ntg).map WSym.tok).length = ntg + 1 := by
    rw [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hl : ((encNat loc).map WSym.tok).length = loc + 1 := by
    rw [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  simp only [ruleSliceBound, hhd, hs, hp, hn, hl] at hj9 ⊢
  omega


/-- **The slice's own run**: with nothing on the head's backup, no mark is written, no
accumulator is moved, and the run is exactly the one that was there before. -/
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
                :: (ruleHeadSyms source pop ntg loc ++ tail))))) [] [] [] [] [])) := by
  obtain ⟨j, w', hj, hrun⟩ := ruleSlice_gen states A source pop ntg loc push tail [] [] []
    (Or.inl ⟨rfl, rfl, rfl⟩) w
  refine ⟨j, w', ?_, by simpa only [List.nil_append] using hrun⟩
  simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using hj

/-- **And with the continuation asked for**: the same slice, with the **carried accumulator**
moved off the store stack into the frame and the rule continuation's mark written above it —
which is where the route finds the accumulator, and why it never has to ride on a stack the word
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
          [] [] [] [] [])) := by
  obtain ⟨j, w', hj, hrun⟩ := ruleSlice_gen states A source pop ntg loc push tail
    [WSym.rmark] (WSym.rmark :: (acc ++ [WSym.ssep])) acc (Or.inr ⟨rfl, rfl⟩) w
  refine ⟨j, w', ?_, by simpa only [List.cons_append, List.append_assoc,
    List.singleton_append, List.nil_append] using hrun⟩
  simpa only [List.length_singleton, Nat.one_mul] using hj

/-- **From a raw rule record to the suffix table its first target's word leads to.** The rule
record, the declaration records and the frozen edge store go in; the word is sliced out by its own
count, turned around, the base layer built and the dynamic program run; and what the machine halts
with denotes `Obligation.leadTable` for that word at every declaration, with the rule's head and
everything after the word handed back untouched. -/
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
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j1, w1, hj1, h1⟩ := ruleSlice_run states A source pop ntg loc push tail w
  obtain ⟨j2, w2, out, hj2, h2, hlen, hsem, hok, hnd, hsz⟩ :=
    canonWord_leadTable states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW push
      (ruleHeadSyms source pop ntg loc ++ tail) w1 (ruleHead_no_rmark source pop ntg loc tail)
      hW hKQ hSPcap hSW hLT hcs
  exact ⟨j1 + j2, w2, out, by omega, RunsTo.trans h1 h2, hlen, hsem, hok, hnd, hsz⟩

/-! ## The route from the word driver's finish into the target step

The word driver's finish now **dispatches**: with the rule continuation's mark on the frame it
does not halt, and this route takes over with the suffix table the driver computed still on the
store stack, the declaration records and the frozen table still in hand, and the rule's head on
the frame.

What it has to do is dig this target's **location** out of that head — the head is four unary
numbers and the location is the last of them — and hand the target step the frame it reads: the
location on top, the declaration records below it, and then the carried accumulator where the
gather's own pass will find it. The declaration records are **duplicated** on the way, because
the mask writer consumes a copy; the other copy, the frozen table and the rest of the head stay
in the residual frame. -/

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
          [] [] [] [] [WSym.amark])) := by
  have hhead : ruleHeadSyms source pop ntg loc ++ tail
      = (encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
          ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok ++ tail))) := by
    simp only [ruleHeadSyms, List.map_append, List.append_assoc]
  rw [hhead]
  -- the carried accumulator, taken off the frame the slice wrote it into
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.out) (self := WLbl.rt0)
    (cont := WLbl.rt1) rfl (by decide) acc hacc
    ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
      ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok ++ tail)))) w
    (wska [] [] prev sms.reverse
      (acc ++ WSym.ssep :: ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
        ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok ++ tail)))))
      [] [] tbl.reverse [] []) rfl
  simp only [wska_at_out, wska_cand, wska_out, List.append_nil] at h0
  -- the rule's head, moved aside number by number
  obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.rt1)
    (cont := WLbl.rt2) rfl (by decide) source _ w0
    (wska [] [] prev sms.reverse
      ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
        ++ ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok ++ tail)))) []
      acc.reverse tbl.reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.rt2)
    (cont := WLbl.rt3) rfl (by decide) pop _ w1
    (wska [] ((encNat source).map WSym.tok).reverse prev sms.reverse
      ((encNat pop).map WSym.tok ++ ((encNat ntg).map WSym.tok
        ++ ((encNat loc).map WSym.tok ++ tail))) [] acc.reverse tbl.reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk] at h2
  obtain ⟨w3, h3⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.rt3)
    (cont := WLbl.rt4) rfl (by decide) ntg _ w2
    (wska [] (((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse)
      prev sms.reverse
      ((encNat ntg).map WSym.tok ++ ((encNat loc).map WSym.tok ++ tail)) [] acc.reverse
      tbl.reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk] at h3
  have hkey : ((encNat ntg).map WSym.tok).reverse
        ++ (((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse)
      = ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).reverse := by
    simp only [List.map_append, List.reverse_append, List.append_assoc]
  rw [hkey] at h3
  -- this target's location, taken off the head
  obtain ⟨w4, h4⟩ := moveNum_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.rt4)
    (cont := WLbl.rt5) rfl (by decide) loc _ w3
    (wska [] ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).reverse prev
      sms.reverse ((encNat loc).map WSym.tok ++ tail) [] acc.reverse tbl.reverse [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h4
  -- and the frame rebuilt from the bottom: the head,
  have h5 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.rt5)
    (cont := WLbl.rt6) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).reverse w4
    (wska [] ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).reverse prev
      sms.reverse tail ((encNat loc).map WSym.tok).reverse acc.reverse tbl.reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.rt6) (L' := WLbl.rt7) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev sms.reverse
      ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)
      ((encNat loc).map WSym.tok).reverse acc.reverse tbl.reverse [] [])
  simp only [wska_at_cand, wska_cand] at h6
  -- the frozen table,
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.rt7)
    (cont := WLbl.rt8) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev sms.reverse
      (WSym.ssep :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))
      ((encNat loc).map WSym.tok).reverse acc.reverse tbl.reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.rt8) (L' := WLbl.rt9) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev sms.reverse
      (tbl ++ WSym.ssep :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))
      ((encNat loc).map WSym.tok).reverse acc.reverse [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  -- the declaration records, duplicated: one copy for the writer, one for the residual frame,
  have h9 := xfer2_run (src := WStk.sbk) (d1 := WStk.cand) (d2 := WStk.kbk) (self := WLbl.rt9)
    (cont := WLbl.rt10) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) sms.reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev sms.reverse
      (WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))
      ((encNat loc).map WSym.tok).reverse acc.reverse [] [] []) rfl
  simp only [wska_at_cand, wska_at_kbk, wska_sbk, wska_cand, wska_kbk, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h9
  -- the spent table's own end mark, so the loop can drop it,
  have h10 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.rt10) (L' := WLbl.rt11)
    rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms prev []
      (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))
      ((encNat loc).map WSym.tok).reverse acc.reverse [] [] [])
  simp only [wska_at_cand, wska_cand] at h10
  have h11 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.rt11) (L' := WLbl.rt12)
    rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms prev []
      (WSym.esep :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))
      ((encNat loc).map WSym.tok).reverse acc.reverse [] [] [])
  simp only [wska_at_cand, wska_cand] at h11
  -- the carried accumulator, where the gather's own pass finds it,
  have h12 := xfer_run (src := WStk.out) (dst := WStk.cand) (self := WLbl.rt12)
    (cont := WLbl.rt13) (upd := fun w => { w with sym := none }) rfl (by decide) acc.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms prev []
      (WSym.ssep :: WSym.esep :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))
      ((encNat loc).map WSym.tok).reverse acc.reverse [] [] []) rfl
  simp only [wska_at_cand, wska_out, wska_cand, List.reverse_reverse,
    List.length_reverse] at h12
  have h13 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.rt13) (L' := WLbl.rt14)
    rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms prev []
      (acc ++ WSym.ssep :: WSym.esep :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))
      ((encNat loc).map WSym.tok).reverse [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h13
  -- the writer's copy of the records, turned around and laid on the frame,
  have h14 := xfer_run (src := WStk.kbk) (dst := WStk.sbk) (self := WLbl.rt14)
    (cont := WLbl.rt15) (upd := fun w => { w with sym := none }) rfl (by decide) sms
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms prev []
      (WSym.ssep :: (acc ++ WSym.ssep :: WSym.esep :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))))
      ((encNat loc).map WSym.tok).reverse [] [] [] []) rfl
  simp only [wska_at_sbk, wska_kbk, wska_sbk, List.append_nil] at h14
  have h15 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.rt15)
    (cont := WLbl.rt16) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev sms.reverse
      (WSym.ssep :: (acc ++ WSym.ssep :: WSym.esep :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))))
      ((encNat loc).map WSym.tok).reverse [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h15
  -- and the location back on top, with the carry flag left for the writer's return
  have h16 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.rt16)
    (cont := WLbl.rt17) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat loc).map WSym.tok).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev []
      (sms ++ WSym.ssep :: (acc ++ WSym.ssep :: WSym.esep :: (sms ++ WSym.ssep
        :: (tbl ++ WSym.ssep
          :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))))
      ((encNat loc).map WSym.tok).reverse [] [] [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h16
  have h17 := step_pushc (k := WStk.pbk) (x := WSym.amark) (L := WLbl.rt17) (L' := WLbl.j0) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] prev []
      ((encNat loc).map WSym.tok ++ (sms ++ WSym.ssep :: (acc ++ WSym.ssep :: WSym.esep
        :: (sms ++ WSym.ssep :: (tbl ++ WSym.ssep
          :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))))
      [] [] [] [] [])
  simp only [wska_at_pbk, wska_pbk] at h17
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 (RunsTo.one h6)
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 (RunsTo.one h10)
  have c10 := RunsTo.trans c9 (RunsTo.one h11)
  have c11 := RunsTo.trans c10 h12
  have c12 := RunsTo.trans c11 (RunsTo.one h13)
  have c13 := RunsTo.trans c12 h14
  have c14 := RunsTo.trans c13 h15
  have c15 := RunsTo.trans c14 h16
  have hchain := RunsTo.trans c15 (RunsTo.one h17)
  refine ⟨_, _, ?_, hchain⟩
  have hhd : ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok).length
      = (source + 1) + (pop + 1) + (ntg + 1) := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
  have hl : ((encNat loc).map WSym.tok).length = loc + 1 := by
    simp only [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  simp only [targetRouteBound, hhd, hl]
  omega

/-! ## One target's gather and join

The suffix table a target's replacement word leads to is on the store stack and the target's
**location** is on the frame. This turns that location into the one-element obligation set the
mask writer reads, writes its mask with the **same writer** every other mask comes from, makes
that mask the key a **keyed gather** selects the location's entry of the table with, and lets the
gather's own fold join it into the accumulator — deduplicated to the canonical cap. No mask and
no entry is supplied.

The run ends at `.m1`, the merge the per-state loop already uses, with the table and the frame
below it untouched: that is the re-entrant point a per-target loop would come back to, and the
**residual frame** is exactly `layerSyms stores ++ rest`. -/

/-- **The writer's return mark, chosen by the carry flag.** Nothing on the head's backup: the
target step's own mark, and the identity accumulator the gather writes. -/
theorem step_j7_nil (w : WSt) (s : WStk → List WSym) (h : s .pbk = []) :
    TM2.step wProgram (wcfg .j7 w s)
      = some (wcfg .j8 { w with sym := none }
          (Function.update s .cand (WSym.ssep :: WSym.jmark :: s .cand))) := by
  show some (TM2.stepAux (wProgram .j7) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  simp only [Option.isNone_none, Bool.cond_true, Function.update_self, Function.update_idem]
  rfl

/-- And with the flag: the **carried accumulator's** mark, which the writer's return reads and
answers by setting the flag again for the gather's initialization. -/
theorem step_j7_cons (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .pbk = x :: xs) :
    TM2.step wProgram (wcfg .j7 w s)
      = some (wcfg .j8 { w with sym := some x }
          (Function.update (Function.update s .pbk xs) .cand
            (WSym.ssep :: WSym.amark :: s .cand))) := by
  show some (TM2.stepAux (wProgram .j7) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Function.update_self, Function.update_idem]
  rw [show (Function.update s .pbk xs) .cand = s .cand from
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.pbk) xs s]
  rfl

theorem step_j12 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .j12 w s)
      = some (wcfg .j13 { w with sym := (s .cbk).head? }
          (Function.update s .cbk (s .cbk).tail)) := by
  show some (TM2.stepAux (wProgram .j12) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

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
      res.length ≤ 2 ^ states.length := by
  -- the location, taken off the frame and laid down as a one-element obligation set
  obtain ⟨w0, h0⟩ := moveNum_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.j0)
    (cont := WLbl.j1) rfl (by decide) loc (stateStore states ++ WSym.ssep :: rest) w
    (wska [] [] (layerSyms stores) []
      ((encNat loc).map WSym.tok ++ (stateStore states ++ WSym.ssep :: rest)) [] [] [] [] [])
    rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h0
  have h1 := step_pushc (k := WStk.npre) (x := WSym.sep) (L := WLbl.j1) (L' := WLbl.j2) rfl w0
    (wska [] [] (layerSyms stores) [] (stateStore states ++ WSym.ssep :: rest)
      ((encNat loc).map WSym.tok).reverse [] [] [] [])
  simp only [wska_at_npre, wska_npre] at h1
  have h2 := xfer_run (src := WStk.cbk) (dst := WStk.npre) (self := WLbl.j2)
    (cont := WLbl.j3) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat loc).map WSym.tok).reverse w0
    (wska [] [] (layerSyms stores) [] (stateStore states ++ WSym.ssep :: rest)
      ((encNat loc).map WSym.tok).reverse [] [] [WSym.sep] []) rfl
  simp only [wska_at_npre, wska_cbk, wska_npre, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := step_push3 (k := WStk.npre) (x := WSym.tok Tok.l) (y := WSym.tok Tok.s)
    (z := WSym.tok Tok.u) (L := WLbl.j3) (L' := WLbl.j4) rfl
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] (layerSyms stores) [] (stateStore states ++ WSym.ssep :: rest) [] [] []
      ((encNat loc).map WSym.tok ++ [WSym.sep]) [])
  simp only [wska_at_npre, wska_npre] at h3
  have htail : WSym.tok Tok.u :: WSym.tok Tok.s :: WSym.tok Tok.l
        :: ((encNat loc).map WSym.tok ++ [WSym.sep])
      = tailSyms [Sum.inl loc] ++ [WSym.sep] := by
    simp only [tailSyms, encListWith, encState, List.length_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_cons,
      List.cons_append, List.append_assoc]
    simp only [encNat, List.replicate_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  rw [htail] at h3
  -- the declaration records parked, the table moved into the frame, and the frame marked
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.j4)
    (cont := WLbl.j5) rfl (by decide) (stateStore states) (storeSyms_no_ssep _) rest
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] (layerSyms stores) [] (stateStore states ++ WSym.ssep :: rest) [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h4
  have h5 := xfer_run (src := WStk.str) (dst := WStk.obk) (self := WLbl.j5)
    (cont := WLbl.j6) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores) w4
    (wska [] [] (layerSyms stores) (stateStore states).reverse rest [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) []) rfl
  simp only [wska_at_obk, wska_str, wska_obk, List.append_nil] at h5
  have h6 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.j6)
    (cont := WLbl.j7) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse rest [] [] (layerSyms stores).reverse
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_j7_nil { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse (layerSyms stores ++ rest) [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) []) (wska_at_pbk ..)
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.j8)
    (cont := WLbl.j9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: WSym.jmark :: (layerSyms stores ++ rest)) [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h8
  have h9 := step_pushc (k := WStk.cbk) (x := WSym.esep) (L := WLbl.j9) (L' := WLbl.s0) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: WSym.jmark :: (layerSyms stores ++ rest)) [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) [])
  simp only [wska_at_cbk, wska_cbk] at h9
  -- the mask, written by the same writer every other mask comes from
  obtain ⟨j10, w10, hj10, h10⟩ := tailMask_cont states [Sum.inl loc] KQ WSym.jmark WLbl.j10
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (layerSyms stores ++ rest) []
    { sym := none, eq := w4.eq, hit := w4.hit } hKQ
  -- made the gather's key
  have h11 := drain_run (src := WStk.str) (self := WLbl.j10) (cont := WLbl.j11) rfl
    (stateStore [Sum.inl loc]) w10
    (wska [] [] (stateStore [Sum.inl loc]) [] (layerSyms stores ++ rest) []
      (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_str] at h11
  have h12 := xfer_run (src := WStk.out) (dst := WStk.cbk) (self := WLbl.j11)
    (cont := WLbl.j12) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep])
    { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] [] (layerSyms stores ++ rest) []
      (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_at_cbk, wska_out, wska_cbk, List.append_nil] at h12
  have hrev : (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]).reverse
      = WSym.sep :: (maskSyms (maskFor states [Sum.inl loc])).reverse := by
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
  rw [hrev] at h12
  have h13 := step_j12 { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] [] (layerSyms stores ++ rest)
      (WSym.sep :: (maskSyms (maskFor states [Sum.inl loc])).reverse) [] [] [] [])
  simp only [wska_at_cbk, wska_cbk, List.head?_cons, List.tail_cons] at h13
  have h14 := xfer_run (src := WStk.cbk) (dst := WStk.key) (self := WLbl.j13)
    (cont := WLbl.j14) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states [Sum.inl loc])).reverse
    { sym := some WSym.sep, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] [] (layerSyms stores ++ rest)
      (maskSyms (maskFor states [Sum.inl loc])).reverse [] [] [] []) rfl
  simp only [wska_at_key, wska_cbk, wska_key, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h14
  have h15 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.j14)
    (cont := WLbl.sl0) (upd := fun _ => ({ sym := none, eq := false, hit := false } : WSt))
    rfl (by decide) [] { sym := none, eq := w10.eq, hit := w10.hit }
    (wska (maskSyms (maskFor states [Sum.inl loc])) [] [] [] (layerSyms stores ++ rest)
      [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_nil, List.nil_append,
    List.length_nil] at h15
  -- and the gather, with its own fold
  obtain ⟨j16, w16, res, hj16, h16, hsem, hnd, hmk, hcap⟩ :=
    gatherJoin_cont states stores ent NB (maskFor states [Sum.inl loc]) rest
      ({ sym := none, eq := false, hit := false } : WSt) hlenS hok hden
      (by rw [maskFor, List.length_map]) rfl
  rw [maskOf_maskFor] at hsem
  have c0 := RunsTo.trans h0 (RunsTo.one h1)
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 (RunsTo.one h3)
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 (RunsTo.one h9)
  have c9 := RunsTo.trans c8 h10
  have c10 := RunsTo.trans c9 h11
  have c11 := RunsTo.trans c10 h12
  have c12 := RunsTo.trans c11 (RunsTo.one h13)
  have c13 := RunsTo.trans c12 h14
  have c14 := RunsTo.trans c13 h15
  have hchain := RunsTo.trans c14 h16
  refine ⟨_, _, res, ?_, hchain, hsem, hnd, hmk, hcap⟩
  have hmono : tailMaskBound states.length 1 ((encNat loc).length + 2) KQ
      ≤ tailMaskBound states.length 1 (KQ + 2) KQ :=
    tailMaskBound_mono (le_refl _) (by omega)
  have hsq : (stateStore [Sum.inl loc]).length = (encNat loc).length + 2 := by
    rw [stateStore, List.map_cons, List.map_nil, storeSyms, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, recSyms_length, encState, List.length_cons]
  have hml : (maskSyms (maskFor states [Sum.inl loc])).length = states.length := by
    rw [maskSyms_eq, List.length_map, maskFor, List.length_map]
  have hlt : ((encNat loc).map WSym.tok).length = loc + 1 := by
    rw [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hlenloc : (encNat loc).length = loc + 1 := by
    rw [encNat, List.length_append, List.length_replicate, List.length_singleton]
  simp only [targetJoinBound, hsq, hml, hlt, hlenloc, List.length_append,
    List.length_singleton] at hloc hmono hj10 hj16 ⊢
  omega

/-- **One target's gather and join, from a carried accumulator.** The same step as
`targetJoin_cont` — the location turned into a one-element obligation set, its mask written by the
same writer, that mask made a keyed gather's key — with two differences: the writer's return mark
is the carried accumulator's, so its return sets the carry flag the gather's initialization reads,
and the accumulator the fold starts from is **lifted off the frame** instead of written as the
identity. What the machine halts with therefore denotes `Obligation.joinAll` of this location's
entry into `D`, the carried accumulator's own denotation — with **no identity added**. -/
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
      res.length ≤ 2 ^ states.length := by
  -- the location, taken off the frame and laid down as a one-element obligation set
  obtain ⟨w0, h0⟩ := moveNum_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.j0)
    (cont := WLbl.j1) rfl (by decide) loc
    (stateStore states ++ WSym.ssep :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)) w
    (wska [] [] (layerSyms stores) []
      ((encNat loc).map WSym.tok ++ (stateStore states ++ WSym.ssep
        :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))) [] [] [] [] [WSym.amark])
    rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h0
  have h1 := step_pushc (k := WStk.npre) (x := WSym.sep) (L := WLbl.j1) (L' := WLbl.j2) rfl w0
    (wska [] [] (layerSyms stores) []
      (stateStore states ++ WSym.ssep :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      ((encNat loc).map WSym.tok).reverse [] [] [] [WSym.amark])
  simp only [wska_at_npre, wska_npre] at h1
  have h2 := xfer_run (src := WStk.cbk) (dst := WStk.npre) (self := WLbl.j2)
    (cont := WLbl.j3) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat loc).map WSym.tok).reverse w0
    (wska [] [] (layerSyms stores) []
      (stateStore states ++ WSym.ssep :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      ((encNat loc).map WSym.tok).reverse [] [] [WSym.sep] [WSym.amark]) rfl
  simp only [wska_at_npre, wska_cbk, wska_npre, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := step_push3 (k := WStk.npre) (x := WSym.tok Tok.l) (y := WSym.tok Tok.s)
    (z := WSym.tok Tok.u) (L := WLbl.j3) (L' := WLbl.j4) rfl
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] (layerSyms stores) []
      (stateStore states ++ WSym.ssep :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      [] [] [] ((encNat loc).map WSym.tok ++ [WSym.sep]) [WSym.amark])
  simp only [wska_at_npre, wska_npre] at h3
  have htail : WSym.tok Tok.u :: WSym.tok Tok.s :: WSym.tok Tok.l
        :: ((encNat loc).map WSym.tok ++ [WSym.sep])
      = tailSyms [Sum.inl loc] ++ [WSym.sep] := by
    simp only [tailSyms, encListWith, encState, List.length_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_cons,
      List.cons_append, List.append_assoc]
    simp only [encNat, List.replicate_one, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
  rw [htail] at h3
  -- the declaration records parked, the table moved into the frame, and the frame marked
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.j4)
    (cont := WLbl.j5) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] (layerSyms stores) []
      (stateStore states ++ WSym.ssep :: (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      [] [] [] (tailSyms [Sum.inl loc] ++ [WSym.sep]) [WSym.amark]) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h4
  have h5 := xfer_run (src := WStk.str) (dst := WStk.obk) (self := WLbl.j5)
    (cont := WLbl.j6) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores) w4
    (wska [] [] (layerSyms stores) (stateStore states).reverse
      (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest) [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) [WSym.amark]) rfl
  simp only [wska_at_obk, wska_str, wska_obk, List.append_nil] at h5
  have h6 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.j6)
    (cont := WLbl.j7) (upd := fun w => { w with sym := none }) rfl (by decide)
    (layerSyms stores).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse
      (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest) [] []
      (layerSyms stores).reverse (tailSyms [Sum.inl loc] ++ [WSym.sep]) [WSym.amark]) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_j7_cons { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)) [] [] []
      (tailSyms [Sum.inl loc] ++ [WSym.sep]) [WSym.amark]) WSym.amark [] (wska_at_pbk ..)
  simp only [wska_at_cand, wska_cand, wska_pbk] at h7
  have h8 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.j8)
    (cont := WLbl.j9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := some WSym.amark, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: WSym.amark
        :: (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)))
      [] [] [] (tailSyms [Sum.inl loc] ++ [WSym.sep]) []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h8
  have h9 := step_pushc (k := WStk.cbk) (x := WSym.esep) (L := WLbl.j9) (L' := WLbl.s0) rfl
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: WSym.amark
        :: (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)))
      [] [] [] (tailSyms [Sum.inl loc] ++ [WSym.sep]) [])
  simp only [wska_at_cbk, wska_cbk] at h9
  -- the mask, written by the same writer, returning on the carried accumulator's own mark
  obtain ⟨j10, w10, hj10, h10⟩ := tailMask_cont states [Sum.inl loc] KQ WSym.amark WLbl.ja0
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)) []
    { sym := none, eq := w4.eq, hit := w4.hit } hKQ
  -- the carry flag written again, for the gather's initialization
  have ha := step_pushc (k := WStk.pbk) (x := WSym.amark) (L := WLbl.ja0) (L' := WLbl.j10) rfl
    w10
    (wska [] [] (stateStore [Sum.inl loc]) []
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)) []
      (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]) [] [] [])
  simp only [wska_at_pbk, wska_pbk] at ha
  -- and the mask made the gather's key
  have h11 := drain_run (src := WStk.str) (self := WLbl.j10) (cont := WLbl.j11) rfl
    (stateStore [Sum.inl loc]) w10
    (wska [] [] (stateStore [Sum.inl loc]) []
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)) []
      (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]) [] [] [WSym.amark]) rfl
  simp only [wska_str] at h11
  have h12 := xfer_run (src := WStk.out) (dst := WStk.cbk) (self := WLbl.j11)
    (cont := WLbl.j12) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep])
    { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] []
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest)) []
      (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]) [] [] [WSym.amark]) rfl
  simp only [wska_at_cbk, wska_out, wska_cbk, List.append_nil] at h12
  have hrev : (maskSyms (maskFor states [Sum.inl loc]) ++ [WSym.sep]).reverse
      = WSym.sep :: (maskSyms (maskFor states [Sum.inl loc])).reverse := by
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
  rw [hrev] at h12
  have h13 := step_j12 { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] []
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      (WSym.sep :: (maskSyms (maskFor states [Sum.inl loc])).reverse) [] [] [] [WSym.amark])
  simp only [wska_at_cbk, wska_cbk, List.head?_cons, List.tail_cons] at h13
  have h14 := xfer_run (src := WStk.cbk) (dst := WStk.key) (self := WLbl.j13)
    (cont := WLbl.j14) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states [Sum.inl loc])).reverse
    { sym := some WSym.sep, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] []
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      (maskSyms (maskFor states [Sum.inl loc])).reverse [] [] [] [WSym.amark]) rfl
  simp only [wska_at_key, wska_cbk, wska_key, List.reverse_reverse, List.length_reverse,
    List.append_nil] at h14
  have h15 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.j14)
    (cont := WLbl.sl0) (upd := fun _ => ({ sym := none, eq := false, hit := false } : WSt))
    rfl (by decide) [] { sym := none, eq := w10.eq, hit := w10.hit }
    (wska (maskSyms (maskFor states [Sum.inl loc])) [] [] []
      (layerSyms stores ++ (storeSyms (accM.map maskToks) ++ WSym.ssep :: rest))
      [] [] [] [] [WSym.amark]) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_nil, List.nil_append,
    List.length_nil] at h15
  -- and the gather, with its fold started from the carried accumulator
  obtain ⟨j16, w16, res, hj16, h16, hsem, hnd, hmk, hcap⟩ :=
    gatherJoin_acc states stores ent NB (maskFor states [Sum.inl loc]) accM D rest
      ({ sym := none, eq := false, hit := false } : WSt) hlenS hok hden
      (by rw [maskFor, List.length_map]) hmask hnodup hDden
  rw [maskOf_maskFor] at hsem
  have c0 := RunsTo.trans h0 (RunsTo.one h1)
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 (RunsTo.one h3)
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 (RunsTo.one h9)
  have c9 := RunsTo.trans c8 h10
  have c9a := RunsTo.trans c9 (RunsTo.one ha)
  have c10 := RunsTo.trans c9a h11
  have c11 := RunsTo.trans c10 h12
  have c12 := RunsTo.trans c11 (RunsTo.one h13)
  have c13 := RunsTo.trans c12 h14
  have c14 := RunsTo.trans c13 h15
  have hchain := RunsTo.trans c14 h16
  refine ⟨_, _, res, ?_, hchain, hsem, hnd, hmk, hcap⟩
  have hmono : tailMaskBound states.length 1 ((encNat loc).length + 2) KQ
      ≤ tailMaskBound states.length 1 (KQ + 2) KQ :=
    tailMaskBound_mono (le_refl _) (by omega)
  have hsq : (stateStore [Sum.inl loc]).length = (encNat loc).length + 2 := by
    rw [stateStore, List.map_cons, List.map_nil, storeSyms, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, recSyms_length, encState, List.length_cons]
  have hml : (maskSyms (maskFor states [Sum.inl loc])).length = states.length := by
    rw [maskSyms_eq, List.length_map, maskFor, List.length_map]
  have hlt : ((encNat loc).map WSym.tok).length = loc + 1 := by
    rw [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hlenloc : (encNat loc).length = loc + 1 := by
    rw [encNat, List.length_append, List.length_replicate, List.length_singleton]
  simp only [targetJoinAccBound, targetJoinBound, hsq, hml, hlt, hlenloc, List.length_append,
    List.length_singleton] at hloc hmono hj10 hj16 ⊢
  omega

/-- The target step's charge is monotone in the suffix table it reads, which is how a run that
computes that table on the machine is charged at the canonical cap instead of at its own size. -/
theorem targetJoinAccBound_mono_SPT {W SM KQ NB SPT SPT' LOC SA : Nat} (h : SPT ≤ SPT') :
    targetJoinAccBound W SM KQ NB SPT LOC SA ≤ targetJoinAccBound W SM KQ NB SPT' LOC SA := by
  have hg : gatherJoinBound W NB W SPT ≤ gatherJoinBound W NB W SPT' :=
    gatherJoinBound_mono (le_refl _) (le_refl _) h
  simp only [targetJoinAccBound, targetJoinBound]
  omega

/-! ## One rule target, from the raw record to the joined accumulator

The input is a canonical rule record's head and **one** target — its location and its counted
replacement word — the declaration records, the frozen encoded edge store, and a **carried
accumulator** on the store stack, whose masks denote `D`. Nothing else: no prepared word, no base
layer, no intermediate table, no mask, no target entry.

The accumulator never leaves the store stack until the **slice** writes it into the frame, below
the continuation's mark: that is the one pass where the store stack is free, and it is why the
loop can keep the accumulator in hand across an iteration that owns the store stack for its
suffix table.

The run ends at the loop's head, with the spent suffix table dropped and the frame back in the
shape the loop reads — so this *is* the loop's body. -/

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
      res.length ≤ 2 ^ states.length := by
  -- the word sliced out of the record, and the carried accumulator written into the frame
  obtain ⟨j1, w1, hj1, h1⟩ := ruleSlice_cont states A source pop ntg loc push tail
    (storeSyms (accM.map maskToks)) w
  -- turned around on the frame
  obtain ⟨j2, w2, hj2, h2⟩ := wordPrep_run states A push LT
    (WSym.rmark :: (storeSyms (accM.map maskToks) ++ WSym.ssep
      :: (ruleHeadSyms source pop ntg loc ++ tail))) w1 hLT
  -- the base layer, built from the declaration records
  obtain ⟨j3, w3, hj3, h3⟩ := base_machine states KQ
    (edgeStore A.edges ++ WSym.esep :: (letterStore push.reverse ++ WSym.ssep
      :: (WSym.rmark :: (storeSyms (accM.map maskToks) ++ WSym.ssep
        :: (ruleHeadSyms source pop ntg loc ++ tail))))) w2 hKQ
  -- the dynamic program, up to the finish's dispatch
  have hSPs : (layerSyms (baseStores states)).length ≤ SP := by
    have hsz := baseStores_size states
    have hmul : states.length * (states.length + 2)
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
      refine Nat.mul_le_mul_left _ ?_
      have h1 : states.length + 1 ≤ 2 ^ states.length * (states.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega
    omega
  obtain ⟨j4, w4, out, hj4, h4, hlen, hsem, hok, hnd, hsz⟩ :=
    word_pre_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW push.reverse
      (baseStores states) (Obligation.baseTable states)
      (WSym.rmark :: (storeSyms (accM.map maskToks) ++ WSym.ssep
        :: (ruleHeadSyms source pop ntg loc ++ tail))) w3 hW hKQ
      (baseStores_length states) (baseStores_ok states) (baseStores_nodup states)
      (baseStores_den states) hSPs hSPcap hSW
      (fun γ hγ => hcs γ (List.mem_reverse.1 hγ))
  rw [List.length_reverse] at hj4
  rw [← leadTable_foldl states A push.reverse, List.reverse_reverse] at hsem
  -- which does not halt: the frame carries the rule continuation's mark
  obtain ⟨w5, h5⟩ := wordFinish_cont (stateStore states) (edgeStore A.edges) (layerSyms out)
    (storeSyms (accM.map maskToks) ++ WSym.ssep
      :: (ruleHeadSyms source pop ntg loc ++ tail)) w4
  -- the route into the target step
  obtain ⟨j6, w6, hj6, h6⟩ := route_run (stateStore states) (edgeStore A.edges)
    (storeSyms (accM.map maskToks)) tail (layerSyms out) source pop ntg loc w5
    (storeSyms_no_ssep _)
  -- the step itself, folding into the carried accumulator
  obtain ⟨j7, w7, res, hj7, h7, hsemj, hndj, hmkj, hcapj⟩ :=
    targetJoin_acc states out (Obligation.tableLookup (Obligation.leadTable states A push))
      (2 ^ states.length) KQ loc accM D
      (WSym.esep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))
      w6 hlen hok hsem hKQ hloc hmask hnodup hDden
  -- and the spent suffix table dropped: the loop's head
  obtain ⟨w8, h8⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.lpz)
    (cont := WLbl.lpz2) rfl (by decide) (layerSyms out) (layerSyms_no_esep out)
    (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
      :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))
    w7
    (wska [] [] (storeSyms (res.map maskToks)) []
      (layerSyms out ++ WSym.esep :: (stateStore states ++ WSym.ssep
        :: (edgeStore A.edges ++ WSym.ssep
          :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail))))
      [] [] [] [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h8
  have h9 := drain_run (src := WStk.cbk) (self := WLbl.lpz2) (cont := WLbl.lp0) rfl
    (layerSyms out).reverse w8
    (wska [] [] (storeSyms (res.map maskToks)) []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source ++ encNat pop ++ encNat ntg).map WSym.tok ++ tail)))
      (layerSyms out).reverse [] [] [] []) rfl
  simp only [wska_cbk, List.length_reverse] at h9
  refine ⟨j1 + (j2 + (j3 + (j4 + ((stateStore states).length + 2
    + (j6 + (j7 + ((layerSyms out).length + 1 + ((layerSyms out).length + 1)))))))),
    { sym := none, eq := w8.eq, hit := w8.hit }, res, ?_, ?_, hsemj, hndj, hmkj, hcapj⟩
  · have hmono : targetJoinAccBound states.length (stateStore states).length KQ
          (2 ^ states.length) (layerSyms out).length (encNat loc).length
          (storeSyms (accM.map maskToks)).length
        ≤ targetJoinAccBound states.length (stateStore states).length KQ
            (2 ^ states.length) SP (encNat loc).length
            (storeSyms (accM.map maskToks)).length :=
      targetJoinAccBound_mono_SPT (by omega)
    omega
  · exact RunsTo.trans h1 (RunsTo.trans h2 (RunsTo.trans h3 (RunsTo.trans h4
      (RunsTo.trans h5 (RunsTo.trans h6 (RunsTo.trans h7 (RunsTo.trans h8 h9)))))))

/-! ## The counted target loop

A rule record says how many targets it has, in unary, and then lists them: each a location and a
counted replacement word. The loop reads that count as a **counter** — one unit per target — and
runs the step above once per unit, carrying the accumulator from one target to the next on the
store stack, which is where the slice picks it up.

The frame between iterations is the record itself, with the count standing for how many targets
are left: `declarations ‖ frozen edges ‖ source ‖ pop ‖ count ‖ remaining targets ‖ trailer`. With
the count spent the machine halts with the accumulator it carried, **without reading a target**;
with a target left it digs the head, takes one unit off the count, and hands the rule step a frame
in which the next target's location and word sit exactly where the first one's did. -/

theorem step_lp4_u (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.u :: xs) :
    TM2.step wProgram (wcfg .lp4 w s)
      = some (wcfg .lp5 { w with sym := some (WSym.tok Tok.u) }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .lp4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The count spent**: the terminator is put back, so the record keeps its shape, and the loop
halts without reading a target. -/
theorem step_lp4_s (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .lp4 w s)
      = some (wcfg .lhd { w with sym := some (WSym.tok Tok.s) }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .lp4) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some (WSym.tok Tok.u)) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb]
  rfl

theorem encNat_succ_map (n : Nat) :
    (encNat (n + 1)).map WSym.tok = WSym.tok Tok.u :: (encNat n).map WSym.tok := by
  rw [encNat, encNat, List.replicate_succ, List.cons_append, List.map_cons]

theorem encNat_zero_map : (encNat 0).map WSym.tok = [WSym.tok Tok.s] := by
  rw [encNat, List.replicate_zero, List.nil_append, List.map_cons, List.map_nil]

theorem headSyms_split (source pop n : Nat) :
    (encNat source ++ encNat pop ++ encNat n).map WSym.tok
      = (encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok ++ (encNat n).map WSym.tok) := by
  simp only [List.map_append, List.append_assoc]

theorem headSyms_rev (source pop : Nat) :
    ((encNat pop).map WSym.tok).reverse ++ ((encNat source).map WSym.tok).reverse
      = ((encNat source ++ encNat pop).map WSym.tok).reverse := by
  simp only [List.map_append, List.reverse_append]

theorem ruleHeadSyms_split (source pop n loc : Nat) :
    ruleHeadSyms source pop n loc
      = (encNat source ++ encNat pop).map WSym.tok
          ++ ((encNat n).map WSym.tok ++ (encNat loc).map WSym.tok) := by
  simp only [ruleHeadSyms, List.map_append, List.append_assoc]

/-- **One turn of the loop's frame work**: the count read, one unit taken, and the rule step's own
entry frame built — the declaration records duplicated, the frozen table marked for the word
startup, and the next target's location and word where the step reads them. The carried
accumulator is untouched: it stays on the store stack for the slice. -/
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
          [] [] [] [] [WSym.rmark])) := by
  have hsplit : (encNat source ++ encNat pop).map WSym.tok
        ++ ((encNat (n + 1)).map WSym.tok
          ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))
      = (encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
          ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
            ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest))))) := by
    simp only [List.map_append, encNat_succ_map, List.append_assoc, List.cons_append]
  rw [hsplit]
  -- the declaration records and the frozen table parked
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.lp0)
    (cont := WLbl.lp1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
      ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
        ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest))))))) w
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
          ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
            ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.lp1)
    (cont := WLbl.lp2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
      ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
        ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))) w0
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
        ++ ((encNat pop).map WSym.tok ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
          ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))))
      [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  -- the rule's source and popped symbol moved aside
  obtain ⟨w2, h2⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.lp2)
    (cont := WLbl.lp3) rfl (by decide) source _ w1
    (wska [] [] st (stateStore states).reverse
      ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
        ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
          ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest))))))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.lp3)
    (cont := WLbl.lp4) rfl (by decide) pop _ w2
    (wska [] ((encNat source).map WSym.tok).reverse st (stateStore states).reverse
      ((encNat pop).map WSym.tok ++ (WSym.tok Tok.u :: ((encNat n).map WSym.tok
        ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk] at h3
  rw [headSyms_rev] at h3
  -- one unit of the count taken for this target
  have h4 := step_lp4_u w3
    (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
      (stateStore states).reverse
      (WSym.tok Tok.u :: ((encNat n).map WSym.tok
        ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest))))
      [] [] (edgeStore A.edges).reverse [] [])
    ((encNat n).map WSym.tok ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))
    (wska_at_cand ..)
  rw [wska_cand] at h4
  -- and the frame rebuilt for the rule step
  have h5 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.lp5)
    (cont := WLbl.lp6) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat source ++ encNat pop).map WSym.tok).reverse
    { w3 with sym := some (WSym.tok Tok.u) }
    (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
      (stateStore states).reverse
      ((encNat n).map WSym.tok ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.lp6) (L' := WLbl.lp7) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] st (stateStore states).reverse
      ((encNat source ++ encNat pop).map WSym.tok
        ++ ((encNat n).map WSym.tok ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest))))
      [] [] (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.lp7)
    (cont := WLbl.lp8) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] st (stateStore states).reverse
      (WSym.esep :: ((encNat source ++ encNat pop).map WSym.tok
        ++ ((encNat n).map WSym.tok ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.lp8) (L' := WLbl.lp9) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.esep :: ((encNat source ++ encNat pop).map WSym.tok
        ++ ((encNat n).map WSym.tok ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))
      [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer2_run (src := WStk.sbk) (d1 := WStk.cand) (d2 := WStk.kbk) (self := WLbl.lp9)
    (cont := WLbl.lp10) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) (stateStore states).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] st (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: ((encNat source ++ encNat pop).map WSym.tok
          ++ ((encNat n).map WSym.tok
            ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_at_kbk, wska_sbk, wska_cand, wska_kbk, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h9
  have h10 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.lp10) (L' := WLbl.lp11)
    rfl { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states) st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: ((encNat source ++ encNat pop).map WSym.tok
          ++ ((encNat n).map WSym.tok
            ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h10
  have h11 := xfer_run (src := WStk.kbk) (dst := WStk.sbk) (self := WLbl.lp11)
    (cont := WLbl.lp12) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states) { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states) st []
      (WSym.ssep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: ((encNat source ++ encNat pop).map WSym.tok
          ++ ((encNat n).map WSym.tok
            ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))))
      [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_kbk, wska_sbk, List.append_nil] at h11
  have h12 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.lp12)
    (cont := WLbl.lp13) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] st (stateStore states).reverse
      (WSym.ssep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: ((encNat source ++ encNat pop).map WSym.tok
          ++ ((encNat n).map WSym.tok
            ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))))
      [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h12
  have h13 := step_pushc (k := WStk.pbk) (x := WSym.rmark) (L := WLbl.lp13) (L' := WLbl.n0) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
        :: (edgeStore A.edges ++ WSym.esep
          :: ((encNat source ++ encNat pop).map WSym.tok
            ++ ((encNat n).map WSym.tok
              ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))))))
      [] [] [] [] [])
  simp only [wska_at_pbk, wska_pbk] at h13
  have hframe : (encNat source ++ encNat pop).map WSym.tok
        ++ ((encNat n).map WSym.tok
          ++ ((encNat loc).map WSym.tok ++ (wordSyms push ++ rest)))
      = ruleHeadSyms source pop n loc ++ (wordSyms push ++ rest) := by
    rw [ruleHeadSyms_split, List.append_assoc, List.append_assoc]
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 (RunsTo.one h4)
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 (RunsTo.one h6)
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 (RunsTo.one h10)
  have c10 := RunsTo.trans c9 h11
  have c11 := RunsTo.trans c10 h12
  have hchain := RunsTo.trans c11 (RunsTo.one h13)
  rw [hframe] at hchain
  refine ⟨_, _, ?_, hchain⟩
  have hs : ((encNat source).map WSym.tok).length = source + 1 := by
    simp only [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hp : ((encNat pop).map WSym.tok).length = pop + 1 := by
    simp only [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hsp : ((encNat source ++ encNat pop).map WSym.tok).length = source + pop + 2 := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
    omega
  simp only [targetLoopStepBound, hsp]
  omega

/-- **The loop's halt, dispatched.** With nothing but the record's trailer below the spent count
the loop halts exactly as before — the count's terminator put back; the serializer's mark routes
the fold's masks into the candidate writer, the mark itself consumed. -/
theorem step_lhd_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .lhd w s)
      = some (wcfg .lh0 { w with sym := none }
          (Function.update s .cand [WSym.tok Tok.s])) := by
  show some (TM2.stepAux (wProgram .lhd) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h, h]
  rfl

/-- **The halt mark**: the loop halts as it did, the mark left where it was. -/
theorem step_lhd_halt (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.hmark :: xs) :
    TM2.step wProgram (wcfg .lhd w s)
      = some (wcfg .lh0 { w with sym := some WSym.hmark }
          (Function.update s .cand (WSym.tok Tok.s :: s .cand))) := by
  show some (TM2.stepAux (wProgram .lhd) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true, Function.update_idem,
    Function.update_self]
  rw [← h]
  rfl

/-- **Anything else** — the next rule's first byte, or a driver's own mark — and the masks the
fold left on the store stack are written out as candidate edge records instead. What was read
goes back untouched. -/
theorem step_lhd_cont (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.hmark) :
    TM2.step wProgram (wcfg .lhd w s)
      = some (wcfg .cq0 { w with sym := some x }
          (Function.update s .cand (WSym.tok Tok.s :: s .cand))) := by
  show some (TM2.stepAux (wProgram .lhd) w s) = _
  have hb : ((some x == some WSym.hmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb, Function.update_idem, Function.update_self]
  rw [← h]
  rfl

/-- **The count found spent**: the declaration records and the frozen table parked, the rule's
source and popped symbol moved aside, and the counter's terminator taken — the dig the halt and
the candidate serializer share, with what follows the record on top of the frame. -/
theorem targetDig_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (trailer st : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .lp0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ ((encNat 0).map WSym.tok ++ trailer)))) [] [] [] [] []))
        (wcfg .lhd w' (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
          (stateStore states).reverse trailer [] [] (edgeStore A.edges).reverse [] [])) := by
  have hzero : (encNat 0).map WSym.tok ++ trailer = WSym.tok Tok.s :: trailer := by
    rw [encNat_zero_map, List.singleton_append]
  rw [hzero]
  have hsplit : (encNat source ++ encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer
      = (encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer) := by
    simp only [List.map_append, List.append_assoc]
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.lp0)
    (cont := WLbl.lp1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
      ++ ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer))) w
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer)))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.lp1)
    (cont := WLbl.lp2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer))
    w0
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
        ++ ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer))) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.lp2)
    (cont := WLbl.lp3) rfl (by decide) source _ w1
    (wska [] [] st (stateStore states).reverse
      ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.lp3)
    (cont := WLbl.lp4) rfl (by decide) pop _ w2
    (wska [] ((encNat source).map WSym.tok).reverse st (stateStore states).reverse
      ((encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk] at h3
  rw [headSyms_rev] at h3
  -- the counter's terminator: put back, and no target read
  have h4 := step_lp4_s w3
    (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
      (stateStore states).reverse (WSym.tok Tok.s :: trailer) [] []
      (edgeStore A.edges).reverse [] []) trailer (wska_at_cand ..)
  simp only [wska_cand] at h4
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have hchain := RunsTo.trans c2 (RunsTo.one h4)
  rw [← hsplit] at hchain
  refine ⟨_, _, ?_, hchain⟩
  have hsp : ((encNat source ++ encNat pop).map WSym.tok).length = source + pop + 2 := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
    omega
  simp only [targetLoopDigBound, hsp]
  omega

/-- **The count spent**: the loop reads the counter's terminator, hands the rule's head, the
frozen table and the declaration records back to the frame, and halts — with the accumulator it
carried still on the store stack and **no target read**. The record comes back exactly as it went
in, its count exhausted. -/
theorem targetHalt_end (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (trailer st : List WSym) (w3 : WSt)
    (htr : ∀ x ∈ trailer.head?, x = WSym.hmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ targetLoopHaltBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop).map WSym.tok).length
          - targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .lhd w3 (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
          (stateStore states).reverse trailer [] [] (edgeStore A.edges).reverse [] []))
        (whlt w' (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ ((encNat 0).map WSym.tok ++ trailer)))) [] [] [] [] [])) := by
  -- and the dispatch: nothing asked for, so the loop halts as it did
  obtain ⟨wd, hd⟩ : ∃ wd, TM2.step wProgram
      (wcfg .lhd w3
        (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
          (stateStore states).reverse trailer [] []
          (edgeStore A.edges).reverse [] []))
      = some (wcfg .lh0 wd
        (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
          (stateStore states).reverse (WSym.tok Tok.s :: trailer) [] []
          (edgeStore A.edges).reverse [] [])) := by
    cases trailer with
    | nil =>
      have h := step_lhd_nil { w3 with sym := some (WSym.tok Tok.s) }
        (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
          (stateStore states).reverse ([] : List WSym) [] []
          (edgeStore A.edges).reverse [] []) (wska_at_cand ..)
      simp only [wska_cand] at h
      exact ⟨_, h⟩
    | cons x xs =>
      have hx : x = WSym.hmark := htr x (by simp)
      subst hx
      have h := step_lhd_halt { w3 with sym := some (WSym.tok Tok.s) }
        (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
          (stateStore states).reverse (WSym.hmark :: xs) [] []
          (edgeStore A.edges).reverse [] []) xs (wska_at_cand ..)
      simp only [wska_cand] at h
      exact ⟨_, h⟩
  -- the head, the table and the records handed back
  have h5 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.lh0)
    (cont := WLbl.lh1) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat source ++ encNat pop).map WSym.tok).reverse wd
    (wska [] ((encNat source ++ encNat pop).map WSym.tok).reverse st
      (stateStore states).reverse (WSym.tok Tok.s :: trailer) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.lh1) (L' := WLbl.lh2) rfl
    { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] st (stateStore states).reverse
      ((encNat source ++ encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer) [] []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.lh2)
    (cont := WLbl.lh3) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] st (stateStore states).reverse
      (WSym.ssep :: ((encNat source ++ encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.lh3) (L' := WLbl.lh4) rfl
    { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source ++ encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer))
      [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.lh4)
    (cont := WLbl.lh5) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] st (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source ++ encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer)))
      [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have h10 := step_hlt (L := WLbl.lh5) rfl { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source ++ encNat pop).map WSym.tok ++ WSym.tok Tok.s :: trailer)))
      [] [] [] [] [])
  have c4 := RunsTo.trans (RunsTo.one hd) h5
  have c5 := RunsTo.trans c4 (RunsTo.one h6)
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have hchain := RunsTo.trans c8 (RunsTo.one h10)
  refine ⟨_, _, ?_, hchain⟩
  have hsp : ((encNat source ++ encNat pop).map WSym.tok).length = source + pop + 2 := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
    omega
  simp only [targetLoopHaltBound, targetLoopDigBound, hsp]
  omega

/-- **A declared state, declared once, canonicalizes to itself.** This is what makes the machine's
target step and the rule semantics agree target for target: the step folds the entry of **every
position** the location's mask selects, and a duplicate-free declaration list has exactly one. -/
theorem canon_singleton_of_mem : ∀ (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat),
    q ∈ states → states.Nodup → Saturation.canon states [q] = [q] := by
  intro states
  induction states with
  | nil => intro q hq _; simp at hq
  | cons p ps ih =>
    intro q hq hnd
    have hnd' := List.nodup_cons.1 hnd
    rw [Saturation.canon, List.filter_cons]
    split
    · rename_i hc
      have hpq : p = q := by simpa using hc
      subst hpq
      refine congrArg (List.cons p) ?_
      rw [List.filter_eq_nil_iff]
      intro r hr hrp
      have hrq : r = p := by simpa using hrp
      exact hnd'.1 (hrq ▸ hr)
    · rename_i hc
      have hpq : p ≠ q := by
        intro hce
        exact hc (by simp [hce])
      have hqps : q ∈ ps := by
        rcases List.mem_cons.1 hq with h | h
        · exact absurd h.symm hpq
        · exact h
      have ihq := ih q hqps hnd'.2
      rw [Saturation.canon] at ihq
      exact ihq

/-- **One target's fold, against the rule semantics.** The machine's target step folds the
location's entry into the accumulator once — which is exactly `Obligation.joinAll`'s own step for
that target, provided the location is declared and declared once. -/
theorem joinAll_canon_singleton (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (q : Nat ⊕ Nat)
    (acc : List (List (Nat ⊕ Nat))) (hq : q ∈ states) (hnd : states.Nodup) :
    Obligation.joinAll states ent (Saturation.canon states [q]) acc
      = Obligation.joinStep states acc (ent q) := by
  rw [canon_singleton_of_mem states q hq hnd, Obligation.joinAll, Obligation.joinAll]

theorem maskStore_length_le (states : List (Nat ⊕ Nat)) (ms : List (List Bool))
    (hnodup : ms.Nodup) (hm : ∀ m ∈ ms, ∃ T, m = maskFor states T) :
    (storeSyms (ms.map maskToks)).length ≤ 2 ^ states.length * (states.length + 1) := by
  have hwidth : ∀ r ∈ ms.map maskToks, r.length ≤ states.length := by
    intro r hr
    obtain ⟨m, hmm, hmr⟩ := List.mem_map.1 hr
    obtain ⟨T, hT⟩ := hm m hmm
    rw [← hmr, maskToks_length, hT, maskFor_length]
  have h := storeSyms_length_le states.length (ms.map maskToks) hwidth
  rw [List.length_map] at h
  exact Nat.le_trans h
    (Nat.mul_le_mul_right _ (maskList_length_le_two_pow states ms hnodup hm))


/-- **The count spent, end to end**: the dig and the halt — the record back exactly as it went
in, its count exhausted, and the accumulator still on the store stack. -/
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
              ++ ((encNat 0).map WSym.tok ++ trailer)))) [] [] [] [] [])) := by
  obtain ⟨j0, w3, hj0, hdig⟩ := targetDig_run states A source pop trailer st w
  obtain ⟨j1, w', hj1, hend⟩ := targetHalt_end states A source pop trailer st w3 htr
  refine ⟨j0 + j1, w', ?_, RunsTo.trans hdig hend⟩
  simp only [targetLoopHaltBound, targetLoopDigBound] at hj0 hj1 ⊢
  omega

theorem encTarget_map_tok (tg : Target Nat Nat) :
    (encTarget tg).map WSym.tok
      = (encNat tg.location).map WSym.tok ++ wordSyms tg.push := by
  rw [encTarget, List.map_append, wordSyms]

theorem tgtSyms_cons (tg : Target Nat Nat) (ts : List (Target Nat Nat)) :
    ((tg :: ts).flatMap encTarget).map WSym.tok
      = (encNat tg.location).map WSym.tok
          ++ (wordSyms tg.push ++ (ts.flatMap encTarget).map WSym.tok) := by
  rw [List.flatMap_cons, List.map_append, encTarget_map_tok, List.append_assoc]

theorem headSyms_assoc (source pop n : Nat) (rest : List WSym) :
    (encNat source ++ encNat pop ++ encNat n).map WSym.tok ++ rest
      = (encNat source ++ encNat pop).map WSym.tok ++ ((encNat n).map WSym.tok ++ rest) := by
  simp only [List.map_append, List.append_assoc]

/-- **The counted target loop.** One iteration per unit of the record's own target count, the
accumulator carried from one target to the next on the store stack, and the count spent returning
that accumulator without reading a target. The invariant is stated for an **arbitrary** carried
accumulator and an arbitrary suffix of the target list, which is what makes it an induction. -/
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
        res.length ≤ 2 ^ states.length := by
  intro ts
  induction ts with
  | nil =>
    intro accM D w _ hmask hnodup hDden _
    obtain ⟨j, w', hj, hrun⟩ := targetDig_run states A source pop trailer
      (storeSyms (accM.map maskToks)) w
    refine ⟨j, w', accM, ?_, ?_, ?_, hnodup, hmask,
      maskList_length_le_two_pow states accM hnodup hmask⟩
    · simp only [targetLoopBound, targetLoopHaltBound, targetLoopDigBound, List.length_nil,
        Nat.zero_mul, Nat.zero_add] at hj ⊢
      omega
    · simpa only [List.length_nil, List.flatMap_nil, List.map_nil, List.nil_append,
        encNat_zero_map] using hrun
    · intro T
      simpa only [Obligation.joinAll] using hDden T
  | cons tg ts ih =>
    intro accM D w hlen hmask hnodup hDden hts
    obtain ⟨hloc0, hlocL, hlenL, hLS, hSW, hcs⟩ := hts tg (List.mem_cons_self ..)
    have hSAcap : (storeSyms (accM.map maskToks)).length
        ≤ 2 ^ states.length * (states.length + 1) :=
      maskStore_length_le states accM hnodup hmask
    -- the count read, one unit taken, and the frame built for the rule step
    obtain ⟨j1, w1, hj1, h1⟩ := targetIter_run states A source pop ts.length tg.location
      tg.push ((ts.flatMap encTarget).map WSym.tok ++ trailer)
      (storeSyms (accM.map maskToks)) w
    -- this target's whole run, folded into the carried accumulator
    obtain ⟨j2, w2, res, hj2, h2, hsem2, hnd2, hmk2, hcap2⟩ :=
      ruleTarget_cont states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW source pop ts.length
        tg.location tg.push accM D ((ts.flatMap encTarget).map WSym.tok ++ trailer) w1 hW hKQ
        hSPcap hSW (fun γ hγ => (hcs γ hγ).1) (Nat.le_trans hlocL hLOCKQ) hmask hnodup hDden hcs
    -- and the rest of the targets, from the accumulator this one left
    obtain ⟨j3, w3, out, hj3, h3, hsem3, hnd3, hmk3, hcap3⟩ :=
      ih res (Obligation.joinStep states D
          (Obligation.leadSetsDp states A (Sum.inl tg.location) tg.push)) w2
        (by simp only [List.length_cons] at hlen; omega) hmk2 hnd2
        (by
          intro T
          rw [← hsem2 T, Obligation.leadSetsDp,
            joinAll_canon_singleton states _ (Sum.inl tg.location) D hloc0 hnd])
        (fun tg' htg' => hts tg' (List.mem_cons_of_mem tg htg'))
    refine ⟨j1 + (j2 + j3), w3, out, ?_, ?_, ?_, hnd3, hmk3, hcap3⟩
    · -- one iteration's charge, at the caps the record allows
      have hmul1 : tg.push.length
            * wordStepBound states.length NT ST (stateStore states).length SS KQ WG
                (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
                (2 ^ states.length) K SW
          ≤ LEN * wordStepBound states.length NT ST (stateStore states).length SS KQ WG
                (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
                (2 ^ states.length) K SW := Nat.mul_le_mul_right _ hlenL
      have hmul2 : tg.push.length * (2 * LT + 3) ≤ LEN * (2 * LT + 3) :=
        Nat.mul_le_mul_right _ hlenL
      have hhd : (ruleHeadSyms source pop ts.length tg.location).length
          ≤ ((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1) + LOC := by
        have hcnt : (encNat ts.length).length ≤ NTG + 1 := by
          simp only [encNat, List.length_append, List.length_replicate, List.length_singleton]
          simp only [List.length_cons] at hlen
          omega
        have hsp : ((encNat source ++ encNat pop).map WSym.tok).length
            = (encNat source).length + (encNat pop).length := by
          simp only [List.length_map, List.length_append]
        simp only [ruleHeadSyms, List.length_map, List.length_append, hsp]
        omega
      have hlocm : ((encNat tg.location).map WSym.tok).length ≤ LOC := by
        simpa only [List.length_map] using hlocL
      have hcntm : ((encNat source ++ encNat pop ++ encNat ts.length).map WSym.tok).length
          ≤ ((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1) := by
        have hcnt : (encNat ts.length).length ≤ NTG + 1 := by
          simp only [encNat, List.length_append, List.length_replicate, List.length_singleton]
          simp only [List.length_cons] at hlen
          omega
        simp only [List.length_map, List.length_append]
        simp only [List.length_map, List.length_append] at *
        omega
      have hroute : targetRouteBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop ++ encNat ts.length).map WSym.tok).length
            ((encNat tg.location).map WSym.tok).length
            (storeSyms (accM.map maskToks)).length
          ≤ targetRouteBound (stateStore states).length (edgeStore A.edges).length
              (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1)) LOC
              (2 ^ states.length * (states.length + 1)) := by
        simp only [targetRouteBound]
        omega
      have hjoin : targetJoinAccBound states.length (stateStore states).length KQ
            (2 ^ states.length) SP (encNat tg.location).length
            (storeSyms (accM.map maskToks)).length
          ≤ targetJoinAccBound states.length (stateStore states).length KQ
              (2 ^ states.length) SP LOC (2 ^ states.length * (states.length + 1)) := by
        simp only [targetJoinAccBound, targetJoinBound]
        omega
      have hstep : targetLoopStepBound (stateStore states).length (edgeStore A.edges).length
            ((encNat source ++ encNat pop).map WSym.tok).length
          ≤ targetLoopStepBound (stateStore states).length (edgeStore A.edges).length
              (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1)) := by
        simp only [targetLoopStepBound]
        omega
      have hiter : j1 + j2 ≤ targetIterBound states.length NT ST (stateStore states).length SS
            KQ WG (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW LEN
            (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1) + LOC)
            (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1)) LOC LS
            (2 ^ states.length * (states.length + 1)) := by
        simp only [targetIterBound, ruleSliceAccBound, ruleSliceBound, wordPrepBound]
          at hj1 hj2 ⊢
        omega
      simp only [targetLoopBound, List.length_cons] at hj3 ⊢
      set IB := targetIterBound states.length NT ST (stateStore states).length SS KQ WG
        (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
        (2 ^ states.length) K SW LEN
        (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1) + LOC)
        (((encNat source ++ encNat pop).map WSym.tok).length + (NTG + 1)) LOC LS
        (2 ^ states.length * (states.length + 1)) with hIB
      have hsucc : (ts.length + 1) * IB = ts.length * IB + IB := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hframe : (encNat source ++ encNat pop ++ encNat ts.length).map WSym.tok
            ++ ((ts.flatMap encTarget).map WSym.tok ++ trailer)
          = (encNat source ++ encNat pop).map WSym.tok
              ++ ((encNat ts.length).map WSym.tok
                ++ ((ts.flatMap encTarget).map WSym.tok ++ trailer)) :=
        headSyms_assoc source pop ts.length _
      rw [hframe] at h2
      have hin : ((encNat (ts.length + 1)).map WSym.tok
            ++ (((tg :: ts).flatMap encTarget).map WSym.tok ++ trailer))
          = (encNat (ts.length + 1)).map WSym.tok
              ++ ((encNat tg.location).map WSym.tok
                ++ (wordSyms tg.push ++ ((ts.flatMap encTarget).map WSym.tok ++ trailer))) := by
        rw [tgtSyms_cons, List.append_assoc, List.append_assoc]
      simp only [List.length_cons, hin]
      exact RunsTo.trans h1 (RunsTo.trans h2 h3)
    · intro T
      rw [Obligation.joinAll]
      exact hsem3 T

/-- **A rule record splits exactly as the loop reads it**: the source, the popped symbol, the
target count, and then the targets. -/
theorem encRule_map_tok (r : Rule Nat Nat) :
    (encRule r).map WSym.tok
      = (encNat r.source ++ encNat r.pop).map WSym.tok
          ++ ((encNat r.targets.length).map WSym.tok
            ++ (r.targets.flatMap encTarget).map WSym.tok) := by
  simp only [encRule, encListWith, List.map_append, List.append_assoc]

/-- **One whole rule, from its canonical record to its obligation masks.** The input is the
record `(encRule r).map tok` — source, popped symbol, target count, then the targets, each a
location and a counted replacement word — the declaration records, the frozen encoded edge store,
the identity accumulator serialized on the store stack, and whatever follows the record. The
machine runs one iteration per unit of the record's **own** count, each computing that target's
suffix table from the raw edge records and folding its entry into the accumulator carried from
the targets before it, and halts when the count is spent.

What it halts with denotes `Obligation.ruleSets states A r` member for member — the per-rule fold
`satCandidates` takes its obligation sets from, before any edge is serialized — duplicate-free,
canonical and inside the `2 ^ |states|` cap. The record comes back with its count exhausted and
the trailer untouched. -/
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
      res.length ≤ 2 ^ states.length := by
  obtain ⟨j, w', res, hj, hrun, hsem, hnd', hmk, hcap⟩ :=
    targets_loop states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS
      r.targets.length r.source r.pop trailer hW hKQ hSPcap hnd hLOCKQ r.targets
      [maskFor states []] (Obligation.joinStart states) w (le_refl _)
      (fun a ha => ⟨[], by rw [List.mem_singleton] at ha; exact ha⟩) (List.nodup_singleton _)
      (joinStart_den states) hts
  simp only [List.map_cons, List.map_nil] at hrun
  obtain ⟨j2, w2, hj2, hend⟩ := targetHalt_end states A r.source r.pop trailer
    (storeSyms (res.map maskToks)) w' htr
  refine ⟨j + j2, w2, res, ?_, ?_, ?_, hnd', hmk, hcap⟩
  · simp only [targetLoopBound, targetLoopHaltBound, targetLoopDigBound] at hj hj2 ⊢
    omega
  · rw [encRule_map_tok, List.append_assoc, List.append_assoc]
    exact RunsTo.trans (by simpa only [List.append_assoc] using hrun) hend
  · intro T
    rw [Obligation.ruleSets]
    exact hsem T

/-- **And that is the rule's slice of the saturation round's candidates**: each obligation set the
machine's masks denote gives the edge `⟨inl r.source, r.pop, T⟩` the round proposes for this rule,
in `Saturation.satCandidates` itself — the serialization of those edges is all that is left. -/
theorem ruleSets_mem_satCandidates (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (r : Rule Nat Nat) (hr : r ∈ sys.rules)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r' ∈ sys.rules, ∀ tg ∈ r'.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (T : List (Nat ⊕ Nat)) (hT : T ∈ Obligation.ruleSets states A r) :
    (⟨Sum.inl r.source, r.pop, T⟩ : Edge (Nat ⊕ Nat) Nat)
      ∈ Saturation.satCandidates states sys A := by
  have hdp : (⟨Sum.inl r.source, r.pop, T⟩ : Edge (Nat ⊕ Nat) Nat)
      ∈ Obligation.satCandidatesDp states sys A := by
    rw [Obligation.satCandidatesDp, List.mem_flatMap]
    exact ⟨r, hr, List.mem_map.2 ⟨T, hT, rfl⟩⟩
  exact (Obligation.mem_satCandidatesDp_iff_mem_satCandidates hstates hroots).1 hdp

/-! ## The per-rule fold's own semantics

Three facts the eventual per-target loop turns on, stated against `Obligation.joinAll` itself —
the semantics of a rule, not of the machine:

* **zero targets return the carried accumulator**, not `joinStart`;
* a target whose location is **off the declared domain** contributes the identity, because
  `canon states [q]` is empty there;
* a **declared** target whose suffix entry is **empty annihilates** the fold — conjunction with
  nothing to conjoin leaves no obligation set at all.

The second and third are genuinely different, and only the second is an identity. -/

theorem joinAll_nil_targets (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (acc : List (List (Nat ⊕ Nat))) :
    Obligation.joinAll states ent [] acc = acc := rfl

theorem joinStep_nil_opts (states : List (Nat ⊕ Nat)) (acc : List (List (Nat ⊕ Nat))) :
    Obligation.joinStep states acc [] = [] := by
  rw [Obligation.joinStep]
  simp

theorem joinAll_from_nil (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) :
    ∀ (ts : List (Nat ⊕ Nat)), Obligation.joinAll states ent ts [] = [] := by
  intro ts
  induction ts with
  | nil => rfl
  | cons a as ih =>
    rw [Obligation.joinAll, Obligation.joinStep]
    simpa using ih

theorem canon_singleton_eq_nil (states : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat)
    (h : q ∉ states) : Saturation.canon states [q] = [] := by
  rw [Saturation.canon, List.filter_eq_nil_iff]
  intro p hp hpq
  have hpe : p = q := by simpa using hpq
  exact h (hpe ▸ hp)

/-- **Off the declared domain: the identity.** A target entering a location no declaration holds
contributes nothing, and the carried accumulator comes through unchanged. -/
theorem offDomain_identity (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (q : Nat ⊕ Nat)
    (acc : List (List (Nat ⊕ Nat))) (h : q ∉ states) :
    Obligation.joinAll states ent (Saturation.canon states [q]) acc = acc := by
  rw [canon_singleton_eq_nil states q h]
  rfl

/-- **A declared target with an empty suffix entry annihilates.** There is nothing to conjoin
with, so no obligation set survives — which is *not* the identity. -/
theorem emptyEntry_annihilates (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (q : Nat ⊕ Nat)
    (acc : List (List (Nat ⊕ Nat))) (hq : q ∈ states) (hent : ent q = []) :
    Obligation.joinAll states ent (Saturation.canon states [q]) acc = [] := by
  have hmem : q ∈ Saturation.canon states [q] := by
    rw [Saturation.canon, List.mem_filter]
    exact ⟨hq, by simp⟩
  cases hc : Saturation.canon states [q] with
  | nil => rw [hc] at hmem; simp at hmem
  | cons a as =>
    have ha : a = q := by
      have hin : a ∈ Saturation.canon states [q] := by rw [hc]; exact List.mem_cons_self ..
      rw [Saturation.canon, List.mem_filter] at hin
      simpa using hin.2
    rw [Obligation.joinAll, ha, hent, joinStep_nil_opts, joinAll_from_nil]

end Silmaril.Proofs.Computability.Pds.Store
