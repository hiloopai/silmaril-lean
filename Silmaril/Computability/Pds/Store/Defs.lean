module

public import Silmaril.Computability.Pds.Obligation.Thms
public import Silmaril.Computability.Pds.Saturation.Defs
public import Silmaril.Computability.Pds.Encode.Defs
public import Silmaril.Computability.Pds.Machine.Defs
public import Silmaril.Computability.Pds.Stage.Defs

/-!
# A mutable work store for the saturation table

Every machine in this region so far **reads**: a pass hands its successor the encoding it was
given, with every counter clear. Saturation does not read — it *accumulates*, and the table it
accumulates is exponentially large in the input. This topic is the work store that holds it, as
a real `Turing.FinTM2`.

## The representation

A **record** is a token string — for the saturation table, `Encode.encEdge e`, the encoding of
one automaton edge. The store is a stack of records, each terminated by a separator:

```
storeSyms [r₁, r₂, …] = r₁ ++ [sep] ++ r₂ ++ [sep] ++ …
```

Nothing is a unary tally. A record's length is polynomial in the query (an edge's encoding is
its source, its letter and its obligation list, each a unary index below the state count), and
the store holds as many records as the saturation derives — so the store's **length** is what
grows exponentially, never the height of a counter. That is the point: the machine's storage is
serialized work, and every operation below costs a polynomial in the storage it is handed.

## The operations

`find` scans the store for the record on the key stack; `insert` is `find` followed by an
append when it was absent, so the store afterwards is `List.insert`'s result — which is exactly
what the charged cost model's `unionC` does one edge at a time. `union` runs `insert` once per
record on the candidate stack, and the store it leaves is the saturation round's edge set, member
for member (`Thms.union_satStep`).

Six stacks, fifteen labels, and one state record of twenty-four values. Each transition pops at
most one symbol from one stack and pushes at most one onto two others, which is what `TM2.Stmt`
gives in a single label-to-label step: comparing two stacks' heads is **one** transition, not a
protocol.

No reachability claim and no complexity-class claim: this is the store and its operations, with
a simulation theorem against `Saturation`'s set model and explicit transition bounds. The
checker's saturation loop is not built here, and the embedding into the validator machine of
[the clause topic](../Clause/Defs.lean) is stated, not performed.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## The alphabet, the stacks, the labels and the state -/

/-- The store's alphabet: the tokens a record is made of, and the separator that ends one. -/
inductive WSym where
  /-- The end of a record. -/
  | sep
  /-- One token of a record. -/
  | tok (t : Tok)
  /-- The end of a **store** in a framed sequence of them: what the fold's loop steps over. -/
  | ssep
  /-- The end of the **sequence**: what the fold's loop stops at, leaving everything below it —
  a frozen layer, say — exactly as it was. Distinct from `ssep`, so that an empty store (one
  `ssep`) is still told from the end of the sequence. -/
  | esep
  /-- The end of a sequence a **continuation** follows: the fold's loop head routes to the
  merge phase instead of halting. -/
  | kmark
  /-- The per-state loop's own mark: the candidate loop's exit reads it and goes back to the
  loop head. It is pushed back, so one mark serves every iteration. -/
  | qmark
  /-- **The layer driver's mark**, one per declaration: it follows that declaration's store of
  edge masks, so the per-state loop's exit reads it and the driver takes over. -/
  | dmark
  /-- **The mask writer's mark**: the lookup's own exit reads it and writes one bit of the mask
  being built, instead of taking the candidate loop. -/
  | bmark
  /-- **The slot builder's mark**: the generation scan's handover reads it and builds the slot's
  frame instead of entering the candidate loop. -/
  | gmark
  /-- And the mark the mask writer's exit reads, to come back for the next edge's tail. -/
  | tmark
  /-- **The slot builder's own exit mark**: the slot run's last step reads it and the
  per-declaration driver takes over, instead of halting. -/
  | smark
  /-- **The mask sequence producer's own exit mark**: the driver's last step reads it below the
  sequence it built and hands the sequence to the layer run, instead of halting. -/
  | lmark
  /-- **The word driver's own exit mark**: the same handoff, but the layer run's last step reads
  it below the spent layer and the next letter is run, instead of halting. -/
  | wmark
  /-- **The base layer builder's own exit mark**: the mask writer's last step reads it in place of
  the slot builder's and files the mask as a whole store of the base layer. -/
  | nmark
  /-- **The target step's own exit mark**: the same writer, with its mask becoming the key a
  keyed gather selects a target's entry with. -/
  | jmark
  /-- **The rule continuation's mark**, left on the frame below the word a rule slice framed: the
  word driver's finish reads it and routes the suffix table it computed into the target step,
  instead of halting. -/
  | rmark
  /-- **The carried accumulator's mark**: the same target step, with the fold's input taken from
  the frame instead of the identity the gather writes. It is also the flag the route leaves for
  the writer's return and the gather's initialization. -/
  | amark
  /-- **The target loop's own mark**: the fold's loop head reads it below the gathered sequence
  and the loop takes over — the spent suffix table dropped, the count read, the next target run —
  instead of halting. -/
  | omark
  /-- **The target loop's halt mark**: the loop's dispatch reads it at the head of what follows a
  rule's record and halts, the mark left in place. Anything else there — the next rule's first
  byte, or the driver's own mark — means the fold's masks are written out as encoded candidate
  edges instead. -/
  | hmark
  /-- **The rule-list driver's own mark**: it stands between the rules still to run and the
  candidate records already generated, so the driver finds its accumulator without knowing how
  long the rules are. -/
  | pmark
  /-- **The round's own mark**, at the head of what the driver carries below its accumulator: the
  driver's finish reads it and hands the candidate records and the frozen snapshot to the union
  loop — one whole saturation round — instead of halting. -/
  | xmark
  /-- **The iteration's own mark**, written above the frame the round's transfer rebuilds: the
  union loop's exit reads it and the round's table is carried back to the round entry, one unit of
  the carried count spent, instead of the exit halting. -/
  | imark
  /-- **The acceptance pass's own mark**: the mask writer's return reads it and the obligation
  entry is decided against the final mask the writer just produced, instead of halting. -/
  | ymark
  /-- **The coupling's own mark**: the word driver's finish reads it and the suffix table it
  computed is carried into the keyed selection of the query's own slot, instead of halting; the
  mask writer's return reads it again and the selection scan takes over. -/
  | zmark
  /-- **The prepared query's own mark**: the fuel generator carries it above the letter records,
  and the iteration's stop reads it and hands the saturated table and the query's own regions to
  the word-and-acceptance run, instead of halting. -/
  | vmark
  deriving DecidableEq, Repr

instance : Fintype WSym where
  elems := {.sep, .ssep, .esep, .kmark, .qmark, .dmark, .bmark, .gmark, .tmark, .smark,
    .lmark, .wmark, .nmark, .jmark, .rmark, .amark, .omark, .hmark, .pmark, .xmark, .imark, .ymark, .zmark, .vmark, .tok .u,
    .tok .s, .tok .l, .tok .r}
  complete := by
    intro x
    cases x with
    | sep => simp
    | ssep => simp
    | esep => simp
    | kmark => simp
    | qmark => simp
    | dmark => simp
    | bmark => simp
    | gmark => simp
    | tmark => simp
    | smark => simp
    | lmark => simp
    | wmark => simp
    | nmark => simp
    | jmark => simp
    | rmark => simp
    | amark => simp
    | omark => simp
    | hmark => simp
    | pmark => simp
    | xmark => simp
    | imark => simp
    | ymark => simp
    | zmark => simp
    | vmark => simp
    | tok t => cases t <;> simp

instance : Inhabited WSym := ⟨.sep⟩

/-- The machine's six stacks. -/
inductive WStk where
  /-- The record being looked up. -/
  | key
  /-- The key's symbols already consumed, reversed. -/
  | kbk
  /-- **The store**: the records, each terminated by a separator. -/
  | str
  /-- The part of the store already scanned, reversed. -/
  | sbk
  /-- The records still to be inserted. -/
  | cand
  /-- One candidate's symbols, reversed, while it is moved onto the key. -/
  | cbk
  /-- **The generated records**: what the generation scan produces, read off a frozen table. -/
  | out
  /-- A matched record's tail, reversed, while the record is moved aside. -/
  | obk
  /-- The **new head** a generated record is given, reversed, kept across the whole scan. -/
  | npre
  /-- That head's backup, while it is copied onto a generated record. -/
  | pbk
  deriving DecidableEq, Repr

instance : Fintype WStk where
  elems := {.key, .kbk, .str, .sbk, .cand, .cbk, .out, .obk, .npre, .pbk}
  complete := by intro x; cases x <;> simp

/-- Every stack holds the same alphabet, so a configuration's stacks are a function
`WStk → List WSym` and `Function.update` is all a frame argument needs. -/
@[reducible] def wAlph : WStk → Type := fun _ => WSym

instance : Fintype (wAlph .key) := inferInstanceAs (Fintype WSym)

instance (k : WStk) : DecidableEq (wAlph k) := inferInstanceAs (DecidableEq WSym)

/-- The machine's labels. -/
inductive WLbl where
  /-- Pop the next key symbol. -/
  | cmp
  /-- A key symbol in hand: pop the store's next symbol and compare. -/
  | srd
  /-- The key ran out: the record must end here. -/
  | kend
  /-- This record is not the key: consume the rest of it. -/
  | skip
  /-- Put the key back for the next record. -/
  | nkey
  /-- Put the key back, the scan being over. -/
  | fkey
  /-- Put the store back. -/
  | fstr
  /-- The verdict: continue, or append the key. -/
  | ans
  /-- Start the appended record. -/
  | sep0
  /-- Move the key aside to append it in order. -/
  | mv1
  /-- Append it, keeping the key. -/
  | mv2
  /-- The operation's exit: drop the key, then take the next candidate. -/
  | loop
  /-- Move one candidate record aside. -/
  | next
  /-- Put it on the key. -/
  | cp2
  /-- No candidates left. -/
  | over
  /-- **The generation scan**: pop the next symbol of the head being matched. -/
  | gcmp
  /-- A head symbol in hand: pop the record's and compare. -/
  | gsrd
  /-- The head matched: capture the rest of the record as the new record's tail. -/
  | gend
  /-- Start the generated record. -/
  | gsep
  /-- Its tail. -/
  | gtail
  /-- Its new head. -/
  | ghead
  /-- Put that head back for the next record. -/
  | gnpr
  /-- This record's head does not match: move the rest of it aside. -/
  | gskip
  /-- Put the matched head back and take the next record. -/
  | gnext
  /-- The table is exhausted: put the head back. -/
  | gfkey
  /-- And the table. -/
  | gfstr
  /-- Move the generated records aside, so that moving them onto the candidate stack keeps
  their symbols in order. -/
  | gmv
  /-- And onto the candidate stack. -/
  | gmv2
  /-- Drop the new head: the candidate loop is entered with only the table and the candidates. -/
  | gclr
  /-- **The binary join**: take the next alternative of the first store. -/
  | jo1
  /-- Put it in hand. -/
  | jo2
  /-- Take the next bit of the second store's alternative. -/
  | ji0
  /-- And the matching bit of the one in hand, writing their union. -/
  | ji1
  /-- The pair is complete: start its record. -/
  | je1
  /-- Its bits. -/
  | je2
  /-- Put the alternative in hand back for the next pair. -/
  | je3
  /-- The second store is exhausted for this alternative: put it back. -/
  | jb1
  /-- Drop the alternative in hand and take the next one. -/
  | jb2
  /-- Both stores are consumed: enter the candidate loop. -/
  | jdone
  /-- **The fold**: move the accumulator aside. -/
  | f1
  /-- And into the join's first operand. -/
  | f2
  /-- Take the next option store off the sequence. -/
  | f3
  /-- Put the sequence's marker back, so the candidate loop knows where to stop. -/
  | f3b
  /-- And the store into the join's second operand. -/
  | f4
  /-- **The gather**: start the accumulator's one record, which the mask's width determines. -/
  | sl0
  /-- Read the next bit of the obligation mask, and add a clear bit to the accumulator. -/
  | sl1
  /-- Move the layer's next store aside, copying it out when its bit was set. -/
  | sl2
  /-- The mask is spent: put the layer back. -/
  | sl3
  /-- Mark the end of the gathered sequence, so the fold stops above the layer. -/
  | sl4
  /-- And lay the gathered stores on top of that mark. -/
  | sl5
  /-- **The per-state entry loop**: park the layer the gather will read. -/
  | q0
  /-- Take the next edge's mask off the framed store of them, or find them spent. -/
  | q1
  /-- Put it in hand. -/
  | q2
  /-- Park the masks still to read. -/
  | q3
  /-- Mark the end of the accumulator, -/
  | q4
  /-- move it aside, -/
  | q5
  /-- and into the frame the gather rides above. -/
  | q6
  /-- Mark the end of the remaining masks, -/
  | q7
  /-- and put them back. -/
  | q8
  /-- Mark the end of the layer, -/
  | q9
  /-- put the layer back on top, and gather. -/
  | q10
  /-- **The merge**: park the layer again, -/
  | m1
  /-- park the remaining masks, -/
  | m2
  /-- park the accumulator, -/
  | m3
  /-- and rebuild the frame the next iteration reads: the accumulator's mark, -/
  | m4
  /-- the masks, -/
  | m5
  /-- the layer's mark, -/
  | m6
  /-- the layer, -/
  | m7
  /-- the loop's own mark, -/
  | m8
  /-- the candidate loop's stop, -/
  | m9
  /-- above which the accumulator becomes the candidates to deduplicate into the fold's
  output. -/
  | m10
  /-- **The masks are spent**: read what follows the state's masks — the driver's mark, or the
  end of the run. -/
  | x1
  /-- Put the layer back, -/
  | x2
  /-- and halt with the state's entry on the store stack. -/
  | x3
  /-- **The layer driver**: park the frozen layer the whole assembly reads. -/
  | y0
  /-- Park the masks still to read, -/
  | d0
  /-- emit the entry just finished into the layer being built, -/
  | d1
  /-- mark its end, -/
  | d2
  /-- mark the end of the masks, -/
  | d3
  /-- put them back, -/
  | d4
  /-- and look: another declaration, or the end of the sequence. -/
  | d5
  /-- Another one: mark the end of the layer, -/
  | d6
  /-- put the layer back on top, and build that declaration's entry. -/
  | d7
  /-- **The sequence is spent**: the layer being built becomes the store. -/
  | z0
  /-- **Splitting an edge's obligation tail**: drop its count prefix, -/
  | s0
  /-- turn each encoded state into a record of its own, -/
  | s1
  /-- and lay the records down in order, as the store a lookup reads. -/
  | s2
  /-- **Writing a mask**: take the next declaration, -/
  | c0
  /-- put it in hand, -/
  | c1
  /-- mark the lookup's exit for the bit writer, -/
  | c2
  /-- stop the candidate loop before it starts, and look the declaration up. -/
  | c3
  /-- Write the bit the lookup answered. -/
  | c4
  /-- The declarations are spent: start the mask's record, -/
  | c5
  /-- The declaration was absent: take it back off the store. -/
  | c6
  /-- and lay the bits down in order. -/
  | c7
  /-- The mask is written: halt, or hand on. -/
  | c8
  /-- The handover's first pass, when the slot builder's mark is absent. -/
  | gmv0
  /-- **Building one declaration's slot**: drop the key the scan matched with, -/
  | u0
  /-- park the declaration records, -/
  | u1
  /-- take the frozen table off the store stack, -/
  | u2
  /-- lay it in the frame, -/
  | u3
  /-- mark its end, -/
  | u4
  /-- move the matched tails aside, -/
  | u5
  /-- lay them in the frame too, -/
  | u6
  /-- mark their end, -/
  | u7
  /-- put the declarations back on top, -/
  | u8
  /-- and mark the empty slot the first mask is filed into. -/
  | u9
  /-- **One tail per edge**: duplicate the declaration records, -/
  | t0
  /-- look: another tail, or the end of them, -/
  | t1
  /-- take one tail off the frame, -/
  | t2
  /-- put it where the splitter reads it, -/
  | t3
  /-- mark the declarations' end, -/
  | t4
  /-- put the frame's copy back, -/
  | t5
  /-- mark the writer's return, -/
  | t6
  /-- mark the working copy's end, -/
  | t7
  /-- and put that copy on top, for the mask writer. -/
  | t8
  /-- The mask is written: drop the splitter's store, -/
  | t9
  /-- move the mask aside, -/
  | t10
  /-- add it to the slot, -/
  | t11
  /-- and mark the slot's end for the next mask. -/
  | t12
  /-- **The tails are spent**: drop the spare copy of the declarations, -/
  | e0
  /-- take the slot's mark off, -/
  | e1
  /-- move the slot aside, -/
  | e2
  /-- make it the store, -/
  | e3
  /-- mark the declarations' end, -/
  | e4
  /-- put them back above the frozen table, -/
  | e5
  /-- and halt with the slot, or hand on to the driver. -/
  | e6
  /-- **The per-declaration driver**: park the declaration records the masks are over, -/
  | p0
  /-- park the frozen table, -/
  | p1
  /-- take the next declaration — or, the declarations spent, finish, -/
  | p2
  /-- park the ones still to come, -/
  | p3
  /-- duplicate the letter: one copy builds this head, one goes back in the frame, -/
  | p4
  /-- look whether a slot is waiting to be filed, -/
  | p5
  /-- file it, newest symbol first, -/
  | p6
  /-- with its store mark and the driver's, -/
  | p7
  /-- then rebuild the frame: the letter's mark, -/
  | p8
  /-- the letter, -/
  | p9
  /-- the remaining declarations' mark, -/
  | p10
  /-- those declarations, -/
  | p11
  /-- the table's mark, -/
  | p12
  /-- the table, back on the store stack, -/
  | p13
  /-- the declaration records' mark, -/
  | p14
  /-- those records, -/
  | p15
  /-- the slot builder's own mark, -/
  | p16
  /-- the head this declaration and the letter make, -/
  | p17
  /-- and the exit mark that brings the driver back. -/
  | p18
  /-- **The declarations are spent**: the letter aside, -/
  | r0
  /-- look whether a last slot is waiting, -/
  | r1
  /-- file it, -/
  | r2
  /-- with its marks, -/
  | r3
  /-- lay the whole sequence on the store stack, in order, -/
  | r4
  /-- drop the letter, -/
  | r5
  /-- put the table back in the frame, -/
  | r6
  /-- mark the declarations' end, -/
  | r7
  /-- put the declaration records back, -/
  | r8
  /-- and halt with the sequence. -/
  | r9
  /-- **The sequence is built**: either that was all that was asked for, or the frame says a
  previous layer follows and the layer run is to read what was produced. -/
  | rx
  /-- **The handoff**: the frozen previous layer taken off the frame, -/
  | v0
  /-- the table back in the frame, -/
  | v1
  /-- the declaration records' mark, -/
  | v2
  /-- those records, -/
  | v3
  /-- the two sequence marks the layer run reads below its input, and the mark that tells the
  spent layer from the frame below it, -/
  | v4
  /-- the sequence moved off the store stack, -/
  | v5
  /-- and back onto the frame — two passes, so its order is preserved, -/
  | v6
  /-- the layer's own mark, -/
  | v7
  /-- and the frozen previous layer on top, where the layer run starts. -/
  | v8
  /-- **The layer run's own look**: either that layer was what was asked for, or the frame says a
  word is being read and the next letter is to be run. -/
  | x2d
  /-- **The word driver**: the spent layer discarded, -/
  | g0
  /-- the declaration records duplicated — the letter run consumes one copy, -/
  | g1
  /-- the frozen table parked, -/
  | g2
  /-- the next letter taken off the framed word — or, the word spent, finish, -/
  | g3
  /-- the letters still to come parked, -/
  | g4
  /-- then the frame rebuilt from the bottom: the word's mark, -/
  | g5
  /-- the letters still to come, -/
  | g6
  /-- the previous layer's mark and the table's, -/
  | g7
  /-- the layer just computed moved off the store stack, -/
  | g8
  /-- and back onto the frame — two passes, so its order is preserved, -/
  | g9
  /-- the handoff mark and the empty accumulator's marks, -/
  | g10
  /-- this letter, -/
  | g11
  /-- the declaration records' mark, -/
  | g12
  /-- the copy the letter run consumes, -/
  | g13
  /-- the table's mark, -/
  | g14
  /-- the frozen table, -/
  | g15
  /-- the declaration records' mark, -/
  | g16
  /-- and the copy that is handed back — then the letter is run. -/
  | g17
  /-- **The word is spent**: the spare copy of the declaration records dropped, -/
  | g18
  /-- the frozen table back in the frame, -/
  | g19
  /-- its mark, -/
  | g20
  /-- the declaration records back on top, -/
  | g21
  /-- and halt with the layer the word leads to. -/
  | g22
  /-- **The base layer builder**: the declaration records duplicated — one copy is consumed by
  each mask, -/
  | b0
  /-- the next declaration taken, -/
  | b1
  /-- the ones still to come parked, -/
  | b2
  /-- its singleton obligation set written where the mask writer reads a tail: the terminator, -/
  | b3
  /-- the declaration itself, -/
  | b4
  /-- and the count prefix of a one-element list, -/
  | b5
  /-- then the frame: the declarations still to come's mark, -/
  | b6
  /-- those declarations, -/
  | b7
  /-- the records' mark, -/
  | b8
  /-- the copy the next mask will consume, -/
  | b9
  /-- this builder's own exit mark and the records' mark, -/
  | b10
  /-- the copy this mask consumes, -/
  | b11
  /-- and the accumulator's mark — then the mask is written. -/
  | b12
  /-- **The mask is written**: the splitter's store dropped, -/
  | b13
  /-- the mask filed as one store of the layer, -/
  | b14
  /-- with the store's mark. -/
  | b15
  /-- **The declarations are spent**: the spare copy dropped, -/
  | bz0
  /-- the records' mark, -/
  | bz1
  /-- the records back in the frame, -/
  | bz2
  /-- and the layer laid on the store stack, in declaration order. -/
  | bz3
  /-- **The canonical word, turned around on the frame**: the declaration records parked, -/
  | k0
  /-- the copy the masks are written against parked too, -/
  | k1
  /-- the frozen table parked, -/
  | k2
  /-- the word's count prefix skipped — this input is already validated, -/
  | k3
  /-- then, letter by letter: another one, or the word is spent, -/
  | k4
  /-- the letter moved aside, its own token order reversed, -/
  | k5
  /-- its record's terminator written first, -/
  | k6
  /-- and the letter written back in order, above the letters already turned around, -/
  | k7
  /-- the turned-around word moved off, -/
  | k8
  /-- and onto the frame — two passes, so the letters' order is preserved, -/
  | k9
  /-- then the table's mark, -/
  | k10
  /-- the table, -/
  | k11
  /-- the records' mark, -/
  | k12
  /-- the copy the masks are written against, -/
  | k13
  /-- the records' mark again, -/
  | k14
  /-- and the records the base builder reads. -/
  | k15
  /-- **One rule's step**: the declaration records parked, -/
  | n0
  /-- the copy the masks are written against parked too, -/
  | n1
  /-- the frozen table parked, -/
  | n2
  /-- the rule's source moved aside, -/
  | n3
  /-- the symbol it pops, -/
  | n4
  /-- how many targets it has, -/
  | n5
  /-- the first target's location — the head is kept, whole, for the continuation, -/
  | n6
  /-- the target's replacement word's count taken as a counter, -/
  | n7
  /-- its terminator dropped, -/
  | n8
  /-- then one letter per unit of the counter: another one, or the word is sliced, -/
  | n9
  /-- that letter moved aside, -/
  | n10
  /-- the head put back below the word, -/
  | n11
  /-- the continuation's own mark, written only when the caller asked for one — so the slice's
  own run is unchanged, -/
  | n11m
  /-- the word's own mark, -/
  | n12
  /-- its letters, in order, -/
  | n13
  /-- its count's terminator, -/
  | n14
  /-- and its count — the word is now framed exactly as the word startup reads it, -/
  | n15
  /-- then the table's mark, -/
  | n16
  /-- the table, -/
  | n17
  /-- the records' mark, -/
  | n18
  /-- the copy the masks are written against, -/
  | n19
  /-- the records' mark again, -/
  | n20
  /-- and the declaration records. -/
  | n21
  /-- **One target's gather and join**: the target's location taken off the frame, -/
  | j0
  /-- laid down as a one-element obligation set: its terminator, -/
  | j1
  /-- the location itself, -/
  | j2
  /-- its tag and the one-element count, -/
  | j3
  /-- the declaration records parked, -/
  | j4
  /-- the suffix table moved off the store stack, -/
  | j5
  /-- and into the frame, in order — where the gather will read it, -/
  | j6
  /-- this step's own exit mark and the records' mark, -/
  | j7
  /-- the records back on top, -/
  | j8
  /-- and the writer's accumulator mark — then the mask is written. -/
  | j9
  /-- **The mask is written**: the splitter's store dropped, -/
  | j10
  /-- the mask moved off the output stack, -/
  | j11
  /-- its record's terminator dropped, -/
  | j12
  /-- the mask made the gather's key, -/
  | j13
  /-- and the comparison flag cleared — then the gather and its fold. -/
  | j14
  /-- **The writer's return, with a carried accumulator**: the carry flag written again, for the
  gather's initialization, and then the target step's own return. -/
  | ja0
  /-- **The word driver's finish, dispatched**: the frame's own mark read — absent, the driver
  halts exactly as before; present, the suffix table it computed is routed into the target
  step. -/
  | gdp
  /-- **The route from the word driver's finish into the target step**: the rule's source moved
  aside, -/
  | rt0
  /-- the symbol it pops, -/
  | rt1
  /-- how many targets it has — the head is kept for the continuation, -/
  | rt2
  /-- this target's location, -/
  | rt3
  /-- the carried accumulator taken off the frame, -/
  | rt4
  /-- then the frame, rebuilt from the bottom: the rule's head, -/
  | rt5
  /-- its mark, -/
  | rt6
  /-- the frozen table, -/
  | rt7
  /-- its mark, -/
  | rt8
  /-- the declaration records — duplicated, one copy for the writer and one kept in the
  residual frame, -/
  | rt9
  /-- the records' mark, -/
  | rt10
  /-- the carried accumulator, where the gather's own pass will find it, -/
  | rt11
  /-- its mark, -/
  | rt12
  /-- the writer's copy of the records moved aside, -/
  | rt13
  /-- and onto the frame in order, -/
  | rt14
  /-- then the location, back on top — the target step's own entry, -/
  | rt15
  /-- with the carry flag left for it. -/
  | rt16
  /-- **The carried accumulator, lifted into the fold's input**: taken off the frame the gather
  has just read the layer from, -/
  | ac0
  /-- and onto the store stack, in order, where the fold reads its accumulator. -/
  | ac1
  /-- Then the layer back on the frame, -/
  | ac2
  /-- the **loop's** own mark below the gathered sequence, -/
  | ac3
  /-- and the gathered stores on top of it. -/
  | ac4
  /-- **The target loop, re-entered**: the spent suffix table moved off the frame, -/
  | lpz
  /-- and dropped. -/
  | lpz2
  /-- **The target loop's head**: the declaration records parked, -/
  | lp0
  /-- the frozen table parked, -/
  | lp1
  /-- the rule's source moved aside, -/
  | lp2
  /-- the symbol it pops, -/
  | lp3
  /-- then the count read: one unit taken for this target, or the count found spent, -/
  | lp4
  /-- the head put back above the next target, -/
  | lp5
  /-- the table's mark, -/
  | lp6
  /-- the frozen table, -/
  | lp7
  /-- the records' mark, -/
  | lp8
  /-- the declaration records, duplicated — one copy for the base builder, one for the driver, -/
  | lp9
  /-- the records' mark again, -/
  | lp10
  /-- the second copy turned around, -/
  | lp11
  /-- and laid on the frame — the rule step's own entry, -/
  | lp12
  /-- with the continuation asked for. -/
  | lp13
  /-- **The count is spent**: the rule's head put back, -/
  | lh0
  /-- the table's mark, -/
  | lh1
  /-- the frozen table, -/
  | lh2
  /-- the records' mark, -/
  | lh3
  /-- the declaration records, -/
  | lh4
  /-- and the machine halts with the joined accumulator on the store stack. -/
  | lh5
  /-- **The continuation's mark, written for a carried accumulator**: the accumulator moved off
  the store stack, -/
  | n11a
  /-- and into the frame below the mark, in order, -/
  | n11b
  /-- then the mark itself. -/
  | n11c
  /-- **The route's last push**: the spent table's own end mark, so the loop can drop it. -/
  | rt17
  /-- **The loop's halt, dispatched**: the head of what follows the record read, and left in
  place — the halt mark or the end of the frame halts the loop; anything else, including the next
  rule's first byte, writes the fold's masks out as candidate edges. -/
  | lhd
  /-- **The serializer's setup**, from the dig the loop's halt left: the rule's head put back on
  the frame **and** kept, -/
  | cq0
  /-- the table's mark, -/
  | cq1
  /-- the frozen table, -/
  | cq2
  /-- the records' mark, -/
  | cq3
  /-- the declaration records, -/
  | cq4
  /-- then the kept head turned around, -/
  | cq5
  /-- and again, so it reads in order, -/
  | cq6
  /-- with the control tag above it: the record prefix is complete. -/
  | cq7
  /-- **One candidate record**: the next mask taken off the store, -/
  | cs0
  /-- its bits laid out in declaration order, -/
  | cs1
  /-- then, bit by bit: another declaration to weigh, or the mask spent, -/
  | ce1
  /-- that declaration's record copied back, and out when its bit is set — one unit of the target
  count per selected position, -/
  | ce2
  /-- then the record written: its prefix, -/
  | ce3
  /-- the target count, -/
  | ce4
  /-- its terminator, -/
  | ce5
  /-- the selected declarations turned around, -/
  | ce6
  /-- and written in declaration order, -/
  | ce6b
  /-- the record's own separator, -/
  | ce7
  /-- the prefix kept for the next record, -/
  | ce8
  /-- and the declarations put back. -/
  | ce9
  /-- **The masks are spent**: the kept prefix dropped, -/
  | csf
  /-- the candidate records laid on the store stack, -/
  | csf2
  /-- and the driver takes over. -/
  | csf3
  /-- **The rule-list driver's entry**: the declaration records parked, -/
  | dv0
  /-- the frozen table parked, -/
  | dv1
  /-- the list's own count taken off the head of the rule store, -/
  | ds2
  /-- the rules themselves moved aside **twice** — one copy to run, one to keep, -/
  | ds3
  /-- the mark that says what to do when the list is spent parked, -/
  | ds4
  /-- the kept copy's own terminator written, -/
  | ds5
  /-- the kept rules written back below everything the driver will touch, -/
  | ds6
  /-- the count written above them and kept as well, so the copy is a canonical counted list, -/
  | ds7
  /-- the parked mark put back at the head of what the driver carries, -/
  | ds8
  /-- the accumulator's own mark written, -/
  | ds9
  /-- and the kept count turned around -/
  | ds10
  /-- and put back as the count every turn reads. -/
  | ds11
  /-- **The list spent, dispatched**: the head of what the driver carries below its accumulator
  read, and left in place — the round's mark hands the records to the union loop, anything else
  halts the driver exactly as before. -/
  | dfm
  /-- **The round's transfer**: the spent count's terminator dropped, -/
  | rn0
  /-- the round's mark parked, -/
  | rn1
  /-- the kept rule list moved aside, -/
  | rn2
  /-- the mark put back below it, where the next round reads it, -/
  | rn3
  /-- the kept list's own terminator, -/
  | rn4
  /-- the kept list itself, in order, -/
  | rn5
  /-- the declarations' terminator, -/
  | rn6
  /-- the declaration records back, -/
  | rn7
  /-- the union loop's own stop mark, so everything below it survives the round, -/
  | rn8
  /-- the candidate records laid above it **in order**, -/
  | rn9
  /-- and the frozen snapshot laid on the store stack, where it becomes the round's mutable
  table. -/
  | rn10
  /-- **The iteration's own turn**: the declaration records parked, -/
  | it0
  /-- the system's rule list parked, -/
  | it1
  /-- the round's mark dropped, -/
  | it2
  /-- and one unit of the carried count read — spent, another round follows; the count's
  terminator, and the iteration stops. -/
  | it3
  /-- **Another round**: the round's mark and the frame's own separator written back, -/
  | it4
  /-- the rule list back, -/
  | it5
  /-- the table region's separator, -/
  | it6
  /-- the round's table turned around -/
  | it7
  /-- and laid in the frame **in order**, where the next round reads it as its snapshot, -/
  | it8
  /-- the declarations' separator, -/
  | it9
  /-- and the declaration records back: the round entry again, with the store stack empty. -/
  | it10
  /-- **The count spent**: the round's mark and the frame's separator written back, -/
  | ith0
  /-- the rule list back, -/
  | ith1
  /-- the declarations' separator, -/
  | ith2
  /-- the declaration records back, -/
  | ith3
  /-- and the machine halts, the last round's table on the store stack. -/
  | ith4
  /-- **The fuel generator's dig**: the declaration records parked **and counted**, -/
  | fg0
  /-- the edge snapshot parked, -/
  | fg1
  /-- the rule list parked, -/
  | fg2
  /-- the letter records parked and counted, -/
  | fg3
  /-- and the doubling accumulator started at one. -/
  | fg4
  /-- **The doubling loop**: one unit of the declaration count spent a turn, -/
  | fg5
  /-- the accumulator doubled, -/
  | fg6
  /-- and turned back around: `2 ^ |states|` when the count is spent. -/
  | fg7
  /-- **The first multiplication**: one unit of the letter count spent a turn, -/
  | fg8
  /-- a copy of the multiplicand added to the product, -/
  | fg9
  /-- and the multiplicand restored: `|letters| · 2 ^ |states|`. -/
  | fg10
  /-- The spent multiplicand dropped, -/
  | fg11
  /-- the declaration records counted **again**, from the records themselves, -/
  | fg12
  /-- and turned back around. -/
  | fg13
  /-- **The second multiplication**: one unit of that count spent a turn, -/
  | fg14
  /-- a copy of the product added, -/
  | fg15
  /-- and restored: `|states| · (|letters| · 2 ^ |states|)`. -/
  | fg16
  /-- The spent multiplicand dropped, -/
  | fg17
  /-- and the frame built: the letter records' own mark, -/
  | fg18
  /-- the letter records put back below everything the rounds touch, -/
  | fg19
  /-- the count's own separator and terminator, -/
  | fg20
  /-- the count itself, -/
  | fg21
  /-- the round's mark and the rule region's separator, -/
  | fg22
  /-- the rule list back, -/
  | fg23
  /-- the table region's separator, -/
  | fg24
  /-- the snapshot laid on the store stack, where the first round reads it, -/
  | fg25
  /-- and the declaration records back: the iteration's own entry, with the fuel it needs. -/
  | fg26
  /-- **The acceptance decision**: one obligation mask of the entry walked against the final mask,
  one declaration at a time — a set bit the final mask does not carry clears the flag; the
  record's separator decides, and the entry's own end rejects. -/
  | ay0
  /-- **This set was not entirely final**: the final mask put back and the next one tried. -/
  | ay1
  /-- **Accepted**: some obligation set is entirely final — the answer written, -/
  | ay2
  /-- **Rejected**: no set was, or there were none at all — the answer written, -/
  | ay3
  /-- the final mask dropped, -/
  | ay4
  /-- what was walked of it dropped, -/
  | ay5
  /-- the rest of the entry dropped, -/
  | ay6
  /-- and with it, -/
  | ay7
  /-- the machine halts with the answer on the key stack. -/
  | ay8
  /-- **The coupling's setup**: the frozen edge store dropped — the query's answer does not need
  it again, -/
  | kz0
  /-- the encoded initial control tag taken off the frame, -/
  | kz1
  /-- the final-state declarations' separator written back, -/
  | kz2
  /-- the declaration records laid on the frame **twice**: once for the acceptance pass, once
  parked for this pass, -/
  | kz3
  /-- the suffix table turned around -/
  | kz4
  /-- and laid on the frame in order, above everything the acceptance pass still needs — the
  table's own store separators delimit it, -/
  | kz5
  /-- the coupling's mark and the declarations' separator written, so that the mask writer's
  return carries on into the selection, -/
  | kz6
  /-- the parked declaration copy turned around -/
  | kz7
  /-- and laid on the frame: the mask writer's own entry, -/
  | kz8
  /-- with the initial control tag as its target store. -/
  | kz9
  /-- **The selection's setup**: the spent tag dropped, -/
  | kg0
  /-- the written mask turned around, -/
  | kg1
  /-- its record separator dropped, -/
  | kg2
  /-- and laid on the key stack, one bit a declaration. -/
  | kg3
  /-- **The keyed selection**: one bit of that mask a store of the layer — -/
  | kg4
  /-- the store the bit sets kept, -/
  | kg5
  /-- the stores it does not dropped. -/
  | kg6
  /-- **The handoff**: the dropped stores discarded, -/
  | kg7
  /-- the second declaration copy parked, -/
  | kg8
  /-- the final-state declarations taken off the frame -/
  | kg9
  /-- and laid on the store stack, where the acceptance pass reads them, -/
  | kg10
  /-- the entry's own terminator, -/
  | kg11
  /-- the selected slot laid on the frame in order, -/
  | kg12
  /-- the acceptance mark, -/
  | kg13
  /-- the declarations' separator, -/
  | kg14
  /-- and the declaration records back: the acceptance pass's own entry. -/
  | kg15
  /-- **The prepared query's handoff**: the spent rule list dropped — the query's answer does not
  need it again, -/
  | qc0
  /-- the letter records taken off the frame -/
  | qc1
  /-- and dropped: the letter scope is what the fuel was computed from, and the word run reads the
  word, -/
  | qc2
  /-- the edge region's own delimiter written, -/
  | qc3
  /-- the saturated table turned around -/
  | qc4
  /-- and laid on the frame where the word driver reads its frozen store, -/
  | qc5
  /-- the declarations' separator, -/
  | qc6
  /-- the declaration records laid on the frame **twice**: the base builder consumes one copy, -/
  | qc7
  /-- the second copy's separator, -/
  | qc8
  /-- that copy turned around -/
  | qc9
  /-- and laid down: the word startup's own entry. -/
  | qc10
  /-- **A rule is done**: the declaration records parked, -/
  | dr0
  /-- the frozen table parked, -/
  | dr1
  /-- the spent rule's source dropped, -/
  | dr2
  /-- the symbol it popped, -/
  | dr3
  /-- and its exhausted target count, -/
  | dr4
  /-- then the rules still to run moved aside, down to the driver's own mark, -/
  | dv2
  /-- the mark itself taken, -/
  | dv3
  /-- and the count read: one rule more, or the list spent, -/
  | dv4
  /-- the rest of the count parked, -/
  | dv5
  /-- the records just written turned around, -/
  | dv6
  /-- and prepended to the accumulator, -/
  | dv7
  /-- the count back, -/
  | dv8
  /-- the driver's mark, -/
  | dv9
  /-- the rules still to run, -/
  | dv10
  /-- the table's mark, -/
  | dv11
  /-- the frozen table, -/
  | dv12
  /-- the records' mark, and the identity accumulator's own record separator, -/
  | dv13
  /-- then the declaration records back — one clear bit of the next rule's identity accumulator
  per record, which is what `Obligation.joinStart` serializes to. -/
  | dv14
  /-- **The list is spent**: the count parked, -/
  | df0
  /-- the last records turned around, -/
  | df1
  /-- and prepended to the accumulator, -/
  | df2
  /-- the whole accumulator taken off the frame, -/
  | df3
  /-- and laid on the store stack in order, -/
  | df4
  /-- then the frame rebuilt: the spent count, -/
  | df5
  /-- the rules (none left), -/
  | df6
  /-- the table's mark, -/
  | df7
  /-- the frozen table, -/
  | df8
  /-- the records' mark, -/
  | df9
  /-- the declaration records, -/
  | df10
  /-- and the machine halts with the system's candidate records on the store stack. -/
  | df11
  deriving DecidableEq, Repr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
instance : Fintype WLbl where
  elems := {.cmp, .srd, .kend, .skip, .nkey, .fkey, .fstr, .ans, .sep0, .mv1, .mv2, .loop,
    .next, .cp2, .over, .gcmp, .gsrd, .gend, .gsep, .gtail, .ghead, .gnpr, .gskip, .gnext,
    .gfkey, .gfstr, .gmv, .gmv2, .gclr, .jo1, .jo2, .ji0, .ji1, .je1, .je2, .je3, .jb1,
    .jb2, .jdone, .f1, .f2, .f3, .f3b, .f4, .sl0, .sl1, .sl2, .sl3, .sl4, .sl5, .q0, .q1,
    .q2, .q3, .q4, .q5, .q6, .q7, .q8, .q9, .q10, .m1, .m2, .m3, .m4, .m5, .m6, .m7, .m8,
    .m9, .m10, .x1, .x2, .x3, .y0, .d0, .d1, .d2, .d3, .d4, .d5, .d6, .d7, .z0, .s0, .s1,
    .s2, .c0, .c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .gmv0, .u0, .u1, .u2, .u3, .u4, .u5, .u6,
    .u7, .u8, .t0, .t1, .t2, .t3, .t4, .t5, .t6, .t7, .t8, .t9, .t10, .t11, .t12, .e0, .e1,
    .e2, .e3, .e4, .e5, .e6, .u9, .p0, .p1, .p2, .p3, .p4, .p5, .p6, .p7, .p8, .p9, .p10,
    .p11, .p12, .p13, .p14, .p15, .p16, .p17, .p18, .r0, .r1, .r2, .r3, .r4, .r5, .r6,
    .r7, .r8, .r9, .rx, .v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .x2d, .g0, .g1, .g2, .g3,
    .g4, .g5, .g6, .g7, .g8, .g9, .g10, .g11, .g12, .g13, .g14, .g15, .g16, .g17, .g18, .g19,
    .g20, .g21, .g22, .b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8, .b9, .b10, .b11, .b12,
    .b13, .b14, .b15, .bz0, .bz1, .bz2, .bz3, .k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7, .k8,
    .k9, .k10, .k11, .k12, .k13, .k14, .k15, .n0, .n1, .n2, .n3, .n4, .n5, .n6, .n7, .n8,
    .n9, .n10, .n11, .n11m, .n12, .n13, .n14, .n15, .n16, .n17, .n18, .n19, .n20, .n21, .j0, .j1,
    .j2, .j3, .j4, .j5, .j6, .j7, .j8, .j9, .j10, .j11, .j12, .j13, .j14, .ja0, .gdp,
    .rt0, .rt1, .rt2, .rt3, .rt4, .rt5, .rt6, .rt7, .rt8, .rt9, .rt10, .rt11, .rt12, .rt13,
    .rt14, .rt15, .rt16, .rt17, .ac0, .ac1, .ac2, .ac3, .ac4, .lpz, .lpz2, .lp0, .lp1, .lp2,
    .lp3, .lp4, .lp5, .lp6, .lp7, .lp8, .lp9, .lp10, .lp11, .lp12, .lp13, .lh0, .lh1, .lh2,
    .lh3, .lh4, .lh5, .n11a, .n11b, .n11c, .lhd, .cq0, .cq1, .cq2, .cq3, .cq4, .cq5, .cq6,
    .cq7, .cs0, .cs1, .ce1, .ce2, .ce3, .ce4, .ce5, .ce6, .ce6b, .ce7, .ce8, .ce9, .csf,
    .csf2, .csf3, .dv0, .dv1, .ds2, .ds3, .ds4, .ds5, .ds6, .ds7, .ds8, .ds9, .ds10, .ds11,
    .ay0, .ay1, .ay2, .ay3, .ay4, .ay5, .ay6, .ay7, .ay8, .kz0, .kz1, .kz2, .kz3, .kz4,
    .kz5, .kz6, .kz7, .kz8, .kz9, .kg0, .kg1, .kg2, .kg3, .kg4, .kg5, .kg6, .kg7, .kg8, .kg9, .kg10,
    .kg11, .kg12, .kg13, .kg14, .kg15,
    .qc0, .qc1, .qc2, .qc3, .qc4, .qc5, .qc6, .qc7, .qc8, .qc9, .qc10,
    .fg0, .fg1, .fg2, .fg3, .fg4, .fg5, .fg6, .fg7, .fg8, .fg9, .fg10, .fg11, .fg12, .fg13,
    .fg14, .fg15, .fg16, .fg17, .fg18, .fg19, .fg20, .fg21, .fg22, .fg23, .fg24, .fg25, .fg26,
    .dfm, .rn0, .rn1, .rn2, .rn3, .rn4, .rn5, .rn6, .rn7, .rn8, .rn9, .rn10, .it0, .it1,
    .it2, .it3, .it4, .it5, .it6, .it7, .it8, .it9, .it10, .ith0, .ith1, .ith2, .ith3, .ith4,
    .dr0, .dr1, .dr2, .dr3, .dr4, .dv2, .dv3, .dv4, .dv5, .dv6,
    .dv7, .dv8, .dv9, .dv10, .dv11, .dv12, .dv13, .dv14, .df0, .df1, .df2, .df3, .df4, .df5,
    .df6, .df7, .df8, .df9, .df10, .df11}
  complete := by intro x; cases x <;> decide

instance : Inhabited WLbl := ⟨.cmp⟩

/-- The machine's state: the symbol in hand, whether the record being compared still agrees
with the key, and whether some record has matched. -/
structure WSt where
  /-- The symbol just popped, or `none` at the end of a stack. -/
  sym : Option WSym
  /-- The record being compared still agrees with the key. -/
  eq : Bool
  /-- A record matched the key. -/
  hit : Bool
  deriving DecidableEq, Repr

instance : Inhabited WSt := ⟨⟨none, true, false⟩⟩

/-- Twenty-four states, which the machine model requires to be finitely many. -/
instance : Fintype WSt :=
  Fintype.ofBijective (fun p : Option WSym × Bool × Bool => (⟨p.1, p.2.1, p.2.2⟩ : WSt))
    (by
      refine ⟨?_, ?_⟩
      · intro a b h
        obtain ⟨a1, a2, a3⟩ := a
        obtain ⟨b1, b2, b3⟩ := b
        simp only [WSt.mk.injEq] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, h.2.1, h.2.2⟩
      · intro w
        exact ⟨(w.sym, w.eq, w.hit), rfl⟩)

/-- A record's symbols are never the separator, which is how the scan finds a record's end. -/
def recSyms (r : List Tok) : List WSym := r.map WSym.tok ++ [WSym.sep]

/-- The store's symbols: the records, each terminated. -/
def storeSyms (rs : List (List Tok)) : List WSym := rs.flatMap recSyms

/-- A key's symbols: the record, with **no** terminator — the key stack running out is what
tells the scan that the key ended. -/
def keySyms (r : List Tok) : List WSym := r.map WSym.tok

/-! ## The statements

Five shapes, each used at several labels: this is the reusable part. -/

section Stmts

/-- Move one symbol from `src` to `dst` and loop; at the end of `src`, update the state with
`upd` and continue at `cont`. -/
def xfer (src dst : WStk) (self cont : WLbl) (upd : WSt → WSt) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.load upd (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self)))

/-- The same, pushing the symbol onto **two** stacks — which is how a record is appended to the
store while the key is kept. -/
def xfer2 (src d1 d2 : WStk) (self cont : WLbl) (upd : WSt → WSt) :
    TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.load upd (TM2.Stmt.goto fun _ => cont))
      (TM2.Stmt.push d1 (fun w => w.sym.getD .sep)
        (TM2.Stmt.push d2 (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- Drop one symbol of `src` and loop; at its end continue at `cont`. -/
def drain (src : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.goto fun _ => self))

/-- Move one record from `src` to `dst`, stopping at its separator — which is dropped. At the
end of `src`, **and at a store separator**, continue at `done` instead, consuming the separator:
this is how the candidate loop knows where a fold's remaining sequence begins. -/
def scanRecS (src dst : WStk) (self cont done : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => done)
      (TM2.Stmt.branch (fun w => w.sym == some .ssep)
        (TM2.Stmt.goto fun _ => done)
        (TM2.Stmt.branch (fun w => w.sym == some .sep)
          (TM2.Stmt.goto fun _ => cont)
          (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self)))))

/-- Move one record from `src` to `dst`, stopping at its separator — which is dropped. At the
end of `src` continue at `done` instead. -/
def scanRec (src dst : WStk) (self cont done : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => done)
      (TM2.Stmt.branch (fun w => w.sym == some .sep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- Move one **store** of a framed sequence from `src` to `dst`, stopping at the store
separator, which is dropped: this is how the fold takes the next operand off the sequence. -/
def scanStore (src dst : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some .ssep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- Move a whole framed **sequence** from `src` to `dst`, stopping at the sequence marker,
which is dropped: this is how the per-state loop parks the layer it has just gathered from. -/
def scanSeq (src dst : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some .esep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- Move symbols from `src` to `dst` until a given mark, which is **left in place** — so a mark
at the bottom of a stack survives the pass that empties it. -/
def scanUntil (m : WSym) (src dst : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some m)
        (TM2.Stmt.push src (fun _ => m) (TM2.Stmt.goto fun _ => cont))
        (TM2.Stmt.push dst (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self))))

/-- Move a whole framed store from `src` onto **two** stacks at once, stopping at the store
mark, which is dropped: how the declaration records are duplicated — one copy for the frame, one
for the mask writer to consume. -/
def scanStore2 (src d1 d2 : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some .ssep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.push d1 (fun w => w.sym.getD .sep)
          (TM2.Stmt.push d2 (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self)))))

/-- Drop one **unary number** of `src`, its terminator included: how an encoded list's count
prefix is skipped, the elements after it being self-delimiting. -/
def dropNum (src : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some (.tok .s))
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.goto fun _ => self)))

/-- Move one **unary number** of `src` to `dst`, its terminator included — so a letter of a
canonically encoded word is moved with its own token order reversed, and the terminator is kept.
At the end of `src` continue at `cont`. -/
def moveNum (src dst : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.push dst (fun w => w.sym.getD .sep)
        (TM2.Stmt.branch (fun w => w.sym == some (.tok .s))
          (TM2.Stmt.goto fun _ => cont)
          (TM2.Stmt.goto fun _ => self))))

/-- Move a framed store from `src` to `dst`, stopping at the store mark or the end of the stack,
and **count its records** on `cnt`: one `u` per record separator. This is how the machine reads a
number — the declaration count, the letter count — off canonical data instead of being handed
it. -/
def tally (src dst cnt : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some .ssep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.push dst (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.push cnt (fun _ => .tok .u) (TM2.Stmt.goto fun _ => self))
            (TM2.Stmt.goto fun _ => self)))))

/-- Move a unary number from `src` to `dst`, writing **two** symbols for each one read: the
doubling pass, whose cost is its own output. -/
def dbl (src dst : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.push dst (fun w => w.sym.getD (.tok .u))
        (TM2.Stmt.push dst (fun w => w.sym.getD (.tok .u)) (TM2.Stmt.goto fun _ => self))))

/-- Spend one unit of a counter: the loop body if there is one, the exit if there is not. -/
def tick (src : WStk) (body done : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => done)
      (TM2.Stmt.goto fun _ => body))

/-- Drop one record of `src`, its separator included, and continue at `cont`: how an
append-if-absent is undone when the lookup's answer was the only thing wanted. -/
def dropRec (src : WStk) (self cont : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => cont)
      (TM2.Stmt.branch (fun w => w.sym == some .sep)
        (TM2.Stmt.goto fun _ => cont)
        (TM2.Stmt.goto fun _ => self)))

/-- **Which mark a gather writes.** The gathered sequence is terminated by the mark the fold's
loop head will read: `esep` halts there, `kmark` continues at the merge phase. The request rides
in the state's comparison flag, which the gather preserves, so one gather serves both. -/
def markOf (w : WSt) : WSym := if w.eq then WSym.esep else WSym.kmark

/-- Move one record from `src` to `dst`, **keeping** its separator — so `src` can be restored
exactly — and continue at `cont`; at the end of `src` continue at `done`. -/
def moveRec (src dst : WStk) (self cont done : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => done)
      (TM2.Stmt.push dst (fun w => w.sym.getD .sep)
        (TM2.Stmt.branch (fun w => w.sym == some .sep)
          (TM2.Stmt.goto fun _ => cont)
          (TM2.Stmt.goto fun _ => self))))

/-- The same, **copying** the record's symbols onto a second stack as it goes — the separator
excluded. This is how a matched record's tail is captured while the record itself is moved
aside, in one transition per symbol. -/
def moveRec2 (src d1 d2 : WStk) (self cont done : WLbl) : TM2.Stmt wAlph WLbl WSt :=
  TM2.Stmt.pop src (fun w v => { w with sym := v })
    (TM2.Stmt.branch (fun w => w.sym.isNone)
      (TM2.Stmt.goto fun _ => done)
      (TM2.Stmt.push d1 (fun w => w.sym.getD .sep)
        (TM2.Stmt.branch (fun w => w.sym == some .sep)
          (TM2.Stmt.goto fun _ => cont)
          (TM2.Stmt.push d2 (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => self)))))

/-- The state after the store's symbol is compared with the key symbol in hand: a separator
ends the record while the key still has symbols, so the record is **not** the key. -/
def srdUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some .sep => { sym := some .sep, eq := false, hit := w.hit }
  | some s => { sym := some s, eq := w.eq && (w.sym == some s), hit := w.hit }

/-- The state after the store's symbol is read with the key **exhausted**: a separator here
ends the record exactly where the key ended, so the record matches if every symbol agreed. -/
def kendUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some .sep => { sym := some .sep, eq := w.eq, hit := w.hit || w.eq }
  | some s => { sym := some s, eq := false, hit := w.hit }

/-- The state after a record's symbol is compared with the head symbol in hand, in the
**generation** scan: the comparison's answer, which the scan branches on at once. -/
def gsrdUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some s => { sym := some s, eq := w.sym == some s, hit := w.hit }

/-- **One bit of a canonical union**: the mask bit of the alternative in hand, or-ed with the
one the second store's alternative carries. A set bit is the token `s`, a clear bit `u`. -/
def orSym (hi : Bool) (sym : Option WSym) : WSym :=
  if hi || sym == some (WSym.tok Tok.s) then WSym.tok Tok.s else WSym.tok Tok.u

/-- The state while the rest of a longer record is consumed. -/
def skipUpd (w : WSt) (v : Option WSym) : WSt :=
  match v with
  | none => { w with sym := none }
  | some s => { sym := some s, eq := false, hit := w.hit }

end Stmts

/-! ## The machine -/

/-- **The store machine.** `cmp` … `ans` are the lookup; `sep0` … `mv2` the append;
`loop` … `cp2` the candidate loop that runs the pair once per candidate record. -/
def wProgram : WLbl → TM2.Stmt wAlph WLbl WSt
  | .cmp => TM2.Stmt.pop .key (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .kend)
        (TM2.Stmt.push .kbk (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => .srd)))
  | .srd => TM2.Stmt.pop .str srdUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .fkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.goto fun _ => .nkey)
            (TM2.Stmt.goto fun _ => .cmp))))
  | .kend => TM2.Stmt.pop .str kendUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .fkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.branch (fun w => w.eq)
              (TM2.Stmt.goto fun _ => .fkey)
              (TM2.Stmt.goto fun _ => .nkey))
            (TM2.Stmt.goto fun _ => .skip))))
  | .skip => TM2.Stmt.pop .str skipUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .fkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.goto fun _ => .nkey)
            (TM2.Stmt.goto fun _ => .skip))))
  | .nkey => xfer .kbk .key .nkey .cmp (fun w => { sym := none, eq := true, hit := w.hit })
  | .fkey => xfer .kbk .key .fkey .fstr (fun w => { w with sym := none })
  | .fstr => xfer .sbk .str .fstr .ans (fun w => { w with sym := none })
  | .ans => TM2.Stmt.branch (fun w => w.hit)
      (TM2.Stmt.goto fun _ => .loop)
      (TM2.Stmt.goto fun _ => .sep0)
  | .sep0 => TM2.Stmt.push .str (fun _ => .sep) (TM2.Stmt.goto fun _ => .mv1)
  | .mv1 => xfer .key .kbk .mv1 .mv2 (fun w => { w with sym := none })
  | .mv2 => xfer2 .kbk .str .key .mv2 .loop (fun w => { w with sym := none })
  | .loop => drain .key .loop .next
  | .next => scanRecS .cand .cbk .next .cp2 .over
  | .cp2 => xfer .cbk .key .cp2 .cmp (fun _ => { sym := none, eq := true, hit := false })
  -- the generation scan: a prefix match against a frozen table, with the matched record's
  -- tail copied and given a new head
  | .gcmp => TM2.Stmt.pop .key (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .gend)
        (TM2.Stmt.push .kbk (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => .gsrd)))
  | .gsrd => TM2.Stmt.pop .str gsrdUpd
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .gfkey)
        (TM2.Stmt.push .sbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.goto fun _ => .gnext)
            (TM2.Stmt.branch (fun w => w.eq)
              (TM2.Stmt.goto fun _ => .gcmp)
              (TM2.Stmt.goto fun _ => .gskip)))))
  | .gend => moveRec2 .str .sbk .obk .gend .gsep .gfkey
  | .gsep => TM2.Stmt.push .out (fun _ => .sep) (TM2.Stmt.goto fun _ => .gtail)
  | .gtail => xfer .obk .out .gtail .ghead (fun w => { w with sym := none })
  | .ghead => xfer2 .npre .out .pbk .ghead .gnpr (fun w => { w with sym := none })
  | .gnpr => xfer .pbk .npre .gnpr .gnext (fun w => { w with sym := none })
  | .gskip => moveRec .str .sbk .gskip .gnext .gfkey
  | .gnext => xfer .kbk .key .gnext .gcmp (fun w => { w with sym := none })
  | .gfkey => xfer .kbk .key .gfkey .gfstr (fun w => { w with sym := none })
  | .gfstr => xfer .sbk .str .gfstr .gmv (fun w => { w with sym := none })
  | .gmv => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym == some .gmark)
        (TM2.Stmt.goto fun _ => .u0)
        (TM2.Stmt.branch (fun w => w.sym.isNone)
          (TM2.Stmt.goto fun _ => .gmv0)
          (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
            (TM2.Stmt.goto fun _ => .gmv0))))
  | .gmv0 => xfer .out .obk .gmv0 .gmv2 (fun w => { w with sym := none })
  | .gmv2 => xfer .obk .cand .gmv2 .gclr (fun w => { w with sym := none })
  | .gclr => drain .npre .gclr .loop
  -- **The binary join of two stores of alternatives.** The first store's alternatives are on
  -- `out`, the second's on `npre`; `key` holds the one in hand, `kbk` its backup, `obk` the
  -- union being built and `pbk` the second store's backup. Nothing else is touched, so the
  -- candidate loop takes over with the table and the candidates alone.
  | .jo1 => scanRec .out .kbk .jo1 .jo2 .jdone
  | .jo2 => xfer .kbk .key .jo2 .ji0 (fun w => { w with sym := none })
  | .ji0 => TM2.Stmt.pop .npre (fun w v => { sym := v, eq := w.eq, hit := v == some (.tok .s) })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .jb1)
        (TM2.Stmt.branch (fun w => w.sym == some .sep)
          (TM2.Stmt.push .pbk (fun _ => .sep) (TM2.Stmt.goto fun _ => .je1))
          (TM2.Stmt.push .pbk (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => .ji1))))
  | .ji1 => TM2.Stmt.pop .key (fun w v => { sym := v, eq := w.eq, hit := w.hit })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .ji0)
        (TM2.Stmt.push .kbk (fun w => w.sym.getD .sep)
          (TM2.Stmt.push .obk (fun w => orSym w.hit w.sym)
            (TM2.Stmt.goto fun _ => .ji0))))
  | .je1 => TM2.Stmt.push .cand (fun _ => .sep) (TM2.Stmt.goto fun _ => .je2)
  | .je2 => xfer .obk .cand .je2 .je3 (fun w => { w with sym := none })
  | .je3 => xfer .kbk .key .je3 .ji0 (fun w => { w with sym := none })
  | .jb1 => xfer .pbk .npre .jb1 .jb2 (fun w => { w with sym := none })
  | .jb2 => drain .key .jb2 .jo1
  | .jdone => drain .npre .jdone .loop
  -- **The fold's loop head.** With the sequence exhausted the machine halts, the accumulator on
  -- the store stack; otherwise the accumulator becomes the join's first operand, the next option
  -- store its second, and the binary join runs again.
  | .over => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        TM2.Stmt.halt
        (TM2.Stmt.branch (fun w => w.sym == some .esep)
          TM2.Stmt.halt
          (TM2.Stmt.branch (fun w => w.sym == some .kmark)
            (TM2.Stmt.goto fun _ => .m1)
            (TM2.Stmt.branch (fun w => w.sym == some .qmark)
              (TM2.Stmt.goto fun _ => .q0)
              (TM2.Stmt.branch (fun w => w.sym == some .bmark)
                (TM2.Stmt.goto fun _ => .c4)
                (TM2.Stmt.branch (fun w => w.sym == some .omark)
                  (TM2.Stmt.goto fun _ => .lpz)
                  (TM2.Stmt.branch (fun w => w.sym == some .imark)
                    (TM2.Stmt.goto fun _ => .it0)
                    (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
                      (TM2.Stmt.goto fun _ => .f1)))))))))
  | .f1 => xfer .str .cbk .f1 .f2 (fun w => { w with sym := none })
  | .f2 => xfer .cbk .out .f2 .f3 (fun w => { w with sym := none })
  | .f3 => scanStore .cand .cbk .f3 .f3b
  | .f3b => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .f4)
  | .f4 => xfer .cbk .npre .f4 .jo1 (fun w => { w with sym := none })
  -- **The gather.** The obligation mask is on `key`, the frozen layer on `cand`: one bit and
  -- one store at a time, the layer goes to `cbk` and the selected stores to `obk`, so the layer
  -- can be put back exactly and the selection comes out in order. The accumulator the fold
  -- starts from is written here too — one clear bit per declaration, the mask's own width.
  | .sl0 => TM2.Stmt.pop .pbk (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.push .str (fun _ => .sep) (TM2.Stmt.goto fun _ => .sl1))
        (TM2.Stmt.push .pbk (fun w => w.sym.getD .amark) (TM2.Stmt.goto fun _ => .sl1)))
  | .sl1 => TM2.Stmt.pop .key (fun w v => { sym := v, eq := w.eq, hit := v == some (.tok .s) })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.pop .pbk (fun w v => { w with sym := v })
          (TM2.Stmt.branch (fun w => w.sym.isNone)
            (TM2.Stmt.goto fun _ => .sl3)
            (TM2.Stmt.goto fun _ => .ac0)))
        (TM2.Stmt.pop .pbk (fun w v => { w with sym := v })
          (TM2.Stmt.branch (fun w => w.sym.isNone)
            (TM2.Stmt.push .str (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .sl2))
            (TM2.Stmt.push .pbk (fun w => w.sym.getD .amark)
              (TM2.Stmt.goto fun _ => .sl2)))))
  -- **The carried accumulator**, taken off the frame the gather has just read the layer from
  -- and laid on the store stack in order, where the fold reads its accumulator. The comparison
  -- flag is set, so the gathered sequence is terminated by the mark the fold halts at.
  | .ac0 => scanStore .cand .npre .ac0 .ac1
  | .ac1 => xfer .npre .str .ac1 .ac2 (fun w => { w with sym := none })
  | .ac2 => xfer .cbk .cand .ac2 .ac3 (fun w => { w with sym := none })
  | .ac3 => TM2.Stmt.push .cand (fun _ => .omark) (TM2.Stmt.goto fun _ => .ac4)
  | .ac4 => xfer .obk .cand .ac4 .over (fun w => { w with sym := none })
  | .sl2 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .sl3)
        (TM2.Stmt.branch (fun w => w.hit)
          (TM2.Stmt.push .cbk (fun w => w.sym.getD .sep)
            (TM2.Stmt.push .obk (fun w => w.sym.getD .sep)
              (TM2.Stmt.branch (fun w => w.sym == some .ssep)
                (TM2.Stmt.goto fun _ => .sl1)
                (TM2.Stmt.goto fun _ => .sl2))))
          (TM2.Stmt.push .cbk (fun w => w.sym.getD .sep)
            (TM2.Stmt.branch (fun w => w.sym == some .ssep)
              (TM2.Stmt.goto fun _ => .sl1)
              (TM2.Stmt.goto fun _ => .sl2)))))
  | .sl3 => xfer .cbk .cand .sl3 .sl4 (fun w => { w with sym := none })
  | .sl4 => TM2.Stmt.push .cand markOf (TM2.Stmt.goto fun _ => .sl5)
  | .sl5 => xfer .obk .cand .sl5 .over (fun w => { w with sym := none })
  -- **The per-state entry loop.** One gather and fold per outgoing edge of one declared state,
  -- each fold's output deduplicated into the accumulator by the candidate loop. The layer and
  -- the masks still to read are parked on the backups between iterations, so the gather always
  -- finds the layer on top of the candidate stack and the accumulator below the frame.
  | .q0 => scanSeq .cand .sbk .q0 .q1
  | .q1 => scanRecS .cand .cbk .q1 .q2 .x1
  | .q2 => xfer .cbk .key .q2 .q3 (fun w => { w with sym := none })
  | .q3 => scanStore .cand .pbk .q3 .q4
  | .q4 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .q5)
  | .q5 => xfer .str .kbk .q5 .q6 (fun w => { w with sym := none })
  | .q6 => xfer .kbk .cand .q6 .q7 (fun w => { w with sym := none })
  | .q7 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .q8)
  | .q8 => xfer .pbk .cand .q8 .q9 (fun w => { w with sym := none })
  | .q9 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .q10)
  | .q10 => xfer .sbk .cand .q10 .sl0 (fun w => { sym := none, eq := false, hit := w.hit })
  | .m1 => scanSeq .cand .sbk .m1 .m2
  | .m2 => scanStore .cand .pbk .m2 .m3
  | .m3 => scanStore .cand .kbk .m3 .m4
  | .m4 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .m5)
  | .m5 => xfer .pbk .cand .m5 .m6 (fun w => { w with sym := none })
  | .m6 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .m7)
  | .m7 => xfer .sbk .cand .m7 .m8 (fun w => { w with sym := none })
  | .m8 => TM2.Stmt.push .cand (fun _ => .qmark) (TM2.Stmt.goto fun _ => .m9)
  | .m9 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .m10)
  | .m10 => xfer .kbk .cand .m10 .loop (fun w => { w with sym := none })
  | .x1 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .x2)
        (TM2.Stmt.branch (fun w => w.sym == some .dmark)
          (TM2.Stmt.goto fun _ => .d0)
          (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep) (TM2.Stmt.goto fun _ => .x2))))
  | .x2 => xfer .sbk .cand .x2 .x3 (fun w => { w with sym := none })
  | .x3 => TM2.Stmt.halt
  -- **The layer driver.** One per-state run per declaration, in declaration order: the frozen
  -- layer stays parked on the backup between them, each finished entry is emitted into the
  -- layer being built — which rides at the bottom of the candidate stack, reversed, so that one
  -- pass at the end puts it in order on the store stack — and the mark after each declaration's
  -- masks is what hands control back here.
  | .y0 => scanSeq .cand .sbk .y0 .d5
  | .d0 => scanSeq .cand .pbk .d0 .d1
  | .d1 => xfer .str .cand .d1 .d2 (fun w => { w with sym := none })
  | .d2 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .d3)
  | .d3 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .d4)
  | .d4 => xfer .pbk .cand .d4 .d5 (fun w => { w with sym := none })
  | .d5 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .z0)
        (TM2.Stmt.branch (fun w => w.sym == some .esep)
          (TM2.Stmt.goto fun _ => .z0)
          (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep) (TM2.Stmt.goto fun _ => .d6))))
  | .d6 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .d7)
  | .d7 => xfer .sbk .cand .d7 .q0 (fun w => { w with sym := none })
  | .z0 => scanSeq .cand .str .z0 .x2d
  | .x2d => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .x2)
        (TM2.Stmt.branch (fun w => w.sym == some .wmark)
          (TM2.Stmt.goto fun _ => .g0)
          (TM2.Stmt.push .cand (fun w => w.sym.getD .sep)
            (TM2.Stmt.goto fun _ => .x2))))
  -- **From an encoded edge's obligation tail to a mask.** The tail is a unary count and then
  -- the targets' encodings, each self-delimiting; `s0`–`s2` turn it into the store of records a
  -- lookup reads, and `c0`–`c8` write one bit per declaration — the lookup's own answer on that
  -- declaration — with the store put back exactly as it was.
  | .s0 => dropNum .npre .s0 .s1
  | .s1 => TM2.Stmt.pop .npre (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .s2)
        (TM2.Stmt.branch (fun w => w.sym == some .sep)
          (TM2.Stmt.goto fun _ => .s2)
          (TM2.Stmt.branch (fun w => w.sym == some (.tok .s))
            (TM2.Stmt.push .pbk (fun w => w.sym.getD .sep)
              (TM2.Stmt.push .pbk (fun _ => .sep) (TM2.Stmt.goto fun _ => .s1)))
            (TM2.Stmt.push .pbk (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => .s1)))))
  | .s2 => xfer .pbk .str .s2 .c0 (fun _ => { sym := none, eq := true, hit := false })
  | .c0 => scanRecS .cand .kbk .c0 .c1 .c5
  | .c1 => xfer .kbk .key .c1 .c2 (fun _ => { sym := none, eq := true, hit := false })
  | .c2 => TM2.Stmt.push .cand (fun _ => .bmark) (TM2.Stmt.goto fun _ => .c3)
  | .c3 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .cmp)
  | .c4 => TM2.Stmt.push .cbk (fun w => if w.hit then WSym.tok .s else WSym.tok .u)
      (TM2.Stmt.branch (fun w => w.hit)
        (TM2.Stmt.goto fun _ => .c0)
        (TM2.Stmt.goto fun _ => .c6))
  | .c5 => TM2.Stmt.push .out (fun _ => .sep) (TM2.Stmt.goto fun _ => .c7)
  | .c6 => dropRec .str .c6 .c0
  | .c7 => scanSeq .cbk .out .c7 .c8
  | .c8 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        TM2.Stmt.halt
        (TM2.Stmt.branch (fun w => w.sym == some .tmark)
          (TM2.Stmt.goto fun _ => .t9)
          (TM2.Stmt.branch (fun w => w.sym == some .nmark)
            (TM2.Stmt.goto fun _ => .b13)
            (TM2.Stmt.branch (fun w => w.sym == some .jmark)
              (TM2.Stmt.goto fun _ => .j10)
              (TM2.Stmt.branch (fun w => w.sym == some .amark)
                (TM2.Stmt.goto fun _ => .ja0)
                (TM2.Stmt.branch (fun w => w.sym == some .ymark)
                  (TM2.Stmt.load (fun w => { w with eq := true }) (TM2.Stmt.goto fun _ => .ay0))
                  (TM2.Stmt.branch (fun w => w.sym == some .zmark)
                    (TM2.Stmt.goto fun _ => .kg0)
                    (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep) TM2.Stmt.halt))))))))
  -- **One declaration's slot, from the frozen store.** The generation scan has already matched
  -- the head and left the matching records' tails on the output stack; `u0`–`u8` lay the table,
  -- those tails and the declaration records down in a protected frame on the candidate stack,
  -- `t0`–`t12` convert one tail at a time — each conversion consuming only a *copy* of the
  -- declarations — and `e0`–`e5` make the finished slot the store.
  | .u0 => drain .key .u0 .u1
  | .u1 => scanStore .cand .sbk .u1 .u2
  | .u2 => xfer .str .obk .u2 .u3 (fun w => { w with sym := none })
  | .u3 => xfer .obk .cand .u3 .u4 (fun w => { w with sym := none })
  | .u4 => TM2.Stmt.push .cand (fun _ => .dmark) (TM2.Stmt.goto fun _ => .u5)
  | .u5 => xfer .out .obk .u5 .u6 (fun w => { w with sym := none })
  | .u6 => xfer .obk .cand .u6 .u7 (fun w => { w with sym := none })
  | .u7 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .u8)
  | .u8 => xfer .sbk .cand .u8 .u9 (fun w => { w with sym := none })
  | .u9 => TM2.Stmt.push .cbk (fun _ => .esep) (TM2.Stmt.goto fun _ => .t0)
  | .t0 => scanStore2 .cand .sbk .kbk .t0 .t1
  | .t1 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .e0)
        (TM2.Stmt.branch (fun w => w.sym == some .dmark)
          (TM2.Stmt.goto fun _ => .e0)
          (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep) (TM2.Stmt.goto fun _ => .t2))))
  | .t2 => moveRec .cand .obk .t2 .t3 .e0
  | .t3 => xfer .obk .npre .t3 .t4 (fun w => { w with sym := none })
  | .t4 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .t5)
  | .t5 => xfer .sbk .cand .t5 .t6 (fun w => { w with sym := none })
  | .t6 => TM2.Stmt.push .cand (fun _ => .tmark) (TM2.Stmt.goto fun _ => .t7)
  | .t7 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .t8)
  | .t8 => xfer .kbk .cand .t8 .s0 (fun _ => { sym := none, eq := true, hit := false })
  | .t9 => drain .str .t9 .t10
  | .t10 => xfer .out .obk .t10 .t11 (fun w => { w with sym := none })
  | .t11 => xfer .obk .cbk .t11 .t12 (fun w => { w with sym := none })
  | .t12 => TM2.Stmt.push .cbk (fun _ => .esep) (TM2.Stmt.goto fun _ => .t0)
  | .e0 => drain .kbk .e0 .e1
  | .e1 => TM2.Stmt.pop .cbk (fun w v => { w with sym := v }) (TM2.Stmt.goto fun _ => .e2)
  | .e2 => scanUntil .smark .cbk .obk .e2 .e3
  | .e3 => xfer .obk .str .e3 .e4 (fun w => { w with sym := none })
  | .e4 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .e5)
  | .e5 => xfer .sbk .cand .e5 .e6 (fun w => { w with sym := none })
  | .e6 => TM2.Stmt.pop .cbk (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        TM2.Stmt.halt
        (TM2.Stmt.branch (fun w => w.sym == some .smark)
          (TM2.Stmt.push .out (fun _ => .smark) (TM2.Stmt.goto fun _ => .p0))
          (TM2.Stmt.push .cbk (fun w => w.sym.getD .sep) TM2.Stmt.halt)))
  -- **The per-declaration driver.** One slot run per declaration, in declaration order: the
  -- head is built at runtime from the next declaration record and a copy of the encoded letter,
  -- the finished slots accumulate reversed at the bottom of the candidate stack, and the frozen
  -- table and the declaration records are carried through the frame and handed back.
  | .p0 => scanStore .cand .sbk .p0 .p1
  | .p1 => scanSeq .cand .kbk .p1 .p2
  | .p2 => scanRecS .cand .obk .p2 .p3 .r0
  | .p3 => scanStore .cand .pbk .p3 .p4
  | .p4 => scanStore2 .cand .obk .cbk .p4 .p5
  | .p5 => TM2.Stmt.pop .out (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .p8)
        (TM2.Stmt.goto fun _ => .p6))
  | .p6 => xfer .str .cand .p6 .p7 (fun w => { w with sym := none })
  | .p7 => TM2.Stmt.push .cand (fun _ => .ssep)
      (TM2.Stmt.push .cand (fun _ => .dmark) (TM2.Stmt.goto fun _ => .p8))
  | .p8 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .p9)
  | .p9 => xfer .cbk .cand .p9 .p10 (fun w => { w with sym := none })
  | .p10 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .p11)
  | .p11 => xfer .pbk .cand .p11 .p12 (fun w => { w with sym := none })
  | .p12 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .p13)
  | .p13 => xfer .kbk .str .p13 .p14 (fun w => { w with sym := none })
  | .p14 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .p15)
  | .p15 => xfer .sbk .cand .p15 .p16 (fun w => { w with sym := none })
  | .p16 => TM2.Stmt.push .cand (fun _ => .gmark) (TM2.Stmt.goto fun _ => .p17)
  | .p17 => xfer .obk .key .p17 .p18
      (fun _ => ({ sym := none, eq := true, hit := false } : WSt))
  | .p18 => TM2.Stmt.push .cbk (fun _ => .smark) (TM2.Stmt.goto fun _ => .gcmp)
  | .r0 => scanStore .cand .obk .r0 .r1
  | .r1 => TM2.Stmt.pop .out (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .r4)
        (TM2.Stmt.goto fun _ => .r2))
  | .r2 => xfer .str .cand .r2 .r3 (fun w => { w with sym := none })
  | .r3 => TM2.Stmt.push .cand (fun _ => .ssep)
      (TM2.Stmt.push .cand (fun _ => .dmark) (TM2.Stmt.goto fun _ => .r4))
  | .r4 => scanSeq .cand .str .r4 .r5
  | .r5 => drain .obk .r5 .rx
  | .rx => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .r6)
        (TM2.Stmt.branch (fun w => w.sym == some .lmark)
          (TM2.Stmt.goto fun _ => .v0)
          (TM2.Stmt.branch (fun w => w.sym == some .wmark)
            (TM2.Stmt.push .npre (fun _ => .wmark) (TM2.Stmt.goto fun _ => .v0))
            (TM2.Stmt.push .cand (fun w => w.sym.getD .sep)
              (TM2.Stmt.goto fun _ => .r6)))))
  | .r6 => xfer .kbk .cand .r6 .r7 (fun w => { w with sym := none })
  | .r7 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .r8)
  | .r8 => xfer .sbk .cand .r8 .r9 (fun w => { w with sym := none })
  | .r9 => TM2.Stmt.halt
  -- **The handoff into the layer run.** The sequence is on the store stack in declaration
  -- order; the layer run reads it on the candidate stack, below the frozen previous layer and
  -- above the two sequence marks. Two passes move a stack and preserve its order.
  | .v0 => scanSeq .cand .cbk .v0 .v1
  | .v1 => xfer .kbk .cand .v1 .v2 (fun w => { w with sym := none })
  | .v2 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .v3)
  | .v3 => xfer .sbk .cand .v3 .v4 (fun w => { w with sym := none })
  | .v4 => TM2.Stmt.pop .npre (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.push .cand (fun _ => .esep)
          (TM2.Stmt.push .cand (fun _ => .esep)
            (TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .v5))))
        (TM2.Stmt.push .cand (fun _ => .wmark)
          (TM2.Stmt.push .cand (fun _ => .esep)
            (TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .v5)))))
  | .v5 => xfer .str .obk .v5 .v6 (fun w => { w with sym := none })
  | .v6 => xfer .obk .cand .v6 .v7 (fun w => { w with sym := none })
  | .v7 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .v8)
  | .v8 => xfer .cbk .cand .v8 .y0 (fun w => { w with sym := none })
  -- **The word driver.** One letter run per letter of the framed word, right to left as the
  -- dynamic program reads it: the spent layer is discarded, the layer just computed becomes the
  -- next run's previous layer, the next letter is taken off the word, and the frozen table and
  -- the declaration records are carried through and handed back.
  | .g0 => drain .sbk .g0 .g1
  | .g1 => scanStore2 .cand .kbk .sbk .g1 .g2
  | .g2 => scanSeq .cand .obk .g2 .g3
  | .g3 => scanRecS .cand .npre .g3 .g4 .g18
  | .g4 => scanStore .cand .pbk .g4 .g5
  | .g5 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .g6)
  | .g6 => xfer .pbk .cand .g6 .g7 (fun w => { w with sym := none })
  | .g7 => TM2.Stmt.push .cand (fun _ => .esep)
      (TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .g8))
  | .g8 => xfer .str .cbk .g8 .g9 (fun w => { w with sym := none })
  | .g9 => xfer .cbk .cand .g9 .g10 (fun w => { w with sym := none })
  | .g10 => TM2.Stmt.push .cand (fun _ => .wmark)
      (TM2.Stmt.push .cand (fun _ => .esep)
        (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .g11)))
  | .g11 => xfer .npre .cand .g11 .g12 (fun w => { w with sym := none })
  | .g12 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .g13)
  | .g13 => xfer .sbk .cand .g13 .g14 (fun w => { w with sym := none })
  | .g14 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .g15)
  | .g15 => xfer .obk .cand .g15 .g16 (fun w => { w with sym := none })
  | .g16 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .g17)
  | .g17 => xfer .kbk .cand .g17 .p0 (fun w => { w with sym := none })
  | .g18 => drain .kbk .g18 .gdp
  | .gdp => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .g19)
        (TM2.Stmt.branch (fun w => w.sym == some .rmark)
          (TM2.Stmt.goto fun _ => .rt0)
          (TM2.Stmt.branch (fun w => w.sym == some .zmark)
            (TM2.Stmt.goto fun _ => .kz0)
            (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
              (TM2.Stmt.goto fun _ => .g19)))))
  | .g19 => xfer .obk .cand .g19 .g20 (fun w => { w with sym := none })
  | .g20 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .g21)
  | .g21 => xfer .sbk .cand .g21 .g22 (fun w => { w with sym := none })
  | .g22 => TM2.Stmt.halt
  -- **The base layer builder.** One singleton mask per declaration, written by the same mask
  -- writer the edge masks use: the declaration's own one-element obligation set is laid where the
  -- writer reads a tail, so the mask sets **every** position holding that tagged state — all
  -- repeated declarations, not just the one being read.
  | .b0 => scanStore2 .cand .sbk .kbk .b0 .b1
  | .b1 => scanRecS .cand .obk .b1 .b2 .bz0
  | .b2 => scanStore .cand .pbk .b2 .b3
  | .b3 => TM2.Stmt.push .npre (fun _ => .sep) (TM2.Stmt.goto fun _ => .b4)
  | .b4 => xfer .obk .npre .b4 .b5 (fun w => { w with sym := none })
  | .b5 => TM2.Stmt.push .npre (fun _ => .tok .s)
      (TM2.Stmt.push .npre (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .b6))
  | .b6 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .b7)
  | .b7 => xfer .pbk .cand .b7 .b8 (fun w => { w with sym := none })
  | .b8 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .b9)
  | .b9 => xfer .kbk .cand .b9 .b10 (fun w => { w with sym := none })
  | .b10 => TM2.Stmt.push .cand (fun _ => .nmark)
      (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .b11))
  | .b11 => xfer .sbk .cand .b11 .b12 (fun w => { w with sym := none })
  | .b12 => TM2.Stmt.push .cbk (fun _ => .esep)
      (TM2.Stmt.goto fun _ => .s0)
  | .b13 => drain .str .b13 .b14
  | .b14 => xfer .out .cbk .b14 .b15 (fun w => { w with sym := none })
  | .b15 => TM2.Stmt.push .cbk (fun _ => .ssep) (TM2.Stmt.goto fun _ => .b0)
  | .bz0 => drain .kbk .bz0 .bz1
  | .bz1 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .bz2)
  | .bz2 => xfer .sbk .cand .bz2 .bz3 (fun w => { w with sym := none })
  | .bz3 => xfer .cbk .str .bz3 .g0 (fun w => { w with sym := none })
  -- **The canonical word, turned around.** `Encode` writes a replacement word as a unary count
  -- and then one self-delimiting unary letter after another; the dynamic program reads it right
  -- to left. This moves each letter aside and writes it back above the ones already turned
  -- around — so the letters end up reversed while **each letter's own token order is kept** —
  -- and hands the result to the base layer builder.
  | .k0 => scanStore .cand .sbk .k0 .k1
  | .k1 => scanStore .cand .kbk .k1 .k2
  | .k2 => scanSeq .cand .obk .k2 .k3
  | .k3 => dropNum .cand .k3 .k4
  | .k4 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .k8)
        (TM2.Stmt.push .cand (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .ssep)
            (TM2.Stmt.goto fun _ => .k8)
            (TM2.Stmt.goto fun _ => .k5))))
  | .k5 => moveNum .cand .npre .k5 .k6
  | .k6 => TM2.Stmt.push .pbk (fun _ => .sep) (TM2.Stmt.goto fun _ => .k7)
  | .k7 => xfer .npre .pbk .k7 .k4 (fun w => { w with sym := none })
  | .k8 => xfer .pbk .cbk .k8 .k9 (fun w => { w with sym := none })
  | .k9 => xfer .cbk .cand .k9 .k10 (fun w => { w with sym := none })
  | .k10 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .k11)
  | .k11 => xfer .obk .cand .k11 .k12 (fun w => { w with sym := none })
  | .k12 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .k13)
  | .k13 => xfer .kbk .cand .k13 .k14 (fun w => { w with sym := none })
  | .k14 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .k15)
  | .k15 => xfer .sbk .cand .k15 .b0 (fun w => { w with sym := none })
  -- **One rule's step.** A canonical `encRule` record is four unary numbers — the source, the
  -- popped symbol, the target count and the first target's location — and then that target's
  -- replacement word, `encListWith encNat`. This slices the word out and frames it exactly as
  -- the word startup reads it, keeping the head and everything after the word (the rest of the
  -- targets and of the rule store) below it for a continuation.
  | .n0 => scanStore .cand .sbk .n0 .n1
  | .n1 => scanStore .cand .kbk .n1 .n2
  | .n2 => scanSeq .cand .obk .n2 .n3
  | .n3 => moveNum .cand .key .n3 .n4
  | .n4 => moveNum .cand .key .n4 .n5
  | .n5 => moveNum .cand .key .n5 .n6
  | .n6 => moveNum .cand .key .n6 .n7
  | .n7 => moveNum .cand .cbk .n7 .n8
  | .n8 => TM2.Stmt.pop .cbk (fun w v => { w with sym := v })
      (TM2.Stmt.goto fun _ => .n9)
  | .n9 => TM2.Stmt.pop .cbk (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .n11)
        (TM2.Stmt.push .out (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .n10)))
  | .n10 => moveNum .cand .npre .n10 .n9
  | .n11 => xfer .key .cand .n11 .n11m (fun w => { w with sym := none })
  | .n11m => TM2.Stmt.pop .pbk (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .n12)
        (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .n11a)))
  | .n11a => xfer .str .cbk .n11a .n11b (fun w => { w with sym := none })
  | .n11b => xfer .cbk .cand .n11b .n11c (fun w => { w with sym := none })
  | .n11c => TM2.Stmt.push .cand (fun _ => .rmark) (TM2.Stmt.goto fun _ => .n12)
  | .n12 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .n13)
  | .n13 => xfer .npre .cand .n13 .n14 (fun w => { w with sym := none })
  | .n14 => TM2.Stmt.push .cand (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .n15)
  | .n15 => xfer .out .cand .n15 .n16 (fun w => { w with sym := none })
  | .n16 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .n17)
  | .n17 => xfer .obk .cand .n17 .n18 (fun w => { w with sym := none })
  | .n18 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .n19)
  | .n19 => xfer .kbk .cand .n19 .n20 (fun w => { w with sym := none })
  | .n20 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .n21)
  | .n21 => xfer .sbk .cand .n21 .k0 (fun w => { w with sym := none })
  -- **One target's gather and join.** The target's location is turned into the one-element
  -- obligation set the mask writer reads, the writer's mask becomes the key a keyed gather
  -- selects that location's entry of its own suffix table with, and the gather's fold joins it
  -- into the accumulator — all on this machine, with no mask supplied.
  | .j0 => moveNum .cand .cbk .j0 .j1
  | .j1 => TM2.Stmt.push .npre (fun _ => .sep) (TM2.Stmt.goto fun _ => .j2)
  | .j2 => xfer .cbk .npre .j2 .j3 (fun w => { w with sym := none })
  | .j3 => TM2.Stmt.push .npre (fun _ => .tok .l)
      (TM2.Stmt.push .npre (fun _ => .tok .s)
        (TM2.Stmt.push .npre (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .j4)))
  | .j4 => scanStore .cand .sbk .j4 .j5
  | .j5 => xfer .str .obk .j5 .j6 (fun w => { w with sym := none })
  | .j6 => xfer .obk .cand .j6 .j7 (fun w => { w with sym := none })
  | .j7 => TM2.Stmt.pop .pbk (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.push .cand (fun _ => .jmark)
          (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .j8)))
        (TM2.Stmt.push .cand (fun _ => .amark)
          (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .j8))))
  | .j8 => xfer .sbk .cand .j8 .j9 (fun w => { w with sym := none })
  | .j9 => TM2.Stmt.push .cbk (fun _ => .esep) (TM2.Stmt.goto fun _ => .s0)
  | .j10 => drain .str .j10 .j11
  | .j11 => xfer .out .cbk .j11 .j12 (fun w => { w with sym := none })
  | .j12 => TM2.Stmt.pop .cbk (fun w v => { w with sym := v })
      (TM2.Stmt.goto fun _ => .j13)
  | .j13 => xfer .cbk .key .j13 .j14 (fun w => { w with sym := none })
  | .j14 => xfer .obk .cand .j14 .sl0
      (fun _ => ({ sym := none, eq := false, hit := false } : WSt))
  | .ja0 => TM2.Stmt.push .pbk (fun _ => .amark) (TM2.Stmt.goto fun _ => .j10)
  -- **The route from the word driver's finish into the target step.** The rule's head is moved
  -- aside number by number, so this target's location is reached and the three numbers above it
  -- are kept; then the frame is rebuilt from the bottom, with the declaration records duplicated
  -- — one copy for the mask writer, one kept in the residual frame — and the carried accumulator
  -- laid where the gather's own pass will find it.
  | .rt0 => scanStore .cand .out .rt0 .rt1
  | .rt1 => moveNum .cand .kbk .rt1 .rt2
  | .rt2 => moveNum .cand .kbk .rt2 .rt3
  | .rt3 => moveNum .cand .kbk .rt3 .rt4
  | .rt4 => moveNum .cand .cbk .rt4 .rt5
  | .rt5 => xfer .kbk .cand .rt5 .rt6 (fun w => { w with sym := none })
  | .rt6 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rt7)
  | .rt7 => xfer .obk .cand .rt7 .rt8 (fun w => { w with sym := none })
  | .rt8 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rt9)
  | .rt9 => xfer2 .sbk .cand .kbk .rt9 .rt10 (fun w => { w with sym := none })
  | .rt10 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .rt11)
  | .rt11 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rt12)
  | .rt12 => xfer .out .cand .rt12 .rt13 (fun w => { w with sym := none })
  | .rt13 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rt14)
  | .rt14 => xfer .kbk .sbk .rt14 .rt15 (fun w => { w with sym := none })
  | .rt15 => xfer .sbk .cand .rt15 .rt16 (fun w => { w with sym := none })
  | .rt16 => xfer .cbk .cand .rt16 .rt17 (fun w => { w with sym := none })
  | .rt17 => TM2.Stmt.push .pbk (fun _ => .amark) (TM2.Stmt.goto fun _ => .j0)
  -- **The target loop.** The spent suffix table is dropped, the declaration records and the
  -- frozen table parked, the rule's source and popped symbol moved aside, and the target count
  -- read: one unit taken and this target's location and word run, or the count found spent and
  -- the machine halting with the joined accumulator on the store stack. The carried accumulator
  -- never leaves the store stack between iterations: the rule slice is what writes it into the
  -- frame, where the route finds it.
  | .lpz => scanSeq .cand .cbk .lpz .lpz2
  | .lpz2 => drain .cbk .lpz2 .lp0
  | .lp0 => scanStore .cand .sbk .lp0 .lp1
  | .lp1 => scanStore .cand .obk .lp1 .lp2
  | .lp2 => moveNum .cand .kbk .lp2 .lp3
  | .lp3 => moveNum .cand .kbk .lp3 .lp4
  | .lp4 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .lh0)
        (TM2.Stmt.branch (fun w => w.sym == some (.tok .u))
          (TM2.Stmt.goto fun _ => .lp5)
          (TM2.Stmt.goto fun _ => .lhd)))
  -- **The loop's halt, dispatched.** The spent count is off and what follows the record is looked
  -- at: no mark and the count's terminator goes back and the loop halts exactly as before; the
  -- serializer's mark and the fold's masks are written out as encoded candidate edges, the mark
  -- itself consumed.
  | .lhd => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.push .cand (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .lh0))
        (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
          (TM2.Stmt.branch (fun w => w.sym == some .hmark)
            (TM2.Stmt.push .cand (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .lh0))
            (TM2.Stmt.push .cand (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .cq0)))))
  | .lp5 => xfer .kbk .cand .lp5 .lp6 (fun w => { w with sym := none })
  | .lp6 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .lp7)
  | .lp7 => xfer .obk .cand .lp7 .lp8 (fun w => { w with sym := none })
  | .lp8 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .lp9)
  | .lp9 => xfer2 .sbk .cand .kbk .lp9 .lp10 (fun w => { w with sym := none })
  | .lp10 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .lp11)
  | .lp11 => xfer .kbk .sbk .lp11 .lp12 (fun w => { w with sym := none })
  | .lp12 => xfer .sbk .cand .lp12 .lp13 (fun w => { w with sym := none })
  | .lp13 => TM2.Stmt.push .pbk (fun _ => .rmark) (TM2.Stmt.goto fun _ => .n0)
  | .lh0 => xfer .kbk .cand .lh0 .lh1 (fun w => { w with sym := none })
  | .lh1 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .lh2)
  | .lh2 => xfer .obk .cand .lh2 .lh3 (fun w => { w with sym := none })
  | .lh3 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .lh4)
  | .lh4 => xfer .sbk .cand .lh4 .lh5 (fun w => { w with sym := none })
  | .lh5 => TM2.Stmt.halt
  -- **The candidate serializer.** One canonical `encEdge` record per mask of the fold's output:
  -- the rule's source tagged as a control state and its popped symbol make a prefix kept for
  -- every record, and then each mask is walked against the declaration records — the selected
  -- ones counted for the target list's own count prefix and written in declaration order. The
  -- declaration records, the frozen table, the rule's head and the trailer are all put back.
  | .cq0 => xfer2 .kbk .cand .cbk .cq0 .cq1 (fun w => { w with sym := none })
  | .cq1 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .cq2)
  | .cq2 => xfer .obk .cand .cq2 .cq3 (fun w => { w with sym := none })
  | .cq3 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .cq4)
  | .cq4 => xfer .sbk .cand .cq4 .cq5 (fun w => { w with sym := none })
  | .cq5 => xfer .cbk .sbk .cq5 .cq6 (fun w => { w with sym := none })
  | .cq6 => xfer .sbk .kbk .cq6 .cq7 (fun w => { w with sym := none })
  | .cq7 => TM2.Stmt.push .kbk (fun _ => .tok .l) (TM2.Stmt.goto fun _ => .cs0)
  | .cs0 => scanRec .str .sbk .cs0 .cs1 .csf
  | .cs1 => xfer .sbk .key .cs1 .ce1 (fun w => { w with sym := none })
  | .ce1 => TM2.Stmt.pop .key (fun w v => { sym := v, eq := w.eq, hit := v == some (.tok .s) })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .ce3)
        (TM2.Stmt.goto fun _ => .ce2))
  | .ce2 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .ce3)
        (TM2.Stmt.branch (fun w => w.sym == some .sep)
          (TM2.Stmt.push .cbk (fun _ => .sep)
            (TM2.Stmt.branch (fun w => w.hit)
              (TM2.Stmt.push .npre (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .ce1))
              (TM2.Stmt.goto fun _ => .ce1)))
          (TM2.Stmt.branch (fun w => w.hit)
            (TM2.Stmt.push .cbk (fun w => w.sym.getD .sep)
              (TM2.Stmt.push .obk (fun w => w.sym.getD .sep) (TM2.Stmt.goto fun _ => .ce2)))
            (TM2.Stmt.push .cbk (fun w => w.sym.getD .sep)
              (TM2.Stmt.goto fun _ => .ce2)))))
  | .ce3 => xfer2 .kbk .out .pbk .ce3 .ce4 (fun w => { w with sym := none })
  | .ce4 => xfer .npre .out .ce4 .ce5 (fun w => { w with sym := none })
  | .ce5 => TM2.Stmt.push .out (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .ce6)
  | .ce6 => xfer .obk .npre .ce6 .ce6b (fun w => { w with sym := none })
  | .ce6b => xfer .npre .out .ce6b .ce7 (fun w => { w with sym := none })
  | .ce7 => TM2.Stmt.push .out (fun _ => .sep) (TM2.Stmt.goto fun _ => .ce8)
  | .ce8 => xfer .pbk .kbk .ce8 .ce9 (fun w => { w with sym := none })
  | .ce9 => xfer .cbk .cand .ce9 .cs0 (fun w => { w with sym := none })
  | .csf => drain .kbk .csf .csf2
  | .csf2 => xfer .out .str .csf2 .csf3 (fun w => { w with sym := none })
  | .csf3 => TM2.Stmt.goto fun _ => .dr0
  -- **The rule-list driver.** One rule a turn, against the same frozen table: the declaration
  -- records and that table parked, the rule just run dropped from the record store, the rules
  -- still to run moved aside down to the driver's own mark, the count read, the records just
  -- written prepended to the accumulator, and the frame rebuilt — with the next rule's identity
  -- accumulator written as the declaration records go back, one clear bit a record.
  | .dv0 => scanStore .cand .sbk .dv0 .dv1
  | .dv1 => scanStore .cand .obk .dv1 .ds2
  | .ds2 => moveNum .cand .kbk .ds2 .ds3
  | .ds3 => scanStore2 .cand .cbk .npre .ds3 .ds4
  | .ds4 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.push .pbk (fun w => w.sym.getD .ssep) (TM2.Stmt.goto fun _ => .ds5))
  | .ds5 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .ds6)
  | .ds6 => xfer .npre .cand .ds6 .ds7 (fun w => { w with sym := none })
  | .ds7 => xfer2 .kbk .cand .npre .ds7 .ds8 (fun w => { w with sym := none })
  | .ds8 => xfer .pbk .cand .ds8 .ds9 (fun w => { w with sym := none })
  | .ds9 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .ds10)
  | .ds10 => xfer .npre .pbk .ds10 .ds11 (fun w => { w with sym := none })
  | .ds11 => xfer .pbk .cand .ds11 .dv4 (fun w => { w with sym := none })
  | .dfm => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .df4)
        (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
          (TM2.Stmt.branch (fun w => w.sym == some .xmark)
            (TM2.Stmt.goto fun _ => .rn0)
            (TM2.Stmt.goto fun _ => .df4))))
  | .rn0 => drain .kbk .rn0 .rn1
  | .rn1 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.push .pbk (fun w => w.sym.getD .ssep) (TM2.Stmt.goto fun _ => .rn2))
  | .rn2 => scanStore .cand .cbk .rn2 .rn3
  | .rn3 => xfer .pbk .cand .rn3 .rn4 (fun w => { w with sym := none })
  | .rn4 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rn5)
  | .rn5 => xfer .cbk .cand .rn5 .rn6 (fun w => { w with sym := none })
  | .rn6 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rn7)
  | .rn7 => xfer .sbk .cand .rn7 .rn8 (fun w => { w with sym := none })
  | .rn8 => TM2.Stmt.push .cand (fun _ => .imark)
      (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .rn9))
  | .rn9 => xfer .npre .cand .rn9 .rn10 (fun w => { w with sym := none })
  | .rn10 => xfer .obk .str .rn10 .loop (fun w => { w with sym := none })
  | .it0 => scanStore .cand .sbk .it0 .it1
  | .it1 => scanStore .cand .cbk .it1 .it2
  | .it2 => TM2.Stmt.pop .cand (fun w v => { w with sym := v }) (TM2.Stmt.goto fun _ => .it3)
  | .it3 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym == some (.tok .u))
        (TM2.Stmt.goto fun _ => .it4)
        (TM2.Stmt.push .cand (fun w => w.sym.getD (.tok .s)) (TM2.Stmt.goto fun _ => .ith0)))
  | .it4 => TM2.Stmt.push .cand (fun _ => .xmark)
      (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .it5))
  | .it5 => xfer .cbk .cand .it5 .it6 (fun w => { w with sym := none })
  | .it6 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .it7)
  | .it7 => xfer .str .npre .it7 .it8 (fun w => { w with sym := none })
  | .it8 => xfer .npre .cand .it8 .it9 (fun w => { w with sym := none })
  | .it9 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .it10)
  | .it10 => xfer .sbk .cand .it10 .dv0 (fun w => { w with sym := none })
  | .ith0 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.pop .cand (fun w v => { w with sym := v })
        (TM2.Stmt.pop .cand (fun w v => { w with sym := v })
          (TM2.Stmt.branch (fun w => w.sym == some .vmark)
            (TM2.Stmt.goto fun _ => .qc0)
            (TM2.Stmt.branch (fun w => w.sym.isNone)
              (TM2.Stmt.push .cand (fun _ => .ssep)
                (TM2.Stmt.push .cand (fun _ => .tok .s)
                  (TM2.Stmt.push .cand (fun _ => .xmark)
                    (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .ith1)))))
              (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
                (TM2.Stmt.push .cand (fun _ => .ssep)
                  (TM2.Stmt.push .cand (fun _ => .tok .s)
                    (TM2.Stmt.push .cand (fun _ => .xmark)
                      (TM2.Stmt.push .cand (fun _ => .ssep)
                        (TM2.Stmt.goto fun _ => .ith1))))))))))
  | .ith1 => xfer .cbk .cand .ith1 .ith2 (fun w => { w with sym := none })
  | .ith2 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .ith3)
  | .ith3 => xfer .sbk .cand .ith3 .ith4 (fun w => { w with sym := none })
  | .ith4 => TM2.Stmt.halt
  | .fg0 => tally .cand .sbk .key .fg0 .fg1
  | .fg1 => scanStore .cand .obk .fg1 .fg2
  | .fg2 => scanStore .cand .cbk .fg2 .fg3
  | .fg3 => tally .cand .pbk .out .fg3 .fg4
  | .fg4 => TM2.Stmt.push .str (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .fg5)
  | .fg5 => tick .key .fg6 .fg8
  | .fg6 => dbl .str .npre .fg6 .fg7
  | .fg7 => xfer .npre .str .fg7 .fg5 (fun w => { w with sym := none })
  | .fg8 => tick .out .fg9 .fg11
  | .fg9 => xfer2 .str .npre .kbk .fg9 .fg10 (fun w => { w with sym := none })
  | .fg10 => xfer .npre .str .fg10 .fg8 (fun w => { w with sym := none })
  | .fg11 => drain .str .fg11 .fg12
  | .fg12 => tally .sbk .npre .key .fg12 .fg13
  | .fg13 => xfer .npre .sbk .fg13 .fg14 (fun w => { w with sym := none })
  | .fg14 => tick .key .fg15 .fg17
  | .fg15 => xfer2 .kbk .npre .str .fg15 .fg16 (fun w => { w with sym := none })
  | .fg16 => xfer .npre .kbk .fg16 .fg14 (fun w => { w with sym := none })
  | .fg17 => drain .kbk .fg17 .fg18
  | .fg18 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym == some .vmark)
        (TM2.Stmt.push .npre (fun _ => .vmark)
          (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .fg19)))
        (TM2.Stmt.branch (fun w => w.sym.isNone)
          (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .fg19))
          (TM2.Stmt.push .cand (fun w => w.sym.getD .ssep)
            (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .fg19)))))
  | .fg19 => xfer .pbk .cand .fg19 .fg20 (fun w => { w with sym := none })
  | .fg20 => TM2.Stmt.pop .npre (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.push .cand (fun _ => .ssep)
          (TM2.Stmt.push .cand (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .fg21)))
        (TM2.Stmt.push .cand (fun w => w.sym.getD .vmark)
          (TM2.Stmt.push .cand (fun _ => .ssep)
            (TM2.Stmt.push .cand (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .fg21)))))
  | .fg21 => xfer .str .cand .fg21 .fg22 (fun w => { w with sym := none })
  | .fg22 => TM2.Stmt.push .cand (fun _ => .xmark)
      (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .fg23))
  | .fg23 => xfer .cbk .cand .fg23 .fg24 (fun w => { w with sym := none })
  | .fg24 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .fg25)
  | .fg25 => xfer .obk .str .fg25 .fg26 (fun w => { w with sym := none })
  | .fg26 => xfer .sbk .cand .fg26 .it0 (fun w => { w with sym := none })
  | .ay0 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .ay3)
        (TM2.Stmt.branch (fun w => w.sym == some .ssep)
          (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .ay3))
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.branch (fun w => w.eq)
              (TM2.Stmt.goto fun _ => .ay2)
              (TM2.Stmt.goto fun _ => .ay1))
            (TM2.Stmt.branch (fun w => w.sym == some (.tok .s))
              (TM2.Stmt.pop .out (fun w v => { w with sym := v })
                (TM2.Stmt.push .obk (fun w => w.sym.getD .sep)
                  (TM2.Stmt.branch (fun w => w.sym == some (.tok .s))
                    (TM2.Stmt.goto fun _ => .ay0)
                    (TM2.Stmt.load (fun w => { w with eq := false })
                      (TM2.Stmt.goto fun _ => .ay0)))))
              (TM2.Stmt.pop .out (fun w v => { w with sym := v })
                (TM2.Stmt.push .obk (fun w => w.sym.getD .sep)
                  (TM2.Stmt.goto fun _ => .ay0)))))))
  | .ay1 => xfer .obk .out .ay1 .ay0 (fun w => { w with sym := none, eq := true })
  | .ay2 => TM2.Stmt.push .key (fun _ => .tok .s) (TM2.Stmt.goto fun _ => .ay4)
  | .ay3 => TM2.Stmt.push .key (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .ay4)
  | .ay4 => drain .out .ay4 .ay5
  | .ay5 => drain .obk .ay5 .ay6
  | .ay6 => scanStore .cand .obk .ay6 .ay7
  | .ay7 => drain .obk .ay7 .ay8
  | .ay8 => TM2.Stmt.halt
  | .kz0 => drain .obk .kz0 .kz1
  | .kz1 => scanStore .cand .npre .kz1 .kz2
  | .kz2 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .kz3)
  | .kz3 => xfer2 .sbk .cand .kbk .kz3 .kz4 (fun w => { w with sym := none })
  | .kz4 => xfer .str .pbk .kz4 .kz5 (fun w => { w with sym := none })
  | .kz5 => xfer .pbk .cand .kz5 .kz6 (fun w => { w with sym := none })
  | .kz6 => TM2.Stmt.push .cand (fun _ => .zmark)
      (TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .kz7))
  | .kz7 => xfer .kbk .sbk .kz7 .kz8 (fun w => { w with sym := none })
  | .kz8 => xfer .sbk .cand .kz8 .kz9 (fun w => { w with sym := none })
  | .kz9 => xfer .npre .str .kz9 .c0 (fun w => { w with sym := none })
  | .kg0 => drain .str .kg0 .kg1
  | .kg1 => xfer .out .npre .kg1 .kg2 (fun w => { w with sym := none })
  | .kg2 => TM2.Stmt.pop .npre (fun w v => { w with sym := v }) (TM2.Stmt.goto fun _ => .kg3)
  | .kg3 => xfer .npre .key .kg3 .kg4 (fun w => { w with sym := none })
  | .kg4 => TM2.Stmt.pop .key (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .kg7)
        (TM2.Stmt.branch (fun w => w.sym == some (.tok .s))
          (TM2.Stmt.goto fun _ => .kg5)
          (TM2.Stmt.goto fun _ => .kg6)))
  | .kg5 => scanStore .cand .out .kg5 .kg4
  | .kg6 => scanStore .cand .pbk .kg6 .kg4
  | .kg7 => drain .pbk .kg7 .kg8
  | .kg8 => scanStore .cand .sbk .kg8 .kg9
  | .kg9 => scanStore .cand .npre .kg9 .kg10
  | .kg10 => xfer .npre .str .kg10 .kg11 (fun w => { w with sym := none })
  | .kg11 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .kg12)
  | .kg12 => xfer .out .cand .kg12 .kg13 (fun w => { w with sym := none })
  | .kg13 => TM2.Stmt.push .cand (fun _ => .ymark) (TM2.Stmt.goto fun _ => .kg14)
  | .kg14 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .kg15)
  | .kg15 => xfer .sbk .cand .kg15 .c0 (fun w => { w with sym := none })
  | .qc0 => drain .cbk .qc0 .qc1
  | .qc1 => scanStore .cand .cbk .qc1 .qc2
  | .qc2 => drain .cbk .qc2 .qc3
  | .qc3 => TM2.Stmt.push .cand (fun _ => .esep) (TM2.Stmt.goto fun _ => .qc4)
  | .qc4 => xfer .str .npre .qc4 .qc5 (fun w => { w with sym := none })
  | .qc5 => xfer .npre .cand .qc5 .qc6 (fun w => { w with sym := none })
  | .qc6 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .qc7)
  | .qc7 => xfer2 .sbk .cand .kbk .qc7 .qc8 (fun w => { w with sym := none })
  | .qc8 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .qc9)
  | .qc9 => xfer .kbk .sbk .qc9 .qc10 (fun w => { w with sym := none })
  | .qc10 => xfer .sbk .cand .qc10 .k0 (fun w => { w with sym := none })
  | .dr0 => scanStore .cand .sbk .dr0 .dr1
  | .dr1 => scanStore .cand .obk .dr1 .dr2
  | .dr2 => dropNum .cand .dr2 .dr3
  | .dr3 => dropNum .cand .dr3 .dr4
  | .dr4 => dropNum .cand .dr4 .dv2
  | .dv2 => scanUntil .pmark .cand .cbk .dv2 .dv3
  | .dv3 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.goto fun _ => .dv4)
  | .dv4 => TM2.Stmt.pop .cand (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .df0)
        (TM2.Stmt.branch (fun w => w.sym == some (.tok .u))
          (TM2.Stmt.goto fun _ => .dv5)
          (TM2.Stmt.push .cand (fun w => w.sym.getD (.tok .s))
            (TM2.Stmt.goto fun _ => .df0))))
  | .dv5 => moveNum .cand .kbk .dv5 .dv6
  | .dv6 => xfer .str .npre .dv6 .dv7 (fun w => { w with sym := none })
  | .dv7 => xfer .npre .cand .dv7 .dv8 (fun w => { w with sym := none })
  | .dv8 => xfer .kbk .cand .dv8 .dv9 (fun w => { w with sym := none })
  | .dv9 => TM2.Stmt.push .cand (fun _ => .pmark) (TM2.Stmt.goto fun _ => .dv10)
  | .dv10 => xfer .cbk .cand .dv10 .dv11 (fun w => { w with sym := none })
  | .dv11 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .dv12)
  | .dv12 => xfer .obk .cand .dv12 .dv13 (fun w => { w with sym := none })
  | .dv13 => TM2.Stmt.push .cand (fun _ => .ssep)
      (TM2.Stmt.push .str (fun _ => .sep) (TM2.Stmt.goto fun _ => .dv14))
  | .dv14 => TM2.Stmt.pop .sbk (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => .lp0)
        (TM2.Stmt.push .cand (fun w => w.sym.getD .sep)
          (TM2.Stmt.branch (fun w => w.sym == some .sep)
            (TM2.Stmt.push .str (fun _ => .tok .u) (TM2.Stmt.goto fun _ => .dv14))
            (TM2.Stmt.goto fun _ => .dv14))))
  | .df0 => moveNum .cand .kbk .df0 .df1
  | .df1 => xfer .str .npre .df1 .df2 (fun w => { w with sym := none })
  | .df2 => xfer .npre .cand .df2 .df3 (fun w => { w with sym := none })
  | .df3 => scanStore .cand .npre .df3 .dfm
  | .df4 => xfer .npre .str .df4 .df5 (fun w => { w with sym := none })
  | .df5 => xfer .kbk .cand .df5 .df6 (fun w => { w with sym := none })
  | .df6 => xfer .cbk .cand .df6 .df7 (fun w => { w with sym := none })
  | .df7 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .df8)
  | .df8 => xfer .obk .cand .df8 .df9 (fun w => { w with sym := none })
  | .df9 => TM2.Stmt.push .cand (fun _ => .ssep) (TM2.Stmt.goto fun _ => .df10)
  | .df10 => xfer .sbk .cand .df10 .df11 (fun w => { w with sym := none })
  | .df11 => TM2.Stmt.halt

/-- **The store machine, bundled.** The key stack is the input and the store is the output:
the operations are run from an explicit configuration, and what they leave on `str` is the
table the next operation reads. -/
def wStore : FinTM2 where
  K := WStk
  k₀ := .key
  k₁ := .str
  Γ := wAlph
  Λ := WLbl
  main := .cmp
  σ := WSt
  initialState := ⟨none, true, false⟩
  m := wProgram

/-! ## Configurations -/

/-- All ten stacks, named. -/
def wska (key kbk str sbk cand cbk out obk npre pbk : List WSym) : WStk → List WSym
  | .key => key
  | .kbk => kbk
  | .str => str
  | .sbk => sbk
  | .cand => cand
  | .cbk => cbk
  | .out => out
  | .obk => obk
  | .npre => npre
  | .pbk => pbk

/-- The six stacks the lookup and the append use, with the generation scan's four empty. -/
def wsk (key kbk str sbk cand cbk : List WSym) : WStk → List WSym :=
  wska key kbk str sbk cand cbk [] [] [] []

/-- A running configuration. -/
def wcfg (l : WLbl) (w : WSt) (s : WStk → List WSym) : TM2.Cfg wAlph WLbl WSt where
  l := some l
  var := w
  stk := s

/-- A halted configuration. -/
def whlt (w : WSt) (s : WStk → List WSym) : TM2.Cfg wAlph WLbl WSt where
  l := none
  var := w
  stk := s

/-- The state a scan starts in: nothing in hand, this record still agreeing, nothing found. -/
def wStart : WSt := ⟨none, true, false⟩

/-- The generation scan's entry: the head to match on `key`, the frozen table on `str`, the new
head on `npre` **reversed**, and everything else empty. -/
def genStart (k p : List WSym) (str cand : List WSym) : WStk → List WSym :=
  wska k [] str [] cand [] [] [] p.reverse []

/-! ## What the operations compute

The store denotes a list of records, and the operations are `List.contains` and `List.insert`
on it. `Thms.find_syms` and `Thms.insert_syms` are those statements about the machine. -/

/-- The records a store holds, as the machine's scan sees them. -/
def storeRecs (rs : List (List Tok)) : List (List Tok) := rs

/-- Append-if-absent, on records. -/
def insertRec (r : List Tok) (rs : List (List Tok)) : List (List Tok) :=
  if r ∈ rs then rs else r :: rs

/-- Append-if-absent, on **edges** — the operation the saturation round performs, one candidate
at a time. -/
def insertEdge (e : Edge (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  if e ∈ es then es else e :: es

/-- The store of an edge list: one record per edge, in the encoding the checker already
uses. -/
def edgeStore (es : List (Edge (Nat ⊕ Nat) Nat)) : List WSym :=
  storeSyms (es.map encEdge)

/-- The key of an edge. -/
def edgeKey (e : Edge (Nat ⊕ Nat) Nat) : List WSym := keySyms (encEdge e)

/-- Inserting a whole candidate list of **records**, one at a time — the machine's candidate
loop, as a function of lists. -/
def insertAllRec (cs : List (List Tok)) (rs : List (List Tok)) : List (List Tok) :=
  cs.foldl (fun acc c => insertRec c acc) rs

/-- Inserting a whole candidate list, one at a time, newest first — the machine's candidate
loop, as a function of lists. -/
def insertAll (cs : List (Edge (Nat ⊕ Nat) Nat)) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  cs.foldl (fun acc c => insertEdge c acc) es

/-! ## What the generation scan computes

Reading a frozen table and emitting one record per match, with the match's head replaced: on
edge records that is `Obligation.edgesFrom` followed by a rehead, which is `satCandidates` for a
rule with one target and a one-letter replacement word (`Thms.genEdges_satCandidates`). -/

/-- The records of a table whose head is `k`, each given the head `p` instead — newest first,
which is the order a stack produces. -/
def genRecs (k p : List Tok) (rs : List (List Tok)) : List (List Tok) :=
  (rs.filter fun r => k.isPrefixOf r).map fun r => p ++ r.drop k.length

/-- The head of an edge record: its source and its letter, which is what a generation step
matches on. -/
def edgeHead (q : Nat ⊕ Nat) (γ : Nat) : List Tok := encState q ++ encNat γ

/-- The generated candidates, as edges: every stored edge out of `q` reading `γ`, with the
source and letter a rule's conclusion gives it. -/
def genEdges (q : Nat ⊕ Nat) (γ : Nat) (src pop : Nat) (es : List (Edge (Nat ⊕ Nat) Nat)) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  (es.filter fun e => e.source == q && e.letter == γ).map
    fun e => ⟨Sum.inl src, pop, e.targets⟩

/-! ## Masks: canonical obligation sets as fixed-width records

A canonical obligation set is `states.filter (· ∈ T)` — it keeps the declared states that occur
in `T`, duplicate declarations included. So it is determined by **one bit per declaration**, and
the union of two canonical sets is the **bitwise or** of their masks. That is the representation
the join runs on: a mask is a record of `states.length` tokens, the union is one lockstep pass,
canonicalization is free, and `insert`'s record equality is mask equality — so the accumulator
is deduplicated by the operation that is already proved.

`Thms.orMask_maskFor` and `Thms.maskOf_maskFor` are the bridge back to
`Obligation.joinStep`. -/

/-- The mask of a set, against a declaration list: one bit per declaration. -/
def maskFor (states : List (Nat ⊕ Nat)) (T : List (Nat ⊕ Nat)) : List Bool :=
  states.map fun q => decide (q ∈ T)

/-- The set a mask denotes: the declarations whose bit is set. -/
def maskOf : List (Nat ⊕ Nat) → List Bool → List (Nat ⊕ Nat)
  | [], _ => []
  | _ :: _, [] => []
  | q :: qs, b :: bs => if b then q :: maskOf qs bs else maskOf qs bs

/-- The bitwise or of two masks: the union of the sets they denote. -/
def orMask : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => (a || b) :: orMask as bs

/-- A mask as a record: one token per bit. -/
def maskToks (m : List Bool) : List Tok := m.map fun b => if b then Tok.s else Tok.u

/-- A record read back as a mask. -/
def toMask (r : List Tok) : List Bool := r.map fun t => t == Tok.s

/-- One bit, as a symbol: a set bit is the token `s`, a clear bit `u`. -/
def bitSym (b : Bool) : WSym := WSym.tok (if b then Tok.s else Tok.u)

/-- A mask's symbols, as the join reads and writes them. -/
def maskSyms (m : List Bool) : List WSym := (maskToks m).map WSym.tok

/-- **A framed sequence of option stores**: each store's records, then a store separator. An
empty store is one separator — which is how "no choices" is told from "one choice, the empty
obligation set". The sequence rides on the **candidate stack**, below the separator the
candidate loop stops at, so every operation that frames that stack frames the sequence. -/
def seqSyms (stores : List (List (List Tok))) : List WSym :=
  stores.flatMap fun st => storeSyms st ++ [WSym.ssep]

/-- Where the candidate loop stops: at the end of the stack, or at a store separator — which it
consumes, leaving the rest of the sequence. -/
inductive StopMark : List WSym → List WSym → Prop
  /-- Nothing below the candidates. -/
  | nil : StopMark [] []
  /-- A sequence below them. -/
  | mark (rest : List WSym) : StopMark (WSym.ssep :: rest) rest

/-- Where the fold stops: at the end of the stack, or at the **sequence** marker — which it
consumes, leaving everything below it untouched. That is how a frozen layer survives a fold
that reads a selection out of it. -/
inductive SeqEnd : List WSym → List WSym → Prop
  /-- Nothing below the sequence. -/
  | nil : SeqEnd [] []
  /-- A frozen layer, say, below it. -/
  | mark (rest : List WSym) : SeqEnd (WSym.esep :: rest) rest

/-! ## A frozen keyed layer, and the gather

A suffix layer assigns each **declared state** its canonical obligation sets. Serialized, that
is one option store per declaration, in declaration order — the same framing the fold consumes,
so a gathered selection is a fragment of the layer and nothing is re-encoded.

The key is a **position**: the `i`-th store is the `i`-th declaration's. Equality is therefore
positional, which is what makes duplicate declarations harmless — a table's entry is a function
of its key, so two positions declaring the same state hold the same store
(`Thms.layerStores_dup`). Off the declared domain there is no position at all, and
`Obligation.tableLookup` answers `[]` there: no choices, which is exactly what an **empty
store** means in the sequence. A present state with no alternatives is that same empty store;
one *choice* that happens to be the empty obligation set is a store with one **all-clear mask**
record, which is a different serialization (`Thms.layerSyms_empty_ne_zero`). -/

/-- **A frozen layer**: one option store per declared state, in declaration order. -/
def layerSyms (stores : List (List (List Bool))) : List WSym :=
  seqSyms (stores.map fun ms => ms.map maskToks)

/-- The positional layer **of a table**: what each declared state leads to, as masks. -/
def layerStores (states : List (Nat ⊕ Nat)) (tab : Obligation.Table (Nat ⊕ Nat)) :
    List (List (List Bool)) :=
  states.map fun q => (Obligation.tableLookup tab q).map (maskFor states)

/-- **What a gather selects**: the stores whose declaration the obligation mask sets, in
declaration order. -/
def selectStores : List Bool → List (List (List Bool)) → List (List (List Bool))
  | [], _ => []
  | _, [] => []
  | b :: bs, s :: ss => if b then s :: selectStores bs ss else selectStores bs ss

/-- Append-if-absent on masks: what the candidate loop does to the store, read back. -/
def insertMask (m : List Bool) (ms : List (List Bool)) : List (List Bool) :=
  if m ∈ ms then ms else m :: ms

/-- And over a whole list of them. -/
def insertAllMask (cs ms : List (List Bool)) : List (List Bool) :=
  cs.foldl (fun acc c => insertMask c acc) ms

/-- **What the binary join enumerates**: every pair of alternatives, or-ed. One record per pair
— and the candidate loop then deduplicates them into the accumulator, which is what keeps a
fold's accumulators inside `2 ^ states.length` (`Thms.join_length_le_two_pow`). -/
def joinPairs (as bs : List (List Bool)) : List (List Bool) :=
  as.flatMap fun a => bs.map fun b => orMask a b

/-- **The fold, on masks**: one deduplicated binary join per option store, each reading the
accumulator the last one left. This is `Obligation.joinAll`'s shape, and
`Thms.joinAll_machine` is the machine running it. -/
def foldMasks : List (List (List Bool)) → List (List Bool) → List (List Bool)
  | [], accM => accM
  | optM :: rest, accM => foldMasks rest (insertAllMask (joinPairs accM optM).reverse [])

/-! ## A state's outgoing edges, pre-indexed

The gather's index for one declared state is **one fixed-width mask per outgoing edge**, in the
order `Obligation.edgesFrom` gives them. That is a named interface, not a precomputed join: each
mask is the edge's own canonical target set, and the machine still has to look every target up
in the layer, join the alternatives and deduplicate them.

How it will be built at runtime, from the frozen saturation edge table: the generation scan of
[the round](Defs.lean) already finds exactly the records whose head is a given source and
letter — `Thms.edgeHead_prefix` is `Obligation.edgesFrom` — and copies each match's **tail**,
which is the edge's obligation list. Turning such a tail into a fixed-width mask is one pass per
declaration over that tail, with the lookup the store already decides; that pass is **not built
here**, and until it is, the masks are supplied. -/

/-- **The pre-indexed edge masks of a declared state**: the canonical target set of each edge
out of `q` reading `γ`, as a mask. -/
def edgeMasks (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat)
    (γ : Nat) : List (List Bool) :=
  (Obligation.edgesFrom A q γ).map fun e => maskFor states e.targets

/-- **A framed sequence of per-declaration mask stores**: each declaration's edge masks, then
the store mark, then the **driver's mark** — which is what hands control back to the driver when
the per-state loop has read that declaration's last mask. One slot per declaration, in
declaration order, and a declaration with no outgoing edge is one empty slot. -/
def maskSeqSyms (stores : List (List (List Bool))) : List WSym :=
  stores.flatMap fun ms => storeSyms (ms.map maskToks) ++ [WSym.ssep, WSym.dmark]

/-- **A layer denotes an entry assignment**, position by position: the `i`-th declaration's
store holds exactly the alternatives that declaration leads to — in **any order**, with any
duplicates in the declaration list. This is the *input* invariant of a layer run, and
`Thms.layer_machine` establishes it for the output, so a layer differing from
`Obligation.layer` in order can be fed straight back in without sorting or re-encoding. -/
def LayerDen (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool)))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) : Prop :=
  List.Forall₂ (fun q ms => ∀ T, T ∈ ent q ↔ ∃ b ∈ ms, T = maskOf states b) states stores

/-- What a frozen layer's stores must look like: canonical masks, boundedly many. -/
def LayerOK (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))) (NB : Nat) : Prop :=
  ∀ ms ∈ stores, (∀ b ∈ ms, ∃ T, b = maskFor states T) ∧ ms.length ≤ NB

/-- **What the per-state loop computes**, on masks: one gather-and-fold per edge mask, each
deduplicated into the accumulator. The accumulator is the *candidates* and the fold's output the
*store*, which is the order the machine finds them in; membership is symmetric, so the entry is
the union either way. -/
def entryMasks (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))) :
    List (List Bool) → List (List Bool) → List (List Bool)
  | [], acc => acc
  | m :: ms, acc =>
      entryMasks states stores ms
        (insertAllMask acc (foldMasks (selectStores m stores) [maskFor states []]))

/-- **What the layer driver computes**, on masks: one entry per declaration, in declaration
order, each the per-state loop's own result. `Thms.layer_machine` is the machine running it. -/
def layerMasks (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (stores : List (List (List Bool))) : List (List (List Bool)) :=
  states.map fun q => entryMasks states stores (edgeMasks states A q γ) []

/-! ## From encoded edges to masks

A canonical obligation set is a mask over the declaration list, and the declarations and an
edge's targets both arrive **encoded**: `Encode.encState` tags a control location `l` and an
auxiliary state `r`, so equal indexes with different tags are different records. The converter
below turns an edge record's obligation tail into exactly that mask, with the lookup the store
already decides answering one declaration at a time. No mask is supplied. -/

/-- A list of states, as the **store of records** a lookup reads: one record per state, in
order. -/
def stateStore (xs : List (Nat ⊕ Nat)) : List WSym := storeSyms (xs.map encState)

/-- What the splitting pass writes: every token, with a record separator after each `s` — the
token that ends a unary number, and so each encoded state. -/
def splitToks : List Tok → List WSym
  | [] => []
  | t :: ts =>
      (if t = Tok.s then [WSym.tok t, WSym.sep] else [WSym.tok t]) ++ splitToks ts

/-- An edge record's **obligation tail**, as symbols: the unary count and then the targets'
encodings, each self-delimiting. This is exactly what `Encode.encEdge` puts after the head the
generation scan matches. -/
def tailSyms (targets : List (Nat ⊕ Nat)) : List WSym :=
  (encListWith encState targets).map WSym.tok

/-! ## The bounds

Every bound is a polynomial in the **storage the operation is handed**: the store's symbol
count, the key's, and the number of records. Nothing here is uniform in the input length,
because the store is not: that is what makes the resource argument honest. -/

/-- One record, compared against the key: the lockstep, the rest of the record, and the key put
back. -/
def recCost (nr nk : Nat) : Nat := 3 * nr + 3 * nk + 5

/-- **A lookup**: one record each, then the key and the scanned store put back. -/
def findBound (S K N : Nat) : Nat := 4 * S + N * (3 * K + 5) + K + 4

/-- **An append-if-absent**: the lookup, the separator, and the key moved across twice. -/
def insertBound (S K N : Nat) : Nat := findBound S K N + (2 * K + 4)

/-- **One iteration of the candidate loop**: the key dropped, the next candidate moved onto it,
and the insert. -/
def stepBound (S W N : Nat) : Nat := insertBound S W N + (3 * W + 4)

/-- **The candidate loop**: one iteration per candidate, at the largest the store ever gets. -/
def unionBound (W N M : Nat) : Nat := M * stepBound ((N + M) * (W + 1)) W (N + M) + (W + 3)

/-- **One record of a generation scan**: the head matched or rejected, the record moved aside,
and — when it matched — its tail copied and the new head written. Linear in the record and the
two heads, with no product anywhere. -/
def genStep (W K P : Nat) : Nat := 3 * W + 3 * K + 3 * P + 8

/-- **A generation scan**: one step per record of the frozen table, then the head and the table
put back. The intermediate output is one record per match, each of length at most `W + P`, so
both the work and the output stay linear in the table the scan was handed. -/
def genBound (W K P N : Nat) : Nat := N * genStep W K P + (K + 1) + (N * (W + 1) + 1) + 3

/-- **The handover**: the generated records moved twice — so their symbols keep their order —
and the new head dropped. -/
def genMoveBound (W P N : Nat) : Nat := 2 * (N * (W + P + 1)) + P + 4

/-- **One machine round** for a rule the generation scan covers: generate from the frozen table,
hand the candidates over, and union them in. -/
def roundBound (W K P N : Nat) : Nat :=
  genBound W K P N + genMoveBound W P N + unionBound (W + P) N N

/-- **One pair of alternatives**: two transitions a bit, the record written, and the alternative
in hand put back. -/
def pairCost (W : Nat) : Nat := 4 * W + 5

/-- **One alternative against the whole second store**: a pair each, then the second store put
back and the alternative in hand dropped. -/
def innerCost (W NB : Nat) : Nat := NB * (pairCost W + (W + 1)) + (3 * W + 6)

/-- **The binary join**: one inner pass per alternative of the first store, each preceded by
reading that alternative, and the second store dropped at the end. -/
def joinBound (W NA NB : Nat) : Nat :=
  NA * (innerCost W NB + (2 * W + 4)) + (NB * (W + 1) + 2)

/-- **One fold step**: the join, then the candidate loop that deduplicates its `NA * NB`
records into the accumulator. The *accumulator* is what a fold carries, and canonicality caps
it at `2 ^ states.length` however many pairs were enumerated on the way. -/
def joinStepBound (W NA NB NACC : Nat) : Nat :=
  joinBound W NA NB + unionBound W NACC (NA * NB)

/-- **One iteration of the fold**: the loop head, the accumulator moved into the join's first
operand, the next option store into its second, and the binary step — at the largest the
accumulator can ever be, which canonicality caps at `2 ^ W`. -/
def foldStepBound (W NB : Nat) : Nat :=
  joinStepBound W (2 ^ W) NB 0 + 2 * (2 ^ W * (W + 1)) + 2 * (NB * (W + 1)) + 6

/-- **The whole fold**: one iteration per option store, and the loop head's last look. -/
def joinAllBound (W NB M : Nat) : Nat := M * foldStepBound W NB + 1

/-- **A gather**: one transition per mask bit, one per layer symbol moved aside — the selected
ones copied out in the same transition — one per symbol putting the layer back, one per gathered
symbol, and the accumulator's separator and the sequence marker. Linear in the serialized layer
and the mask's width. -/
def gatherBound (S W : Nat) : Nat := 3 * S + W + 5

/-- **A gather and the fold it feeds**, as one program: no option sequence is computed outside
the machine. -/
def gatherJoinBound (W NB M S : Nat) : Nat := gatherBound S W + joinAllBound W NB M

/-- **One iteration of the per-state loop**: the layer, the masks still to read and the
accumulator each moved off the frame and back — twice, once to make room for the gather and once
to make the accumulator the candidate list — one mask read, the gather and its fold, and the
candidate loop that deduplicates the fold's output into the accumulator. `SL` is the serialized
layer, `SM` the masks still to read, `SA` the accumulator. -/
def entryStepBound (W NB SL SM SA : Nat) : Nat :=
  gatherJoinBound W NB W SL + unionBound W (2 ^ W) (2 ^ W)
    + 4 * SL + 4 * SM + 4 * SA + 2 * (W + 1) + 24

/-- **One whole entry**: one iteration per outgoing edge, each charged at the largest the
accumulator can be — which canonicality caps at `2 ^ W` masks of `W + 1` symbols — and the
closing pass that finds the masks spent, reads the mark after them and puts the layer back. -/
def entryBound (W NB SL K : Nat) : Nat :=
  K * entryStepBound W NB SL (K * (W + 1)) (2 ^ W * (W + 1)) + (2 * SL + 8)

/-- **Splitting a tail**: the count prefix dropped, one transition per symbol of the targets'
encodings with their records' separators written, and the records laid down in order. `NT` is the
target count and `ST` the split store's symbol count. -/
def splitBound (NT ST : Nat) : Nat := NT + 2 * ST + 4

/-- **One declaration's bit**: the declaration read and put in hand, the two marks, the lookup —
charged at the store's largest, since an absent declaration is appended and taken back off — the
key drained, the marks read back, the bit written and the append undone. -/
def bitBound (ST KQ NT : Nat) : Nat :=
  insertBound (ST + KQ + 1) KQ (NT + 1) + 4 * KQ + 10

/-- **A whole mask**: one bit per declaration, then the mask's record laid down. -/
def maskBound (W ST KQ NT : Nat) : Nat := W * bitBound ST KQ NT + (W + 4)

/-- **A tail converted to a mask**: the split, then the mask. Polynomial in the encoded sizes:
the target count, the tail's length, the longest declaration encoding and the declaration
count. -/
def tailMaskBound (W NT ST KQ : Nat) : Nat := splitBound NT ST + maskBound W ST KQ NT

/-- **One tail converted and filed**: the declaration records duplicated and put back, the tail
read off the frame, the conversion itself, the splitter's store dropped and the mask filed in the
slot. `SM` is the serialized declaration records, `ST` one tail's record, `SS` the splitter's
store and `W` the declaration count. -/
def slotStepBound (W NT ST SM SS KQ : Nat) : Nat :=
  tailMaskBound W NT SS KQ + 3 * SM + 2 * ST + 2 * (W + 2) + SS + 14

/-- **One declaration's whole slot**: the generation scan over the frozen table — which charges
the records it passes over as well as the ones it matches — the frame laid down, one conversion
per matching tail, and the slot made the store. `WG` bounds a stored record, `N` is the table's
record count, `SL` the table's symbols, `STL` the matched tails' symbols, `M` their count and
`K` the head's length. -/
def slotBound (W NT ST SM SS KQ WG N SL STL M K : Nat) : Nat :=
  genBound WG K 0 N + 1 + (K + 2 * SM + 2 * SL + 2 * STL + 10)
    + M * slotStepBound W NT ST SM SS KQ + (3 * SM + 2 * (M * (W + 2)) + 9)

/-- **One declaration of the mask sequence**: the frame dismantled a part at a time, the slot
just built filed into the sequence being accumulated, the next head assembled from that
declaration's record and a copy of the letter, and that declaration's whole slot run — charged at
the largest head and the most matching tails any declaration has. `LT` is the encoded letter and
`SLM` one slot's symbols. -/
def seqStepBound (W NT ST SM SS KQ WG N SL STL M LT SLM : Nat) : Nat :=
  slotBound W NT ST SM SS KQ WG N SL STL M WG
    + (4 * SM + 2 * SL + 3 * LT + 2 * KQ + SLM + 19)

/-- **The sequence finished**: the look that finds no declaration left, the letter dropped, the
last slot filed, the whole sequence laid down on the store stack in declaration order, and the
look that asks what the frame wants done with it. `SQ` is the sequence's symbols. -/
def seqFinishBound (SM SL LT SLM SQ : Nat) : Nat := SM + SL + 2 * LT + SQ + SLM + 10

/-- **The sequence kept**: nothing follows it in the frame, so the frozen table and the
declaration records are handed back and the machine halts. -/
def seqHaltBound (SM SL : Nat) : Nat := SM + SL + 5

/-- **The sequence handed on**: the frozen previous layer taken off the frame, the table and the
declaration records put below the two sequence marks, the sequence moved across in **two**
passes — which is what preserves its order — and the previous layer laid on top, where the layer
run starts. `SP` is the previous layer's symbols. -/
def seqHandoffBound (SM SL SP SQ : Nat) : Nat := 2 * SP + 2 * SQ + SL + SM + 11

/-- **A whole one-letter mask sequence**: one slot per declaration, then the finish. Polynomial
in the serialized inputs — the declaration records, the frozen table, the letter and the widest
slot — with no enumeration of anything the machine was not handed. -/
def seqBound (W NT ST SM SS KQ WG N SL STL M LT SLM SQ : Nat) : Nat :=
  W * seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM + seqFinishBound SM SL LT SLM SQ
    + seqHaltBound SM SL

/-- **One declaration of a layer**: the look that finds another declaration, the layer put back
on top, that declaration's whole entry, and the driver's own pass — the masks still to read
moved aside and back, and the finished entry emitted into the layer being built. `SQ` is the
serialized mask sequence still to read. -/
def layerStepBound (W NB SL SQ K : Nat) : Nat :=
  entryBound W NB SL K + 2 * SQ + 2 ^ W * (W + 1) + SL + 9

/-- **A whole one-letter layer**: one declaration at a time, then the pass that turns the layer
being built into the store and puts the frozen layer back. `N` is the declaration count. -/
def layerBound (W NB SL SQ K N : Nat) : Nat :=
  N * layerStepBound W NB SL SQ K + (N * (2 ^ W * (W + 1) + 1) + 2 * SL + 7)

/-- **The framed replacement word**: one record per letter, each the letter's unary encoding,
the whole store terminated by the store mark. The word is framed **last letter first**, which is
the order the dynamic program reads it. -/
def letterStore (cs : List Nat) : List WSym := storeSyms (cs.map encNat)

/-- **A whole letter, end to end**: the mask sequence produced from the frozen edge store and the
declaration records, handed across to the layer run in the same machine, and that layer run. The
only exponential is the one the canonical store cap already carries, in `layerBound`; everything
the producer and the handoff cost is polynomial in the serialized inputs. -/
def letterBound (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K : Nat) : Nat :=
  W * seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM + seqFinishBound SM SL LT SLM SQ
    + seqHandoffBound SM SL SP SQ + layerBound W NB SP SQ K W

/-- **The base layer**: reading nothing, a declared state leads to itself — as a mask, the
positions holding that **same tagged state**, which is every repeated declaration of it. -/
def baseStores (states : List (Nat ⊕ Nat)) : List (List (List Bool)) :=
  states.map fun q => [maskFor states [q]]

/-- **The canonically encoded replacement word**, as `Encode` writes it, in tokens: a unary count
and then one self-delimiting unary letter after another. This is the input the word startup takes;
`letterStore` is what it turns that into. -/
def wordSyms (word : List Nat) : List WSym := (encListWith encNat word).map WSym.tok

/-- **One target's gather and join**: the location turned into the one-element obligation set the
writer reads, the mask written, made the gather's key, and the suffix table put back where the
gather reads it — then the gather and its fold. `SPT` is the suffix table's symbols and `LOC` the
location's tokens. -/
def targetJoinBound (W SM KQ NB SPT LOC : Nat) : Nat :=
  tailMaskBound W 1 (KQ + 2) KQ + gatherJoinBound W NB W SPT
    + (2 * SM + 2 * SPT + 2 * LOC + 2 * W + KQ + 18)

/-- **The route from the word driver's finish into the target step**: the rule's head moved
aside number by number so this target's location is reached, then the frame rebuilt from the
bottom — the head and the frozen table kept, the declaration records duplicated and the carried
accumulator laid where the gather's own pass finds it. `HD` is the head's tokens above the
location, `LOC` the location's, `SA` the carried accumulator's and `SM`, `SL` the declaration
records' and the table's. -/
def targetRouteBound (SM SL HD LOC SA : Nat) : Nat :=
  2 * HD + 2 * LOC + 2 * SA + 3 * SM + SL + 17

/-- **One target's gather and join from a carried accumulator**: the same step, with the writer's
return setting the carry flag and the accumulator lifted off the frame into the fold's input. -/
def targetJoinAccBound (W SM KQ NB SPT LOC SA : Nat) : Nat :=
  targetJoinBound W SM KQ NB SPT LOC + (2 * SA + 3)

/-- **The head of a rule record**, in tokens: the source, the popped symbol, the target count and
the first target's location — kept whole, so a continuation can read the rule it came from. -/
def ruleHeadSyms (source pop ntg loc : Nat) : List WSym :=
  (encNat source ++ encNat pop ++ encNat ntg ++ encNat loc).map WSym.tok

/-- **Slicing one target's replacement word out of a rule record**: the frame dug down to the
record, the four head numbers moved aside, the word's count taken as a counter and one letter
moved per unit of it, then the head put back below the word, the word framed as the word startup
reads it, and the frame rebuilt. `HD` is the head's tokens, `N` the word's letter count and `LS`
its letters' tokens. -/
def ruleSliceBound (SM SL HD N LS : Nat) : Nat :=
  4 * SM + 2 * SL + 2 * HD + 2 * LS + 3 * N + 18

/-- **Turning the canonical word around**: the frame dug down to the word, the count prefix
skipped, one letter moved aside and written back per letter — `2 * LT + 3` transitions a letter,
the look that finds another included — the turned-around word laid back on the frame in two
order-preserving passes, and the frame rebuilt. `SW` is the turned-around word's symbols and `N`
the word's length. -/
def wordPrepBound (SM SL LT SW N : Nat) : Nat :=
  4 * SM + 2 * SL + N * (2 * LT + 3) + N + 2 * SW + 13

/-- **One declaration of the base layer**: the records duplicated and put back, the declaration
read and laid down as a one-element obligation set, the mask written by the same writer the edge
masks use, and that mask filed as a whole store of the layer. -/
def baseStepBound (W SM KQ : Nat) : Nat :=
  tailMaskBound W 1 (KQ + 1) KQ + 5 * SM + 3 * KQ + W + 18

/-- **The whole base layer**: one mask per declaration, then the records handed back and the
layer laid on the store stack in declaration order. Quadratic in the serialized declarations —
one lookup per declaration per declaration — and nothing else. -/
def baseBound (W SM KQ : Nat) : Nat :=
  W * (baseStepBound W SM KQ + (W + 2)) + (3 * SM + 6)

/-- **One letter of a word**: the frame rebuilt for the next letter run — the spent layer
discarded, the declaration records duplicated, the layer just computed moved into the frame in
two passes, the next letter taken off the word and the letters still to come put back — and then
that letter's whole run. `SP` bounds a serialized layer and `SW` the framed word. -/
def wordStepBound (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW : Nat) : Nat :=
  (3 * SM + 2 * SL + 2 * LT + 2 * SW + 3 * SP + 18)
    + letterBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K

/-- **The word is spent**: the spent layer discarded, the declaration records duplicated and the
table parked — the same look that takes a letter finds none — then the spare copy dropped and the
table and the records handed back. -/
def wordFinishBound (SM SL SP : Nat) : Nat := SP + 3 * SM + 2 * SL + 10

/-- **The word spent, up to the finish's dispatch**: the frame rebuilt one last time and the look
that finds no letter left. What follows is either the halt — the finish above — or the route into
the target step, when the frame carries the rule continuation's mark. -/
def wordPreBound (SM SL SP : Nat) : Nat := SP + SM + SL + 4

/-- **A whole replacement word**: one letter run per letter, then the finish. Polynomial in the
serialized inputs and the word's length, with the single exponential the canonical store cap
already carries inside `layerBound`. -/
def wordBound (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN : Nat) : Nat :=
  LEN * wordStepBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW
    + wordFinishBound SM SL SP

/-- **The slice, with the continuation asked for**: the same slice, plus the carried
accumulator moved off the store stack and into the frame below the continuation's mark — which is
where the route finds it, and why the accumulator never has to be carried on a stack the word
driver uses. `SA` is the accumulator's serialized symbols. -/
def ruleSliceAccBound (SM SL HD N LS SA : Nat) : Nat :=
  ruleSliceBound SM SL HD N LS + (2 * SA + 3)

/-- **One turn of the target loop's own frame work**: the declaration records and the frozen
table parked, the rule's source and popped symbol moved aside, one unit of the count taken, and
the frame rebuilt for the rule step — the records duplicated, one copy for the base builder and
one for the driver. `HD2` is the head above this target's location. -/
def targetLoopStepBound (SM SL HD2 : Nat) : Nat := 4 * SM + 2 * SL + 2 * HD2 + 12

/-- **The count spent**: the same dig, then the rule's head, the frozen table and the records
handed back, and the halt. -/
def targetLoopHaltBound (SM SL HD2 : Nat) : Nat := 2 * SM + 2 * SL + 2 * HD2 + 10

/-- **The count found spent**: the declaration records and the frozen table parked and the rule's
source and popped symbol moved aside — the dig the halt and the serializer share. -/
def targetLoopDigBound (SM SL HD2 : Nat) : Nat := SM + SL + HD2 + 3

/-- **One whole iteration of the target loop**: the loop's frame work, the slice with the
accumulator written into the frame, the word turned around, the base layer, the dynamic program up
to its finish's dispatch, the route, the target step with the carried accumulator, and the spent
suffix table dropped. -/
def targetIterBound (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN HD HD2 LOC LS
    SA : Nat) : Nat :=
  targetLoopStepBound SM SL HD2
    + (ruleSliceAccBound SM SL HD LEN LS SA
      + (wordPrepBound SM SL LT SW LEN
        + (baseBound W SM KQ
          + ((LEN * wordStepBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW
                + wordPreBound SM SL SP)
            + ((SM + 2)
              + (targetRouteBound SM SL HD2 LOC SA
                + (targetJoinAccBound W SM KQ NB SP LOC SA + (2 * SP + 2))))))))

/-- **The whole loop**: one iteration per target, then the count found spent. Polynomial in the
serialized record and the declarations, with the single exponential the canonical store cap
already carries. -/
def targetLoopBound (W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN HD HD2 LOC LS SA
    NTG : Nat) : Nat :=
  NTG * targetIterBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K SW LEN HD HD2 LOC LS SA
    + targetLoopHaltBound SM SL HD2

/-- **The candidate serializer's setup**, from the dig the loop's halt leaves: the rule's head put
back on the frame and kept, the frozen table and the declaration records put back, and the kept
head turned around twice so it reads in order — with the control tag above it, which is the prefix
every candidate record starts with. `PF` is that prefix. -/
def candSetupBound (SM SL PF : Nat) : Nat := SM + SL + 3 * PF + 5

/-- **One candidate record**: the mask taken off the store and laid out in declaration order, the
declarations walked against it — one transition a bit and one a declaration symbol, the selected
ones copied out and counted — and the record written: the prefix (once out, once kept), the target
count, the selected declarations and the separators. The selected declarations' tokens are charged at the whole declaration store, which bounds them. -/
def candStepBound (SM W PF : Nat) : Nat := 4 * SM + 4 * W + 2 * PF + 11

/-- **The masks spent**: the kept prefix dropped and the candidate records laid on the store
stack. `SC` is the candidate store's symbols. -/
def candFinishBound (PF SC : Nat) : Nat := PF + SC + 4

/-- **The whole serialization**: the setup, one record a mask, and the finish. `NB` bounds the
masks — the canonical cap does, at `2 ^ W`. -/
def candBound (SM SL W PF SC NB : Nat) : Nat :=
  candSetupBound SM SL PF + NB * candStepBound SM W PF + candFinishBound PF SC

/-- **The prefix every candidate record of one rule starts with**: the rule's source, tagged as a
control state, and the symbol it pops. The serializer keeps it and writes it once a mask. -/
def candPrefix (source pop : Nat) : List WSym :=
  (encState (Sum.inl source) ++ encNat pop).map WSym.tok

/-- **The candidate edges one rule's fold proposes**: one edge per mask of the fold's output, with
the rule's source tagged as a control state, the symbol it pops, and the declarations the mask
selects — in declaration order. -/
def candEdges (states : List (Nat ⊕ Nat)) (source pop : Nat) (ms : List (List Bool)) :
    List (Edge (Nat ⊕ Nat) Nat) :=
  ms.map fun m => ⟨Sum.inl source, pop, maskOf states m⟩

/-- **One turn of the rule-list driver**: the declaration records and the frozen table parked,
the rule just run dropped from the record store, the rules still to run moved aside and back, the
count read and put back, the records just written prepended to the accumulator, and the frame
rebuilt with the next rule's identity accumulator written as the records go back. `RS` is the
rules still to run, `CT` the count, `SC` the records just written and `HD` the spent rule's head.
-/
def ruleListStepBound (SM SL RS CT SC HD : Nat) : Nat :=
  2 * SM + 2 * SL + 2 * RS + 2 * CT + 2 * SC + HD + 17

/-- **The driver's entry**: the declaration records and the frozen table parked, the rules moved
aside **twice** — one copy to run, one written back below everything the driver touches, so the
rule list survives a round that consumes it — and the list's count taken off the head of the rule
store, kept with that copy and put back below the driver's own mark, where every turn reads it.
`CT` is the count — the number of rules. -/
def ruleListSetupBound (SM SL RS CT : Nat) : Nat := SM + SL + 2 * RS + 4 * CT + 16

/-- **The list spent**: the last records prepended and the whole accumulator moved aside, up to
the dispatch that decides whether a round follows. `AC` is the accumulator, `SC` the records last
written. -/
def ruleListDigBound (SC AC : Nat) : Nat := 2 * SC + AC + 5

/-- **And the driver's own halt**: the accumulator laid on the store stack and the frame handed
back. -/
def ruleListHaltBound (SM SL AC : Nat) : Nat := AC + SM + SL + 10

/-- **The list spent, end to end.** -/
def ruleListFinishBound (SM SL AC SC : Nat) : Nat :=
  ruleListDigBound SC AC + ruleListHaltBound SM SL AC

/-- **The whole rule list, to the dispatch**: one turn a rule — the driver's own frame work and
that rule's whole run, charged at `RB` — then the list found spent. -/
def ruleListLoopBound (SM SL RS CT SC HD AC RB K : Nat) : Nat :=
  K * (ruleListStepBound SM SL RS CT SC HD + RB) + ruleListDigBound SC AC

/-- **The whole rule list, halting.** -/
def ruleListBound (SM SL RS CT SC HD AC RB K : Nat) : Nat :=
  ruleListLoopBound SM SL RS CT SC HD AC RB K + ruleListHaltBound SM SL AC

/-- **The round's transfer**: the kept rule list turned around below the round's mark, the
declarations handed back, the candidate records laid above the union loop's stop mark **in order**,
and the frozen snapshot laid on the store stack as the round's mutable table. `CP` is the kept
list and `AC` the candidate store. -/
def roundTransferBound (SM SL AC CP : Nat) : Nat := 2 * CP + SM + SL + AC + 15

/-- **One whole saturation round**: the entry, the rule list, the transfer and the union. `W`
bounds an edge record, `NE` the snapshot's edges and `NC` the round's candidates. -/
def satRoundBound (SM SL RS CT SC HD AC RB K CP W NE NC : Nat) : Nat :=
  ruleListSetupBound SM SL RS CT + ruleListLoopBound SM SL RS CT SC HD AC RB K
    + roundTransferBound SM SL AC CP + unionBound W NE NC

/-- **The frame a round of the iteration starts from**: the declaration records, the table it
reads as its snapshot, the system's own canonically encoded counted rule list, the round's mark,
the carried count and the trailer. `CP` below is the rule list's length. -/
def iterEntry (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (tbl fuel trailer : List WSym) :
    List WSym :=
  stateStore states ++ WSym.ssep :: (tbl ++ WSym.ssep
    :: ((encListWith encRule sys.rules).map WSym.tok ++ WSym.ssep :: WSym.xmark
      :: (fuel ++ WSym.ssep :: trailer)))

/-- **And the frame between rounds**, with the table on the store stack instead of in it: what
the union loop's exit leaves and what the iteration's turn reads. -/
def iterFrame (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (fuel trailer : List WSym) :
    List WSym :=
  stateStore states ++ WSym.ssep :: ((encListWith encRule sys.rules).map WSym.tok
    ++ WSym.ssep :: WSym.xmark :: (fuel ++ WSym.ssep :: trailer))

/-- **The iteration's own dig**: the declarations and the rule list parked, the round's mark
dropped and one symbol of the carried count read. -/
def iterDigBound (SM CP : Nat) : Nat := SM + CP + 4

/-- **One more round**: the frame rebuilt with the round's table laid in it **in order**, where
the next round reads it as its snapshot. `TB` is the table's own store. -/
def iterStepBound (SM CP TB : Nat) : Nat := SM + CP + 2 * TB + 7

/-- **The count spent**: the frame handed back, the last round's table left on the store
stack. -/
def iterStopBound (SM CP : Nat) : Nat := SM + CP + 5

/-- **The bounded iteration**: one dig, one rebuild, one whole round and the union loop's own
dispatch per unit of the carried count, then the count found spent. `RD` is one round's charge,
uniform over the tables the rounds produce. -/
def satIterBound (SM CP TB RD K : Nat) : Nat :=
  K * (iterDigBound SM CP + iterStepBound SM CP TB + RD + 1)
    + (iterDigBound SM CP + iterStopBound SM CP)

/-- **What one rule's run is charged against**, stated once so that a whole list of rules can be
run under a single hypothesis: every cap the per-rule machinery needs, for every target of the
rule. This is exactly `ruleCandidates_machine`'s own hypothesis. -/
def ruleFits (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SW LEN LOC LS : Nat) (r : Rule Nat Nat) : Prop :=
  ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ states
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
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K))

/-- **What the driver asks of one rule**: run from the driver's own frame — the record below the
declaration records and the frozen table, the identity accumulator on the store stack, and
anything but the halt mark at the head of what follows the record — to the driver's dispatch,
leaving a candidate store that is exactly that rule's slice of the round's candidates, inside `SC`
symbols and `RB` transitions.

This is `ruleCandidates_machine`'s own conclusion, named so that the rule-list driver's induction
can take it as a hypothesis and the caller can discharge it once, with its own caps. -/
def ruleRuns (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (RB SC : Nat)
    (r : Rule Nat Nat) : Prop :=
  ∀ (trailer : List WSym) (w : WSt), trailer ≠ [] → (∀ y ∈ trailer.head?, y ≠ WSym.hmark) →
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ RB ∧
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
      (edgeStore cands).length ≤ SC ∧
      (∀ e ∈ cands, e.source = Sum.inl r.source ∧ e.letter = r.pop
        ∧ ∃ T, e.targets = Saturation.canon states T)

/-- **The frame the fuel generator starts from**: the declaration records, the edge snapshot, the
system's own canonically encoded counted rule list, the **letter records** and the trailer — the
prepared canonical query regions, with no fuel anywhere. -/
def genFrame (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat)
    (letters : List Nat) (trailer : List WSym) : List WSym :=
  stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
    :: ((encListWith encRule sys.rules).map WSym.tok ++ WSym.ssep
      :: (letterStore letters ++ WSym.ssep :: trailer)))

/-- **The generator's dig**: the declarations and the letters counted off their own records, the
snapshot and the rule list parked. -/
def fuelDigBound (SM SL RS LS : Nat) : Nat := SM + SL + RS + LS + 4

/-- **The doubling loop**: one pass a declaration, each pass linear in the value it doubles, so
the whole loop is linear in its own output. -/
def fuelDoubleBound (W : Nat) : Nat := 3 * 2 ^ W + 3 * W + 1

/-- **One multiplication**: one copy of the multiplicand `M` per unit of the multiplier `N`, and
the multiplicand restored each time. -/
def fuelMulBound (M N : Nat) : Nat := N * (2 * M + 3) + 1

/-- **The frame built**, with the count written into it and the snapshot laid on the store
stack. -/
def fuelFrameBound (SM SL RS LS K : Nat) : Nat := SM + SL + RS + LS + K + 10

/-- **The whole generator**: the digs, the doubling, the two multiplications with their spent
multiplicands dropped, the declarations counted again off their own records, and the frame built
with the count in it. Everything is in terms of the input regions' lengths and the two counts the
machine reads off them. -/
def fuelGenBound (SM SL RS LS W L : Nat) : Nat :=
  fuelDigBound SM SL RS LS + 1 + fuelDoubleBound W
    + fuelMulBound (2 ^ W) L + (2 ^ W + 1)
    + (2 * SM + 2)
    + fuelMulBound (L * 2 ^ W) W + (L * 2 ^ W + 1)
    + fuelFrameBound SM SL RS LS (W * (L * 2 ^ W))

/-- **What the selection scan keeps**: the selected stores' own records, the layer's separators
consumed. For a duplicate-free declaration list and a single-state mask that is one slot's
records, which is exactly what the acceptance pass decides. -/
def selSyms (bits : List Bool) (stores : List (List (List Bool))) : List WSym :=
  (selectStores bits stores).flatMap fun ms => storeSyms (ms.map maskToks)

/-- **The keyed selection scan**: one transition a layer symbol, one a store, one to finish. -/
def coupleSelBound (L NS : Nat) : Nat := L + NS + 1

/-- **One obligation set decided**: one declaration at a time against the final mask, then the
record's separator. -/
def acceptStepBound (W : Nat) : Nat := 2 * W + 2

/-- **The whole decision**: one set at a time, then the answer written and what is left of the
entry dropped. `NM` bounds the entry's sets and `EN` its symbols. -/
def acceptBound (W NM EN : Nat) : Nat := NM * acceptStepBound W + 2 * EN + 2 * W + 10

/-- **The coupling's own transitions**: the word run's finish into the setup that puts the tag
where the mask writer reads a target store and the suffix table where the selection scans it, then
the selection, then the handoff that lays the selected slot, the final-state declarations and the
declaration records where the acceptance pass reads them. `NS` is the declaration count, `SM` the
declaration records, `TB` the frozen edge store, `TG` the encoded initial control tag, `L` the
serialized layer and `FN` the final-state records. -/
def coupleMoveBound (NS SM TB TG L FN : Nat) : Nat :=
  TB + 3 * TG + 6 * SM + 4 * L + 2 * NS + 2 * FN + coupleSelBound L NS + 26

/-- **The whole coupling**: its own transitions, the mask the selection is keyed on, and the
acceptance pass it hands to. `KQ` caps an encoded declaration, `NB` a slot's masks and `FL` the
final-state declarations. -/
def coupleBound (NS SM TB TG L FN KQ NB FL : Nat) : Nat :=
  coupleMoveBound NS SM TB TG L FN + maskBound NS TG KQ 1
    + (maskBound NS FN KQ FL + acceptBound NS NB L)

/-- **What the iteration asks of one round**: from the frame a round starts in — the declaration
records, this table as its snapshot, the system's own counted rule list, the round's mark, the
carried count and the trailer — the machine reaches the union loop's exit within `RD` transitions
and leaves a table that is `Saturation.satStep`'s, member for member, duplicate-free and inside
`TB` symbols, with the frame handed back and the iteration's own mark on top of it.

This is `satRound_machine`'s own conclusion, named so that the iteration's induction can take it
as a hypothesis for **every** table its rounds produce — which is what makes the charge `RD` and
the record bound `TB` uniform over the rounds. -/
def roundRuns (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (RD TB : Nat)
    (trailer : List WSym) (B : Automaton (Nat ⊕ Nat) Nat) : Prop :=
  ∀ (fuel : List WSym) (w : WSt),
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ RD ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (iterEntry states sys (edgeStore B.edges) fuel trailer) [] [] [] [] []))
        (wcfg .over w' (wsk [] [] (edgeStore es) []
          (WSym.imark :: iterFrame states sys fuel trailer) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB

/-! ## The prepared query, end to end

The saturation's own exit leaves the saturated table on the store stack and the iteration's frame
on the candidate stack, with the query's own regions — the canonically encoded stack word, the
coupling's mark, the encoded initial control tag, the final-state declarations and the trailer —
riding below, untouched by the fuel generator and by every round. The handoff moves that table
into the word driver's edge region and hands the word startup its own entry. -/

/-- **The word startup's entry, as the query hands it over**: the declaration records twice (the
base builder consumes one copy), the frozen edge store, the **canonically encoded** stack word, the
coupling's mark, the encoded initial control tag, the final-state declarations and the trailer. -/
def startFrame (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat)
    (word : List Nat) (trailer : List WSym) : List WSym :=
  stateStore states ++ WSym.ssep :: (stateStore states ++ WSym.ssep
    :: (edgeStore A.edges ++ WSym.esep :: (wordSyms word ++ WSym.ssep :: WSym.zmark
      :: (stateStore [q0] ++ WSym.ssep :: (stateStore A.final ++ WSym.ssep :: trailer)))))

/-- **The prepared query's own frame**: the fuel generator's frame, with the query's mark and the
query's regions as its trailer. Every region is canonical encoded data; no fuel, no base layer, no
saturated table, no slot, no mask and no answer is in it. -/
def queryFrame (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (letters : List Nat) (q0 : Nat ⊕ Nat) (word : List Nat)
    (trailer : List WSym) : List WSym :=
  genFrame states sys A letters (WSym.vmark
    :: (wordSyms word ++ WSym.ssep :: WSym.zmark
      :: (stateStore [q0] ++ WSym.ssep :: (stateStore A.final ++ WSym.ssep :: trailer))))

/-- **What the query asks of the word-and-acceptance run**, stated once so that it can be assumed
for *every* table the rounds could reach — the table the saturation leaves is existential, so the
caps the word run is charged against cannot be stated about it in advance. This is the same device
`roundRuns` uses for a round, and `wordAccepts_of_caps` discharges it from the run itself. -/
def wordAccepts (states : List (Nat ⊕ Nat)) (q0 : Nat ⊕ Nat) (word : List Nat)
    (trailer : List WSym) (J : Nat) (A : Automaton (Nat ⊕ Nat) Nat) : Prop :=
  ∀ (w : WSt), ∃ (j : Nat) (w' : WSt),
    j ≤ J ∧
    RunsTo wProgram j
      (wcfg .k0 w (wska [] [] [] [] (startFrame states A q0 word trailer) [] [] [] [] []))
      (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
        trailer [] [] [] [] []))

/-- **The rounds alone**: the iteration's own loop, from the carried count to the spent one, with
the stop's dispatch left to the caller — the halt, or the query's handoff. -/
def satRoundsBound (SM CP TB RD K : Nat) : Nat :=
  K * (iterDigBound SM CP + iterStepBound SM CP TB + RD + 1)

/-- **The query's handoff**: the spent rule list and the letter records dropped, the saturated
table moved into the word driver's edge region, and the declaration records laid down twice. `RL`
is the serialized rule list, `LS` the letter records, `TB` the table and `SM` the declarations. -/
def queryMoveBound (SM TB RL LS : Nat) : Nat :=
  RL + 2 * LS + 2 * TB + 3 * SM + 11

/-- **The whole prepared query**: the fuel, the rounds, the stop's dispatch, the handoff and the
word-and-acceptance run. -/
def queryBound (SM SL RS LS W L TB RD K JW : Nat) : Nat :=
  fuelGenBound SM SL RS LS W L + satRoundsBound SM RS TB RD K
    + (iterDigBound SM RS + 1) + queryMoveBound SM TB RS LS + JW

end Silmaril.Computability.Pds.Store
