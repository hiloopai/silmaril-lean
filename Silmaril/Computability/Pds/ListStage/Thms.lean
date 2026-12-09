module

public import Silmaril.Computability.Pds.ListStage.Defs
import Silmaril.Proofs.Computability.Pds.ListStage

public section

namespace Silmaril.Computability.Pds.ListStage

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## Label lifting: an embedded stage runs step for step

The reusable composition interface. A stage written against its own labels is embedded into a
composite machine by any injection of labels the composite `Extends`, and its runs transfer
with **no overhead**: the same transition counts, the same stacks. This is what lets the
decoder's fields be written and verified one at a time. -/

section Lift

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ Λ' σ : Type}

/-- **One lifted transition.** -/
theorem step_relabel {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} {f : Λ → Λ'}
    (hM : Extends M M' f) (c : TM2.Cfg Γ Λ σ) :
    TM2.step M' (Cfg.mapLabel f c) = (TM2.step M c).map (Cfg.mapLabel f) :=
  Proofs.Computability.Pds.ListStage.step_relabel hM c

/-- **A lifted run is a run of the larger machine, step for step.** -/
theorem runSteps_relabel {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} {f : Λ → Λ'}
    (hM : Extends M M' f) (k : Nat) (c : TM2.Cfg Γ Λ σ) :
    runSteps M' k (Cfg.mapLabel f c) = (runSteps M k c).map (Cfg.mapLabel f) :=
  Proofs.Computability.Pds.ListStage.runSteps_relabel hM k c

/-- **Lifted runs compose with the same counts**: `RunsTo` transfers, so
[the sequencing lemma](../Stage/Thms.lean) applies to embedded stages unchanged. -/
theorem RunsTo_relabel {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} {f : Λ → Λ'}
    (hM : Extends M M' f) {k : Nat} {c c' : TM2.Cfg Γ Λ σ} (h : RunsTo M k c c') :
    RunsTo M' k (Cfg.mapLabel f c) (Cfg.mapLabel f c') :=
  Proofs.Computability.Pds.ListStage.RunsTo_relabel hM h

end Lift

/-! ## The shared builders' transitions

Each proved once for `numFirst`/`numSecond` and instantiated at both the length prefix and
the elements, via the hypothesis `listProgram L = numFirst next`. -/

theorem step_numFirst_cons (L next : Lbl) (hL : listProgram L = numFirst next) (s : St)
    (b : Bool) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg s L (b :: bs) o c) = some (cfg (.got b) next bs o c) :=
  Proofs.Computability.Pds.ListStage.step_numFirst_cons L next hL s b bs o c

/-- At the end of the input the first-bit statement **rejects**. -/
theorem step_numFirst_nil (L next : Lbl) (hL : listProgram L = numFirst next) (s : St)
    (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg s L [] o c) = some (hlt .reject [] o c) :=
  Proofs.Computability.Pds.ListStage.step_numFirst_nil L next hL s o c

theorem step_numSecond_unit_cnt (L again : Lbl)
    (hL : listProgram L = numSecond .cnt () again (TM2.Stmt.goto fun _ => .loop))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (false :: bs) o c)
      = some (cfg .start again bs o (() :: c)) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_unit_cnt L again hL bs o c

theorem step_numSecond_term_cnt (L again : Lbl)
    (hL : listProgram L = numSecond .cnt () again (TM2.Stmt.goto fun _ => .loop))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (true :: bs) o c)
      = some (cfg .term .loop bs o c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_term_cnt L again hL bs o c

theorem step_numSecond_unit_out (L again : Lbl)
    (hL : listProgram L = numSecond .out .tick again
      (TM2.Stmt.push .out (fun _ => OutSym.sep) (TM2.Stmt.goto fun _ => .loop)))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (false :: bs) o c)
      = some (cfg .start again bs (OutSym.tick :: o) c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_unit_out L again hL bs o c

/-- At an element's terminator the continuation writes the **separator**. -/
theorem step_numSecond_term_out (L again : Lbl)
    (hL : listProgram L = numSecond .out .tick again
      (TM2.Stmt.push .out (fun _ => OutSym.sep) (TM2.Stmt.goto fun _ => .loop)))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (true :: bs) o c)
      = some (cfg .term .loop bs (OutSym.sep :: o) c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_term_out L again hL bs o c

/-! ## Rejection

The second-bit statement rejects on a missing partner bit and on a first bit that is not
`false`, at either instantiation. -/

theorem step_numSecond_nil_cnt (b : Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got b) .len2 [] o c) = some (hlt .reject [] o c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_nil_cnt b o c

theorem step_numSecond_bad_cnt (b : Bool) (bs : List Bool) (o : List OutSym)
    (c : List Unit) :
    TM2.step listProgram (cfg (.got true) .len2 (b :: bs) o c)
      = some (hlt .reject bs o c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_bad_cnt b bs o c

theorem step_numSecond_nil_out (b : Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got b) .el2 [] o c) = some (hlt .reject [] o c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_nil_out b o c

theorem step_numSecond_bad_out (b : Bool) (bs : List Bool) (o : List OutSym)
    (c : List Unit) :
    TM2.step listProgram (cfg (.got true) .el2 (b :: bs) o c)
      = some (hlt .reject bs o c) :=
  Proofs.Computability.Pds.ListStage.step_numSecond_bad_out b bs o c

/-! ## The counted loop's transitions -/

/-- One work tick popped: read an element. The incoming state is irrelevant. -/
theorem step_loop_cons (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg s .loop bs o (() :: c)) = some (cfg .start .el1 bs o c) :=
  Proofs.Computability.Pds.ListStage.step_loop_cons' s bs o c

/-- No work ticks left: **accept**. -/
theorem step_loop_nil (s : St) (bs : List Bool) (o : List OutSym) :
    TM2.step listProgram (cfg s .loop bs o []) = some (hlt .accept bs o []) :=
  Proofs.Computability.Pds.ListStage.step_loop_nil' s bs o

theorem halted_hlt (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    Halted listProgram (hlt s bs o c) :=
  Proofs.Computability.Pds.ListStage.halted_hlt s bs o c

theorem accepts_hlt (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    accepts (hlt s bs o c) = (s == St.accept) :=
  Proofs.Computability.Pds.ListStage.accepts_hlt s bs o c

/-! ## The stages, and the counted loop

`numBits` is the coding of one unary number; the length prefix and the elements are the same
construction run against different stacks. Every count below is **exact**. -/

theorem numBits_eq (m : Nat) :
    numBits m = tokensBits (List.replicate m Tok.u) ++ [false, true] :=
  Proofs.Computability.Pds.ListStage.numBits_eq m

/-- **The units of a number**: exactly two transitions each, one tick each. -/
theorem len_ticks (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (2 * m)
      (cfg .start .len1 (tokensBits (List.replicate m Tok.u) ++ bs) o c)
      (cfg .start .len1 bs o (List.replicate m () ++ c)) :=
  Proofs.Computability.Pds.ListStage.len_ticks m bs o c

/-- **The length prefix**: exactly `2 * n + 2` transitions, `n` work ticks pushed, the
machine at the loop label with the suffix unread. -/
theorem len_prefix (n : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (2 * n + 2) (cfg .start .len1 (numBits n ++ bs) o c)
      (cfg .term .loop bs o (List.replicate n () ++ c)) :=
  Proofs.Computability.Pds.ListStage.len_prefix n bs o c

theorem el_ticks (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (2 * m)
      (cfg .start .el1 (tokensBits (List.replicate m Tok.u) ++ bs) o c)
      (cfg .start .el1 bs (List.replicate m OutSym.tick ++ o) c) :=
  Proofs.Computability.Pds.ListStage.el_ticks m bs o c

/-- **One element**: exactly `2 * m + 2` transitions, `m` ticks and a separator on the output
stack, back at the loop. -/
theorem el_one (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (2 * m + 2) (cfg .start .el1 (numBits m ++ bs) o c)
      (cfg .term .loop bs (OutSym.sep :: (List.replicate m OutSym.tick ++ o)) c) :=
  Proofs.Computability.Pds.ListStage.el_one m bs o c

/-- **The counted loop, run to its continuation**: one work tick consumed per element, the
elements' numbers framed on the output stack in order, the input suffix preserved, at exactly
`elemsCost ms` transitions. This is the repetition machinery the decoder's nested fields and
the checker's work loops need. -/
theorem elems_run (ms : List Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (elemsCost ms)
      (cfg .term .loop (elemsBits ms ++ bs) o (List.replicate ms.length () ++ c))
      (cfg .term .loop bs (framed ms ++ o) c) :=
  Proofs.Computability.Pds.ListStage.elems_run ms bs o c

/-- **The whole field**: prefix, loop, accept — exactly `listCost ms` transitions. -/
theorem listReader_run (ms : List Nat) (bs : List Bool) (o : List OutSym) :
    RunsTo listProgram (listCost ms)
      (cfg .start .len1 (numBits ms.length ++ (elemsBits ms ++ bs)) o [])
      (hlt .accept bs (framed ms ++ o) []) :=
  Proofs.Computability.Pds.ListStage.listReader_run ms bs o

/-! ## Correctness against the specification -/

/-- **Parsing determines the input**: a successful decode exhibits the bits as a length
prefix, the elements' codings, and the suffix. -/
theorem decListBits_sound {bs : List Bool} {ms : List Nat} {rest : List Bool}
    (h : decListBits bs = some (ms, rest)) :
    bs = numBits ms.length ++ (elemsBits ms ++ rest) :=
  Proofs.Computability.Pds.ListStage.decListBits_sound h

/-- **The machine computes the specification.** On a well-formed field it accepts at exactly
`listCost ms` transitions, with `framed ms` on the output stack and the **unconsumed suffix**
on the input stack. -/
theorem listReader_success {bs : List Bool} {ms : List Nat} {rest : List Bool}
    (h : decListBits bs = some (ms, rest)) :
    runSteps listProgram (listCost ms) (cfg .start .len1 bs [] [])
      = some (hlt .accept rest (framed ms) []) :=
  Proofs.Computability.Pds.ListStage.listReader_success h

/-- **The linear bound, on every input**: the machine halts within `4 * |bits| + 1`
transitions — truncated lengths, partial or malformed elements, a zero-length field and a
trailing suffix alike. Proved from a measure that every transition decreases, so no
well-formedness assumption is used. -/
theorem listReader_halts (bs : List Bool) (o : List OutSym) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ 4 * bs.length + 1 ∧
        runSteps listProgram k (cfg .start .len1 bs o []) = some (hlt s' bs' o' c') :=
  Proofs.Computability.Pds.ListStage.listReader_halts bs o

/-- The halting bound in the form a composite machine uses it: a halted configuration is
reached from any intermediate label, given a bit in hand at the second-bit labels. -/
theorem halts_from (n : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit)
    (s : St) (L : Lbl) (hinv : L = .len2 ∨ L = .el2 → ∃ b, s = .got b)
    (hn : 4 * bs.length + 2 * c.length ≤ n) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ n + 1 ∧ runSteps listProgram k (cfg s L bs o c) = some (hlt s' bs' o' c') :=
  Proofs.Computability.Pds.ListStage.halts_from n bs o c s L hinv hn

/-! ## The specification is the encoded list decoder -/

theorem decCountBits_tokensBits (n : Nat) (ts : List Tok) :
    decCountBits n (tokensBits ts)
      = (Encode.decCount Encode.decNat n ts).map fun p => (p.1, tokensBits p.2) :=
  Proofs.Computability.Pds.ListStage.decCountBits_tokensBits n ts

/-- **The bit-level field decoder is `Encode.decListWith Encode.decNat`**, through the
two-bits-per-token coding: the same numbers, the remainder re-encoded. So the machine above
computes a field of [the encoded checker's](../Checker/Defs.lean) grammar, not a
look-alike. -/
theorem decListBits_tokensBits (ts : List Tok) :
    decListBits (tokensBits ts)
      = (Encode.decListWith Encode.decNat ts).map fun p => (p.1, tokensBits p.2) :=
  Proofs.Computability.Pds.ListStage.decListBits_tokensBits ts

/-! ## Determinism of the observation

A run reaches **at most one** halted configuration, at one step count. Stated for an
arbitrary machine: it is what lets a success theorem and a rejection theorem be combined into
an observation equivalence. -/

section Unique

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ}

theorem runSteps_bind_add (m k : Nat) (c : TM2.Cfg Γ Λ σ) :
    runSteps M (k + m) c = (runSteps M k c).bind (runSteps M m) :=
  Proofs.Computability.Pds.ListStage.runSteps_bind_add m k c

/-- **The halted configuration and its step count are unique.** -/
theorem halt_unique {k k' : Nat} {c h h' : TM2.Cfg Γ Λ σ}
    (hk : runSteps M k c = some h) (hh : Halted M h)
    (hk' : runSteps M k' c = some h') (hh' : Halted M h') : h = h' ∧ k = k' :=
  Proofs.Computability.Pds.ListStage.halt_unique hk hh hk' hh'

end Unique

/-! ## Rejection, and the observation equivalence -/

/-- Rejection on a malformed number, at the length prefix. -/
theorem num_fail_cnt {bs : List Bool} (h : Stage.decNatBits bs = none) (o : List OutSym)
    (c : List Unit) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo listProgram j (cfg .start .len1 bs o c) (hlt .reject bs' o' c') :=
  Proofs.Computability.Pds.ListStage.num_fail_cnt bs.length bs le_rfl h o c

/-- Rejection on a malformed number, at an element. -/
theorem num_fail_out {bs : List Bool} (h : Stage.decNatBits bs = none) (o : List OutSym)
    (c : List Unit) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo listProgram j (cfg .start .el1 bs o c) (hlt .reject bs' o' c') :=
  Proofs.Computability.Pds.ListStage.num_fail_out bs.length bs le_rfl h o c

/-- Rejection inside the counted loop: the well-formed elements are run to the continuation
and the failing one rejects. -/
theorem loop_fail {n : Nat} {bs : List Bool} (h : decCountBits n bs = none) (s : St)
    (o : List OutSym) (c : List Unit) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo listProgram j (cfg s .loop bs o (List.replicate n () ++ c))
        (hlt .reject bs' o' c') :=
  Proofs.Computability.Pds.ListStage.loop_fail n bs h s o c

/-- **Rejection on decoder failure**: whenever the field specification fails — a truncated
length, a malformed or missing element, an odd tail — the machine halts in `reject`. -/
theorem listReader_reject {bs : List Bool} (h : decListBits bs = none) (o : List OutSym) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo listProgram j (cfg .start .len1 bs o []) (hlt .reject bs' o' c') :=
  Proofs.Computability.Pds.ListStage.listReader_reject h o

/-- **Observation equivalence on every bit string.** The machine halts within the uniform
bound `4 * |bits| + 1`; it accepts **iff** the field specification succeeds; and on success
the halted configuration is exactly the framed output, the unread suffix and an empty work
stack, reached in exactly `listCost ms` transitions. -/
theorem listReader_decides (bs : List Bool) :
    ∃ (k : Nat) (h : TM2.Cfg alph Lbl St), k ≤ 4 * bs.length + 1 ∧
      runSteps listProgram k (cfg .start .len1 bs [] []) = some h ∧
      Halted listProgram h ∧
      (accepts h = true ↔ (decListBits bs).isSome = true) ∧
      (∀ (ms : List Nat) (rest : List Bool), decListBits bs = some (ms, rest) →
        h = hlt .accept rest (framed ms) [] ∧ k = listCost ms) :=
  Proofs.Computability.Pds.ListStage.listReader_decides bs

/-- **The field machine, from the `Program` initialization path.** The input alphabet is
`Bool`, so `Turing.initList` is literally the entry configuration. -/
theorem initList_eq (bs : List Bool) :
    Turing.initList listReader bs = cfg .start .len1 bs [] [] :=
  Proofs.Computability.Pds.ListStage.initList_eq bs

/-- The verified field run, from `Turing.initList`. -/
theorem listReader_success_initList {bs : List Bool} {ms : List Nat} {rest : List Bool}
    (h : decListBits bs = some (ms, rest)) :
    runSteps listProgram (listCost ms) (Turing.initList listReader bs)
      = some (hlt .accept rest (framed ms) []) := by
  rw [initList_eq]
  exact listReader_success h

end Silmaril.Computability.Pds.ListStage
