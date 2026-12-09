module

public import Silmaril.Computability.Pds.Schema.Defs
import Silmaril.Proofs.Computability.Pds.Schema

public section

namespace Silmaril.Computability.Pds.Schema

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.ListStage
open Turing

/-! ## The builders are the list stage's

A compiled field and [the standalone field machine](../ListStage/Defs.lean) are the same
statements; only the label type differs. -/

theorem numFirst_eq (next : Lbl) : numFirst next = numFirstG next :=
  Proofs.Computability.Pds.Schema.numFirst_eq next

theorem numSecond_eq (tgt : Stk) (sym : alph tgt) (again : Lbl)
    (onTerm : TM2.Stmt alph Lbl St) :
    numSecond tgt sym again onTerm = numSecondG tgt sym again onTerm :=
  Proofs.Computability.Pds.Schema.numSecond_eq tgt sym again onTerm

theorem cfg_eq (s : St) (l : Lbl) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    cfg s l bs o c = cfgG s l bs o c :=
  Proofs.Computability.Pds.Schema.cfg_eq s l bs o c

theorem hlt_eq (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    hlt s bs o c = hltG s bs o c :=
  Proofs.Computability.Pds.Schema.hlt_eq s bs o c

/-! ## The generic transitions

Proved once against a hypothesis of the form `M L = numFirstG next`, for an **arbitrary**
machine over the three stacks — the interface a compiled field is used through. -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_numFirstG_cons (L next : Λ) (hL : M L = numFirstG next) (s : St) (b : Bool)
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG s L (b :: bs) o c) = some (cfgG (.got b) next bs o c) :=
  Proofs.Computability.Pds.Schema.step_numFirstG_cons L next hL s b bs o c

theorem step_numFirstG_nil (L next : Λ) (hL : M L = numFirstG next) (s : St)
    (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG s L [] o c) = some (hltG .reject [] o c) :=
  Proofs.Computability.Pds.Schema.step_numFirstG_nil L next hL s o c

theorem step_numSecondG_unit_out (L again : Λ) (onTerm : TM2.Stmt alph Λ St)
    (hL : M L = numSecondG .out .tick again onTerm)
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got false) L (false :: bs) o c)
      = some (cfgG .start again bs (OutSym.tick :: o) c) :=
  Proofs.Computability.Pds.Schema.step_numSecondG_unit_out L again onTerm hL bs o c

/-- **The continuation transition**: at the terminator the separator is written, the state is
reset and control passes to `cont` — in **one** transition, since `TM2.stepAux` runs a
statement tree up to the first `goto`. This is why sequencing compiled fields costs nothing
and the next field starts in the state its own theorems assume. -/
theorem step_numSecondG_term_out (L again cont : Λ)
    (hL : M L = numSecondG .out .tick again (doneWith cont))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got false) L (true :: bs) o c)
      = some (cfgG .start cont bs (OutSym.sep :: o) c) :=
  Proofs.Computability.Pds.Schema.step_numSecondG_term_out L again cont hL bs o c

theorem step_numSecondG_nil (L again : Λ) (tgt : Stk) (sym : alph tgt)
    (onTerm : TM2.Stmt alph Λ St) (hL : M L = numSecondG tgt sym again onTerm) (b : Bool)
    (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got b) L [] o c) = some (hltG .reject [] o c) :=
  Proofs.Computability.Pds.Schema.step_numSecondG_nil L again tgt sym onTerm hL b o c

theorem step_numSecondG_bad (L again : Λ) (tgt : Stk) (sym : alph tgt)
    (onTerm : TM2.Stmt alph Λ St) (hL : M L = numSecondG tgt sym again onTerm) (b : Bool)
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got true) L (b :: bs) o c) = some (hltG .reject bs o c) :=
  Proofs.Computability.Pds.Schema.step_numSecondG_bad L again tgt sym onTerm hL b bs o c

theorem halted_hltG (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    Halted M (hltG s bs o c) :=
  Proofs.Computability.Pds.Schema.halted_hltG s bs o c

theorem acceptsG_hltG (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    acceptsG (hltG (Λ := Λ) s bs o c) = (s == St.accept) :=
  Proofs.Computability.Pds.Schema.acceptsG_hltG s bs o c

end Steps

/-! ## The compiled number field

Three theorems, for any machine containing the two labels: the units, the run to the
continuation, and rejection. Together they are total on bit strings. -/

section NumStage

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ}

theorem numStage_ticks (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) (m : Nat) (bs : List Bool)
    (o : List OutSym) (c : List Unit) :
    RunsTo M (2 * m) (cfgG .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) o c)
      (cfgG .start L1 bs (List.replicate m OutSym.tick ++ o) c) :=
  Proofs.Computability.Pds.Schema.numStage_ticks h1 h2 m bs o c

/-- **The field, run to its continuation**: exactly `2 * m + 2` transitions, the number in
ticks under a separator, the machine at `cont` in state `start`. -/
theorem numStage_run (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) (m : Nat) (bs : List Bool)
    (o : List OutSym) (c : List Unit) :
    RunsTo M (2 * m + 2) (cfgG .start L1 (numBits m ++ bs) o c)
      (cfgG .start cont bs (OutSym.sep :: (List.replicate m OutSym.tick ++ o)) c) :=
  Proofs.Computability.Pds.Schema.numStage_run h1 h2 m bs o c

/-- **Rejection**, within `|bits| + 2` transitions, whenever the number specification
fails. -/
theorem numStage_fail (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) {bs : List Bool}
    (h : Stage.decNatBits bs = none) (o : List OutSym) (c : List Unit) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      j ≤ bs.length + 2 ∧ RunsTo M j (cfgG .start L1 bs o c) (hltG .reject bs' o' c') :=
  Proofs.Computability.Pds.Schema.numStage_fail h1 h2 bs.length bs le_rfl h o c

end NumStage

/-! ## The list field, embedded

`targetProgram` contains [the field program](../ListStage/Defs.lean) verbatim at the
`Sum.inr` labels, so `Extends` holds by construction and every field theorem transfers
**step for step** — the field machine is reused, not rewritten. -/

theorem extends_field : Extends listProgram targetProgram Sum.inr :=
  Proofs.Computability.Pds.Schema.extends_field

theorem field_run (ms : List Nat) (bs : List Bool) (o : List OutSym) :
    RunsTo targetProgram (listCost ms)
      (cfgG .start (Sum.inr Lbl.len1) (numBits ms.length ++ (elemsBits ms ++ bs)) o [])
      (hltG .accept bs (framed ms ++ o) []) :=
  Proofs.Computability.Pds.Schema.field_run ms bs o

theorem field_reject {bs : List Bool} (h : decListBits bs = none) (o : List OutSym) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo targetProgram j (cfgG .start (Sum.inr Lbl.len1) bs o [])
        (hltG .reject bs' o' c') :=
  Proofs.Computability.Pds.Schema.field_reject h o

theorem field_halts (bs : List Bool) (o : List OutSym) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ 4 * bs.length + 1 ∧
        runSteps targetProgram k (cfgG .start (Sum.inr Lbl.len1) bs o [])
          = some (hltG s' bs' o' c') :=
  Proofs.Computability.Pds.Schema.field_halts bs o

/-- The location stage's two labels, as the generic theorems need them. -/
theorem loc1_eq : targetProgram (Sum.inl NLbl.n1) = numFirstG (Sum.inl NLbl.n2) :=
  Proofs.Computability.Pds.Schema.loc1_eq

theorem loc2_eq : targetProgram (Sum.inl NLbl.n2)
    = numSecondG .out .tick (Sum.inl NLbl.n1) (doneWith (Sum.inr Lbl.len1)) :=
  Proofs.Computability.Pds.Schema.loc2_eq

theorem length_numBits (m : Nat) : (numBits m).length = 2 * m + 2 :=
  Proofs.Computability.Pds.Schema.length_numBits m

/-! ## The production -/

/-- **The machine reads a target**: the location stage runs to the field's entry label, the
field runs to its halt, and the counts add to `targetCost loc push`. The output stack is the
field's own serialization extended by the location — `framed (loc :: push)` — and the unread
suffix is preserved. -/
theorem targetReader_success {bs : List Bool} {loc : Nat} {push : List Nat}
    {rest : List Bool} (h : decTargetBits bs = some ((loc, push), rest)) :
    runSteps targetProgram (targetCost loc push)
        (cfgG .start (Sum.inl NLbl.n1) bs [] [])
      = some (hltG .accept rest (framed (loc :: push)) []) :=
  Proofs.Computability.Pds.Schema.targetReader_success h

/-- **Rejection on decoder failure**, at the location or anywhere inside the field. -/
theorem targetReader_reject {bs : List Bool} (h : decTargetBits bs = none) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo targetProgram j (cfgG .start (Sum.inl NLbl.n1) bs [] [])
        (hltG .reject bs' o' c') :=
  Proofs.Computability.Pds.Schema.targetReader_reject h

/-- **The linear halting bound on every input**: at most `4 * |bits| + 3` transitions. -/
theorem targetReader_halts (bs : List Bool) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ 4 * bs.length + 3 ∧
        runSteps targetProgram k (cfgG .start (Sum.inl NLbl.n1) bs [] [])
          = some (hltG s' bs' o' c') :=
  Proofs.Computability.Pds.Schema.targetReader_halts bs

/-- **Observation equivalence for the production**: the machine halts within the bound,
accepts **iff** `decTargetBits` succeeds, and on success its halted configuration is exactly
the serialized target, the unread suffix and an empty work stack, at exactly `targetCost`
transitions. -/
theorem targetReader_decides (bs : List Bool) :
    ∃ (k : Nat) (h : TM2.Cfg alph TLbl St), k ≤ 4 * bs.length + 3 ∧
      runSteps targetProgram k (cfgG .start (Sum.inl NLbl.n1) bs [] []) = some h ∧
      Halted targetProgram h ∧
      (acceptsG h = true ↔ (decTargetBits bs).isSome = true) ∧
      (∀ (loc : Nat) (push : List Nat) (rest : List Bool),
        decTargetBits bs = some ((loc, push), rest) →
          h = hltG .accept rest (framed (loc :: push)) [] ∧ k = targetCost loc push) :=
  Proofs.Computability.Pds.Schema.targetReader_decides bs

/-! ## The specification is the grammar's own production -/

/-- **`decTargetBits` is `Encode.decTarget`**, through the two-bits-per-token coding: the same
location and replacement word, the remainder re-encoded. So the machine above reads
[the encoded grammar's](../Encode/Defs.lean) target production, not a look-alike. -/
theorem decTargetBits_tokensBits (ts : List Tok) :
    decTargetBits (tokensBits ts)
      = (Encode.decTarget ts).map fun p => ((p.1.location, p.1.push), tokensBits p.2) :=
  Proofs.Computability.Pds.Schema.decTargetBits_tokensBits ts

/-- **The `Program` initialization path** is the production machine's entry configuration. -/
theorem initList_eq (bs : List Bool) :
    Turing.initList targetReader bs = cfgG .start (Sum.inl NLbl.n1) bs [] [] :=
  Proofs.Computability.Pds.Schema.initList_eq bs

/-- The production run, from `Turing.initList`. -/
theorem targetReader_success_initList {bs : List Bool} {loc : Nat} {push : List Nat}
    {rest : List Bool} (h : decTargetBits bs = some ((loc, push), rest)) :
    runSteps targetProgram (targetCost loc push) (Turing.initList targetReader bs)
      = some (hltG .accept rest (framed (loc :: push)) []) := by
  rw [initList_eq]
  exact targetReader_success h

end Silmaril.Computability.Pds.Schema
