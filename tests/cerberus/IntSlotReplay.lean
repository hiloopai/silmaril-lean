module

import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Compiler.Core.Verified.StrongSequence.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms

open Silmaril.Cerberus Core Dynamics MemoryTrace IntSlot

namespace IntSlotExample

open Mem.Concrete (IntRange)
open Mem.Concrete.InitializedInt (Holds)

private def slot : Sym := ⟨⟨[]⟩, 1, .id "slot"⟩
private def env (id addr : Int) : Env := extendEnv [(slot,.object (.pointer (.allocated id addr)))] ∅
private def typeArg : PE := .mk [] () (.val (.ctype (Mem.Concrete.intType [])))
private def ptrArg : PE := .mk [] () (.sym slot)

private def action (op : Op) : EE := .mk [] (.action (.mk .pos (.mk .unknown () (match op with
  | .read => .load typeArg ptrArg .na
  | .write z _ => .store false typeArg ptrArg (.mk [] () (.val (.loaded (.specified (.integer z))))) .na))))

private def discard (op : Op) : Pattern Sym := .mk [] (.base (none, match op with
  | .read => .loaded .integer
  | .write .. => .unit))

private def body : List Op → EE
  | [] => Interleave.literal [] [] .unit
  | op :: ops => .mk [] (.sseq (discard op) (.mk [] (.bound (action op))) (body ops))

private def entry (id addr : Int) (ops : List Op) : Cursor := ⟨.effectExpr (body ops) (env id addr), []⟩

private def plain : Control → Bool
  | .raise _ | .jumping .. => false
  | _ => true

private theorem plain_sound (c : Control) (h : plain c = true) : Interleave.Plain c := by
  cases c <;> simp_all [plain, Interleave.Plain]

/-- A tiny test-only driver for silent `.next` requests. A memory effect,
choice, jump or raise makes the check fail, rather than getting erased. -/
private def nexts (file : Program) (labels : Labels) (m : Mem.Concrete.State) :
    Nat → Cursor → Option Cursor
  | 0, a => some a
  | n+1, a => match requestAux file labels m a.control a.stack false with
    | .next c k => if plain c then nexts file labels m n ⟨c,k⟩ else none
    | _ => none

private theorem nexts_sound {file : Program} {labels : Labels} {m : Mem.Concrete.State}
    {n : Nat} {a b : Cursor} (h : nexts file labels m n a = some b) :
    Local file labels false (a.at m) [] (b.at m) := by
  induction n generalizing a with
  | zero => cases h; exact .refl
  | succ n ih =>
    cases a with
    | mk c k =>
      unfold nexts at h
      split at h
      · rename_i c' k' eq
        split at h
        · rename_i hp
          exact .head (ev := none) (.next eq (plain_sound c' hp)) (ih h)
        · contradiction
      · contradiction

private def segment (file : Program) (labels : Labels) (id addr : Int) (op : Op) (ops : List Op) :
    Segment file labels id addr op (entry id addr (op :: ops)) (entry id addr ops) where
  ann := []
  stack := [.bound, .strongBind (discard op) (body ops) (env id addr)]
  enter old m h := by
    refine ⟨m, ?_, ⟨h.live,rfl,fun _ _ => rfl⟩⟩
    cases op
    · apply nexts_sound (n := 7)
      simp [nexts, entry, body, action, plain, requestAux.eq_def, awaitsScheduling, arguments, Op.ready,
        typeArg, ptrArg, env, extendEnv, Map.lookup, Map.insert, runtimeValue]
    · apply nexts_sound (n := 9)
      simp [nexts, entry, body, action, plain, requestAux.eq_def, awaitsScheduling, arguments, Op.ready,
        typeArg, ptrArg, env, extendEnv, Map.lookup, Map.insert, runtimeValue, runtimeLoaded, runtimeObject]
  leave old m h := by
    refine ⟨m, ?_, ⟨h.live,rfl,fun _ _ => rfl⟩⟩
    cases op
    all_goals
      apply nexts_sound (n := 2)
      simp [nexts, entry, Op.returned, discard, plain, requestAux.eq_def, awaitsScheduling, matchPattern, extendEnv]

private theorem plan (file : Program) (labels : Labels) (id addr : Int) (ops : List Op) :
    Plan file labels id addr (entry id addr ops) ops (entry id addr []) := by
  induction ops with
  | nil => exact .nil _
  | cons op ops ih => exact .cons (segment file labels id addr op ops) ih

private def ops : List Op :=
  [.read, .write (-4) (by unfold IntRange; decide), .read, .read, .write 29 (by unfold IntRange; decide), .read]

/-- A real continuous Raw strong sequence, not a list of unrelated runs.
The two typed stores overwrite the one linked pointer, including a negative value. -/
example (file : Program) (labels : Labels) (id addr : Int) (m : Mem.Concrete.State)
    (h : Holds m id addr 8) :
    ∃ m', Replay file labels id addr ((entry id addr ops).at m) 8 ops [8,-4,-4,29]
      ((entry id addr []).at m') 29 ∧
      Run file labels ((entry id addr ops).at m) ["Load","Store","Load","Load","Store","Load"]
        ((entry id addr []).at m') ∧ Holds m' id addr 29 :=
  replay (plan file labels id addr ops) h

section StrongSequenceRegression

open Silmaril.Compile.Core.Verified.StrongSequence
open Bmc.GlobalScalarInit (Body)

private def testStore : Op := .write 18 (by unfold IntRange; decide)

private def typedOperand (op : Op) : Body :=
  let t := .mk [] .ctype (.val (.ctype (Mem.Concrete.intType [])))
  let p := .mk [] (.object .pointer) (.sym slot)
  .mk [] (.bound (.mk [] (.action (.mk .pos (.mk .unknown () (match op with
    | .read => .load t p .na
    | .write z _ => .store false t p (.mk [] (.loaded .integer) (.val (.loaded (.specified (.integer z))))) .na))))))

private def typedSeq : Body := .mk [] (.sseq (discard testStore) (typedOperand testStore) (typedOperand .read))

private def checked : Checked typedSeq := (check typedSeq).get (by decide)

example : (check (.mk [] (.wseq (discard testStore) (typedOperand testStore) (typedOperand .read)))).isNone := by
  decide

-- The paths come from the typed and erased source traversals, not the operation list.
example : parentRows checked.leftRows checked.rightRows =
    [([0,0],.pos,.store .na),([1,0],.pos,.load .na)] := rfl

private theorem leaf (file : Program) (labels : Labels) (id addr old : Int)
    (op : Op) (k : List Frame) (m : Mem.Concrete.State) (h : Holds m id addr old) :
    ∃ m', RoutedPlan file labels id addr ⟨.effectExpr (.mk [] (.bound (action op))) (env id addr),k,m⟩
      old [op] ⟨(op.returned old addr k).control,k,m'⟩ := by
  obtain ⟨m',step,after⟩ := Op.step (file := file) (labels := labels) op [] (.bound :: k) h
  let start : Op → Cursor := fun op => ⟨.effectExpr (.mk [] (.bound (action op))) (env id addr),k⟩
  have front : Local file labels false ((start op).at m) []
      ((op.ready id addr [] (.bound :: k)).at m) := by
    cases op
    · apply nexts_sound (n := 6) (a := start .read) (b := Op.read.ready id addr [] (.bound :: k))
      simp [start, nexts, action, plain, requestAux.eq_def, awaitsScheduling, arguments, Op.ready,
        typeArg, ptrArg, env, extendEnv, Map.lookup, Map.insert, runtimeValue]
    · rename_i z fits
      apply nexts_sound (n := 8) (a := start (.write z fits)) (b := (Op.write z fits).ready id addr [] (.bound :: k))
      simp [start, nexts, action, plain, requestAux.eq_def, awaitsScheduling, arguments, Op.ready,
        typeArg, ptrArg, env, extendEnv, Map.lookup, Map.insert, runtimeValue, runtimeLoaded, runtimeObject]
  have back : Local file labels false ((op.returned old addr (.bound::k)).at m') []
      ⟨(op.returned old addr k).control,k,m'⟩ := by
    apply nexts_sound (n := 1) (a := op.returned old addr (.bound::k))
      (b := ⟨(op.returned old addr k).control,k⟩)
    cases op <;> simp [nexts, plain, Op.returned, requestAux.eq_def, awaitsScheduling]
  exact ⟨m',.cons h ⟨_,_,front,.primitive h step after,back⟩ (.nil after)⟩

/-- The checked leading store changes the read supplying a guard from 17 to 18. -/
example (file : Program) (labels : Labels) (id addr : Int) (m : Mem.Concrete.State)
    (held : Holds m id addr 17) :
    ∃ m', Run file labels ⟨.effectExpr checked.raw (env id addr),[],m⟩ ["Store","Load"]
      ⟨.value (.loaded (.specified (.integer 18))),[],m'⟩ ∧ Holds m' id addr 18 := by
  obtain ⟨mid,wr⟩ := leaf file labels id addr 17 testStore
    [.strongBind checked.pat checked.rawRight (env id addr)] m held
  obtain ⟨m',rd⟩ := leaf file labels id addr 18 .read [] mid wr.endSlot
  have l : LocatedPlan file labels id addr checked.leftRows checked.leftRows [testStore]
      ⟨.effectExpr checked.rawLeft (env id addr),[.strongBind checked.pat checked.rawRight (env id addr)],m⟩ 17
      ⟨.value .unit,[.strongBind checked.pat checked.rawRight (env id addr)],mid⟩ := ⟨.refl _,rfl,wr⟩
  have r : LocatedPlan file labels id addr checked.rightRows checked.rightRows [.read]
      ⟨.effectExpr checked.rawRight (env id addr),[],mid⟩ 18
      ⟨.value (.loaded (.specified (.integer 18))),[],m'⟩ := ⟨.refl _,rfl,rd⟩
  have combined := checked.compose (v := .unit) (bs := []) rfl l r
  exact ⟨m',combined.runs.replay.2⟩

end StrongSequenceRegression

open Bmc Cat WitnessSmt RankedReplay

private def carrier : Carrier 7 where
  initial := 8
  fits := by unfold IntRange; decide
  ordinary i := match i.val with
    | 1 => .write (-4) (by unfold IntRange; decide)
    | 3 => .write 99 (by unfold IntRange; decide)
    | 5 => .write 29 (by unfold IntRange; decide)
    | _ => .read

private def datum (i : Rank 7) : Int :=
  match i.val with | 1 => 8 | 3 | 5 => -4 | 7 => 29 | _ => 0

private def stored (i : Rank 7) : Int := if i = 4 then 0 else carrier.payload i

private def fixed (values : Rank 7 → Int) : Fixed 8 where
  event i := ⟨if i = 0 then .initial else .ordinary 0, formOf (carrier.op i)⟩
  active i := i != 4
  sameLoc _ _ := true
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => some true,
    fun r s => decide (values r = stored s)⟩
  structural rel i j := (rel == .po) && i != 0 && decide (i < j)

private def link (values : Rank 7 → Int) : Linked carrier (fixed values) where
  readValue := values
  writeValue := stored
  initialActive := rfl
  initialRank i := by
    change ((if i = 0 then ConcreteRC11.Thread.initial else .ordinary 0) == .initial) = (i == 0)
    by_cases z : i = 0 <;> simp [z]
  form _ := rfl
  ordinaryOrder nonzero _ _ before := by simp [fixed, nonzero, before]
  oneSlot _ _ _ _ _ _ := rfl
  specifiedRead _ _ := rfl
  writeOperand {s} active _ := by
    have noninactive : s ≠ 4 := by simpa [fixed] using active
    exact ⟨rfl, by simp [stored, noninactive]⟩
  scalarIndex _ _ _ _ := rfl
  valueOperand _ _ _ _ := rfl

private def serialStructure (values : Rank 7 → Int) : SerialStructure carrier (fixed values) where
  toLinked := link values
  oneThread := ⟨0, by intro i nonzero _; simp [fixed, nonzero]⟩
  exactPo {a b} _ _ := by
    by_cases z : b = 0
    · subst b; simp [fixed]
    · by_cases za : a = 0 <;> simp [fixed, z, za]
  sameSlot _ _ := rfl
  noAsw _ _ := by simp [fixed]

private def serial : Serial carrier (fixed datum) where
  toSerialStructure := serialStructure datum
  computedReads := by
    have allRanks : ∀ r : Rank 7, (fixed datum).active r = true → carrier.op r = .read →
        (link datum).readValue r = finalValue carrier.initial ((Carrier.prefix (fixed datum) r).map carrier.op) := by
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
      repeat' apply And.intro
      all_goals first | (intros; rfl) | (intro _ bad; cases bad)
    exact fun {r} => allRanks r

example : (script (fixed datum)).Sat := serial.canonicalSat

-- This rules out every assignment of RF and clocks for a wrong active read.
example : ¬ (script (fixed (fun i => if i = 5 then 8 else datum i))).Sat := by
  intro sat
  have agrees : (serialStructure (fun i => if i = 5 then 8 else datum i)).ReadsAgree :=
    (serialStructure _).scriptSat_iff.mp sat
  have read := @agrees 5 rfl rfl
  change (8 : Int) = -4 at read
  contradiction

-- No hand-authored read/write table is required for the synthetic carrier.
example : (script (synthesize carrier (fun i => i != 4) 0)).Sat :=
  (synthesized carrier (fun i => i != 4) 0 rfl).canonicalSat

-- Canonical RF skips the inactive competing store, and initialization does not use po.
example : (canonical carrier (fixed datum)).rf 5 = 2 ∧
    (canonical carrier (fixed datum)).rf 1 = 0 := ⟨rfl,rfl⟩

private def choices : Choices 8 :=
  ⟨fun i => match i.val with | 3 | 5 => 2 | 7 => 6 | _ => 0, fun i => i.val⟩

private theorem accepted : Passes (fixed datum) choices := by
  refine ⟨rfl, [true,true,true,true,true], ?_, rfl⟩
  rw [← Cached.evalChecks_eq]
  rfl

private theorem linkedPlan (file : Dynamics.Program) (labels : Labels) (id addr : Int) (rs : List (Rank 7)) :
    SegmentPlan carrier file labels id addr (entry id addr (rs.map carrier.op)) rs (entry id addr []) := by
  induction rs with
  | nil => exact .nil _
  | cons i rest ih => exact .cons (segment file labels id addr (carrier.op i) (rest.map carrier.op)) ih

-- The model must really pass the value check; keeping its selectors and
-- clocks while changing a primitive read value does not preserve acceptance.
example : ((fixed (fun i => if i = 5 then 8 else datum i)).witness choices).check
    (fixed datum).active (fixed datum).initial = false := rfl

-- The first read is linked to the initial value without an initial po edge.
example : (fixed datum).structural .po 0 1 = false ∧ choices.rf 1 = 0 ∧
    (link datum).readValue 1 = (link datum).writeValue 0 :=
  let h := (link datum).readAt accepted [] [2,3,5,6,7] 1 rfl rfl
  ⟨rfl,h.1,h.2.2.trans (link datum).initialValue.symm⟩

-- Row 4 exists but is inactive, so row 5 reads row 2, not row 4.
example : choices.rf (5 : Rank 7) = 2 ∧ (link datum).readValue 5 =
    finalValue carrier.initial ([1,2,3].map carrier.op) :=
  let h := (link datum).readAt accepted [1,2,3] [6,7] 5 rfl rfl
  ⟨h.1,h.2.2⟩

/-- One accepted model, one ranked carrier, and the actual Raw strong sequence.
Omit both the initial event and the inactive competing write from the reader. -/
example (file : Dynamics.Program) (labels : Labels) (id addr : Int) (m : Mem.Concrete.State)
    (h : Holds m id addr 8) :
    ∃ m', Replay file labels id addr ((entry id addr ops).at m) 8 ops [8,-4,-4,29]
        ((entry id addr []).at m') 29 ∧
      Run file labels ((entry id addr ops).at m) ["Load","Store","Load","Load","Store","Load"]
        ((entry id addr []).at m') ∧ Holds m' id addr 29 :=
  (link datum).agreement serial.canonicalPasses (linkedPlan file labels id addr (Carrier.rows (fixed datum))) h

end IntSlotExample
