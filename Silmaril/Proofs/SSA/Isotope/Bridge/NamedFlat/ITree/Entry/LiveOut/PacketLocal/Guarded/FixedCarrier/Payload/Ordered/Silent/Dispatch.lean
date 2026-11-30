module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.Defs
import Silmaril.Semantics.Elgot.Partition.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.Thms
import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Shape.Category.Iteration.Finite.CFG.Dependent.Native.ExitUB.Thms
import Mathlib.Tactic.FinCases

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Elgot (iter liftPure mapReturn partitionStep iter_partition iter_partition_outer)
open Silmaril.Elgot.ITree (Tree diverge iterate_fixpoint iterate_uniformity iterate_pure_loop vis_bind)
open LambdaSSA (Flat FiniteCFG)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Transfer region)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay
open LambdaSSA.UB.Overlay.Shape.Category (splitPayload)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration hiding Row Table
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (Head ConfigurationEnumeration StateTransition)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit Packets numberedInterface requestTypes encodeValue restoreAt bitValue)
open PayloadRecognition (packetValue)
open Identity (layout)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits)
open Syntax (Payload StatePrimitives)
open Relation (ReflTransGen)

attribute [local instance] requestTypes

universe v

variable {Φ : Type} {slots : List Bool} {A : Syntax.Ty}
  (p : Machine Φ slots A) (caller : Payload Bit)

local notation "g" => p.control (fun _ => false)

private def phaseAt {R : List Syntax.Ty} {A : Syntax.Ty} (q : Packet R) : Phase R A := ⟨.inr q⟩

set_option backward.isDefEq.respectTransparency false in
theorem scan_head (fuel : Nat) (q : Packet (layout slots)) :
    (p.scan caller fuel q).map Prod.snd = (g).scan caller fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    rw [Machine.scan]
    erw [LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Table.scan.eq_def]
    cases step : (g).step caller q with
    | inl next =>
      simpa only [step] using ih next
    | inr head =>
      simp only [step, Option.map_some]

theorem scan_path {fuel : Nat} {q origin : Packet (layout slots)}
    {head : Head (Recognize.signature Φ) (layout slots)}
    (found : p.scan caller fuel q = some (origin, head)) :
    ReflTransGen (fun a b => (g).step caller a = .inl b) q origin ∧ (g).step caller origin = .inr head := by
  induction fuel generalizing q with
  | zero => cases found
  | succ fuel ih =>
    rw [Machine.scan] at found
    cases step : (g).step caller q with
    | inl next =>
      rw [step] at found
      obtain ⟨path, ready⟩ := ih found
      exact ⟨.head step path, ready⟩
    | inr ready =>
      rw [step] at found
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨.refl, step⟩

private def silent (phase : Phase (layout slots) A) : Bool :=
  match phase.down with
  | .inl _ => false
  | .inr q => ((g).step caller q).isLeft

local notation "inner" => partitionStep (p.rawStep caller) (silent p caller)

private theorem inner_silent {q next : Packet (layout slots)} (step : (g).step caller q = .inl next) :
    inner (phaseAt q) = pure (.inr (phaseAt next)) := by
  simp [partitionStep, silent, phaseAt, Machine.rawStep, step]

private theorem inner_ready {q : Packet (layout slots)} {head : Head (Recognize.signature Φ) (layout slots)}
    (step : (g).step caller q = .inr head) :
    iter inner (phaseAt q) = headBody (p.returnPacket caller q) head := by
  rw [iter_partition_outer _ _ _ (by simp [silent, phaseAt, step])]
  simp [Machine.rawStep, phaseAt, step]

private theorem inner_path {q origin : Packet (layout slots)}
    (path : ReflTransGen (fun a b => (g).step caller a = .inl b) q origin) :
    iter inner (phaseAt q) = iter inner (phaseAt origin) := by
  induction path with
  | refl => rfl
  | @tail prev next _ edge ih =>
    refine ih.trans ?_
    rw [congrFun (iterate_fixpoint inner) (phaseAt prev), inner_silent p caller edge]
    simp only [pure_bind, Sum.elim_inr]

private theorem inner_exhausted (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots))
    (notFound : p.scan caller configs.configs.length q = none) :
    iter inner (phaseAt q) = diverge := by
  have exhausted : (g).scan caller configs.configs.length q = none := by
    rw [← scan_head p caller, notFound]
    rfl
  obtain ⟨path, start, hops, _⟩ := (g).exhausted_replay configs caller q exhausted
  let encode (i : ULift.{1} Nat) : Phase (layout slots) A := phaseAt (path i.down)
  let loop (i : ULift.{1} Nat) : Tree (Request Φ) ((Transfer Runtime ⊕ Phase (layout slots) A) ⊕ ULift.{1} Nat) :=
    pure (.inr ⟨i.down + 1⟩)
  have commute : (loop >=> liftPure (Sum.map id encode)) = (liftPure encode >=> inner) := by
    funext i
    change (pure (.inr ⟨i.down + 1⟩) >>= liftPure (Sum.map id encode)) = (pure (encode i) >>= inner)
    simp only [pure_bind, liftPure, Function.comp_apply, Sum.map_inr]
    exact (inner_silent p caller (hops i.down)).symm
  have same := congrFun (iterate_uniformity loop inner encode commute) ⟨0⟩
  change iter loop ⟨0⟩ = (pure (phaseAt (path 0)) >>= iter inner) at same
  rw [pure_bind, start] at same
  exact same.symm.trans (iterate_pure_loop (fun n : ULift.{1} Nat => ⟨n.down + 1⟩) ⟨0⟩)

theorem normalize (configs : ConfigurationEnumeration (layout slots)) :
    iter (p.rawStep caller) = iter (p.normalStep configs caller) := by
  rw [← iter_partition (p.rawStep caller) (silent p caller)]
  congr 1
  funext phase
  rcases phase with ⟨result | q⟩
  · rw [iter_partition_outer _ _ _ rfl]
    rfl
  · change iter inner (phaseAt q) = p.normalStep configs caller (phaseAt q)
    cases found : p.scan caller configs.configs.length q with
    | none =>
      rw [inner_exhausted p caller configs q found]
      simp only [Machine.normalStep, phaseAt, found]
    | some pair =>
      obtain ⟨origin, head⟩ := pair
      obtain ⟨path, ready⟩ := scan_path p caller found
      rw [inner_path p caller path, inner_ready p caller ready]
      simp only [Machine.normalStep, phaseAt, found]

variable {Φ : Type} {slots : List Bool} (p : PacketDispatch.Profile Φ slots) (caller : Payload Bit)

private theorem cast_value {A B : Syntax.Ty} (same : A = B) (value : Payload A) :
    (cast (congrArg Payload same) value).val = value.val := by
  cases same
  rfl

private theorem eval_cast {Γ : List Syntax.Ty} {A B : Syntax.Ty} (same : A = B)
    (e : Syntax.Expr Γ A) (env : Syntax.Bindings Γ) :
    (cast (congrArg (Syntax.Expr Γ) same) e).eval env =
      cast (congrArg Payload same) (e.eval env) := by
  cases same
  rfl

private theorem arm_value {Γ : List Syntax.Ty} (arm : Arm (layout slots)) (literal incoming : Bool) (env : Syntax.Bindings Γ) :
    encodeValue ULift.up ((arm.operand literal incoming).eval env).val =
      if (if arm.useLiteral then literal else incoming) then .inr .unit else .inl .unit := by
  rw [Arm.operand, eval_cast arm.typed.symm, cast_value arm.typed.symm]
  cases (if arm.useLiteral then literal else incoming) <;> rfl

open LiveBit (rawWithLiterals)


private theorem base_step (q : Packet (layout slots))
    (row : Identity.Row Φ (layout slots) ((layout slots).get q.1))
    (isRow : p q.1 = .base row) :
    p.rawStep caller (phaseAt q) = row.step caller q.2 := by
  simp only [Profile.rawStep, Machine.rawStep, phaseAt, LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Table.step, Machine.control, Profile.machine]
  erw [isRow]
  cases row with
  | jump target same =>
    simp only [Row.control, LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step, Identity.Row.step, Identity.jumpPacket]
    erw [eval_cast same.symm]
    rfl
  | ret tag bit typed fs =>
    simp only [Row.control, LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step, Identity.Row.guarded, Identity.Row.step, Identity.activeStep]
    change headBody (p.returnPacket caller q) (.exit tag false) = _
    simp only [headBody, Profile.returnPacket, isRow]
  | request op typed routes =>
    simp only [Row.control, LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step, Identity.Row.guarded, Identity.Row.step, Identity.activeStep]
    change headBody (p.returnPacket caller q) (.request op _ _) = _
    simp only [headBody]
    erw [eval_cast typed]
    rfl

private theorem case_eval {A : Syntax.Ty} (literals : Φ → Option Bool)
    {K : Type 1} (names : Fin ((layout slots).length + 2) ≃ K) (env : Env Runtime)
    (typed : A = Bit) (packet : Payload A) (opcode : Φ) (literal : Bool)
    (agrees : literals opcode = some literal) (left right : Arm (layout slots)) :
    (match splitPayload (cast (congrArg Payload typed) packet) with
     | .inl _ => pure (names (left.target.castAdd 2),
         .pair (if (if left.useLiteral then literal else false) then .inr .unit else .inl .unit) .unit)
     | .inr _ => pure (names (right.target.castAdd 2),
         .pair (if (if right.useLiteral then literal else true) then .inr .unit else .inl .unit) .unit)) =
    (region (rawWithLiterals literals) (extend env (.pair (encodeValue ULift.up packet.val) .unit))
      (Row.code (.bitCase typed opcode literal left right : Row Φ (layout slots) A)).erase >>= liftPure (restoreAt names)) := by
  subst A
  rcases packet with ⟨value, typed⟩
  cases typed with
  | inl t =>
    cases t
    cases literal <;> cases h : left.useLiteral <;> simp [Row.code, Arm.code, Flat.erase, Morphism.CaseSSA.erase, region,
      LambdaSSA.Semantics.Interaction.term, pure_bind, liftPure, Identity.restore_block, splitPayload, encodeValue, h, rawWithLiterals, agrees, bitValue]
  | inr t =>
    cases t
    cases literal <;> cases h : right.useLiteral <;> simp [Row.code, Arm.code, Flat.erase, Morphism.CaseSSA.erase, region,
      LambdaSSA.Semantics.Interaction.term, pure_bind, liftPure, Identity.restore_block, splitPayload, encodeValue, h, rawWithLiterals, agrees, bitValue]

theorem case_replay {K : Type 1} {A : Syntax.Ty} (m : Machine Φ slots A) (caller : Payload Bit)
    (names : Fin ((layout slots).length + 2) ≃ K) (literals : Φ → Option Bool) (i : Fin (layout slots).length)
    (typed : (layout slots).get i = Bit) (opcode : Φ) (literal : Bool) (left right : Arm (layout slots))
    (agrees : literals opcode = some literal)
    (rowEq : m.row i = (Row.bitCase typed opcode literal left right : Row Φ (layout slots) _).control) :
    m.RowReplay caller names literals i (Row.bitCase typed opcode literal left right).code := by
  intro packet env
  have run := case_eval literals names env typed packet opcode literal agrees left right
  change (m.rawStep caller ⟨.inr ⟨i, packet⟩⟩ >>= _) =
    (region (rawWithLiterals literals) (extend env (.pair (encodeValue ULift.up packet.val) .unit))
      (Row.bitCase typed opcode literal left right : Row Φ (layout slots) _).code.erase >>= _)
  have steps : (m.control (fun _ => false)).step caller ⟨i, packet⟩ =
      match splitPayload (cast (congrArg Payload typed) packet) with
      | .inl a => .inl ⟨left.target, (left.operand literal false).eval (((Syntax.emptyBindings.push caller).push packet).push a)⟩
      | .inr b => .inl ⟨right.target, (right.operand literal true).eval (((Syntax.emptyBindings.push caller).push packet).push b)⟩ := by
    change (m.row i).step (fun _ => false) ((Syntax.emptyBindings.push caller).push packet) = _
    rw [rowEq]
    simp only [Row.control, LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step]
    erw [eval_cast typed]
    simp only [Syntax.Expr.eval, Syntax.Bindings.push, Fin.cases_zero]
    cases splitPayload (cast (congrArg Payload typed) packet) <;> rfl
  have evaluated := congrArg (fun t : Tree (Request Φ) (K × Value Runtime) =>
    t >>= fun x => pure (Sum.inr (α := Transfer Runtime) x)) run
  rw [bind_assoc] at evaluated
  simp only [liftPure, Function.comp_apply, pure_bind] at evaluated
  rw [← evaluated]
  simp only [Machine.rawStep]
  erw [steps]
  cases splitPayload (cast (congrArg Payload typed) packet) <;>
    simp only [pure_bind, liftPure, Function.comp_apply, Sum.map_inr, encodePhase, arm_value]

theorem transfer_replay {κ K : Type 1} {P : FlatInstitution.Signature.{0, 0} κ} {A : Syntax.Ty}
    (m : Machine P.Instr slots A) (caller : Payload Bit)
    (names : Fin ((layout slots).length + 2) ≃ K) (literals : P.Instr → Option Bool)
    (i : Fin (layout slots).length) (row : Row P.Instr (layout slots) ((layout slots).get i))
    (supported : row.IsTransfer) (agrees : row.Agrees literals) (rowEq : m.row i = row.control) :
    m.RowReplay caller names literals i row.code := by
  cases row with
  | bitCase typed op bit l r => exact case_replay m caller names literals i typed op bit l r agrees rowEq
  | base base =>
    intro packet env
    have actual := Identity.row_replay (P := P) names i base literals agrees caller packet env
    cases base with
    | ret => cases supported
    | jump j typed =>
      have step : (m.control (fun _ => false)).step caller ⟨i, packet⟩ =
          .inl (Identity.jumpPacket j typed packet) := by
        change (m.row i).step (fun _ => false) ((Syntax.emptyBindings.push caller).push packet) = _
        rw [rowEq]
        simp only [Row.control, LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step]
        erw [eval_cast typed.symm]
        rfl
      simp only [Machine.rawStep]
      erw [step]
      simpa only [Identity.Row.step, pure_bind, liftPure, Function.comp_apply, Sum.map_inr,
        Identity.encodePhase, encodePhase, Row.code] using actual
    | request op typed routes =>
      have step : (m.control (fun _ => false)).step caller ⟨i, packet⟩ =
          .inr (.request op (cast (congrArg Payload typed) packet)
            (fun j reply => ⟨routes.dest j, cast (congrArg Payload (routes.typed j).symm) reply⟩)) := by
        change (m.row i).step (fun _ => false) ((Syntax.emptyBindings.push caller).push packet) = _
        rw [rowEq]
        simp only [Row.control, Identity.Row.guarded,
          LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.Dispatch.Row.step,
          LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Silent.evalHead]
        erw [eval_cast typed]
        rfl
      simp only [Machine.rawStep]
      erw [step]
      simpa only [headBody, Identity.Row.step, Identity.activeStep, bind_assoc, pure_bind, liftPure,
        Function.comp_apply, Sum.map_inr, Identity.encodePhase, encodePhase, Row.code] using actual

section Readback

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ} {seed : V}
  {names : Fin ((layout slots).length + 2) ≃ K} {source : CFG V K P.Instr}
  {literals : P.Instr → Option Bool} {fields : K → List (V × Silmaril.Ty κ)}
  {A : Syntax.Ty} (m : Machine P.Instr slots A)
  (admitted : Admission P (numberedInterface seed names) fields source)
  (codes : Fin (layout slots).length → Flat P.Instr ((layout slots).length + 2) 2)
  (readback : Recognize.NumberedReadback admitted ⟨.br 0 (.pair (.bv 0) .unit), codes⟩)
  (input : V → Value Runtime) (entry : Payload Bit)

local notation "instr" => rawWithLiterals literals
local notation "I" => numberedInterface (κ := κ) seed names
local notation "store" => fun (r : V × Nat) => input (Prod.fst r)
local notation "out" => fun q => FiniteCFG.packedTreeOutput (treeExitNumber (Interface.exits (I)) q)

include readback in
theorem named_tree_of_readback (configs : ConfigurationEnumeration (layout slots))
    (seedValue : input seed = encodeValue ULift.up entry.val)
    (rows : ∀ i, m.RowReplay entry names literals i (codes i)) :
    LiveOut.observeRaw instr (I).exits (fun k => (fields k).map Prod.fst) source input =
      m.tree configs entry ⟨0, entry⟩ := by
  have start : admitted.versioned.source.entry.evalJump (treeModel instr) store =
      pure (encodePhase names (phaseAt (A := A) (⟨0, entry⟩ : Packet (layout slots)))) := by
    rw [readback.entry_eval instr store (fun _ => encodeValue ULift.up entry.val) (fun _ => seedValue.symm)]
    simp only [Flat.erase, Morphism.CaseSSA.erase, region,
      LambdaSSA.Semantics.Interaction.term, pure_bind, phaseAt, encodePhase]
    exact congrArg pure (Identity.restore_block names 0 (.pair (encodeValue ULift.up entry.val) .unit))
  have transfer (phase : Phase (layout slots) A) :
      (m.rawStep entry phase >>= liftPure (Sum.map id (encodePhase names))) =
        mapReturn (CFG.Cyclic.stepSSA (treeModel instr) admitted.versioned.source.blocks store)
          (liftPure out) (encodePhase names phase) := by
    rcases phase with ⟨result | ⟨i, packet⟩⟩
    · simp only [Machine.rawStep, pure_bind, liftPure, Function.comp_apply, Sum.map_inl, id_eq]
      exact (readback.exit_eval instr store (packetValue result) result.1).symm
    · let env : Env Runtime := fun _ => .unit
      change _ = mapReturn (CFG.Cyclic.stepSSA (treeModel instr) admitted.versioned.source.blocks store)
        (liftPure out) (names (i.castAdd 2), Value.pair (encodeValue ULift.up packet.val) .unit)
      unfold mapReturn
      rw [readback.block_eval instr store env]
      simp only [bind_assoc, pure_bind, Sum.elim_inr, Function.comp_apply]
      exact rows i packet env
  exact (Guarded.observe_eq_of_steps (a := admitted) (input := store) _ (m.rawStep entry)
    (encodePhase names) start transfer).trans (congrFun (normalize m entry configs) _)

end Readback

section Named

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {seed first second : V} {names : Fin ((layout slots).length + 2) ≃ K} {source : CFG V K P.Instr}
  {literals : P.Instr → Option Bool}
  (ck : PacketDispatch.Checked (P := P) (slots := slots) (seed := seed) (first := first) (second := second)
    (names := names) source literals)
  (input : V → Value Runtime) (entry : Payload Bit)

local notation "instr" => rawWithLiterals literals
local notation "I" => numberedInterface (κ := κ) seed names
local notation "store" => fun (r : V × Nat) => input (Prod.fst r)
local notation "out" => fun q => FiniteCFG.packedTreeOutput (treeExitNumber (Interface.exits (I)) q)

theorem named_tree (configs : ConfigurationEnumeration (layout slots))
    (seedValue : input seed = encodeValue ULift.up entry.val) :
    LiveOut.observeRaw instr (I).exits (fun _ => [first, second]) source input =
      ck.profile.tree configs entry ⟨0, entry⟩ := by
  apply named_tree_of_readback ck.profile.machine ck.admitted _ ck.readback input entry configs seedValue
  intro i
  cases row : ck.profile i with
  | base base =>
    intro packet env
    change (ck.profile.rawStep entry ⟨.inr ⟨i, packet⟩⟩ >>= _) = _
    rw [show ck.profile.rawStep entry ⟨.inr ⟨i, packet⟩⟩ = _ from base_step ck.profile entry ⟨i, packet⟩ base row]
    have encode_eq : (encodePhase names : Phase (layout slots) PayloadType → _) = Identity.encodePhase names := by
      funext x
      rcases x with ⟨exit | q⟩ <;> rfl
    rw [encode_eq]
    exact Identity.row_replay names i base literals (by simpa [row, Row.Agrees] using ck.literals_agree i)
      entry packet env
  | bitCase typed opcode literal left right =>
    exact case_replay ck.profile.machine entry names literals i typed opcode literal left right
      (by simpa [row, Row.Agrees] using ck.literals_agree i)
      (by change (ck.profile i).control = _; rw [row])

end Named

open Silmaril.Elgot.ITree (ret vis out_ret out_vis out_diverge diverge_bind)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration (close_branch close_terminal)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (pack unpack)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent.Native (denote_exitContinuation)


section Machine

variable {A : Syntax.Ty} (m : Machine Φ slots A)

theorem tree_root (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots)) :
    m.tree configs caller q =
      match m.scan caller configs.configs.length q with
      | none => diverge
      | some (origin, .exit tag _) => ret (packedReturn (m.returnPacket caller origin tag))
      | some (_, .diverge) => diverge
      | some (_, .request f arg next) =>
        vis (.call f arg) (fun r => m.tree configs caller (next r.1 r.2)) := by
  cases found : m.scan caller configs.configs.length q with
  | none =>
    unfold Machine.tree
    rw [congrFun (iterate_fixpoint (m.normalStep configs caller))]
    simp only [Machine.normalStep, found, diverge_bind]
  | some pair =>
    obtain ⟨origin, head⟩ := pair
    unfold Machine.tree
    rw [congrFun (iterate_fixpoint (m.normalStep configs caller)) ⟨.inr q⟩]
    simp only [Machine.normalStep, found]
    cases head with
    | exit tag marked =>
      simp only [headBody, pure_bind, Sum.elim_inr]
      rw [congrFun (iterate_fixpoint (m.normalStep configs caller))]
      simp only [Machine.normalStep, pure_bind, Sum.elim_inl]
      rfl
    | diverge => simp only [headBody, diverge_bind]
    | request f arg next =>
      simp only [headBody, query, vis_bind, pure_bind, Sum.elim_inr]

private theorem decorate_return {σ : Type v} (prim : StatePrimitives Φ σ) (selected : Tag → Bool)
    (a : Packet (Exits A)) (s : σ) :
    decorateOn prim selected (WithTop.some {Outcome.ret a.1 a.2.val s}) A =
      if selected a.1 then ⊤ else WithTop.some {Outcome.ret a.1 a.2.val s} := by
  simp only [decorateOn, denote_exitContinuation]
  cases h : selected a.1 <;> simp [h, Behaviour.bind, Behaviour.possible]
  ext o
  cases o <;> simp [Outcome.bind, h]

theorem observe_step (configs : ConfigurationEnumeration (layout slots)) (q : Packet (layout slots))
    {σ : Type v} (prim : StatePrimitives Φ σ) (s : σ) (selected : Tag → Bool) :
    m.observeAt configs caller q prim s selected =
      match m.scan caller configs.configs.length q with
      | none => WithTop.some {Outcome.diverge}
      | some (origin, .exit tag _) =>
        if selected tag then ⊤ else WithTop.some {Outcome.ret tag (m.returnPacket caller origin tag).2.val s}
      | some (_, .diverge) => WithTop.some {Outcome.diverge}
      | some (_, .request f arg next) =>
        match prim f arg s with
        | .ret a t => let r := unpack a; m.observeAt configs caller (next r.1 r.2) prim t selected
        | .fault t => WithTop.some {Outcome.fault t}
        | .diverge => WithTop.some {Outcome.diverge} := by
  unfold Machine.observeAt
  rw [tree_root caller m configs q]
  have stop (tree : RunTree Φ) (o : Outcome 2 (RunTree Φ) σ)
      (row : treeStepOn prim tree s (constructorDecoder A) = terminalOn o) :
      observeOn prim tree s (constructorDecoder A) = WithTop.some {projectOn o} := by
    rw [observeOn]
    have terminal : feedbackOn prim (constructorDecoder A) (.block 0 (.atom tree) s) =
        WithTop.some {Feedback.external Loop LambdaSSA.UB.Overlay.Shape.TwoRequest.Exits o} := row
    rw [close_terminal terminal]
    simp
  have div : decorateOn prim selected
      (observeOn prim diverge s (constructorDecoder A)) A =
        WithTop.some {Outcome.diverge} := by
    rw [stop _ .diverge (by simp [treeStepOn])]
    simp [decorateOn, projectOn, Behaviour.bind, Behaviour.possible]
    ext o
    cases o <;> simp [Outcome.bind]
  cases found : m.scan caller configs.configs.length q with
  | none => exact div
  | some pair =>
    obtain ⟨origin, head⟩ := pair
    cases head with
    | diverge => exact div
    | exit tag marked =>
      let a := m.returnPacket caller origin tag
      have row : treeStepOn prim (ret (packedReturn a)) s (constructorDecoder A) =
          terminalOn (.ret a.1 (encodeValue (fun _ => diverge) a.2.val) s) := by
        simp only [treeStepOn, out_ret, Part.some_dom, ↓reduceDIte, Part.get_some, constructorDecoder_return]
      rw [stop _ _ row]
      change decorateOn prim selected
          (WithTop.some {Outcome.ret a.1 (encodeValue (fun _ => ()) (encodeValue (fun _ => diverge) a.2.val)) s}) _ = _
      rw [lower_lift, decorate_return]
      have tag_eq : a.1 = tag := by
        exact m.return_tag caller origin tag
      exact congrArg (fun i => if selected i then ⊤ else WithTop.some {Outcome.ret i a.2.val s}) tag_eq
    | request f arg next =>
      let k (r : Packet Packets) := m.tree configs caller (next r.1 r.2)
      have row : treeStepOn prim (vis (.call f arg) k) s (constructorDecoder A) =
        match prim f arg s with
        | .ret a t => WithTop.some {Outcome.ret (Feedback.internal Loop LambdaSSA.UB.Overlay.Shape.TwoRequest.Exits 0) (.atom (k (unpack a))) t}
        | .fault t => terminalOn (.fault t)
        | .diverge => terminalOn .diverge := by
        simp only [treeStepOn, out_vis, Part.some_dom, ↓reduceDIte, Part.get_some]
        cases prim f arg s <;> rfl
      cases h : prim f arg s with
      | ret a t =>
        rw [h] at row
        unfold observeOn
        have branch : feedbackOn prim (constructorDecoder A) (.block 0 (.atom (vis (.call f arg) k)) s) =
            WithTop.some {Outcome.ret (Feedback.internal Loop LambdaSSA.UB.Overlay.Shape.TwoRequest.Exits 0) (.atom (k (unpack a))) t} := row
        rw [close_branch branch]
        simp only [h, k]
      | fault t =>
        rw [h] at row
        rw [stop _ (.fault t) row]
        simp only [h]
        simp [decorateOn, projectOn, Behaviour.bind, Behaviour.possible]
        ext o
        cases o <;> simp [Outcome.bind]
      | diverge =>
        rw [h] at row
        rw [stop _ .diverge row]
        simp only [h]
        simp [decorateOn, projectOn, Behaviour.bind, Behaviour.possible]
        ext o
        cases o <;> simp [Outcome.bind]

end Machine

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
