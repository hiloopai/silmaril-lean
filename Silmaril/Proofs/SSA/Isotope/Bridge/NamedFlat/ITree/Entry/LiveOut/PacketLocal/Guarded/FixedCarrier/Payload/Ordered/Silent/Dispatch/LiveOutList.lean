module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Defs

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat Silmaril.Isotope.Bridge.NamedFlat.Entry
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch (Machine)
open Silmaril.Elgot (liftPure)
open Silmaril.Elgot.ITree (Tree)
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Transfer region)
open LambdaSSA.UB.Overlay
open LiveBit (rawWithLiterals)
open Recognize (encodeValue bitValue)
open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA (Flat FiniteCFG)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration.CFG.Dependent (Packet)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands
  (ConfigurationEnumeration ReplyEnumeration)
open LambdaSSA.UB.Overlay.Shape.DependentRequestTree.NativeExtraction.OpenOperands.Payload (Exits exit_type)
open LambdaSSA.UB.Overlay.Shape.TwoRequest (Tag)
open Recognize (Bit numberedInterface requestTypes)
open Identity (layout)
open Syntax (Payload StatePrimitives Primitives)

attribute [local instance] requestTypes

universe v
variable {K : Type 1}

private def EnvAgrees {A : Syntax.Ty} {n : Nat} (avail : Available A n)
    (bindings : Syntax.Bindings [A, Bit]) (env : Env Runtime) : Prop :=
  ∀ (i : Fin n) expr, avail i = some expr → env i.val = Recognize.encodeValue ULift.up (expr.eval bindings).val

private theorem reads_eval {Φ : Type} {A : Syntax.Ty} {n k : Nat} {avail : Available A n}
    (reads : Reads avail k) (bindings : Syntax.Bindings [A, Bit]) (env : Env Runtime)
    (agrees : EnvAgrees avail bindings env) (lit : Φ → Option Bool) :
    LambdaSSA.Semantics.Interaction.term (rawWithLiterals lit) env (Morphism.CaseSSA.erase (reads.code (Φ := Φ))) =
      pure (encodeValue ULift.up (reads.output.eval bindings).val) := by
  induction reads with
  | nil => rfl
  | cons i expr known rest ih =>
    simp only [Reads.code, Reads.output, Morphism.CaseSSA.erase, LambdaSSA.Semantics.Interaction.term, ih, agrees i expr known, pure_bind,
      Syntax.Expr.eval]
    rfl

private theorem pushed_agrees {A : Syntax.Ty} {n : Nat} {avail : Available A n}
    (bindings : Syntax.Bindings [A, Bit]) (env : Env Runtime) (agrees : EnvAgrees avail bindings env)
    (bit : Bool) :
    EnvAgrees (avail.push bit) bindings (extend env (bitValue bit)) := by
  intro i expr h
  refine Fin.cases ?_ (fun j known => agrees j expr known) i h
  intro known
  have eq : bitExpr bit = expr := Option.some.inj known
  subst expr
  cases bit <;> rfl

private theorem terminal_eval {Φ : Type} {A : Syntax.Ty} {d n k : Nat} {lit : Φ → Option Bool}
    {avail : Available A n} (body : Terminal lit k avail) (bindings : Syntax.Bindings [A, Bit])
    (env : Env Runtime) (agrees : EnvAgrees avail bindings env) :
    region (rawWithLiterals lit) env (body.code (d := d)).erase =
      pure ((body.tag.natAdd d).val, encodeValue ULift.up (body.output.eval bindings).val) := by
  induction body generalizing env with
  | finish tag reads =>
    simp only [Terminal.code, Terminal.tag, Terminal.output, Flat.erase, Morphism.CaseSSA.erase, region,
      LambdaSSA.Semantics.Interaction.term, reads_eval reads bindings env agrees lit, pure_bind, Syntax.Expr.eval]
    rfl
  | write op bit agreesLiteral rest ih =>
    simp only [Terminal.code, Terminal.tag, Terminal.output, Flat.erase, Morphism.CaseSSA.erase, region,
      LambdaSSA.Semantics.Interaction.term, rawWithLiterals, agreesLiteral, pure_bind]
    exact ih (extend env (bitValue bit)) (pushed_agrees bindings env agrees bit)

private theorem entry_agrees {A : Syntax.Ty} (caller : Payload Bit) (incoming : Payload A)
    (env : Env Runtime) :
    EnvAgrees (available A) ((Syntax.emptyBindings.push caller).push incoming)
      (extend (extend (extend env (.pair (encodeValue ULift.up incoming.val) .unit))
        (encodeValue ULift.up incoming.val)) .unit) := by
  intro i expr h
  unfold available at h
  split at h
  · rename_i slotEq
    subst i
    split at h
    · rename_i typeEq
      cases typeEq
      obtain rfl := Option.some.inj h
      rfl
    · cases h
  · cases h

private theorem packet_value {k : Nat} (i : Tag) (a : Payload (resultType k)) :
    (packet i a).2.val = a.val := by
  have cast_value {B C : Syntax.Ty} (eq : B = C) (a : Payload B) :
      (cast (congrArg Payload eq) a).val = a.val := by
    cases eq
    rfl
  exact cast_value (exit_type (A := resultType k) i).symm a

private theorem terminal_row {Φ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
    (p : Profile slots lit k) (caller : Payload Bit)
    (names : Fin ((layout slots).length + 2) ≃ K) (i : Fin (layout slots).length)
    (body : Terminal lit k (available ((layout slots).get i))) (row : p i = .terminal body) :
    p.machine.RowReplay caller names lit i (.let₂ (.bv 0) body.code) := by
  intro incoming env
  let q : Packet (layout slots) := ⟨i, incoming⟩
  have eqStep : (p.machine.control (fun _ => false)).step caller q = .inr (.exit body.tag false) := by
    change (p i).control.step (fun _ => false) ((Syntax.emptyBindings.push caller).push incoming) = _
    rw [row]
    rfl
  simp only [PacketDispatch.Machine.rawStep]
  erw [eqStep]
  have result : p.machine.returnPacket caller q body.tag =
      packet body.tag (body.output.eval ((Syntax.emptyBindings.push caller).push incoming)) := by
    change p.returnPacket caller ⟨i, incoming⟩ body.tag = _
    unfold Profile.returnPacket Profile.output
    rw [row]
  simp only [PacketDispatch.headBody]
  rw [result]
  simp only [pure_bind, liftPure, Function.comp_apply, Sum.map_inr, PacketDispatch.encodePhase,
    Flat.erase, Morphism.CaseSSA.erase, region, LambdaSSA.Semantics.Interaction.term]
  have run := terminal_eval (d := (layout slots).length) body ((Syntax.emptyBindings.push caller).push incoming)
    _ (entry_agrees caller incoming env)
  have decoded : extend env (.pair (encodeValue ULift.up incoming.val) .unit) 0 =
      .pair (encodeValue ULift.up incoming.val) .unit := rfl
  simp only [Fin.val_zero, decoded]
  rw [run, pure_bind]
  unfold Recognize.restoreAt
  rw [dite_eq_left (body.tag.natAdd (layout slots).length).isLt]
  change (pure (Sum.inr (α := Transfer Runtime) (names (body.tag.natAdd (layout slots).length),
    encodeValue ULift.up (packet body.tag (body.output.eval ((Syntax.emptyBindings.push caller).push incoming))).2.val)) : Tree (Request Φ) _) = _
  rw [packet_value]

section Named

variable {κ V K : Type 1} [DecidableEq V] [DecidableEq K]
  {P : FlatInstitution.Signature.{0, 0} κ}
  {slots : List Bool} {seed : V} {names : Fin ((layout slots).length + 2) ≃ K}
  {registers : List V} {source target : CFG V K P.Instr} {literals : P.Instr → Option Bool}

theorem named_tree
    (ck : PacketDispatch.LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
    (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit) (store : V → Value Runtime)
    (seedValue : store seed = encodeValue ULift.up caller.val) :
    LiveOut.observeRaw (rawWithLiterals literals) (numberedInterface (κ := κ) seed names).exits
      (fun _ => registers) source store =
      ck.profile.machine.tree configs caller ⟨0, caller⟩ := by
  have rows (i : Fin (layout slots).length) :
      ck.profile.machine.RowReplay caller names literals i ((ck.profile i).code) := by
    cases row : ck.profile i with
    | transfer control supported agrees =>
      exact PacketDispatch.transfer_replay ck.profile.machine caller names literals i control supported agrees
        (by change (ck.profile i).control = _; rw [row]; rfl)
    | terminal body => exact terminal_row ck.profile caller names i body row
  have eq := PacketDispatch.named_tree_of_readback ck.profile.machine ck.admitted _ ck.readback store caller
    configs seedValue rows
  simpa [PacketDispatch.LiveOutList.fields, List.map_map, Function.comp_def] using eq

theorem observes
    (ck : PacketDispatch.LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
    (configs : ConfigurationEnumeration (layout slots)) (caller : Payload Bit) (store : V → Value Runtime)
    (seedValue : store seed = encodeValue ULift.up caller.val)
    {σ : Type v} (prim : StatePrimitives P.Instr σ) (s : σ) (selected : Tag → Bool) :
    PacketDispatch.LiveOutList.observeNamed source names registers store literals prim s selected =
      ck.profile.machine.observeAt configs caller ⟨0, caller⟩ prim s selected := by
  unfold PacketDispatch.LiveOutList.observeNamed PacketDispatch.Machine.observeAt
  rw [named_tree ck configs caller store seedValue]

variable [DecidableEq P.Instr]
  (lower : PacketDispatch.LiveOutList.Checked (P := P) (seed := seed) (names := names) registers source literals)
  (upper : PacketDispatch.LiveOutList.Checked (P := P) (seed := seed) (names := names) registers target literals)
  (configs : ConfigurationEnumeration (layout slots)) (replies : ReplyEnumeration (Recognize.signature P.Instr))
  (caller : Payload Bit) (store store' : V → Value Runtime) (selected selected' : Tag → Bool)

local notation "verdict" => PacketDispatch.LiveOutList.compare? (some lower) (some upper) configs replies caller store store' selected selected'
local notation "cutoff" => lower.profile.machine.productCutoff configs caller upper.profile.machine replies selected selected'

theorem accepts {σ : Type v} (yes : verdict = some true) (prim : StatePrimitives P.Instr σ) (s : σ) :
    PacketDispatch.LiveOutList.observeNamed source names registers store literals prim s selected ≤
      PacketDispatch.LiveOutList.observeNamed target names registers store' literals prim s selected' := by
  change (if Silent.matchesCaller caller (store seed) && Silent.matchesCaller caller (store' seed) then some (lower.profile.machine.checkProduct configs caller upper.profile.machine replies selected selected')
    else none) = _ at yes
  split at yes
  · rename_i gate
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp gate
    rw [observes lower configs caller store ((Silent.matchesCaller_iff _ _).mp left),
      observes upper configs caller store' ((Silent.matchesCaller_iff _ _).mp right)]
    exact lower.profile.machine.acceptance_sound configs caller upper.profile.machine replies selected selected'
      (Option.some.inj yes) prim s
  · cases yes

theorem rejects (no : verdict = some false) :
    ∃ (prim : Primitives P.Instr cutoff) (s : Fin cutoff),
      ¬ PacketDispatch.LiveOutList.observeNamed source names registers store literals prim s selected ≤
        PacketDispatch.LiveOutList.observeNamed target names registers store' literals prim s selected' := by
  change (if Silent.matchesCaller caller (store seed) && Silent.matchesCaller caller (store' seed) then some (lower.profile.machine.checkProduct configs caller upper.profile.machine replies selected selected')
    else none) = _ at no
  split at no
  · rename_i gate
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp gate
    obtain ⟨prim, s, bad⟩ := lower.profile.machine.rejection_witness configs caller upper.profile.machine
      replies selected selected' (Option.some.inj no)
    refine ⟨prim, s, ?_⟩
    rw [observes lower configs caller store ((Silent.matchesCaller_iff _ _).mp left),
      observes upper configs caller store' ((Silent.matchesCaller_iff _ _).mp right)]
    exact bad
  · cases no

end Named

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
