module

import Silmaril.Semantics.FunctionBag.Footprint.Thms

/-! The #5652 caller/helper pattern with an additional shared interface row. -/

namespace Silmaril.Semantics.FunctionBag.Footprint.Example

private inductive ABI where
  | word | wide
  deriving DecidableEq

private inductive Effect where
  | read | write | clock
  deriving DecidableEq

private inductive Body where
  | entry | helper | shared | isolated

private def entry : FunctionId := ⟨0, 0⟩
private def helper : FunctionId := ⟨1, 0⟩
private def shared : FunctionId := ⟨2, 0⟩
private def isolated : FunctionId := ⟨3, 0⟩

private def callHelper : Import ABI Effect :=
  ⟨⟨"helper-call", (entry, 0), some helper⟩, "helper", .word, [.read, .write]⟩

private def askClock : Import ABI Effect :=
  ⟨⟨"clock-call", (helper, 1), none⟩, "clock", .word, [.clock]⟩

private def enterAlias : Export ABI Effect :=
  ⟨⟨"entry-alias", entry, none⟩, "entry_alias", .word, [.read, .write, .clock]⟩

private def offerHelper : Export ABI Effect :=
  ⟨⟨"from-entry", helper, some (entry, 0)⟩, "helper", .word, [.write]⟩

private def offerShared : Export ABI Effect :=
  ⟨⟨"shared", shared, none⟩, "shared", .word, []⟩

private def sharedWire : Wire := ⟨shared, 2, shared⟩

private def callerShape : Shape ABI Effect :=
  ⟨[entry, shared], [sharedWire], [callHelper], [enterAlias, offerShared], [.read, .write, .clock]⟩

private def providerShape : Shape ABI Effect :=
  ⟨[helper, shared], [sharedWire], [askClock], [offerHelper, offerShared], [.write, .clock]⟩

private def isolatedShape : Shape ABI Effect :=
  ⟨[isolated], [], [], [], []⟩

private def caller : Bag callerShape Body Unit :=
  ⟨fun f => if f.val = entry then .entry else .shared, []⟩

private def provider : Bag providerShape Body Unit :=
  ⟨fun f => if f.val = helper then .helper else .shared, []⟩

private def leaf : Bag isolatedShape Body Unit := ⟨fun _ => .isolated, [()]⟩

private def key (_ : FunctionId) : Body → Option String
  | .entry => some "entry"
  | .helper => some "helper"
  | .shared => some "shared"
  | .isolated => none

private def left := caller.footprint key
private def right := provider.footprint key
private def separate := leaf.footprint key

theorem unnamed_member :
    separate.shape.members = [isolated] ∧ separate.definitions = [] := by decide

private def placement (f : FunctionId) : Nat := 16 * f.owner

private def policy : LinkPolicy ABI Effect (FunctionId → Nat) where
  permits b := b.wire.caller.owner = 0 ∧ b.wire.target.owner = 1
  placed addr bindings :=
    ∀ b ∈ bindings, addr b.wire.caller + 8 ≤ addr b.wire.target

local instance : DecidablePred policy.permits :=
  fun b => inferInstanceAs (Decidable (b.wire.caller.owner = 0 ∧ b.wire.target.owner = 1))

local instance (addr : FunctionId → Nat) (bindings : List (Binding ABI Effect)) :
    Decidable (policy.placed addr bindings) :=
  inferInstanceAs (Decidable (∀ b ∈ bindings, addr b.wire.caller + 8 ≤ addr b.wire.target))

private def disjointJoin : Join left separate := ⟨by decide⟩

private def disjointLink : Linked disjointJoin policy :=
  ⟨⟨[], placement, by decide, by decide, by decide⟩, by decide⟩

theorem disjoint_composes :
    left.Disjoint separate ∧ left.join? separate = some disjointJoin ∧
    disjointJoin.link? policy placement [] = some disjointLink ∧
    disjointLink.view.shape.members = [entry, shared, isolated] ∧
    disjointLink.view.definitions = [⟨"entry", entry⟩, ⟨"shared", shared⟩] ∧
    disjointLink.view.shape.imports = [callHelper] ∧
    disjointLink.view.shape.exports = [enterAlias, offerShared] ∧
    disjointLink.view.shape.wires = [sharedWire] := by
  exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem disjoint_key_footprints : left.keys.Disjoint separate.keys :=
  disjoint_composes.1.keys_disjoint

private def namedJoin : Join left right := ⟨by decide⟩
private def binding : Binding ABI Effect := ⟨callHelper, offerHelper⟩

private def namedLink : Linked namedJoin policy :=
  ⟨⟨[binding], placement, by decide, by decide, by decide⟩, by decide⟩

/-- Shared rows occur once in the join. Flattening installs the cross-owner
wire, removes the helper import and ingress, and preserves the open clock. -/
theorem named_composes :
    "helper" ∈ left.symbols ∧ "helper" ∈ right.symbols ∧
    left.join? right = some namedJoin ∧
    namedJoin.link? policy placement [binding] = some namedLink ∧
    namedLink.view.shape.members = [entry, shared, helper] ∧
    namedLink.view.definitions = [⟨"entry", entry⟩, ⟨"shared", shared⟩, ⟨"helper", helper⟩] ∧
    namedLink.view.shape.imports = [askClock] ∧
    namedLink.view.shape.exports = [enterAlias, offerShared] ∧
    namedLink.view.shape.wires = [sharedWire, ⟨entry, 0, helper⟩] ∧
    namedLink.view.shape.effects = [.read, .write, .clock] := by
  exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem helper_dispatch : namedLink.view.shape.Allows entry (.internal 0 helper) :=
  namedLink.dispatch_allowed (move := .openPort "helper-call") ⟨callHelper, by decide, rfl, rfl⟩

private inductive Role where
  | consumer | provider

private inductive Phase where
  | inspect | link

private def resolutionPolicy :
    Silmaril.Semantics.Footprint.ResolutionPolicy String Role Phase (Binding ABI Effect) where
  roles phase source target := phase = .link ∧ source = .consumer ∧ target = .provider
  permits _ _ _ key b := key = b.required.symbol ∧ policy.permits b

theorem named_resolution :
    Silmaril.Semantics.Footprint.Resolution resolutionPolicy .link .consumer .provider
      left.keys right.keys "helper" binding := by
  have selected : binding ∈ namedLink.witness.bindings := List.mem_cons_self
  exact namedLink.resolution (resolutionPolicy := resolutionPolicy) (phase := .link)
    (consumer := .consumer) (provider := .provider) (binding := binding)
    selected (by decide) (by decide) ⟨rfl, rfl, rfl⟩
    ⟨rfl, namedLink.witness.permits binding selected⟩

theorem named_pair_shares_key :
    (caller, provider) ∈ Silmaril.Semantics.Footprint.relOn
      (fun bag : Bag callerShape Body Unit => (bag.footprint key).keys)
      (fun bag : Bag providerShape Body Unit => (bag.footprint key).keys)
      {views | "helper" ∈ views.1.Shared views.2} :=
  named_resolution.shared

theorem rejects_wrong_phase :
    ¬ Silmaril.Semantics.Footprint.Resolution resolutionPolicy .inspect .consumer .provider
      left.keys right.keys "helper" binding :=
  fun h => Phase.noConfusion h.roles.1

theorem rejects_wrong_role :
    ¬ Silmaril.Semantics.Footprint.Resolution resolutionPolicy .link .provider .provider
      left.keys right.keys "helper" binding :=
  fun h => Role.noConfusion h.roles.2.1

theorem rejects_definition_conflict :
    let renamed := { right with definitions := [⟨"helper", helper⟩, ⟨"other_shared", shared⟩] }
    renamed.Valid ∧ left.join? renamed = none :=
  ⟨by decide, rfl⟩

theorem rejects_export_conflict :
    let other := { right with
      definitions := [⟨"helper", helper⟩]
      shape := { right.shape with exports :=
        [offerHelper, { offerShared with cut := ⟨"other-export", helper, none⟩ }] } }
    other.Valid ∧ left.join? other = none :=
  ⟨by decide, rfl⟩

theorem rejects_import_conflict :
    let other := { right with shape := { right.shape with imports :=
      [{ askClock with cut := { askClock.cut with name := callHelper.cut.name } }] } }
    other.Valid ∧ left.join? other = none :=
  ⟨by decide, rfl⟩

private def badAbiProvider : Footprint ABI Effect :=
  { right with shape := { right.shape with exports := [{ offerHelper with abi := .wide },
    offerShared] } }

private def badAbiJoin : Join left badAbiProvider := ⟨by decide⟩

theorem rejects_bad_abi :
    badAbiJoin.link? policy placement [⟨callHelper, { offerHelper with abi := .wide }⟩] =
      none := by
  rfl

private def callerWithWire : Footprint ABI Effect :=
  { left with shape := { left.shape with wires := [sharedWire, ⟨entry, 0, shared⟩] } }

private def wireConflictJoin : Join callerWithWire right := ⟨by decide⟩

/-- The existing binding check accepts the ports. The flattened footprint
rejects a second closed target at the same caller and site. -/
theorem rejects_wire_conflict :
    planValid wireConflictJoin.view.shape [binding] ∧
    wireConflictJoin.link? policy placement [binding] = none :=
  ⟨by decide, rfl⟩

end Silmaril.Semantics.FunctionBag.Footprint.Example
