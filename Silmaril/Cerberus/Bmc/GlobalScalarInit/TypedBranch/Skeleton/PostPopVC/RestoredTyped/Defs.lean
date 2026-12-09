module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredModel.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3.Defs

/-! Two typed views of one restored witness. The observer authenticates live
producer identities, sorts and ground reads; this wire checks the scoped
references and agreement with the existing body and Boolean readout slices. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped

open Silmaril.Logic.Smt

structure Producer where
  binding : Nat
  slot : Nat
  root : Nat
  lhs : Nat

structure PointerRead where
  producer : Producer
  address : Nat
  leftProv : Int
  leftIndex : Int
  rightProv : Int
  rightIndex : Int

structure LoadedRead where
  producer : Producer
  left : Int
  right : Int

structure Readouts where
  pointer : PointerRead
  loaded : LoadedRead

structure Receipt where
  capture : Capture
  body1 : Body1.Join
  body3 : Body3.Join
  model : RestoredModel.Sample
  typed : Readouts

def decodeForm (form : SE) : Option Readouts := do
  let .list [.atom "restored-typed-v1",
    .list [.atom "pointer", .list [.atom "create", .atom "0"],
      .list [.atom "store", .atom "1", .atom "1", .atom "0"], .list [.atom "slot", pb, ps, pr],
      .list [.atom "reads", .list [.atom "lhs", pl, .atom lp, .atom li],
        .list [.atom "rhs", pa, .atom rp, .atom ri]]],
    .list [.atom "loaded", .list [.atom "path", .atom "1", .atom "0"],
      .list [.atom "slot", ib, is, ir],
      .list [.atom "reads", .list [.atom "lhs", il, .atom lv], .list [.atom "rhs", .atom rv]]]] := form
    | none
  return ⟨⟨⟨← nat pb, ← nat ps, ← nat pr, ← nat pl⟩,
    ← nat pa, ← lp.toInt?, ← li.toInt?, ← rp.toInt?, ← ri.toInt?⟩,
    ⟨⟨← nat ib, ← nat is, ← nat ir, ← nat il⟩, ← lv.toInt?, ← rv.toInt?⟩⟩

def decode (input : String) : Option Receipt := do
  if input.utf8ByteSize > 64 * 1024 then none else
    let some [c, b3, b1, m, t] := readForms input.toUTF8.data.toList | none
    return ⟨← PostPopVC.decodeForm c, ← Body1.decodeForm b1, ← Body3.decodeForm b3,
      ← RestoredModel.decodeForm m, ← decodeForm t⟩

def coordinates (r : Receipt) : Bool :=
  let p := r.typed.pointer.producer
  let l := r.typed.loaded.producer
  p.binding == 79 && p.slot == r.body1.bindingSlot && p.root == r.body1.bindingRoot &&
  p.lhs == r.body1.lhs && r.typed.pointer.address == r.body1.address &&
  l.binding == 76 && l.slot == r.body3.bindingSlot && l.root == r.body3.bindingRoot && l.lhs == r.body3.lhs

structure Linked (r : Receipt) where
  table : Array (Option Bool)
  model : RestoredModel.table r.capture r.model = some table
  roots : coordinates r = true
  check1 : Body1.check r.capture r.body1 = true
  check3 : Body3.check r.capture r.body3 = true
  prov : r.typed.pointer.leftProv = r.body1.field
  rightProv : r.typed.pointer.rightProv = r.typed.pointer.leftProv
  index : r.typed.pointer.leftIndex = r.typed.pointer.rightIndex
  literal : r.typed.loaded.left = r.body3.value
  rightLiteral : r.typed.loaded.right = r.typed.loaded.left
  bit1 : table[r.body1.vcRoot]? = some (some true)
  bit3 : table[r.body3.vcRoot]? = some (some true)

def link (r : Receipt) : Option (Linked r) :=
  match ht : RestoredModel.table r.capture r.model with
  | none => none
  | some t =>
    if h : coordinates r = true ∧ Body1.check r.capture r.body1 = true ∧
        Body3.check r.capture r.body3 = true ∧ r.typed.pointer.leftProv = r.body1.field ∧
        r.typed.pointer.rightProv = r.typed.pointer.leftProv ∧
        r.typed.pointer.leftIndex = r.typed.pointer.rightIndex ∧ r.typed.loaded.left = r.body3.value ∧
        r.typed.loaded.right = r.typed.loaded.left ∧
        t[r.body1.vcRoot]? = some (some true) ∧ t[r.body3.vcRoot]? = some (some true) then
      let ⟨hc, h1, h3, hp, hpr, ha, hl, hlr, hb1, hb3⟩ := h
      some ⟨t, ht, hc, h1, h3, hp, hpr, ha, hl, hlr, hb1, hb3⟩
    else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped
