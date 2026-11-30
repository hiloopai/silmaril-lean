module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.Payload.Ordered.Silent.Dispatch.LiveOutList.Callers.Institution.Opcode.Defs

public section

namespace Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode

open Silmaril.Isotope
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch
open Silmaril.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList
open LambdaSSA (Flat FiniteCFG)
open LambdaSSA.UB.Overlay.Shape.Category.FiniteIteration
open LetCase.LocallyNameless (Tm)
open Identity (layout)

variable {Φ Ψ : Type} {slots : List Bool} {lit : Φ → Option Bool} {k : Nat}
  (e : Φ ≃ Ψ)

private theorem reads_code {A : Syntax.Ty} {n : Nat} {avail : Available A n} (reads : Reads avail k) :
    (reads.code (Φ := Φ)).mapInstr e = reads.code (Φ := Ψ) := by
  induction reads with
  | nil => rfl
  | cons i expr known rest ih =>
    simp only [Reads.code, Tm.mapInstr, ih]

private theorem terminal_code {A : Syntax.Ty} {n d : Nat} {avail : Available A n}
    (body : Terminal lit k avail) :
    (body.renameOpcode e).code (d := d) = (body.code (d := d)).mapInstr e := by
  induction body with
  | finish tag reads =>
    simp only [Terminal.renameOpcode, Terminal.code, Flat.mapInstr, Tm.mapInstr, reads_code e reads]
  | write f bit agrees rest ih =>
    simp only [Terminal.renameOpcode, Terminal.code, Flat.mapInstr, Tm.mapInstr, ih]

private theorem arm_code {R : List Syntax.Ty} (arm : PacketDispatch.Arm R) :
    (arm.code (Φ := Φ)).mapInstr e = arm.code (Φ := Ψ) := rfl

private theorem row_code {A : Syntax.Ty} {R : List Syntax.Ty} (row : LiveOutList.Row R A lit k) :
    (row.renameOpcode e).code = row.code.mapInstr e := by
  cases row with
  | terminal body => simp only [LiveOutList.Row.renameOpcode, LiveOutList.Row.code, Flat.mapInstr, Tm.mapInstr, terminal_code e body]
  | transfer row supported agrees =>
    cases row with
    | base row =>
      cases row with
      | jump => rfl
      | request => rfl
      | ret => cases supported
    | bitCase typed f b left right =>
      simp only [LiveOutList.Row.renameOpcode, LiveOutList.Row.code, PacketDispatch.Row.code, Flat.mapInstr, Tm.mapInstr, arm_code]

theorem expected_rename (p : Profile slots lit k) :
    (p.renameOpcode e).expected = p.expected.mapInstr e :=
  congrArg₂ FiniteCFG.mk rfl (funext fun i => row_code e (p i))

end Silmaril.Proofs.Isotope.Bridge.NamedFlat.Entry.LiveOut.PacketLocal.Guarded.FixedCarrier.OrderedLiveOut.PacketDispatch.LiveOutList.Opcode
