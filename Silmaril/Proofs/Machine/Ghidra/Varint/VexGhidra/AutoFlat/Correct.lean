module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Defs

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat
open Vex
open AutoVP.PCode (Frame Action Node Op)
open Codec (Layout State)

namespace Proofs

theorem helpers (src : String) (w d a b : Nat) :
    helper (helperName src) w d a b = AutoVP.PCode.arithmetic src w d a b := by
  unfold helperName
  split <;> simp_all [helper, AutoVP.PCode.arithmetic]

theorem standard (src name : String) (w d a b : Nat) (h : native src w = some name) :
    compute w a b (.op name [.tmp 1,.tmp 0]) = AutoVP.PCode.arithmetic src w d a b := by
  unfold native at h
  split at h <;> cases h <;> first | rfl | simp [compute, evalOp, AutoVP.PCode.arithmetic]

theorem widening (src name : String) (w d a b : Nat) (h : widen src w d = some name) :
    compute w a b (.op name [.tmp 1]) = AutoVP.PCode.arithmetic src w d a b := by
  unfold widen at h
  split at h <;> cases h <;> rfl

theorem scalarRun (src : String) (w d a b : Nat) (l : Layout) (f : Frame)
    (k : Frame → Nat → Except Fault Action) :
    result l f w a b (scalar src w d) k =
      (AutoVP.PCode.arithmetic src w d a b >>= k f) := by
  by_cases hc : src = "COPY"
  · subst src; rfl
  · cases h : native src w with
    | none =>
      cases hw : widen src w d with
      | none => simp [scalar, hc, h, hw, result, compute, helpers]
      | some name => simp [scalar, hc, h, hw, result, widening src name w d a b hw]
    | some name => simp [scalar, hc, h, result, standard src name w d a b h]

theorem input (f : Frame) (x : Node) : read f (operand x) = f.read x := by
  unfold operand
  split <;> simp_all [read, Frame.read]
  cases f.unique.lookup x.offset <;> rfl

theorem output (l : Layout) (u : Node) (f : Frame) (a b v : Nat) :
    run l (commit u) f a b v = (do return Action.advance 0 (← f.write u v)) := by
  unfold commit
  split <;> simp_all [run, advance, follow, Frame.write, put]
  all_goals first | rfl |
    simp only [Functor.map, Except.map, Bind.bind, Except.bind]
    cases f.guest.write u.offset u.bits v <;> rfl

theorem transfer (f : Frame) (x : Node) : follow f (edge x) = AutoVP.PCode.jump f x := by
  unfold edge AutoVP.PCode.jump
  split <;> rfl

theorem label (l : Layout) (i : Op) (f : Frame) :
    run l (lower i) f 0 0 0 = AutoVP.PCode.step l i f := by
  unfold lower AutoVP.PCode.step
  split <;> simp_all [run, input, transfer, advance, bind, result, output] <;> try rfl
  case h_4 => split <;> rfl
  case h_5 | h_6 =>
    split <;> simp_all [run, result, input, output, follow] <;> rfl
  case h_9 =>
    unfold alu
    split <;> simp_all [bind, run, input, scalarRun, output] <;> rfl

theorem labels (l : Layout) (xs : List Op) (f : Frame) :
    walk l (xs.map lower) f = AutoVP.PCode.walk l xs f := by
  cases xs with
  | nil => simp [walk, AutoVP.PCode.walk]
  | cons i is =>
    rw [List.map_cons, walk, AutoVP.PCode.walk, label]
    congr 1
    funext act
    cases act with
    | stop => rfl
    | advance n h =>
      simp only [← List.map_drop]
      exact labels l (is.drop n) h
termination_by xs.length

theorem program (bs : List (Nat × List Op)) (l : Layout) (n pc : Nat) (g : Guest) (s : State) :
    AutoFlat.execute (bs.map block) l n pc g s = AutoVP.PCode.execute bs l n pc g s := by
  induction n generalizing pc g s with
  | zero => rfl
  | succ n ih =>
    rw [AutoFlat.execute, AutoVP.PCode.execute, List.find?_map]
    simp only [Function.comp_def, block]
    cases bs.find? (fun b => b.1 == pc) <;> simp [block, labels, ih]
    congr 1
