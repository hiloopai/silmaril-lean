module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Graph
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Thms

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Graph.Proofs
open AutoVP.PCode (Frame Node Action)
variable (l : Codec.Layout) (ks : List Nat)

private theorem input (f : Frame) (a : Node) : AutoFlat.read f (AutoFlat.operand a) = f.read a := by
  unfold AutoFlat.operand
  split <;> simp_all [AutoFlat.read,Frame.read]
  cases f.unique.lookup a.offset <;> rfl

private theorem output (u : Node) (f : Frame) (v : Nat) :
    AutoFlat.run l (AutoFlat.commit u) f 0 0 v = (do return Action.advance 0 (← f.write u v)) := by
  unfold AutoFlat.commit
  split <;> simp_all [AutoFlat.run,AutoFlat.advance,AutoFlat.follow,Frame.write,AutoFlat.put]
  all_goals first | rfl | simp [Functor.map, Except.map, bind, Except.bind] <;> split <;> rfl

theorem labels (xs : List Instruction) (f : Frame) :
    Graph.walk l ks (xs.map lower) f = AutoCalls.walk l ks xs f := by
  cases xs with
  | nil => simp [Graph.walk,AutoCalls.walk]
  | cons i rest =>
    cases i with
    | inl op =>
      simp only [List.map_cons,lower,Graph.walk,AutoCalls.walk,AutoFlat.label]
      congr 1
      funext a
      cases a with
      | stop flow => cases flow <;> rfl
      | advance n h =>
        simp only [← List.map_drop]
        exact labels (rest.drop n) h
    | inr op =>
      cases op <;> simp only [List.map_cons,lower,Graph.walk,AutoCalls.walk,effect,input,output]
      case rsp a =>
        cases f.read a with
        | error => rfl
        | ok v => exact labels rest {f with guest := {f.guest with rsp := v}}
      case word u a =>
        cases f.read a with
        | error => rfl
        | ok addr =>
          simp only [bind,Except.bind,Except.mapError]
          cases Calls.loadWord l f.caller addr with
          | error => rfl
          | ok pair =>
            simp only
            cases Frame.write {f with caller := pair.2} u pair.1 with
            | error => rfl
            | ok h => exact labels rest h
termination_by xs.length

theorem step (b : AutoCalls.Block) (s : Calls.Machine) :
    Graph.step l (block b) s = AutoCalls.step l b s := by
  simp only [Graph.step,block,labels,AutoCalls.step]
  rfl

theorem program (bs : List AutoCalls.Block) :
    Graph.execute l (ofFlat bs) = AutoCalls.execute l bs := by
  unfold Graph.execute AutoCalls.execute ofFlat
  congr 1
  funext pc s
  unfold Calls.lookup
  rw [List.filter_map]
  have address (b : AutoCalls.Block) : (block b).address = b.address := rfl
  simp only [Function.comp_def,address]
  cases bs.filter (fun b => b.address == pc) with
  | nil => rfl
  | cons b rest =>
    cases rest with
    | nil => exact step l b s
    | cons => rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Graph.Proofs
