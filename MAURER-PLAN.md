# Maurer public interface

Import Silmaril.Semantics.MaurerMachine.Defs (or .Thms).
Namespace Silmaril.Semantics.MaurerMachine. Use sibling topics, e.g.
MaurerExamples, MaurerUB, MaurerWP, MaurerISA, MaurerInstitution.
Core uses Mathlib, Type u throughout (Type for most examples).

* Computer fields M B : Type u, S : Set (M → B), O : Set (↥S → ↥S),
  base_nontrivial : Nontrivial B,
  splice : ∀ s t : ↥S, ∀ v : M → B, (∀ m, v m = s.val m ∨ v m = t.val m) → v ∈ S,
  finiteDiff : ∀ s t : ↥S, {m | s.val m ≠ t.val m}.Finite
* C.State := ↥C.S, C.Op := ↥C.O, C.step (o : C.Op) (s : C.State) := o.val s,
  C.run (w : List C.Op) (s : C.State) (left to right).
  C.inputRegion, C.outputRegion take arbitrary C.State → C.State.
* Machine fields computer : Computer, memory_nonempty : Nonempty computer.M, A : Type u,
  interp : A → computer.Op × computer.M,
  encode : Bool → computer.B, encode_injective : Function.Injective encode,
  reply_valid : ∀ a (s : computer.State), ∃ b, s.val (interp a).2 = encode b.
  H.State := H.computer.State, H.op a := (H.interp a).1,
  H.cell a := (H.interp a).2, H.step a s := H.computer.step (H.op a) s,
  H.reply a s : Bool (post-step, noncomputable),
  H.run (w : List H.A) (s : H.State), H.replies w s : List Bool.
* In .Category.Defs / .Category.Thms, same namespace,
  Computer.Hom C D fields state : C.State → D.State, op : C.Op → D.Op,
  map_step : ∀ o s, state (C.step o s) = D.step (op o) (state s).
  Machine.Hom H K fields toHom : Computer.Hom H.computer K.computer,
  action : H.A → K.A, map_op : ∀ a, toHom.op (H.op a) = K.op (action a),
  map_reply : ∀ a s, H.reply a s = K.reply (action a) (toHom.state s).
  Mathlib Category instances on Computer, Machine, C.StateObj and H.StateObj
  (type synonyms for states). Word morphisms have .word and .arrives.
