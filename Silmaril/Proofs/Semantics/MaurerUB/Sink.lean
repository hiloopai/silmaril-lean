module

public import Silmaril.Semantics.MaurerUB.Sink.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open Silmaril.Semantics
universe u

theorem sink_run {A X : Type u} (m : MaurerWP.Model A X) (w : List A) (s : Option X) :
    MaurerMachine.Word.run (MaurerUB.Sink.step m) w s = s.bind (MaurerWP.run m w) := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons a w ih =>
    change MaurerMachine.Word.run _ w (s.bind (m a)) = _
    rw [ih]
    cases s <;> rfl

open CategoryTheory Silmaril.Semantics.MaurerUB
variable (H : Machine.{u})

theorem sink_full : H.interpretSink.Full ↔ Function.Surjective H.op := by
  constructor
  · intro h o
    let x : H.SinkObj := none
    let p : H.interpretSink.obj x ⟶ H.interpretSink.obj x := ⟨[o], rfl⟩
    obtain ⟨q, hq⟩ := h.map_surjective p
    have hw : q.word.map H.op = [o] := congrArg MaurerMachine.Word.Hom.word hq
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (hw.symm ▸ List.mem_singleton_self o)
    exact ⟨a, ha⟩
  · intro cover
    constructor
    intro s t p
    obtain ⟨w, hw⟩ := List.map_surjective_iff.mpr cover p.word
    have r := MaurerMachine.Word.map_run (Sink.step H.step) (Sink.step H.computer.step)
      id H.op (fun _ _ => rfl) w s
    rw [hw] at r
    exact ⟨⟨w, r.trans p.arrives⟩, MaurerMachine.Word.Hom.ext hw⟩

theorem sink_faithful : H.interpretSink.Faithful ↔ Function.Injective H.op := by
  constructor
  · intro h a b eq
    let x : H.SinkObj := none
    let p : x ⟶ x := ⟨[a], rfl⟩
    let q : x ⟶ x := ⟨[b], rfl⟩
    have he : H.interpretSink.map p = H.interpretSink.map q :=
      MaurerMachine.Word.Hom.ext (congrArg (fun o => [o]) eq)
    exact List.singleton_inj.mp (congrArg MaurerMachine.Word.Hom.word (h.map_injective he))
  · intro inj
    constructor
    intro s t p q e
    exact MaurerMachine.Word.Hom.ext (List.map_injective_iff.mpr inj
      (congrArg MaurerMachine.Word.Hom.word e))

end Silmaril.Proofs.Semantics.MaurerUB
