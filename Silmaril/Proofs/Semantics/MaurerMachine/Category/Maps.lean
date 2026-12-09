module

public import Silmaril.Semantics.MaurerMachine.Category.Defs
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.EqToHom

public section

namespace Silmaril.Proofs.Semantics.MaurerMachine

open CategoryTheory Silmaril.Semantics.MaurerMachine
universe u

variable {H K : Machine.{u}}

theorem naturality (f : Machine.Hom H K) :
    f.stateFunctor ⋙ K.interpret = H.interpret ⋙ f.toHom.stateFunctor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y p
  apply heq_of_eq
  apply Word.Hom.ext
  change (p.word.map f.action).map K.op = (p.word.map H.op).map f.toHom.op
  rw [List.map_map, List.map_map,
    show K.op ∘ f.action = f.toHom.op ∘ H.op from funext (fun a => (f.map_op a).symm)]

theorem interpret_faithful (H : Machine.{u}) (h : Function.Injective H.op) :
    H.interpret.Faithful := by
  constructor
  intro x y p q he
  apply Word.Hom.ext
  apply List.map_injective_iff.mpr h
  exact congrArg Word.Hom.word he

theorem interpret_injective (s : H.StateObj) (h : H.interpret.Faithful) :
    Function.Injective H.op := by
  intro a b e
  let t : H.StateObj := H.step a s
  let p : s ⟶ t := ⟨[a], rfl⟩
  let q : s ⟶ t := ⟨[b], congrArg (fun o => H.computer.step o s) e.symm⟩
  have hm : H.interpret.map p = H.interpret.map q :=
    Word.Hom.ext (congrArg (fun o => [o]) e)
  have he : [a] = [b] := congrArg Word.Hom.word (h.map_injective hm)
  exact List.singleton_inj.mp he

theorem interpret_full (H : Machine.{u}) (h : Function.Surjective H.op) :
    H.interpret.Full := by
  constructor
  intro x y p
  obtain ⟨w, hw⟩ := List.map_surjective_iff.mpr h p.word
  have ha : H.run w x = y := by rw [H.run_eq, hw]; exact p.arrives
  exact ⟨⟨w, ha⟩, Word.Hom.ext hw⟩

theorem interpret_surjective (s : H.StateObj) (h : H.interpret.Full) :
    Function.Surjective H.op := by
  intro o
  let t : H.StateObj := H.computer.step o s
  let p : H.interpret.obj s ⟶ H.interpret.obj t := ⟨[o], rfl⟩
  obtain ⟨q, hq⟩ := h.map_surjective p
  have he : q.word.map H.op = [o] := congrArg Word.Hom.word hq
  have hm : o ∈ q.word.map H.op := he.symm ▸ List.mem_singleton_self o
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
  exact ⟨a, ha⟩

end Silmaril.Proofs.Semantics.MaurerMachine
