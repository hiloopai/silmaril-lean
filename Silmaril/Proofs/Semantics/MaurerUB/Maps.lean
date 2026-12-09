module

public import Silmaril.Semantics.MaurerUB.Category.Defs

public section

namespace Silmaril.Proofs.Semantics.MaurerUB

open CategoryTheory Silmaril.Semantics Silmaril.Semantics.MaurerUB
universe u

theorem inclusion_full_iff {A X : Type u} {m n : MaurerWP.Model A X}
    (h : MaurerWP.Submodel m n) : (Word.inclusion h).Full ↔ m = n := by
  constructor
  · intro full
    apply h.antisymm
    intro a s t e
    let p : (Word.inclusion h).obj s ⟶ (Word.inclusion h).obj t :=
      ⟨[a], (MaurerWP.run_singleton n a s).trans e⟩
    obtain ⟨q, hq⟩ := full.map_surjective p
    have hw : q.word = [a] := congrArg Word.Hom.word hq
    simpa [hw] using q.arrives
  · rintro rfl
    exact ⟨fun p => ⟨p, rfl⟩⟩

variable {H K : Machine.{u}}

theorem map_replies (f : Machine.Hom H K) (w : List H.A) (s : H.State) :
    H.replies w s = K.replies (w.map f.action) (f.toHom.state s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, Machine.replies, Machine.replies, ← f.map_step]
    cases e : H.step a s with
    | none => rfl
    | some t =>
      have b := f.map_reply a s
      simp only [Machine.reply, ← f.map_step, e, Option.map_some, Option.some.injEq] at b
      simp only [Option.bind_some, Option.map_some, b, ih]

theorem naturality (f : Machine.Hom H K) :
    f.stateFunctor ⋙ K.interpret = H.interpret ⋙ f.toHom.stateFunctor := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y p
  apply heq_of_eq
  apply Word.Hom.ext
  change (p.word.map f.action).map K.op = (p.word.map H.op).map f.toHom.op
  rw [List.map_map, List.map_map,
    show K.op ∘ f.action = f.toHom.op ∘ H.op from funext (fun a => (f.map_op a).symm)]

end Silmaril.Proofs.Semantics.MaurerUB
