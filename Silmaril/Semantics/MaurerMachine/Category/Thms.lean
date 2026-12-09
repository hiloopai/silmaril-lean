module

public import Silmaril.Semantics.MaurerMachine.Category.Defs
public import Mathlib.CategoryTheory.Category.Cat
import Silmaril.Proofs.Semantics.MaurerMachine.Category.Maps

/-! The assignment of word categories is functorial. Interpretation is a
natural transformation between the two assignments on named machines. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerMachine

open CategoryTheory
universe u

namespace Word

variable {X L : Type u} {step : L → X → X} {s t v : Obj step}

@[simp] theorem id_word (s : Obj step) : (𝟙 s : s ⟶ s).word = [] := rfl

@[simp] theorem comp_word (p : s ⟶ t) (q : t ⟶ v) :
    (p ≫ q).word = p.word ++ q.word := rfl

theorem eq_iff_word_eq (p q : s ⟶ t) : p = q ↔ p.word = q.word :=
  ⟨congrArg Hom.word, Hom.ext⟩

/-- Every word gives a path. No two distinct words are identified. -/
def path (step : L → X → X) (s : Obj step) (w : List L) :
    s ⟶ (show Obj step from run step w s) := ⟨w, rfl⟩

end Word

namespace Computer

variable {C D E : Computer.{u}}

theorem Hom.map_run (f : Hom C D) (w : List C.Op) (s : C.State) :
    f.state (C.run w s) = D.run (w.map f.op) (f.state s) :=
  Word.map_run _ _ _ _ f.map_step _ _

@[simp] theorem Hom.map_word (f : Hom C D) {s t : C.StateObj} (p : s ⟶ t) :
    (f.stateFunctor.map p).word = p.word.map f.op := rfl

theorem stateFunctor_id (C : Computer.{u}) :
    Hom.stateFunctor (𝟙 C) = 𝟭 C.StateObj :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ p =>
    heq_of_eq (Word.Hom.ext (List.map_id p.word))

theorem stateFunctor_comp (f : C ⟶ D) (g : D ⟶ E) :
    Hom.stateFunctor (f ≫ g) = Hom.stateFunctor f ⋙ Hom.stateFunctor g :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (Word.Hom.ext (by simp only [Functor.comp_map, Hom.map_word, List.map_map]; rfl))

/-- The functor assigning operation-word categories. -/
def executions : Computer.{u} ⥤ Cat.{u, u} where
  obj C := Cat.of C.StateObj
  map f := (Hom.stateFunctor f).toCatHom
  map_id C := Cat.ext (stateFunctor_id C)
  map_comp f g := Cat.ext (stateFunctor_comp f g)

end Computer

namespace Machine

variable {H K J : Machine.{u}}

theorem Hom.map_run (f : Hom H K) (w : List H.A) (s : H.State) :
    f.toHom.state (H.run w s) = K.run (w.map f.action) (f.toHom.state s) :=
  Word.map_run _ _ _ _ f.map_step _ _

theorem Hom.map_replies (f : Hom H K) (w : List H.A) (s : H.State) :
    H.replies w s = K.replies (w.map f.action) (f.toHom.state s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, replies, f.map_reply, ih, f.map_step]

@[simp] theorem Hom.map_word (f : Hom H K) {s t : H.StateObj} (p : s ⟶ t) :
    (f.stateFunctor.map p).word = p.word.map f.action := rfl

theorem stateFunctor_id (H : Machine.{u}) :
    Hom.stateFunctor (𝟙 H) = 𝟭 H.StateObj :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ p =>
    heq_of_eq (Word.Hom.ext (List.map_id p.word))

theorem stateFunctor_comp (f : H ⟶ K) (g : K ⟶ J) :
    Hom.stateFunctor (f ≫ g) = Hom.stateFunctor f ⋙ Hom.stateFunctor g :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (Word.Hom.ext (by simp only [Functor.comp_map, Hom.map_word, List.map_map]; rfl))

/-- The functor assigning instruction-word categories. -/
def executions : Machine.{u} ⥤ Cat.{u, u} where
  obj H := Cat.of H.StateObj
  map f := (Hom.stateFunctor f).toCatHom
  map_id H := Cat.ext (stateFunctor_id H)
  map_comp f g := Cat.ext (stateFunctor_comp f g)

@[simp] theorem interpret_word (H : Machine.{u}) {s t : H.StateObj} (p : s ⟶ t) :
    (H.interpret.map p).word = p.word.map H.op := rfl

theorem interpret_naturality (f : Hom H K) :
    f.stateFunctor ⋙ K.interpret = H.interpret ⋙ f.toHom.stateFunctor :=
  Proofs.Semantics.MaurerMachine.naturality f

def interpretation : executions.{u} ⟶ forget ⋙ Computer.executions where
  app H := H.interpret.toCatHom
  naturality _ _ f := Cat.ext (interpret_naturality f)

theorem interpret_faithful (H : Machine.{u}) (h : Function.Injective H.op) :
    H.interpret.Faithful :=
  Proofs.Semantics.MaurerMachine.interpret_faithful H h

theorem interpret_full (H : Machine.{u}) (h : Function.Surjective H.op) :
    H.interpret.Full :=
  Proofs.Semantics.MaurerMachine.interpret_full H h

/-- A single state suffices to witness any alias or missing operation. -/
theorem interpret_faithful_iff (H : Machine.{u}) (s : H.State) :
    H.interpret.Faithful ↔ Function.Injective H.op :=
  ⟨Proofs.Semantics.MaurerMachine.interpret_injective s, H.interpret_faithful⟩

theorem interpret_full_iff (H : Machine.{u}) (s : H.State) :
    H.interpret.Full ↔ Function.Surjective H.op :=
  ⟨Proofs.Semantics.MaurerMachine.interpret_surjective s, H.interpret_full⟩

end Machine
end Silmaril.Semantics.MaurerMachine
