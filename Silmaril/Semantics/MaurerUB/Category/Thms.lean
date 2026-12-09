module

public import Silmaril.Semantics.MaurerUB.Category.Defs
import Silmaril.Proofs.Semantics.MaurerUB.Maps
import Silmaril.Proofs.Semantics.MaurerUB.Interpretation

/-! Embedding commutes with forgetting, interpretation and transport of paths.
The equations of functors cover objects as well as morphisms. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

namespace Word

variable {A X : Type u} (f : A → X → X)

theorem embed_unembed : embed f ⋙ unembed f = 𝟭 _ := rfl

theorem unembed_embed : unembed f ⋙ embed f = 𝟭 _ := rfl

def embedFullyFaithful : (embed f).FullyFaithful where
  preimage p := (unembed f).map p
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (embed f).Full := (embedFullyFaithful f).full
instance : (embed f).Faithful := (embedFullyFaithful f).faithful

variable {m n : MaurerWP.Model A X}

instance (h : MaurerWP.Submodel m n) : (inclusion h).Faithful where
  map_injective e := Hom.ext (congrArg (Hom.word (m := n)) e)

theorem inclusion_full_iff (h : MaurerWP.Submodel m n) : (inclusion h).Full ↔ m = n :=
  Proofs.Semantics.MaurerUB.inclusion_full_iff h

end Word

namespace Computer

variable {T U : MaurerMachine.Computer.{u}}

@[simp] theorem preimage_map (f : T ⟶ U) : preimage (embedding.map f) = f := rfl

@[simp] theorem map_preimage (f : total T ⟶ total U) : embedding.map (preimage f) = f := rfl

def fullyFaithful : embedding.{u}.FullyFaithful where
  preimage := preimage
  map_preimage := map_preimage
  preimage_map := preimage_map

instance : embedding.{u}.Full := fullyFaithful.full
instance : embedding.{u}.Faithful := fullyFaithful.faithful

theorem embed_naturality (f : MaurerMachine.Computer.Hom T U) :
    f.stateFunctor ⋙ Word.embed U.step =
      Word.embed T.step ⋙ Hom.stateFunctor (embedding.map f) := rfl

variable {C D E : Computer.{u}}

theorem Hom.map_run (f : Hom C D) (w : List C.Op) (s : C.State) :
    (C.run w s).map f.state = D.run (w.map f.op) (f.state s) :=
  Word.map_run _ _ _ _ f.map_step w s

theorem Hom.ub_iff (f : Hom C D) (w : List C.Op) (s : C.State) :
    D.run (w.map f.op) (f.state s) = none ↔ C.run w s = none := by
  simp [← f.map_run]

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

def executions : Computer.{u} ⥤ Cat.{u, u} where
  obj C := Cat.of C.StateObj
  map f := (Hom.stateFunctor f).toCatHom
  map_id C := Cat.ext (stateFunctor_id C)
  map_comp f g := Cat.ext (stateFunctor_comp f g)

end Computer

namespace Machine

variable {T U : MaurerMachine.Machine.{u}}

@[simp] theorem preimage_map (f : T ⟶ U) : preimage (embedding.map f) = f := rfl

@[simp] theorem map_preimage (f : total T ⟶ total U) : embedding.map (preimage f) = f := rfl

def fullyFaithful : embedding.{u}.FullyFaithful where
  preimage := preimage
  map_preimage := map_preimage
  preimage_map := preimage_map

instance : embedding.{u}.Full := fullyFaithful.full
instance : embedding.{u}.Faithful := fullyFaithful.faithful

theorem embed_naturality (f : MaurerMachine.Machine.Hom T U) :
    f.stateFunctor ⋙ Word.embed U.step =
      Word.embed T.step ⋙ Hom.stateFunctor (embedding.map f) := rfl

variable {H K J : Machine.{u}}

theorem Hom.map_run (f : Hom H K) (w : List H.A) (s : H.State) :
    (H.run w s).map f.toHom.state = K.run (w.map f.action) (f.toHom.state s) :=
  Word.map_run _ _ _ _ f.map_step w s

theorem Hom.ub_iff (f : Hom H K) (w : List H.A) (s : H.State) :
    K.run (w.map f.action) (f.toHom.state s) = none ↔ H.run w s = none := by
  simp [← f.map_run]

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

def executions : Machine.{u} ⥤ Cat.{u, u} where
  obj H := Cat.of H.StateObj
  map f := (Hom.stateFunctor f).toCatHom
  map_id H := Cat.ext (stateFunctor_id H)
  map_comp f g := Cat.ext (stateFunctor_comp f g)

theorem Hom.map_replies (f : Hom H K) (w : List H.A) (s : H.State) :
    H.replies w s = K.replies (w.map f.action) (f.toHom.state s) :=
  Proofs.Semantics.MaurerUB.map_replies f w s

theorem embedding_forget :
    embedding.{u} ⋙ forget = MaurerMachine.Machine.forget ⋙ Computer.embedding := rfl

theorem embed_interpret (T : MaurerMachine.Machine.{u}) :
    Word.embed T.step ⋙ (total T).interpret = T.interpret ⋙ Word.embed T.computer.step := rfl

@[simp] theorem interpret_word (H : Machine.{u}) {s t : H.StateObj} (p : s ⟶ t) :
    (H.interpret.map p).word = p.word.map H.op := rfl

theorem interpret_naturality (f : Hom H K) :
    f.stateFunctor ⋙ K.interpret = H.interpret ⋙ f.toHom.stateFunctor :=
  Proofs.Semantics.MaurerUB.naturality f

def interpretation : executions.{u} ⟶ forget ⋙ Computer.executions where
  app H := H.interpret.toCatHom
  naturality _ _ f := Cat.ext (interpret_naturality f)

/-- On successful paths only operations defined somewhere require a name. -/
theorem interpret_full_iff (H : Machine.{u}) :
    H.interpret.Full ↔ ∀ o s t, H.computer.step o s = some t → ∃ a, H.op a = o :=
  Proofs.Semantics.MaurerUB.interpret_full_iff H

/-- Only aliases of operations defined somewhere obstruct faithfulness. -/
theorem interpret_faithful_iff (H : Machine.{u}) :
    H.interpret.Faithful ↔ ∀ a b s t, H.step a s = some t → H.op a = H.op b → a = b :=
  Proofs.Semantics.MaurerUB.interpret_faithful_iff H

end Machine
end Silmaril.Semantics.MaurerUB
