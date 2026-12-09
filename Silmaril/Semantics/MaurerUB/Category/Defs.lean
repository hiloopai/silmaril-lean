module

public import Silmaril.Semantics.MaurerUB.Thms
public import Silmaril.Semantics.MaurerMachine.Category.Thms

/-! Strict semantic maps preserve and reflect UB. The execution categories
retain exactly successful words between admissible states. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

namespace Word

variable {A B X Y : Type u} (m : MaurerWP.Model A X)

@[implicit_reducible] def Obj (_m : MaurerWP.Model A X) := X

@[ext] structure Hom (s t : Obj m) where
  word : List A
  arrives : MaurerWP.run m word s = some t

instance : Category (Obj m) where
  Hom := Hom m
  id _ := ⟨[], rfl⟩
  comp p q := ⟨p.word ++ q.word, (MaurerWP.run_append_some ..).mpr ⟨_, p.arrives, q.arrives⟩⟩
  id_comp _ := rfl
  comp_id p := Hom.ext (List.append_nil p.word)
  assoc p q r := Hom.ext (List.append_assoc p.word q.word r.word)

def functor (n : MaurerWP.Model B Y) (f : X → Y) (g : A → B)
    (h : ∀ a s, (m a s).map f = n (g a) (f s)) : Obj m ⥤ Obj n where
  obj := f
  map p := ⟨p.word.map g, (map_run m n f g h _ _).symm.trans (congrArg (Option.map f) p.arrives)⟩
  map_id _ := rfl
  map_comp _ _ := Hom.ext List.map_append

/-- Refinement includes every successful path, with its original labels. -/
def inclusion {m n : MaurerWP.Model A X} (h : MaurerWP.Submodel m n) : Obj m ⥤ Obj n where
  obj := id
  map p := ⟨p.word, h.run p.arrives⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def embed (f : A → X → X) : MaurerMachine.Word.Obj f ⥤ Obj (MaurerWP.total f) where
  obj := id
  map p := ⟨p.word, (MaurerWP.run_total f _ _).trans (congrArg some p.arrives)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def unembed (f : A → X → X) : Obj (MaurerWP.total f) ⥤ MaurerMachine.Word.Obj f where
  obj := id
  map p := ⟨p.word, Option.some.inj ((MaurerWP.run_total f _ _).symm.trans p.arrives)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Word

namespace Computer

abbrev StateObj (C : Computer.{u}) := Word.Obj C.step

@[ext] structure Hom (C D : Computer.{u}) where
  state : C.State → D.State
  op : C.Op → D.Op
  map_step : ∀ o s, (C.step o s).map state = D.step (op o) (state s)

instance : Category Computer.{u} where
  Hom := Hom
  id _ := ⟨id, id, fun _ _ => congrFun Option.map_id _⟩
  comp f g := ⟨g.state ∘ f.state, g.op ∘ f.op, fun o s => by
    rw [← Option.map_map, f.map_step, g.map_step]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Hom.stateFunctor {C D : Computer.{u}} (f : Hom C D) : C.StateObj ⥤ D.StateObj :=
  Word.functor C.step D.step f.state f.op f.map_step

def embedding : MaurerMachine.Computer.{u} ⥤ Computer.{u} where
  obj := total
  map f := ⟨f.state, MaurerMachine.Computer.Hom.op f, fun o s => congrArg some (f.map_step o s)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def preimage {C D : MaurerMachine.Computer.{u}} (f : total C ⟶ total D) : C ⟶ D :=
  ⟨f.state, Hom.op f, fun o s => Option.some.inj (f.map_step o s)⟩

end Computer

namespace Machine

abbrev StateObj (H : Machine.{u}) := Word.Obj H.step

@[ext] structure Hom (H K : Machine.{u}) where
  toHom : Computer.Hom H.computer K.computer
  action : H.A → K.A
  map_op : ∀ a, toHom.op (H.op a) = K.op (action a)
  map_reply : ∀ a s, H.reply a s = K.reply (action a) (toHom.state s)

instance : Category Machine.{u} where
  Hom := Hom
  id H := ⟨𝟙 H.computer, id, fun _ => rfl, fun _ _ => rfl⟩
  comp {H} {K} {_} f g := ⟨(show H.computer ⟶ K.computer from f.toHom) ≫ g.toHom, g.action ∘ f.action,
    fun a => (congrArg g.toHom.op (f.map_op a)).trans (g.map_op _),
    fun a s => (f.map_reply a s).trans (g.map_reply _ _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def forget : Machine.{u} ⥤ Computer.{u} where
  obj := computer
  map f := f.toHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem Hom.map_step {H K : Machine.{u}} (f : Hom H K) (a : H.A) (s : H.State) :
    (H.step a s).map f.toHom.state = K.step (f.action a) (f.toHom.state s) := by
  rw [step, f.toHom.map_step, f.map_op, step]

def Hom.stateFunctor {H K : Machine.{u}} (f : Hom H K) : H.StateObj ⥤ K.StateObj :=
  Word.functor H.step K.step f.toHom.state f.action f.map_step

def interpret (H : Machine.{u}) : H.StateObj ⥤ H.computer.StateObj :=
  Word.functor H.step H.computer.step id H.op (fun _ _ => congrFun Option.map_id _)

def embedding : MaurerMachine.Machine.{u} ⥤ Machine.{u} where
  obj := total
  map f := ⟨Computer.embedding.map f.toHom, f.action, f.map_op,
    fun a s => congrArg some (f.map_reply a s)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def preimage {H K : MaurerMachine.Machine.{u}} (f : total H ⟶ total K) : H ⟶ K :=
  ⟨Computer.preimage f.toHom, f.action, f.map_op, fun a s => Option.some.inj (f.map_reply a s)⟩

end Machine
end Silmaril.Semantics.MaurerUB
