module

public import Mathlib.CategoryTheory.Functor.Basic
public import Silmaril.Semantics.MaurerMachine.Thms

/-! Categories of executions and of machines. Machine morphisms are semantic:
they transport states and labels, intertwine execution, and preserve replies. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerMachine

open CategoryTheory
universe u

namespace Word

variable {X L Y K : Type u}

/-- Tag the state space by its alphabet and transition function. -/
@[implicit_reducible] def Obj (_step : L → X → X) := X

/-- A morphism remembers the entire word, including repeated and identity steps. -/
@[ext] structure Hom (step : L → X → X) (s t : Obj step) where
  word : List L
  arrives : run step word s = t

instance (step : L → X → X) : Category (Obj step) where
  Hom := Hom step
  id _ := ⟨[], rfl⟩
  comp p q := ⟨p.word ++ q.word, by rw [run_append, p.arrives, q.arrives]⟩
  id_comp _ := rfl
  comp_id p := Hom.ext (List.append_nil p.word)
  assoc p q r := Hom.ext (List.append_assoc p.word q.word r.word)

/-- Relabel each letter of a path. The step equation transports its endpoint. -/
def functor (step : L → X → X) (next : K → Y → Y) (f : X → Y) (g : L → K)
    (h : ∀ l s, f (step l s) = next (g l) (f s)) : Obj step ⥤ Obj next where
  obj := f
  map p := ⟨p.word.map g, (map_run step next f g h _ _).symm.trans (congrArg f p.arrives)⟩
  map_id _ := rfl
  map_comp _ _ := Hom.ext List.map_append

end Word

namespace Computer

/-- Objects of the operation-word category. -/
abbrev StateObj (C : Computer.{u}) := Word.Obj C.step

/-- Homomorphism of operational semantics. No choice of a coordinate map is required. -/
@[ext] structure Hom (C D : Computer.{u}) where
  state : C.State → D.State
  op : C.Op → D.Op
  map_step : ∀ o s, state (C.step o s) = D.step (op o) (state s)

instance : Category Computer.{u} where
  Hom := Hom
  id _ := ⟨id, id, fun _ _ => rfl⟩
  comp f g := ⟨g.state ∘ f.state, g.op ∘ f.op,
    fun o s => (congrArg g.state (f.map_step o s)).trans (g.map_step _ _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Hom.stateFunctor {C D : Computer.{u}} (f : Hom C D) : C.StateObj ⥤ D.StateObj :=
  Word.functor C.step D.step f.state f.op f.map_step

end Computer

namespace Machine

/-- Objects of the instruction-word category. For operation words use
`H.computer.StateObj`, which has the same states but a different alphabet. -/
abbrev StateObj (H : Machine.{u}) := Word.Obj H.step

/-- Preserve the interpretation on operations and the observable Boolean
reply of each instruction. Reply cell addresses need not be identical. -/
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

/-- Discard the instruction interface and its reply convention. -/
def forget : Machine.{u} ⥤ Computer.{u} where
  obj := computer
  map f := f.toHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem Hom.map_step {H K : Machine.{u}} (f : Hom H K) (a : H.A) (s : H.State) :
    f.toHom.state (H.step a s) = K.step (f.action a) (f.toHom.state s) := by
  rw [step, f.toHom.map_step, f.map_op, step]

def Hom.stateFunctor {H K : Machine.{u}} (f : Hom H K) : H.StateObj ⥤ K.StateObj :=
  Word.functor H.step K.step f.toHom.state f.action f.map_step

/-- Interpret instructions as operations. Aliases can collapse here. -/
def interpret (H : Machine.{u}) : H.StateObj ⥤ H.computer.StateObj :=
  Word.functor H.step H.computer.step id H.op (fun _ _ => rfl)

end Machine
end Silmaril.Semantics.MaurerMachine
