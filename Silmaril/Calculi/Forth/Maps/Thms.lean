module

public import Silmaril.Calculi.Forth.Maps.Defs
public import Silmaril.Calculi.Forth.Thms
import Silmaril.Proofs.Calculi.Forth.Maps

/-! # Strict presentation maps preserve and reflect execution -/

@[expose] public section

namespace Silmaril.Calculi.Forth

open CategoryTheory Alphabet

namespace Presentation

instance : Category Presentation where
  Hom := Hom
  id X := {
    map := 𝟙 X.sig
    dict n := by
      change X.machine.dict n = _
      cases X.machine.dict n <;> simp
    prim p s := by
      change X.machine.applyPrim p (s.map id) = (X.machine.applyPrim p s).map (List.map id)
      rw [List.map_id]; cases X.machine.applyPrim p s <;> simp [Except.map]
    test _ := rfl }
  comp f g := {
    map := f.map ≫ g.map
    dict := by exact Proofs.dictComp f g
    prim := by exact Proofs.primComp f g
    test a := (g.test _).trans (f.test a) }

/-- Forget interpretation, retaining the three alphabets and their maps. -/
def forget : Presentation ⥤ Alphabet where
  obj := Presentation.sig
  map f := f.map

variable {X Y : Presentation} (f : X ⟶ Y) (c : State X.sig.Atom X.sig.Name X.sig.Op)

theorem step_map : Y.machine.step (mapState f.map c) = mapMove f.map (X.machine.step c) :=
  Proofs.stepMap f c

/-- Commutation at every budget preserves exhaustion and the precise fault. -/
theorem run_map (n : Nat) :
    Y.machine.run n (mapState f.map c) = (X.machine.run n c).map (mapOutcome f.map) :=
  Proofs.runMap f c n

/-- Reflection takes a preimage because data maps may identify two literals. -/
theorem eval_map_iff (t : Outcome Y.sig.Atom) :
    Eval Y.machine (mapState f.map c) t ↔
      ∃ r, Eval X.machine c r ∧ mapOutcome f.map r = t :=
  Proofs.evalMap f c t

/-- Change dictionary addresses consistently in keys, calls and branches. -/
def renameMap (X : Presentation) {N : Type} (e : X.sig.Name ≃ N) :
    X.sig ⟶ (⟨X.sig.Atom, N, X.sig.Op⟩ : Alphabet) :=
  ⟨id, e, id⟩

def renamed (X : Presentation) {N : Type} (e : X.sig.Name ≃ N) : Presentation :=
  ⟨⟨X.sig.Atom, N, X.sig.Op⟩,
   ⟨fun n => (X.machine.dict (e.symm n)).map (mapCode (renameMap X e)),
    X.machine.applyPrim, X.machine.test⟩⟩

/-- A concrete family of strict maps, valid also for recursive dictionaries. -/
def rename (X : Presentation) {N : Type} (e : X.sig.Name ≃ N) : X ⟶ renamed X e where
  map := renameMap X e
  dict n := by simp [renamed, renameMap]
  prim p s := by
    change X.machine.applyPrim p (s.map id) = (X.machine.applyPrim p s).map (List.map id)
    rw [List.map_id]; cases X.machine.applyPrim p s <;> simp [Except.map]
  test _ := rfl

end Presentation
end Silmaril.Calculi.Forth
