module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Soundness
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Derivations

@[expose] public section

/-! # Worked derivations and the inclusion of the guarded calculus -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

open Form

def lawT (p : Formula) := imp (box p) p
def lawK (p q : Formula) := imp (box (imp p q)) (imp (box p) (box q))
def law4 (p : Formula) := imp (box p) (box (box p))
def law3 (p q : Formula) := disj (box (imp (box p) q)) (box (imp (box q) p))

theorem reflexivity (c : Calculus) (p : Formula) : Derives c [] [] [lawT p] :=
  Proofs.Logic.Isabelle.Logics.Modal0.reflexivity p

theorem distribution (k : Frame) (p q : Formula) : Derives (.regular k) [] [] [lawK p q] :=
  Proofs.Logic.Isabelle.Logics.Modal0.distribution k p q

theorem four {k : Frame} (h : k ≠ .t) (p : Formula) : Derives (.regular k) [] [] [law4 p] :=
  Proofs.Logic.Isabelle.Logics.Modal0.four h p

theorem linearity (p q : Formula) : Derives (.regular .s43) [] [] [law3 p q] :=
  Proofs.Logic.Isabelle.Logics.Modal0.linearity p q

theorem unguarded : Derives .literal [] [] [box bot] :=
  Proofs.Logic.Isabelle.Logics.Modal0.unguarded

theorem collapse (L R : Context) : Derives .literal [] L R :=
  Proofs.Logic.Isabelle.Logics.Modal0.collapse L R

theorem literal_step {r ps j} (h : Step (.regular .s43) r ps j) : Step .literal r ps j :=
  Proofs.Logic.Isabelle.Logics.Modal0.literal_step h

def forgetGuard : (system (.regular .s43)).Hom (system .literal) :=
  ⟨id, id, fun _ _ _ h => by rw [List.map_id]; exact literal_step h⟩

theorem guarded_le_literal : axioms (.regular .s43) ≤ axioms .literal :=
  Ground.axioms_le forgetGuard fun _ => rfl

/-- Frame validity quantifies over every atomic valuation and point. -/
def OnFrame {W : Type} (R : W → W → Prop) (p : Formula) : Prop :=
  ∀ (V : Nat → W → Prop) w, p.holds (S := atoms) ⟨W, R, V, w⟩ w

/-- A one-world model in every frame class. -/
def singleton (k : Frame) : Model k :=
  ⟨⟨Unit, fun _ _ => True, fun _ _ => False, ()⟩,
    fun _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => .inl trivial⟩

/-- Three worlds with all edges except 0 → 2. -/
def missingEdge (u v : Fin 3) : Prop := u ≠ 0 ∨ v ≠ 2

/-- A root and two incomparable reflexive leaves. -/
def fork (u v : Fin 3) : Prop := u = 0 ∨ u = v

end Silmaril.Logic.Isabelle.Logics.Modal0
