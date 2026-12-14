module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Open

/-! # From a dictionary solution to a control fixpoint -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed CategoryTheory CategoryTheory.Limits

universe u v
variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o : Shape T} {ws : Code A N P} {d : Dictionary A N P}
  {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributiveTensor C] {L : Layout T C}

variable {M : Model S L} (hl : FrameLaws M) {b : Bodies S sig d} {ρ : Model.Names L sig}

include hl in
/-- This frame rule holds even when the assignment does not solve the dictionary. -/
theorem FrameLaws.code (ρ : Model.Names L sig) (p : HasType S sig ws i o) (s : Shape T) :
    M.code ρ (p.frame s) = L.frame s (M.code ρ p) :=
  SolutionProofs.code_frame hl ρ p s

include hl in
theorem FrameLaws.resolve (b : Bodies S sig d) (ρ : Model.Names L sig)
    {n : N} (hp : CallType sig n i j) :
    M.code ρ (b.resolve hp) = L.instantiate (expand M b ρ n) hp :=
  SolutionProofs.resolve_code hl b ρ hp

include hl in
/-- A dictionary solution satisfies every control equation, including saved returns. -/
theorem Solves.at_point (hs : Solves M b ρ) (q : Point S sig o) :
    row M b (𝟙 _) (openPoint M ρ) q = openPoint M ρ q :=
  SolutionProofs.row_eq hl b ρ hs q

variable {X : Space S sig L o} (hx : IsColimit X)

include hl in
theorem Solves.control_fixpoint (hs : Solves M b ρ) :
    let g := Cofan.IsColimit.desc hx (openPoint M ρ)
    body M b hx ≫ coprod.desc (𝟙 _) g = g :=
  SolutionProofs.body_fixed hl b ρ hx hs

include hl in
/-- Uniqueness for this control body suffices. Elgot laws alone do not give it. -/
theorem Solves.closed_of_unique [Iteration C] [ElgotCategory C] (hs : Solves M b ρ)
    (unique : ∃! g : X.pt ⟶ L.obj o, body M b hx ≫ coprod.desc (𝟙 _) g = g)
    (p : HasType S sig ws i o) :
    closed M b hx p = M.code ρ p :=
  SolutionProofs.closed_of_unique hl b ρ hx hs unique p

end Silmaril.Calculi.Forth.Premonoidal.Recursive
