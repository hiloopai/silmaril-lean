module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Thms

/-! # Dictionary equations for open premonoidal Forth interpretations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open Typed CategoryTheory CategoryTheory.Limits

universe u v
variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o : Shape T} {ws : Code A N P} {d : Dictionary A N P}
  {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributiveTensor C] {L : Layout T C}

variable (M : Model S L) (b : Bodies S sig d) (ρ : Model.Names L sig)

/-- Unfold each declared word once, using the supplied assignment for
all calls inside its actual typed body. -/
noncomputable def expand : Model.Names L sig :=
  fun n e ok => M.code ρ (b.typing n e ok)

/-- The dictionary equations by themselves do not select an iterator. -/
def Solves : Prop := expand M b ρ = ρ

/-- Local laws for rebracketing two cuts, pushing a literal and routing
a flag. No interchange of two effectful arrows is assumed. -/
structure FrameLaws : Prop where
  profile {accepted : Effect T → Prop} {i o : Shape T}
    (act : ∀ e, accepted e → L.Arrow e.input e.output) (hp : Profile accepted i o) (s : Shape T) :
    L.instantiate act (hp.frame s) = L.frame s (L.instantiate act hp)
  lit (a : A) (i s : Shape T) :
    M.algebra.lit a (i ++ s) = L.frame s (M.algebra.lit a i)
  branch {t : T} (ok : S.flag t) {i o : Shape T} (f g : L.Arrow i o) (s : Shape T) :
    M.algebra.branch ok (L.frame s f) (L.frame s g) = L.frame s (M.algebra.branch ok f g)

/-- A saved block runs after its callee, innermost continuation first. -/
noncomputable def openKont : {i : Shape T} → Kont S sig o i → L.Arrow i o
  | _, .stop => 𝟙 _
  | _, .save f k => M.code ρ f ≫ openKont k

noncomputable def openPoint (q : Point S sig o) : Entry L q ⟶ L.obj o :=
  M.code ρ q.typing ≫ openKont M ρ q.kont

end Silmaril.Calculi.Forth.Premonoidal.Recursive
