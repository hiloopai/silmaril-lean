module

public import Silmaril.SSA.LambdaRTL.Version.Institution.Defs

/-! Observations of named programs at a common input. Classes identify whole computations
pointwise before forming sentences, independently of the relation used for satisfaction. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.SSA.LambdaRTL.Institution

/-- An interpretation of programs compatible with primitive-alphabet reducts. -/
structure Presentation (M : Type → Type) [Monad M] (α Input Output : Type) where
  Code : Type → Type
  rename : {F G : Type} → (F → G) → Code F → Code G
  observe : {F : Type} → LawfulModel M α F → Code F → Input → Output
  reduct : ∀ {F G : Type} (h : F → G) m p i, observe m (rename h p) i = observe (m.reduct h) p i

namespace Presentation

variable {M : Type → Type} [Monad M] {α Input Output F G : Type}
variable (P Q : Presentation M α Input Output)

/-- No quotient on models or inputs. -/
def agrees (F : Type) : Setoid (P.Code F) where
  r p q := ∀ m i, P.observe m p i = P.observe m q i
  iseqv := ⟨fun _ _ _ => rfl, fun h m i => (h m i).symm, fun h k m i => (h m i).trans (k m i)⟩

abbrev Class (F : Type) := Quotient (P.agrees F)

def value (m : LawfulModel M α F) (p : P.Class F) (i : Input) : Output :=
  Quotient.lift (s := P.agrees F) (fun r => P.observe m r i) (fun _ _ h => h m i) p

def map (h : F → G) : P.Class F → P.Class G :=
  Quotient.map (P.rename h) fun _ _ e m i => by
    rw [P.reduct, P.reduct]
    exact e _ _

/-- A translation preserves the entire observation for each model and input. -/
structure Translation where
  code : {F : Type} → P.Code F → Q.Code F
  correct : ∀ {F : Type} (m : LawfulModel M α F) p i, Q.observe m (code p) i = P.observe m p i

variable {P Q}

def Translation.onClass (f : P.Translation Q) : P.Class F → Q.Class F :=
  Quotient.map f.code fun _ _ e m i => by
    rw [f.correct, f.correct]
    exact e m i

/-- Sentences compare two programs at every common input in one pair-lawful model. -/
def room (P : Presentation M α Input Output) (R : Output → Output → Prop) (S : Sig) :
    Room.{0, 0, 0} where
  Sen := P.Class S.ops × P.Class S.ops
  Mod := Cat.of (Discrete (LawfulModel M α S.ops))
  Sat m j := ∀ i, R (P.value m.as j.1 i) (P.value m.as j.2 i)

/-- An independent execution on the same syntax, with a proof of adequacy. -/
structure Execution (P : Presentation M α Input Output) where
  run : {F : Type} → LawfulModel M α F → P.Code F → Input → Output
  adequate : ∀ {F : Type} (m : LawfulModel M α F) p i, run m p i = P.observe m p i

def Execution.presentation (E : P.Execution) : Presentation M α Input Output where
  Code := P.Code
  rename := P.rename
  observe := E.run
  reduct h m p i := by rw [E.adequate, P.reduct, E.adequate]

def Execution.toDenotation (E : P.Execution) : E.presentation.Translation P :=
  ⟨id, fun m p i => (E.adequate m p i).symm⟩

def Execution.ofDenotation (E : P.Execution) : P.Translation E.presentation :=
  ⟨id, E.adequate⟩

def Translation.execute (f : P.Translation Q) (E : P.Execution) (H : Q.Execution) :
    E.presentation.Translation H.presentation :=
  ⟨f.code, fun m p i => (H.adequate m _ i).trans ((f.correct m p i).trans (E.adequate m p i).symm)⟩

end Presentation
end Silmaril.SSA.LambdaRTL.Version.Equivalence
