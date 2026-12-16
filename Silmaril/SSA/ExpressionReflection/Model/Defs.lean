module

public import Silmaril.SSA.ExpressionReflection.Inhabitation.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms

/-! Constructor data and the free interpretation of effectful instructions
in Neel Krishnaswami's action trees. -/

@[expose] public section

namespace SSA.ExpressionReflection

open CategoryTheory

variable {S : Sig} {Γ Δ : Ctx S} {A : S.Ty}

/-- Open constructor values may have atomic variables at the leaves. -/
abbrev Names (Γ : Ctx S) (b : S.Base) := Var Γ (.base b)
abbrev Data (Γ : Ctx S) (A : S.Ty) := A.interp (Names Γ)

/-- Apply a function to the atoms, preserving all tags and products. -/
def mapData {X Y : S.Base → Type} (f : ∀ b, X b → Y b) :
    (A : S.Ty) → A.interp X → A.interp Y
  | .base b, a => f b a
  | .unit, _ => ()
  | .zero, a => nomatch a
  | .prod A B, a => (mapData f A a.1, mapData f B a.2)
  | .sum A B, a => Sum.map (mapData f A) (mapData f B) a

def move (ρ : Ren Γ Δ) (A : S.Ty) : Data Γ A → Data Δ A :=
  mapData (fun _ x => ρ x) A

/-- Represent constructor data by a pure term with no instruction calls. -/
def reify : (A : S.Ty) → Data Γ A → Tm S .pure Γ A
  | .base _, a => .var a
  | .unit, _ => .unit
  | .zero, a => nomatch a
  | .prod A B, a => .pair (reify A a.1) (reify B a.2)
  | .sum A B, a => Sum.elim (fun x => .inl (reify A x)) (fun x => .inr (reify B x)) a

/-- A partial interpretation of pure symbols on open constructor data. -/
def Table (Γ : Ctx S) :=
  ∀ p : S.POp, Data Γ (S.psrc p) → Data Γ (S.ptrg p) → Prop

def Table.Functional (t : Table Γ) : Prop :=
  ∀ p x y z, t p x y → t p x z → y = z

/-- A model is determined by the carriers and total pure instructions.
Each effectful call records its symbol and input and exposes every reply. -/
structure Model (S : Sig) where
  base : S.Base → Type
  op : ∀ p : S.POp, (S.psrc p).interp base → (S.ptrg p).interp base

abbrev Model.Action (M : Model S) := Σ f : S.EOp, (S.esrc f).interp M.base
abbrev Model.Reply (M : Model S) (a : M.Action) := (S.etrg a.1).interp M.base

noncomputable def Model.interp (M : Model S) : Interp S (Tree.indexedElgotFreyd M.Reply) where
  base := M.base
  pop p := ↾(M.op p)
  eop f := fun x => Tree.node ⟨f, x⟩ Tree.ret

/-- An injective naming that realizes each recorded call. -/
structure Realizes (M : Model S) (t : Table Γ) where
  name : ∀ b, Names Γ b → M.base b
  inj : ∀ b, Function.Injective (name b)
  calls : ∀ p x y, t p x y → M.op p (mapData name _ x) = mapData name _ y

end SSA.ExpressionReflection
