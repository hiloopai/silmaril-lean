module

public import Silmaril.SSA.AssertionPowerset.Refinement.Thms
public import Silmaril.SSA.AssertionCompleteness.Thms

/-! Pure λ_lab programs shared by Neel Krishnaswami's two assertion
models. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison.Pure

open _root_.SSA AssertionPowerset AssertionCompleteness

variable {H N W : Type} [SepAlg H] [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} (C : Spec H S) (I : Ref.Model N S W)

/-- A map on the base data. No relation between the action implementations is needed. -/
abbrev DataMap := (b : S.Base) → C.impl.base b → I.base b

variable {C I} (f : DataMap C I)

def val : (A : S.Ty) → C.impl.ty A → I.ty A
  | .base b => f b
  | .unit => id
  | .zero => PEmpty.elim
  | .sum A B => Sum.map (val A) (val B)
  | .prod A B => Prod.map (val A) (val B)

/-- Pure operations commute with the data map. -/
def Preserves : Prop := ∀ p x, val f _ (C.impl.pop p x) = I.pop p (val f _ x)

def env : (Γ : Ctx S) → C.Env Γ → I.env Γ
  | [] => id
  | A :: Γ => Prod.map (env Γ) (val f A)

def exit : (L : S.LTy) → C.Exit L → I.lab L
  | .top => PEmpty.elim
  | .arr A => val f A
  | .prod L M => Sum.map (exit L) (exit M)

def applyTree {L : S.LTy} : (P : S.CTy) → Ref.Sem I L P → C.Arg P → I.T (I.lab L)
  | .reg, r, _ => r
  | .lab M, t, x => t (exit f M x)

/-- Pure divergence corresponds to no powerset returns. Otherwise both
models return immediately, without inspecting or changing the resource. -/
def Match {X Y A : Type} {R : A → Type} (k : X → Y) (c : Beh H X) (d : Tree R Y) : Prop :=
  (c = ⊥ ∧ d = ⊥) ∨ ∃ x, c = ret x ∧ d = Tree.ret (k x)

end Silmaril.SSA.PowersetComparison.Pure
