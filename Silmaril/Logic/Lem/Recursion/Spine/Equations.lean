module

public import Silmaril.Logic.Lem.Recursion.Spine.Source
public import Silmaril.Logic.Lem.Recursion.Targets.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Target equations in the declared argument order -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core Indreln.Binders
open Directives.Inline (shift)

variable {n : Nat} {F : Fragment} {a t : Ty n}

def Focus.fill {d : Nat} {Γ : Ctx n d} : {t : Ty n} → (p : Focus a t) →
    Term F Γ (.list a) → Term F Γ t → Term F Γ p.rest
  | _, .here _, xs, f => .app f xs
  | _, .next b r, xs, f =>
    .lam (r.fill (rename (shift Γ b) xs) (.app (rename (shift Γ b) f) (.var 0)))

inductive Arm where
  | nil | cons

def Arm.type (a b : Ty n) : Arm → Ty n
  | .nil => b
  | .cons => .arr a (.arr (.list a) b)

namespace Arms

variable (e : Arms F a t) (l : Hom Lists.fragment F)

def sides (j : Arm) :
    let T := Term (F.sum (decl t)) Fin.elim0 (j.type a e.pos.rest)
    T × T :=
  match j with
  | .nil =>
    let xs := (Lists.nil a).map (l.comp Hom.left)
    (e.pos.fill xs (self t), e.pos.fill xs e.nil)
  | .cons =>
    let xs : Term (F.sum (decl t)) (stepCtx a) (.list a) :=
      .app (.app ((Lists.cons a).map (l.comp Hom.left)) (.var 1)) (.var 0)
    (.lam (.lam (e.pos.fill xs (self t))), .lam (.lam (e.pos.fill xs e.cons)))

def hol (j : Arm) := ToHOL.equation (e.sides l j).1 (e.sides l j).2

def isabelle (j : Arm) := ToIsabelle.comparison (e.sides l j).1 (e.sides l j).2

open HOL4.FromLem

def hol4 {O : HOL4.TypeOps} {H : HOL4.Signature O} {B : Library O}
    (L : Link B (F.sum (decl t)) H) (j : Arm) (σ : Fin n → HOL4.Ty O 0) : HOL4.Sentence H :=
  .eq ((closed L (e.sides l j).1).subst σ) ((closed L (e.sides l j).2).subst σ)

/-- Simultaneous satisfaction of the equations with the *original*
recursive references, in each of the three existing target semantics. -/
def Targets {I : TypeModel} (N : Model (F.sum (decl t))) : Prop :=
  (∀ j, ToHOL.family.holds ⟨I, N⟩ (e.hol l j)) ∧
  (∀ j, ToIsabelle.family.holds ⟨I, N⟩ (e.isabelle l j)) ∧
  ∀ (O : HOL4.TypeOps) (H : HOL4.Signature O) (B : Library O) (L : Link B (F.sum (decl t)) H),
    B.Separated → Function.Injective L.name →
    ∃ X : HOL4.Model H, HOL4.FromLem.Standard B X.families ∧ Agrees L N X ∧
      ∀ j σ, (HOL4.room H).Sat (.mk X) (e.hol4 l L j σ)

end Arms
variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}

/-- Evaluate the actual checked arms in the preceding world with a
candidate function bound to the original name. -/
def Origin.value {I : TypeModel} (o : Origin w s b) (M : Model w.frag)
    (δ : TyEnv o.sig.params.length) (f : Val δ o.sig.result) : List (Val δ o.elt) → Val δ o.sig.result
  | [] => o.base.eval M δ ((emptyEnv δ).push f)
  | x :: xs =>
    let ρ := (emptyEnv δ).push (a := .list o.elt) xs
    o.pos.restoreValue o.split.reuses (o.step.eval M δ (ρ.push f) x)

def Origin.Equations {I : TypeModel} (o : Origin w s b) (N : Model (w.frag.sum (decl o.sig.result))) : Prop :=
  ∀ δ xs, let f := N _ (.inr .fresh) δ
    o.pos.At xs f (o.value (N.reduct Hom.left) δ f xs)

/-- Retain both checked expressions with the local recursive
parameter and preserve their formation through publication. -/
def Origin.Forms (o : Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme) : Prop :=
  Elaboration.Lowers (o.world u) s.visible o.sig.params [Source.name b] (one o.sig.result)
    (o.split.rhs o.split.base).val o.sig.result (o.base.erase.map Hom.left) ∧
  Elaboration.Lowers (o.world u) s.visible o.sig.params [Source.name b, o.split.tl]
    ((one (.list o.elt)).push o.sig.result)
    (o.split.stepRhs).val (.arr o.elt (o.pos.stepType o.split.reuses)) (o.step.erase.map Hom.left)

/-- This world fixes the expression rules used to justify the two
arm premises, including nested matches and dictionary resolution. -/
def RealizedAt (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Source.Binding)
    (after : Elaboration.Frame) : Prop :=
  ∃ (b : Source.Binding) (o : Origin w s b)
    (u : Elaboration.Body w.frag o.sig.scheme), Clauses.Input bs b ∧ after = (o.world u).frame ∧
    o.Forms u ∧ Nonempty (Compiled o.arms) ∧ o.arms.Implements w.data w.lists u ∧
    letI := w.types
    o.Equations (o.world u).runtime ∧ o.arms.Targets w.lists (o.world u).runtime

def Realized (s : Elaboration.Scope) (bs : List Source.Binding) (after : Elaboration.Frame) : Prop :=
  ∃ w, RealizedAt w s bs after

end Silmaril.Logic.Lem.Recursion.Spine
