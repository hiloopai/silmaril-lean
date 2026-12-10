module

public import Silmaril.Logic.HOL4.Syntax.Thms

@[expose] public section

/-! # HOL4 in pointed Lean types

Functions are Lean functions. Constants are families indexed by ground type
instances. Extension operators are interpreted on pointed types, and the
individuals of `min` are natural numbers.
-/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O}

structure Families (O : TypeOps) where
  op : ∀ q k, O q = some k → q.thy ≠ "min" → HOL.DenoteKind (kind k)

@[instance_reducible] def Families.toHOL (F : Families O) : HOL.FamilyModel (Symbol O) where
  denote
    | .ind => ⟨Nat, 0⟩
    | .op q k h e => F.op q k h e

abbrev Value (F : Families O) (A : Ty O 0) := @HOL.DenoteTy _ F.toHOL A.lower

abbrev Env (F : Families O) (Γ : List (Ty O 0)) := @HOL.BoundEnv _ F.toHOL _ (context Γ)

abbrev Scheme.Meaning (s : Scheme O) (F : Families O) :=
  (σ : Fin s.params → Ty O 0) → Value F (s.type.subst σ)

structure Model (S : Signature O) where
  families : Families O
  value : ∀ q s, S.lookup q = some s → s.Meaning families

/-- Any interpretation of the type declarations gives a starting model. -/
def Model.empty (F : Families O) : Model (Signature.empty O) :=
  ⟨F, fun _ _ h => nomatch h⟩

/-- Shallow interpretation, by recursion on HOL4 syntax independently of
`HOL.Eval`. A binder extends the environment on the left. -/
noncomputable def Term.denote (M : Model S) {Γ : List (Ty O 0)} {A : Ty O 0} :
    Term S Γ A → Env M.families Γ → Value M.families A
  | .var v, ρ => ρ v.index _ v.lookup
  | .const c h, _ => M.value c.key c.scheme h c.args
  | .app f x, ρ => f.denote M ρ (x.denote M ρ)
  | .lam B t, ρ => fun x =>
      t.denote M (@HOL.extendBoundEnv _ M.families.toHOL _ _ B.lower x ρ)
  | .bool b, _ => b
  | .eq x y, ρ => @decide (x.denote M ρ = y.denote M ρ) (Classical.propDecidable _)
  | .choice p, ρ => @HOL.chooseValue _ M.families.toHOL A.lower (p.denote M ρ)

noncomputable def Term.closed {A : Ty O 0} (t : Term S [] A) (M : Model S) :
    Value M.families A :=
  t.denote M (@HOL.emptyBoundEnv _ M.families.toHOL)

/-- Sorted HOL allows all ambient symbols. Reduct forgets those outside
the visible declarations. -/
structure KernelModel (O : TypeOps) where
  families : Families O
  terms : @HOL.TermModel (Symbol O) _ families.toHOL

def KernelModel.restrict (K : KernelModel O) (S : Signature O) : Model S where
  families := K.families
  value q s _ σ := @HOL.TermModel.denote _ _ K.families.toHOL K.terms
    (.const ⟨q, s, σ⟩) _ rfl

/-- Supply a default only for invisible symbols, which cannot occur in
the image of `Term.lower`. -/
noncomputable def Model.total (M : Model S) (c : Instance O 0) : Value M.families c.type := by
  classical
  exact if h : c.visible S then M.value c.key c.scheme h c.args
    else @HOL.defaultValue _ M.families.toHOL c.type.lower

noncomputable def Model.toKernel (M : Model S) : KernelModel O where
  families := M.families
  terms :=
    letI := M.families.toHOL
    { denote := fun | .const c, _, h => h.symm ▸ M.total c }

end Silmaril.Logic.HOL4
