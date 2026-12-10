module

public import Silmaril.Logic.HOL.Soundness
public import Silmaril.Logic.Lem.Core.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Defs
import Silmaril.Proofs.Logic.Lem.Core.ToHOL

/-! # Exact interpretation and proof transfer for sorted internal HOL -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.ToHOL

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Even coincident carrier interpretations cannot identify nominal heads
or their numeric specializations in the translated syntax. -/
theorem named_head_inj {c d : TypeCtor} {xs : Fin c.numArity → Nat} {ys : Fin d.numArity → Nat}
    {as : Fin c.arity → Ty n} {bs : Fin d.arity → Ty n}
    (h : ty F (.named c xs as) = ty F (.named d ys bs)) : c = d ∧ HEq xs ys :=
  Proofs.named_head_inj h

theorem kinded (F : Fragment) (a : Ty n) : HOL.Kinded (ty F a) :=
  Proofs.kinded F a

theorem typed {l : Linked F n d} (h : HasType F Γ l a) :
    HOL.HasType (ctx F Γ) (term l) (ty F a) :=
  Proofs.typed h

def checked (t : Term F Γ a) : HOL.Checked (sig F n) (ctx F Γ) (ty F a) :=
  ⟨term t.erase, typed t.erase_typed⟩

variable [TypeModel]

/-- Every translated term has exactly the encoded shallow value. -/
theorem eval_iff (M : Model F) (δ : TyEnv n)
    (free : @HOL.FreeEnv _ (families F δ)) (t : Term F Γ a) (ρ : Env δ Γ)
    (y : @HOL.DenoteTy _ (families F δ) (ty F a)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F Γ) free (env F δ ρ)
      (term t.erase) (ty F a) y ↔ y = encode F δ a (t.eval M δ ρ) :=
  Proofs.eval_iff M δ free t ρ y

/-- Exact agreement on open sequents at each type assignment, including all
HOL bound environments. The HOL family and term interpretations are induced. -/
theorem entails_iff (M : Model F) (δ : TyEnv n)
    (ps : List (Term F Γ .bool)) (q : Term F Γ .bool) :
    @HOL.Entails _ _ (families F δ) (primitives M δ) _ (ctx F Γ)
      (ps.map fun p => term p.erase) (term q.erase) ↔
    ∀ ρ : Env δ Γ, (∀ p ∈ ps, p.eval M δ ρ = true) → q.eval M δ ρ = true :=
  Proofs.entails_iff M δ ps q

/-- A kernel certificate works in every Lem model and at every type assignment. -/
theorem sound {ps : List (Term F Γ .bool)} {q : Term F Γ .bool}
    (proof : HOL.Proves (ctx F Γ) (ps.map fun p => term p.erase) (term q.erase))
    (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ)
    (hp : ∀ p ∈ ps, p.eval M δ ρ = true) : q.eval M δ ρ = true := by
  letI := families F δ
  letI := primitives M δ
  exact (entails_iff M δ ps q).mp proof.sound ρ hp

end Silmaril.Logic.Lem.Core.ToHOL
