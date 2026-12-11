module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Thms

/-! # Specializing a checked family alternative -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive
open Elaboration CrossTarget
variable {ss : Sources} {h : Spine .hol ss} {i : Spine .isabelle ss} {path : Key} {l : Surface.Span}

theorem Family.Operand.inline_key {a : Site h path l} {ts b x rhs k n e}
    (src : bindingRhs b = some (x, rhs)) (o : Family.Operand a (.inline ts b) k n e) :
    k = Family.primaryKey h path x.val := by cases o; grind

/-- The family case cannot weaken the guarantee for an ordinary scheme. -/
theorem InlinePair.ordinary {ts b x rhs s} (p : InlinePair h i path l ts b)
    (src : bindingRhs b = some (x, rhs))
    (val : declared h.development (Family.primaryKey h path x.val) = some (.value s)) :
    Nonempty (Pair h i path l ts b) := by
  cases p with
  | inl p => exact ⟨p⟩
  | inr p => have bad := p.val.1.finalType; rw [p.val.1.source.origin.inline_key src, val] at bad; cases bad

theorem Family.Operand.rep_key {a : Site h path l} {dst id xs rhs k n e}
    (o : Family.Operand a (.rep dst id xs rhs) k n e) : Linker.Address a.scope.visible .function id k := by
  cases o with | rep _ rule =>
    generalize xs.length = m, curry (xs.map variablePattern) rhs = e at rule
    cases rule <;> first | assumption | cases ‹Linker.BindingAt ..›

theorem Replacement.Paired.ordinary {dst id xs rhs} (p : Replacement.Paired h i path l dst .function id xs rhs)
    (val : ∀ (a : Site h path l) k, Linker.Address a.scope.visible .function id k →
      ∃ s, declared h.development k = some (.value s)) :
    Nonempty (Replacement.Pair h i path l dst .function id xs rhs) := by
  cases p with
  | value p => exact ⟨p⟩
  | sized p => obtain ⟨_, eq⟩ := val _ _ p.val.1.source.origin.rep_key; cases eq.symm.trans p.val.1.finalType

theorem Family.Pair.factories {u} (p : Family.Pair h i path l u) :
    Nonempty (Factories.Table p.val.1.site.world p.val.2.site.world p.val.1.scope.ctx.factories) :=
  Factories.aligned (ys := p.val.2.scope.entries) p.val.1.scope.installed
    (p.property.2.2.2.2.symm ▸ p.val.2.scope.installed)

namespace Family
open Core Indreln.Binders
open Numeric.Adapter.Constrained (abstract locals erase_arrows supply)
variable {t : Surface.Target} {d : Spine t ss} {u : Input} (b : Body d path l u)
    {T : TypeModel} {M : @Model (Numeric.Vector.types T) b.site.world.frag}
    (D : @Pattern.Includes (Numeric.Vector.types T) _ _ M (@Data.model (Numeric.Vector.types T)))
    (V : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))
    (ν : Numeric.Assignment b.sig.plain.params.sizes.length) (ok : Numeric.Satisfies b.sig.plain.scheme.ranges ν)

/-- The caller chooses any admitted assignment. An inline has
dictionary slots here. A target representation has none. -/
def Body.specialize :=
  letI := Numeric.Vector.types T
  b.checked.term.lower D.hom V.hom ν ok

theorem Body.eval_specialize (δ : TyEnv b.sig.plain.params.types.length)
    (ρ : @Env _ _ (Numeric.Vector.types T) δ (Numeric.Source.ctx (locals [] (u.needs b.sig)) ν)) :
    letI := Numeric.Vector.types T
    (b.specialize D V ν ok).eval M δ ρ = b.checked.term.eval M ν ok δ ρ :=
  Numeric.Expr.eval_lower D V _ ν ok δ ρ

/-- Close an inline with its ordered dictionary arguments. -/
def Body.inline {ts f} (b : Body d path l (.inline ts f)) : b.sig.lower.scheme.Body b.site.world.frag :=
  abstract [] _ b.sig.needs b.checked.term

theorem Body.eval_inline {ts f} (b : Body d path l (.inline ts f))
    {M : @Model (Numeric.Vector.types T) b.site.world.frag}
    (ν : Numeric.Assignment b.sig.plain.params.sizes.length) (ok : Numeric.Satisfies b.sig.plain.scheme.ranges ν)
    (δ : TyEnv b.sig.plain.params.types.length)
    (ds : @Numeric.Adapter.Constrained.Arguments (Numeric.Vector.types T) _ δ b.sig.needs) :
    letI := Numeric.Vector.types T
    Curried.uncurry δ (fun i => (b.sig.needs.get i).goal.dict) (b.sig.plain.scheme.body.erase ν)
      (erase_arrows b.sig.needs b.sig.plain.scheme.body ν ▸ b.inline.eval M ν ok δ (fun i => i.elim0)) ds =
        b.checked.term.eval M ν ok δ (supply ν δ [] (fun i => i.elim0) b.sig.needs ds) :=
  Numeric.Adapter.Constrained.eval_abstract M ν ok δ [] _ _ b.sig.needs b.checked.term ds

/-- A replacement is checked at the plain type. The public instance
still accepts its dictionaries, exactly as in the non-numeric case. -/
def Body.rep {dst p xs e} (b : Body d path l (.rep dst p xs e))
    (A : Hom Data.fragment b.site.world.frag) (B : Hom Numeric.Vector.fragment b.site.world.frag)
    (ν : Numeric.Assignment b.sig.plain.params.sizes.length) (ok : Numeric.Satisfies b.sig.plain.scheme.ranges ν) :
    Elaboration.Body b.site.world.frag (b.sig.instanceAt ν).lower :=
  Classes.abstractArgs ((b.sig.instanceAt ν).domains Ty.param)
    (rename (fun i => i.elim0) (b.checked.term.lower A B ν ok))

/-- Specialization uses the primitive data and vector interpretations.
No dictionary can affect an unquoted target replacement. -/
theorem Body.eval_rep {dst p xs e} (b : Body d path l (.rep dst p xs e))
    {M : @Model (Numeric.Vector.types T) b.site.world.frag}
    (D : @Pattern.Includes (Numeric.Vector.types T) _ _ M (@Data.model (Numeric.Vector.types T)))
    (V : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))
    (ν : Numeric.Assignment b.sig.plain.params.sizes.length) (ok : Numeric.Satisfies b.sig.plain.scheme.ranges ν)
    (δ : TyEnv b.sig.plain.params.types.length)
    (ds : @Env _ _ (Numeric.Vector.types T) δ ((b.sig.instanceAt ν).domains Ty.param)) :
    letI := Numeric.Vector.types T
    Curried.uncurry δ _ _ ((b.rep D.hom V.hom ν ok).value M δ) ds =
      b.checked.term.eval M ν ok δ (fun i => i.elim0) := by
  unfold Body.rep Term.value
  erw [Classes.eval_abstractArgs, eval_rename, Numeric.Expr.eval_lower]
  exact congrArg (b.checked.term.eval M ν ok δ) (funext fun i => i.elim0)

end Family
end Silmaril.Logic.Lem.Directives.Inactive
