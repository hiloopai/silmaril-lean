module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Carriers.Expansion.Evaluation
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Carriers.Expansion.Heads

/-! # Denotation of type-expanded terms in the selected carrier model -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
open Core Elaboration
variable {n d : Nat} {Γ Δ : Ctx n d} {a : Ty n} {F : Fragment} {r : Table} {D : TypeModel}

variable {heads : List TypeCtor}

/-- Use exactly the most recent matching RHS, expanded using the preceding bindings. -/
theorem selected (newer older : List (Binding D heads)) (b : Binding D heads)
    (first : ∀ x ∈ newer, x.head ≠ b.head) (ν : Fin b.head.numArity → Nat) (args : Fin b.head.arity → Ty n) :
    let r := table (newer ++ b :: older)
    type r (.named b.head ν args) = (type (table older) b.rhs).subst (fun i => type r (args i)) :=
  Proofs.selected newer older b first ν args

theorem unlisted (bs : List (Binding D heads)) (c : TypeCtor) (miss : ∀ b ∈ bs, b.head ≠ c)
    (ν : Fin c.numArity → Nat) (args : Fin c.arity → Ty n) :
    type (table bs) (.named c ν args) = .named c ν (fun i => type (table bs) (args i)) :=
  Proofs.unlisted bs c miss ν args

theorem table_agrees (bs : List (Binding D heads)) : Agrees (table bs) D :=
  Proofs.table_agrees bs

/-- This also works with typed imports and a larger policy over the
prepared carriers. It does not require an equation on any whole term. -/
theorem linked {policy inputs} (s : Prepared) (b : DevelopmentWith policy s.groups.types inputs) :
    Agrees (table s.bindings) b.world.types :=
  b.files.extension.types_eq.symm ▸ table_agrees s.bindings

theorem eval (ok : Agrees r D) (M : @Model D F) (δ : TyEnv n) (h : Context r Γ Δ)
    (t : Term F Γ a) (ρ : @Env _ _ D δ Δ) (η : @Env _ _ D δ Γ) (same : ∀ i, HEq (ρ i) (η i)) :
    HEq ((term r h t).eval (model ok M) δ ρ) (t.eval M δ η) :=
  Proofs.eval ok M δ h t ρ η same

/-- First expand the selected term templates in the source signature,
then rewrite types. Only primitive interpretations need to agree. -/
theorem eval_inline {G : Fragment} {rep : Inline.Templates F G n} (ok : Agrees r D)
    (M : @Model D F) (N : @Model D G) (primitives : Inline.Represents rep M N)
    (δ : TyEnv n) (h : Context r Γ Δ) (t : Term F Γ a) (η : @Env _ _ D δ Γ) :
    HEq ((term r h (Inline.expand rep t)).eval (model ok N) δ (env ok h δ η)) (t.eval M δ η) :=
  (eval ok N δ h _ _ η (fun _ => cast_heq _ _)).trans (heq_of_eq (Inline.eval_expand M δ primitives t η))

theorem equation {p q : Term F Γ a} (ok : Agrees r D) (M : @Model D F) (δ : TyEnv n)
    (h : Context r Γ Δ) :
    (∀ ρ, (term r h p).eval (model ok M) δ ρ = (term r h q).eval (model ok M) δ ρ) ↔
      ∀ η, p.eval M δ η = q.eval M δ η :=
  Proofs.equation ok M δ h

/-- Equality with true specializes the equation to Boolean satisfaction. -/
theorem holds (ok : Agrees r D) (M : @Model D F) (h : Context r Γ Δ) (p : Term F Γ .bool) :
    (term r h p).close.holds ⟨D, model ok M⟩ ↔ p.close.holds ⟨D, M⟩ :=
  forall_congr' fun δ => equation (p := p) (q := .bool true) ok M δ h

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
