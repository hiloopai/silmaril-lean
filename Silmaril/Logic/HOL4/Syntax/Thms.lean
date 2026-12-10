module

public import Silmaril.Logic.HOL4.Syntax.Defs
import Silmaril.Proofs.Logic.HOL4.Syntax

@[expose] public section

/-! # Type instantiation and checked lowering to signature-parametric HOL -/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {n m l k : Nat} {S : Signature O}

theorem Fam.subst_comp (A : Fam O n k) (σ : Fin n → Ty O m) (τ : Fin m → Ty O l) :
    (A.subst σ).subst τ = A.subst (fun i => (σ i).subst τ) :=
  Proofs.Logic.HOL4.subst_comp A σ τ

/-- In one ancestry, name and instantiated type determine even the substitution. -/
theorem Instance.eq_of_key_type {c d : Instance O n} (hc : c.visible S) (hd : d.visible S)
    (name : c.key = d.key) (ty : c.type = d.type) : c = d :=
  Proofs.Logic.HOL4.instance_ext hc hd name ty

theorem Instance.subst_type (c : Instance O n) (σ : Fin n → Ty O m) :
    (c.subst σ).type = c.type.subst σ :=
  (Fam.subst_comp c.scheme.type c.args σ).symm

theorem Fam.kinded (A : Fam O 0 k) : HOL.Kinded A.lower :=
  Proofs.Logic.HOL4.kinded A

theorem Var.lookup {Γ : List (Ty O 0)} {A : Ty O 0} (v : Var Γ A) :
    context Γ v.index = A.lower :=
  Proofs.Logic.HOL4.lookup v

def Var.subst (σ : Fin n → Ty O m) {Γ : List (Ty O n)} {A : Ty O n} :
    Var Γ A → Var (Γ.map (Fam.subst σ)) (A.subst σ)
  | .here => .here
  | .there v => .there (v.subst σ)

/-- Simultaneous type instantiation preserves binder positions, even when
two types become identical. -/
def Term.subst (σ : Fin n → Ty O m) {Γ : List (Ty O n)} {A : Ty O n} :
    Term S Γ A → Term S (Γ.map (Fam.subst σ)) (A.subst σ)
  | .var v => .var (v.subst σ)
  | .const c h => c.subst_type σ ▸ .const (c.subst σ) h
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .lam B t => .lam (B.subst σ) (t.subst σ)
  | .bool b => .bool b
  | .eq x y => .eq (x.subst σ) (y.subst σ)
  | .choice p => .choice (p.subst σ)

/-- The result packages sorted syntax and a derivation of `HOL.HasType`.
Instantiate schematic terms with `Term.subst` before lowering. -/
def Term.lower {Γ : List (Ty O 0)} {A : Ty O 0} :
    Term S Γ A → HOL.Checked (Symbol O) (context Γ) A.lower
  | .var v => .bv A.kinded v.index v.lookup
  | .const c _ => ⟨.primTm (.const c), .primTm rfl⟩
  | .app f x => .app f.lower x.lower
  | .lam B t => .lam B.kinded t.lower
  | .bool b => HOL.Checked.boolean b
  | .eq (A := B) x y => .eq B.kinded x.lower y.lower
  | .choice p => .eps A.kinded p.lower

end Silmaril.Logic.HOL4
