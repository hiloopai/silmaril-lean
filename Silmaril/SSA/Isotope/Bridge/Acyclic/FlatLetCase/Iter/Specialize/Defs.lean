module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs

/-! # Specializing a flat graph's captured variables

- `Flat.bsubst σ f`: substitute the bound variables of flat code. Operands
  are substituted, binders move the substitution under them (`upSub`), and
  jump labels are unchanged.
- `FiniteCFG.bsubst σ g`: substitute the captured variables of a graph. The
  entry is substituted at its own depth. Each block row keeps its parameter
  as the newest variable (`upSub σ`). Labels, block count and exits are
  unchanged.
- `Body.bsubst`, `Witness.bsubst`: the exact typing witnesses follow the
  substitution through `Derivation.bsubst` and its typed images
  (`DerivSubst`).

A closed valuation of enumeration captures is the special case
`valσ β ρ`, where `σ i` is the constructor term of the value `ρ i`; its
derivations are `valDS`. The source graph is specialized;
the compiled program is not rewritten.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {labels : Nat}

/-- Substitute the bound variables of flat code. Labels are unchanged. -/
def Flat.bsubst : {n m : Nat} → (Fin n → LetCase.LocallyNameless.Tm Empty Φ m) → Flat Φ labels n → Flat Φ labels m
  | _, _, σ, .br i a => .br i (a.bsubst σ)
  | _, _, σ, .let₁ a b => .let₁ (a.bsubst σ) (Flat.bsubst (LetCase.LocallyNameless.Tm.upSub σ) b)
  | _, _, σ, .let₂ a b =>
      .let₂ (a.bsubst σ) (Flat.bsubst (LetCase.LocallyNameless.Tm.upSub (LetCase.LocallyNameless.Tm.upSub σ)) b)
  | _, _, σ, .case e l r =>
      .case (e.bsubst σ) (Flat.bsubst (LetCase.LocallyNameless.Tm.upSub σ) l)
        (Flat.bsubst (LetCase.LocallyNameless.Tm.upSub σ) r)

/-- Substitute a graph's captured variables, keeping every row parameter. -/
def FiniteCFG.bsubst {blocks exits c c' : Nat} (σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ c')
    (g : FiniteCFG Φ blocks exits c) : FiniteCFG Φ blocks exits c' :=
  ⟨g.entry.bsubst σ, fun i => (g.block i).bsubst (LetCase.LocallyNameless.Tm.upSub σ)⟩

end Silmaril.Isotope.LambdaSSA

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.LocallyNameless (DerivSubst Derivation)

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {labels : Nat} {L : Fin labels → τ}

/-- Substitute a typed flat body along typed images. -/
def Body.bsubst : {n m : Nat} → {γ : BoundCtx τ n} → {δ : BoundCtx τ m} →
    {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m} → DerivSubst (Γ := (.nil : Ctx Empty τ)) γ δ σ →
    {f : Flat Φ labels n} → Body Φ L γ f → Body Φ L δ (f.bsubst σ)
  | _, _, _, _, _, s, _, .br i a => .br i ⟨_, a.2.bsubst s⟩
  | _, _, _, _, _, s, _, .let₁ a tail => .let₁ ⟨_, a.2.bsubst s⟩ (Body.bsubst (s.up _) tail)
  | _, _, _, _, _, s, _, .let₂ a tail => .let₂ ⟨_, a.2.bsubst s⟩ (Body.bsubst ((s.up _).up _) tail)
  | _, _, _, _, _, s, _, .case e left right =>
      .case ⟨_, e.2.bsubst s⟩ (Body.bsubst (s.up _) left) (Body.bsubst (s.up _) right)

/-- Specialize a graph's typing witness along typed images of its captures. -/
def Witness.bsubst {blocks exits c c' : Nat} {g : FiniteCFG Φ blocks exits c} {β : BoundCtx τ c}
    {δ : BoundCtx τ c'} {R : Fin blocks → τ} {D : Fin exits → τ}
    {σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ c'} (s : DerivSubst (Γ := (.nil : Ctx Empty τ)) β δ σ)
    (w : Witness g β R D) : Witness (g.bsubst σ) δ R D where
  entry := w.entry.bsubst s
  block i := (w.block i).bsubst (s.up (R i))

section Valuation

open LetCase.Structural.Finite.Stop.PureAtom (CVal)

variable {α Φ' : Type} [HasTy Φ' (Ty α)]

/-- The constructor terms of a closed valuation of the captures. -/
def valσ {c : Nat} (β : BoundCtx (Ty α) c) (ρ : Silmaril.Isotope.Semantics.BoundEnv (CVal α Φ') β) :
    Fin c → LetCase.LocallyNameless.Tm Empty Φ' 0 :=
  fun i => valTm (β.get i) (ρ i)

/-- Their exact derivations, for enumeration captures. -/
def valDS {c : Nat} (β : BoundCtx (Ty α) c) (hβ : ∀ i, IsEnum (β.get i))
    (ρ : Silmaril.Isotope.Semantics.BoundEnv (CVal α Φ') β) :
    DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β BoundCtx.nil (valσ β ρ) :=
  fun i => valD (β.get i) (hβ i) (ρ i)

end Valuation

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
