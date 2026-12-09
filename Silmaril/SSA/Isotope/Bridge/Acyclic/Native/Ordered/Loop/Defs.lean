module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.MultiExit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Defs

/-! # Native ordered replay through one reachable loop header

`loopRegion a body` is the native cyclic CFG with one local label, the loop
header, entered once from the operand `a`: `.cfg (.br 0 a) 1 (fun _ => body)`.
Its body sees the header packet at index `0` above the shared context. It
returns either the back edge (label `0`, a new packet) or an outward exit
(label `i + 1`, the original exit `i`), so it is typed at `A :: L`.

`LoopLe β L r s` closes native ordered replay at finite exit lists
(`ExitLe`) under the loop congruence:
- `exit`: native ordered replay `ExitLe β L` of acyclic code;
- `loop`: native ordered replay of two loop bodies at `A :: L`, in the
  context extended by the header packet, gives replay of the two loops with
  the **same** entry operand at `L`;
- `trans`, through a typed middle region.

It is a native derivation system on the actual regions, including the cyclic
CFG itself.

`loopCollective body` presents a body arrow on the one-label coproduct of the
dispatcher. It precomposes with the codiagonal `Sigma.desc (fun _ => 𝟙)`,
which retracts the single injection.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

section Collective

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical

universe u x y h k

variable {τ : Type u} [TypeFormers τ] {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [HasFiniteCoproducts V] (J : V ⥤ C)
  (M : LetIter.Semantics.Categorical.TypeModel τ V)

/-- A loop body arrow presented on the one-label coproduct. -/
noncomputable def loopCollective {Γ : VCtx τ} {A : τ} {L : LCtx τ}
    (body : J.obj (ctxObj M (A :: Γ)) ⟶ J.obj (labelObj M (A :: L))) :
    J.obj (ctxObj M Γ ⊗ finiteLabelObj M (fun _ : Fin 1 => A)) ⟶ J.obj (labelObj M (A :: L)) :=
  J.map ((𝟙 (ctxObj M Γ)) ⊗ₘ Sigma.desc (fun _ : Fin 1 => 𝟙 (M.obj A))) ≫ body

end Collective

/-- One loop header entered from `a`. -/
abbrev loopRegion {Φ : Type} (a : LambdaSSA.Tm Φ) (body : Region Φ) : Region Φ :=
  .cfg (.br 0 a) 1 (fun _ => body)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **Native ordered replay through loop headers.** -/
inductive LoopLe : {n : Nat} → BoundCtx (Ty α) n → LCtx (Ty α) → Region Σ' → Region Σ' → Prop
  | exit {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)} {r s : Region Σ'} :
      ExitLe β L r s → LoopLe β L r s
  | loop {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)} {A : Ty α} (a : Operand Σ' β A)
      {p q : Region Σ'} (hp : Region.HasType (A :: β.toList) p (A :: L))
      (hq : Region.HasType (A :: β.toList) q (A :: L)) :
      LoopLe (β.snoc A) (A :: L) p q →
        LoopLe β L (loopRegion (Morphism.CaseSSA.erase a.1) p) (loopRegion (Morphism.CaseSSA.erase a.1) q)
  | trans {n : Nat} {β : BoundCtx (Ty α) n} {L : LCtx (Ty α)} {r s t : Region Σ'}
      (hs : Region.HasType β.toList s L) : LoopLe β L r s → LoopLe β L s t → LoopLe β L r t

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
