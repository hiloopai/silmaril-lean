module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Defs

/-! # Normalizing mixed syntax into keyed trees: symbolic generator test keys

`KTree.knorm d σ` is `BTree.norm` with **symbolic values** that include pure
generator applications (`Free`): the assignment `σ : FAssign Γ Δ` gives each slot
of `Γ` a symbolic value over `Δ`, so a slot bound to `g(a)` denotes the
generator's result, and a test of it produces the **symbolic key** `g(a)`.

`normKK` sequences **every** typed computation with a continuation, in
continuation-passing style, **left to right and each effect once**: an operand
(or the left, then the right component) is normalized first, and the
continuation receives its symbolic value (`Free`), at a renaming into the
context after its effects. Then:
- `g(v)` continues with the generator's symbolic result (`genValue`, one
  `Free.app` leaf projection per atom leaf of the result; an atom result is the
  single application node);
- `test(v)` is the `KTree` test node **keyed by the symbolic atom `v`** (for
  instance `g(x)` for the reply `x` of an earlier request);
- `r_p(v)` is the request node on the symbolic operand `v`, continuing at each
  reply shape with the shape's value over its fresh atoms (a request with the
  empty reply type has no shape: a terminal node);
- pairs and injections continue with the pair or injection of the values;
- `let`, `let₂` and `case` continue through the bound term or scrutinee, then
  the body or the branch of the symbolic injection;
- `abort a` normalizes `a` (of the empty type) and drops the continuation:
  there is no symbolic value of the empty type.

`KTree.knorm d σ` continues by returning the symbolic value (a test-free
leaf). It is total: free names cannot occur in `Tm Empty`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

/-! ## Symbolic generator results -/

theorem pty_prod : ∀ T : PTy α, ProdTy T.ty
  | .atom _ => True.intro
  | .unit => True.intro
  | .pair A B => ⟨pty_prod A, pty_prod B⟩

/-- A symbolic value of a product tree from its atom leaves. -/
def tupleFree {n : Nat} {Δ : BoundCtx (Ty α) n} : (T : PTy α) →
    ((a : α) → LeafPath T.ty a → Free Σ' false Δ (.base a)) → Free Σ' false Δ T.ty
  | .atom a, leaf => leaf a (.here a)
  | .unit, _ => .unit
  | .pair A B, leaf => .pair (tupleFree A (fun a p => leaf a (.fst p)))
      (tupleFree B (fun a p => leaf a (.snd p)))

/-- The symbolic result of a pure generator: one application node per atom
leaf of its result tree. -/
def genValue {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) (x : Free Σ' false Δ (gsrc g)) :
    Free Σ' false Δ (gtrg g).ty :=
  tupleFree (gtrg g) (fun a p => .app (PrSig.gen g : Σ') rfl (pty_prod (gtrg g)) a p x)

/-! ## Symbolic assignments -/

/-- A symbolic value, generator applications included, for every slot of `Γ`. -/
abbrev FAssign (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ Bool] {n m : Nat} (Γ : BoundCtx (Ty α) n)
    (Δ : BoundCtx (Ty α) m) :=
  (i : Fin n) → Free Φ false Δ (Γ.get i)

namespace FAssign

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

def terms (σ : FAssign Σ' Γ Δ) : Fin n → Tm Empty Σ' m := fun i => (σ i).term

def snoc {A : Ty α} (σ : FAssign Σ' Γ Δ) (v : Free Σ' false Δ A) :
    FAssign Σ' (Γ.snoc A) Δ :=
  Fin.cases v σ

def rename {k : Nat} {Δ' : BoundCtx (Ty α) k} (σ : FAssign Σ' Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') : FAssign Σ' Γ Δ' :=
  fun i => (σ i).rename ρ

/-- The variables of an atomic context. -/
def ofAtomic (hΓ : Atomic Γ) : FAssign Σ' Γ Γ :=
  fun i => Free.ofSymbol (atomAssign hΓ i)

end FAssign

/-! ## The normalizer -/

/-- **Sequence a computation with a continuation**, into a keyed tree. Total
on typed terms of the signature: free names cannot occur (`Tm Empty`), and an
`abort` sequences its empty-typed argument and drops the continuation, which
has no value to receive. -/
def normKK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Σ' n} → {X : Ty α} →
    Derivation Σ' Γ₀ Γ t X → {m : Nat} → {Δ : BoundCtx (Ty α) m} →
    FAssign Σ' Γ Δ → {A : Ty α} →
    ({m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Free Σ' false Δ' X →
      KT Δ' A) → KT Δ A
  | _, _, _, _, .bv, _, Δ, σ, _, k => k (.id Δ) (σ _)
  | _, _, _, _, .unit, _, Δ, _, _, k => k (.id Δ) .unit
  | _, _, _, _, .pair da db, _, _, σ, _, k =>
    normKK da σ (fun ρ x =>
      normKK db (FAssign.rename σ ρ) (fun ρ' y => k (ρ.comp ρ') (.pair (x.rename ρ') y)))
  | _, _, _, _, .inl da, _, _, σ, _, k => normKK da σ (fun ρ x => k ρ (.inl x))
  | _, _, _, _, .inr db, _, _, σ, _, k => normKK db σ (fun ρ y => k ρ (.inr y))
  | _, _, _, _, .op (f := .gen g) da, _, _, σ, _, k =>
    normKK da σ (fun ρ x => k ρ (genValue g x))
  | _, _, _, _, .op (f := .prim (.inr ()) ()) dv, _, _, σ, _, k =>
    normKK dv σ (fun ρ x => .test x (k ρ (.inl .unit)) (k ρ (.inr .unit)))
  | _, _, _, _, .op (f := .prim (.inl kk) p) dv, _, _, σ, _, k =>
    normKK dv σ (fun {_} {Δ'} ρ x =>
      .req kk p x (fun s => k (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ'))))
  | _, _, _, _, .let₁ da db, _, _, σ, _, k =>
    normKK da σ (fun ρ v =>
      normKK db (FAssign.snoc (FAssign.rename σ ρ) v) (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .let₂ de dc, _, _, σ, _, k =>
    normKK de σ (fun ρ v =>
      match v with
      | .pair x y => normKK dc (FAssign.snoc (FAssign.snoc (FAssign.rename σ ρ) x) y)
          (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .case de dl dr, _, _, σ, _, k =>
    normKK de σ (fun ρ v =>
      match v with
      | .inl x => normKK dl (FAssign.snoc (FAssign.rename σ ρ) x) (fun ρ' w => k (ρ.comp ρ') w)
      | .inr y => normKK dr (FAssign.snoc (FAssign.rename σ ρ) y) (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .abort da, _, _, σ, _, _ => normKK da σ (fun _ v => nomatch v)
  | _, _, _, _, .fv (x := x) _, _, _, _, _, _ => x.elim

/-- **The keyed normalizer**: every typed term, continued by returning its
symbolic value. -/
def KTree.knorm {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) :
    KT Δ A :=
  normKK d σ (fun _ v => .leaf v.derivation)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
