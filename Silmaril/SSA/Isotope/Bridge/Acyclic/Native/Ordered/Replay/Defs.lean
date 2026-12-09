module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Syntactic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.PureReplay.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs

/-! # Native ordered replay on written structured λSSA

For the test signature `TSig` (free pure generators, the test, visible
requests with labels in preorders `P k`, `abort`) at the purity test
`TEff.pure`, two native syntactic relations on written structured acyclic
λSSA (`Code`, single exit):

- `OpLe a a'` on operands (λSSA expressions, whose erasure is
  `Morphism.CaseSSA.erase`): the **oriented primitive step** raises the label
  of one visible request, `r_p(t) ⊑ r_q(t)` for `p ≤ q`, in any expression
  context, reflexively and transitively;
- `CodeLe c d` on written code: the typed native contextual and transitive
  closure of
  - **native equational replay** (`replay`): native replay with pure β
    (`PureReplayEqv TEff.pure`: the captured replay seed and β for certified
    pure operands) between the literal guarded embeddings `c.guardedSSA 0`
    and `d.guardedSSA 0` at the single exit `[A]`;
  - operand steps (`OpLe`) at returned operands, `let` and `let₂` operands and
    case scrutinees;
  - monotonicity in every structured position (`let₁`, `let₂`, `case`
    branches, `join` entry and block).

Neither relation is premised on compiled LetCase refinement or on ordered
validity; typing is intrinsic to `Code` and `Operand`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "LTm" => LetCase.LocallyNameless.Tm Empty

/-- **Native operand order**: raise the label of one visible request, in any
expression context. -/
inductive OpLe : {n : Nat} → LTm Σ' n → LTm Σ' n → Prop
  | refl {n : Nat} (t : LTm Σ' n) : OpLe t t
  | label {n : Nat} {k : K} {p q : P k} (t : LTm Σ' n) (hpq : p ≤ q) :
      OpLe (.op (TSig.eprim k p) t) (.op (TSig.eprim k q) t)
  | op {n : Nat} (f : Σ') {a a' : LTm Σ' n} : OpLe a a' → OpLe (.op f a) (.op f a')
  | let₁ {n : Nat} {a a' : LTm Σ' n} {b b' : LTm Σ' (n + 1)} :
      OpLe a a' → OpLe b b' → OpLe (.let₁ a b) (.let₁ a' b')
  | pair {n : Nat} {a a' b b' : LTm Σ' n} : OpLe a a' → OpLe b b' → OpLe (.pair a b) (.pair a' b')
  | let₂ {n : Nat} {a a' : LTm Σ' n} {c c' : LTm Σ' (n + 2)} :
      OpLe a a' → OpLe c c' → OpLe (.let₂ a c) (.let₂ a' c')
  | inl {n : Nat} {a a' : LTm Σ' n} : OpLe a a' → OpLe (.inl a) (.inl a')
  | inr {n : Nat} {a a' : LTm Σ' n} : OpLe a a' → OpLe (.inr a) (.inr a')
  | case {n : Nat} {e e' : LTm Σ' n} {l l' r r' : LTm Σ' (n + 1)} :
      OpLe e e' → OpLe l l' → OpLe r r' → OpLe (.case e l r) (.case e' l' r')
  | abort {n : Nat} {a a' : LTm Σ' n} : OpLe a a' → OpLe (.abort a) (.abort a')
  | trans {n : Nat} {a b c : LTm Σ' n} : OpLe a b → OpLe b c → OpLe a c

/-- **Native ordered replay** on written structured λSSA at a single exit. -/
inductive CodeLe : {n : Nat} → {β : BoundCtx (Ty α) n} → {A : Ty α} →
    Code Σ' β A → Code Σ' β A → Prop
  | refl {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} (c : Code Σ' β A) : CodeLe c c
  | replay {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d : Code Σ' β A}
      (h : PureReplayEqv TEff.pure β.toList (c.guardedSSA 0) (d.guardedSSA 0) [A]) :
      CodeLe c d
  | br {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {a a' : Operand Σ' β A} (h : OpLe a.1 a'.1) :
      CodeLe (.br a) (.br a')
  | let₁ {n : Nat} {β : BoundCtx (Ty α) n} {X A : Ty α} {a a' : Operand Σ' β X}
      {b b' : Code Σ' (β.snoc X) A} (ha : OpLe a.1 a'.1) (hb : CodeLe b b') :
      CodeLe (.let₁ a b) (.let₁ a' b')
  | let₂ {n : Nat} {β : BoundCtx (Ty α) n} {X Y A : Ty α} {a a' : Operand Σ' β (.product X Y)}
      {b b' : Code Σ' ((β.snoc X).snoc Y) A} (ha : OpLe a.1 a'.1) (hb : CodeLe b b') :
      CodeLe (.let₂ a b) (.let₂ a' b')
  | case {n : Nat} {β : BoundCtx (Ty α) n} {X Y A : Ty α} {e e' : Operand Σ' β (.coprod X Y)}
      {l l' : Code Σ' (β.snoc X) A} {r r' : Code Σ' (β.snoc Y) A}
      (he : OpLe e.1 e'.1) (hl : CodeLe l l') (hr : CodeLe r r') :
      CodeLe (.case e l r) (.case e' l' r')
  | join {n : Nat} {β : BoundCtx (Ty α) n} {X A : Ty α} {e e' : Code Σ' β X}
      {b b' : Code Σ' (β.snoc X) A} (he : CodeLe e e') (hb : CodeLe b b') :
      CodeLe (.join e b) (.join e' b')
  | trans {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} {c d e : Code Σ' β A} :
      CodeLe c d → CodeLe d e → CodeLe c e

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
