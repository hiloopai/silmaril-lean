module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Defs

/-! # Query blocks on each side of a shared request

`interleaveBlocks q g a s body` runs:

```
x₀ … x_{k-1} ← q        -- an early block of fixed queries over `Δ`
r ← g(a)                -- a request whose argument `a` is over `Δ`
y₀ … y_{l-1} ← s        -- a late block over `Δ` and the reply `r`
body                    -- over `Δ`, the early answers, `r` and the late answers
```

Neither the request argument nor a late key may mention an early answer,
because `a` and `s` are stated over `Δ` and `Δ.snoc R`. Either block may be
empty.

Its request-first form binds `r ← g(a)` and then one list `K` over
`Δ.snoc R` containing the weakened early queries and the late queries.
`blockSlots K σq σs` maps the interleaved body context into the answer
context of `K`:
- early answer `i` goes to answer `σq i`;
- the reply goes to the reply;
- late answer `i` goes to answer `σs i`;
- `Δ` stays in place.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The late block read after the early answers. -/
def lateBlock {k l : Nat} (q : Fin k → Query Φ Δ) (R : Ty α) (s : Fin l → Query Φ (Δ.snoc R)) :
    Fin l → Query Φ ((answerCtx Δ q).snoc R) :=
  fun i => (s i).rename ((answerWeaken Δ q).up R)

/-- Early block, request, late block, body. -/
def interleaveBlocks {k l : Nat} (q : Fin k → Query Φ Δ) (g : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (body : Tm Empty Φ (n + k + 1 + l)) : Tm Empty Φ n :=
  bindQueries q (.let₁ (.op g ((a.rename (answerWeaken Δ q)).term))
    (bindQueries (lateBlock q (instrTrg (τ := Ty α) g) s) body))

/-- The context of an interleaved body. -/
abbrev blocksCtx {k l : Nat} (q : Fin k → Query Φ Δ) (g : Φ)
    (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) : BoundCtx (Ty α) (n + k + 1 + l) :=
  answerCtx _ (lateBlock q (instrTrg (τ := Ty α) g) s)

def interleaveBlocksDerivation {k l : Nat} (q : Fin k → Query Φ Δ) (g : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    {body : Tm Empty Φ (n + k + 1 + l)} {D : Ty α} (d : Derivation Φ Γ₀ (blocksCtx q g s) body D) :
    Derivation Φ Γ₀ Δ (interleaveBlocks q g a s body) D :=
  bindDerivation q (.let₁ (.op (f := g) (a.rename (answerWeaken Δ q)).derivation)
    (bindDerivation (lateBlock q (instrTrg (τ := Ty α) g) s) d))

/-- Early slots into the request-first answer context. -/
def earlySlots {R : Ty α} {m : Nat} (K : Fin m → Query Φ (Δ.snoc R)) :
    {k : Nat} → (Fin k → Fin m) → Fin (n + k) → Fin (n + 1 + m)
  | 0, _ => fun j => (answerWeaken (Δ.snoc R) K).toFun j.succ
  | k + 1, σ => Fin.cases (answerSlot (n + 1) (σ (Fin.last k)))
      (earlySlots K (fun i : Fin k => σ i.castSucc))

/-- All interleaved slots into the request-first answer context. -/
def blockSlots {R : Ty α} {m k : Nat} (K : Fin m → Query Φ (Δ.snoc R)) (σq : Fin k → Fin m) :
    {l : Nat} → (Fin l → Fin m) → Fin (n + k + 1 + l) → Fin (n + 1 + m)
  | 0, _ => Fin.cases ((answerWeaken (Δ.snoc R) K).toFun 0) (earlySlots K σq)
  | l + 1, σs => Fin.cases (answerSlot (n + 1) (σs (Fin.last l)))
      (blockSlots K σq (fun i : Fin l => σs i.castSucc))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
