module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs

/-! # One pure query on each side of a shared request

An interleaved program `interleave p g a s body` runs:

```
let x = p          -- an early fixed query over `Δ`
let r = g(a)       -- a request whose argument `a` is over `Δ`, not `x`
let y = s          -- a late fixed query over `Δ` and the reply `r`, not `x`
body               -- over `x`, `r` and `y`
```

Its request-first form binds the request first and then the two queries as
one list `pair p⁺ s` over `Δ.snoc R`. Here `p⁺` is the early query weakened
past the reply, and the body has its `x` and `r` slots exchanged
(`Tm.up (swapTwo n)`).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- A query read over a larger context. -/
def Query.rename {m : Nat} {Δ' : BoundCtx (Ty α) m} (ρ : BoundCtx.Renaming Δ Δ')
    (q : Query Φ Δ) : Query Φ Δ' :=
  ⟨q.op, q.arg.rename ρ⟩

/-- The two-element list `p, s`. -/
def Query.pair (p s : Query Φ Δ) : Fin 2 → Query Φ Δ := Fin.cases p (fun _ => s)

/-- Early query, shared request, late query, body. -/
def interleave (p : Query Φ Δ) (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) (body : Tm Empty Φ (n + 3)) : Tm Empty Φ n :=
  .let₁ (.op p.op p.arg.term)
    (.let₁ (.op g ((a.rename (BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) p.op))).term))
      (.let₁ (.op s.op ((s.arg.rename
          ((BoundCtx.Renaming.succ Δ (instrTrg (τ := Ty α) p.op)).up
            (instrTrg (τ := Ty α) g))).term))
        body))

/-- The context of an interleaved body: `y`, `r`, `x`, then `Δ`. -/
abbrev interleaveCtx (p : Query Φ Δ) (g : Φ) (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) :
    BoundCtx (Ty α) (n + 3) :=
  ((Δ.snoc (instrTrg (τ := Ty α) p.op)).snoc (instrTrg (τ := Ty α) g)).snoc
    (instrTrg (τ := Ty α) s.op)

def interleaveDerivation (p : Query Φ Δ) (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
    (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) {body : Tm Empty Φ (n + 3)} {D : Ty α}
    (d : Derivation Φ Γ₀ (interleaveCtx p g s) body D) :
    Derivation Φ Γ₀ Δ (interleave p g a s body) D :=
  .let₁ (.op (f := p.op) p.arg.derivation)
    (.let₁ (.op (f := g) (a.rename (BoundCtx.Renaming.succ Δ _)).derivation)
      (.let₁ (.op (f := s.op) (s.arg.rename ((BoundCtx.Renaming.succ Δ _).up _)).derivation) d))

/-- The early query weakened past the reply, then the late query. -/
def requestFirstList (p : Query Φ Δ) (g : Φ) (s : Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) :
    Fin 2 → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)) :=
  Query.pair (p.rename (BoundCtx.Renaming.succ Δ _)) s

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
