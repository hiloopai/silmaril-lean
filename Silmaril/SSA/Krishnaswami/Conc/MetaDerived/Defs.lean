module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaDerived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S14) The derived formers `spawn` and `par` (notes/concurrent/syntax.md 3.12, theorems.md 6.1)

```
spawn (k'. e); r            :=   let a = fork[P, emp] (k'. e); detach a; r
par (k₁. r₁) (k₂. r₂); r    :=   let a = fork[P₁, Q₁] (k₁. r₁); let k₂ = λ_. (join a; r); r₂
```

* `CTm.spawn P E c r`, `CTm.par P₁ Q₁ r₁ r₂ r`: the two formers.  `E` is a formula whose meaning is
  `emp`: the formulas are a parameter, and a model need not have one.
* `CDer.forkBoth`: the rule `fork` of syntax.md 3.11 in both modes, with the condition of the total
  mode on `P` asked in that mode only.
* `CDer.spawn`: the rule `spawn`, in both modes.
* `CDer.par_of_join`: the rule `par`, from the typing of the `join` at the exit of the second thread.
  `CDer.par`: the rule `par` in the partial mode.  `CDer.parObs`: the rule `par` in both modes, with an
  `obs(m, O)` in the frame and the level of `Q₁` below `(m, O)`.

**The effect.**  The notes write `⟨fork⟩ · (ε_c ∥ ⟨detach⟩ · ε)`, where "`⟨detach⟩` stands for `⟨detach(a)⟩`
with `a` taken out by `sub-effect`".  The rule `fork` asks that the effect of the rest is an effect
over `Γ`, weakened by `a`.  `⟨detach⟩` and `⟨join⟩` are the generators at any argument,
`CEffAlg.detachAny` and `CEffAlg.joinAny`: they are over `Γ`, and `⟨detach(a)⟩ ≤ ⟨detach(−)⟩`
(`CEffAlg.detach_wk_le`, `CEffAlg.joinT_wk_le`).

They use (S2).  `par` uses the rules `then` and `frame`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `spawn[P, E] (k'. c); r`, for a formula `E` for `emp`: the child is detached at once. -/
def CTm.spawn (P E : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg) :
    CTm T Γ l .reg :=
  .fork P E c (.detach (.var .z) r.wk)

/-- `par[P₁, Q₁] (k₁. r₁) (k₂. r₂); r`: the second thread runs in the parent, and joins the first
at its exit. -/
def CTm.par (P₁ Q₁ : FmlIn T Γ) (r₁ r₂ : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg) :
    CTm T Γ l .reg :=
  .fork P₁ Q₁ r₁ (.slet (.lam (CTm.join (.var .z) r.wk).wk) r₂.wk)

/-- The body of the exit of the second thread of `par` is `join a; r`, weakened twice. -/
theorem CTm.par_eq (P₁ Q₁ : FmlIn T Γ) (r₁ r₂ : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg) :
    CTm.par P₁ Q₁ r₁ r₂ r =
      .fork P₁ Q₁ r₁ (.slet (.lam (.join (.var (.s .z)) r.wk.wk)) r₂.wk) := rfl

end Ref

end SSA
