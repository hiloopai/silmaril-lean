# Derived rules for λ_lab with assertions

**Neel Krishnaswami** defines the calculus and states the rules in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md).
These are new Silmaril derivations in his original 123-rule `SSA.Ref.Der`.
They extend [RuleCorrespondence](../RuleCorrespondence/Thms.lean).
All declarations below are in `SSA.BaseRuleRepair`.

## Simulation with a variant

Compare `notes/lab-assertions-theory.md` §1.9, `notes/lab-assertions-proof.md`
§§1.8–1.9 and `notes/lab-assertions.md` §§4.1, 4.6 and 4.11.
Write `J = ∃n. N` for the first invariant. The variant rule has the
following inputs in [`variant`](Variant/Thms.lean).

| Input | Reason |
| --- | --- |
| `ρ`, `hρ`, `wf`, `smaller` | Equivariant well-founded relation and partial typing of the first body at the decreasing back edge, as in `fix-unique`. |
| `hs`, `ht'`, `hh` | Common exits, second body at its invariant, change of entry. All partial. |
| `square`, `hx`, `hz` | The contracted equation and its two §4.1 typings. |
| `hu` | §4.1 typing of the right side of the conclusion, `h[fix s t']`. |

The ordinal references in §4.11 are ambiguous. In the §4.6 display the
second body has its own line and the last line is the square. The proof
explicitly uses the square and unfolds the second loop. We take both
the square and the second-body typing as premises. The ordinary typing
of the **first** body follows by narrowing the back edge and hiding the
variant. Hence the left endpoint is typed. No determinism, nonblocking,
totality, transitivity, weakening law or ban on any base rule is needed.
`erase` and `variant_ungraded` accommodate independently chosen effects
by setting the effects on both input and output records to `Fx.none`.

The proof text contracts two further terms. The public
`RuleCorrespondence.derive_variant` asks for their typings as
`unfold'` and `plug`. We avoid both. The key is that stoup substitution
into `let k = k; t` stops at the new binder.

* [`unfold_let`](Simulation/Thms.lean) wraps the body in this identity
  let, uses fix-β, then removes the wrapper by congruence.
* `unique_let` uses the same wrapper with fix-unique.
  `variant_let` proves the equation with lets in both the premise and
  the conclusion. It needs **no** substituted typing.
* [`project_lab` and `project_reg`](Projection/Thms.lean) preserve
  grades and modes when replacing the stoup by the second projection.
  In the frame and read-only rules the unused component can first be
  given impossible entries, then narrowed. In effect transfer, both
  operands are typed, so stoup β transports the equation.
* `project_lab` supplies `h[snd k]` in
  `RuleCorrespondence.square_iff`. This converts the contracted square
  to the let square. A final stoup β uses `hu`.

This solves simulation without asserting general preservation of fix-β
or either intermediate typing. In particular, general stoup substitution
cannot be treated as a lemma of the unrestricted base calculus. See
[`Read.label_failure`](../BaseStructure/Read/Thms.lean).

## Public import and checks

Run `lake build --wfail +Silmaril.SSA.BaseRuleRepair.Thms` and
`lake env leanchecker --fresh Silmaril.SSA.BaseRuleRepair.Thms`.
Save the following as `Client.lean` and run
`lake env lean -DwarningAsError=true Client.lean`.

```lean
import Silmaril.SSA.BaseRuleRepair.Thms

open SSA SSA.Ref SSA.BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}

-- A block that immediately selects the common exits.
example (hs : Der Sg E (.lab .part L s K)) :
    Der Sg E (.eqLab L (.fix s (.fst .stoup)) s K) := by
  have body : Der Sg E (.lab .part (.prod K K) (.fst .stoup) K) := .fst .stoup
  have q := Der.pair hs (.fix hs body)
  exact (unfold_let hs body).transLab
    ((Der.stoupBetaLab (.sletLab q body) q.fst).transLab (.andBeta1 q.fst hs))

#check variant_ungraded
#print axioms variant
```
