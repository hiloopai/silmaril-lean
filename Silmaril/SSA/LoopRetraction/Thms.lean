module

public import Silmaril.SSA.LoopRetraction.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
import Silmaril.Proofs.SSA.LoopRetraction

/-!
# Loop simulation with a pure map back

Silmaril proofs of the argument in Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ghost.md`, case (b), at
`160b170496130716d9d78849209f18feb0a1a2ce`.
-/

public section

namespace SSA.LoopRetraction

open Designated SepAlg
open Designated.Ref hiding CDerOn StoupRules
open scoped ProdAlg
open Lockset.Ref (CDerOn StoupRules)
open Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- The unrestricted calculus has every composition rule. -/
theorem Steps.all (b : Bool) : Steps (fun _ _ => True) b :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

section Syntax

variable {I : Interpretation A B W} {T : ThrModel I N}
  {Sg : OpSpecs T} {E : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
  {h : CTm T Γ ξ m' (.lab m)} {π : CTm T Γ ξ m (.lab m')}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k m') (.lab m')}

/-- Cancellation with explicit stoup bindings. Here even the round
trip uses a binding. There is no substitution into the typing of `h`. -/
theorem cancel (D : Steps R b) {x : CTm T Γ ξ l (.lab m)} {y : CTm T Γ ξ l (.lab m')}
    (dx : CDerOn Sg E Ax R (.lab .part L x M))
    (dh : CDerOn Sg E Ax R (.lab .part M' h M)) (dp : CDerOn Sg E Ax R (.lab .part M π M'))
    (projected : CDerOn Sg E Ax R (.lab .part L (π.ssubst x) M'))
    (back : CDerOn Sg E Ax R (.eqLab b M (.slet π h) .stoup M))
    (loop : CDerOn Sg E Ax R (.eqLab b L y (π.ssubst x) M')) :
    CDerOn Sg E Ax R (.eqLab b L x (.slet y h) M) :=
  Proofs.cancel D dx dh dp projected back loop

/-- Only the two map typings need to avoid read-only invariance.
The exit, loop bodies and equations can use the full target rule set. -/
theorem Composites.of_noRoInv {R₀ : Bool → CRuleD16 → Prop}
    (H : StoupRules Sg E Ax R) (sub : ∀ b c, R₀ b c → R b c) (no : ¬ R₀ false .roInv)
    (dh : CDerOn Sg E Ax R₀ (.lab .part M' h M))
    (dp : CDerOn Sg E Ax R₀ (.lab .part M π M'))
    {x : CTm T Γ ξ l (.lab m)} {y : CTm T Γ ξ l (.lab m')}
    (dx : CDerOn Sg E Ax R (.lab .part L x M)) (dy : CDerOn Sg E Ax R (.lab .part L y M')) :
    Composites Sg E Ax R L M M' h π x y :=
  Proofs.composites H sub no dh dp dx dy

/-- Krishnaswami’s derived fix-simulation rule with a pure map back.
Either uniformity rule suffices. For the restricted rule check names
on the *second* invariant. Neither purity nor determinism is required of `h`. -/
theorem derive (D : Steps R b) (allowed : R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames M')
    (pure : π.Pure)
    (ds : CDerOn Sg E Ax R (.lab .part L s K))
    (dt : CDerOn Sg E Ax R (.lab .part (.prod K M) t M))
    (du : CDerOn Sg E Ax R (.lab .part (.prod K M') u M'))
    (dh : CDerOn Sg E Ax R (.lab .part M' h M)) (dp : CDerOn Sg E Ax R (.lab .part M π M'))
    (C : Composites Sg E Ax R L M M' h π (.fix s t) (.fix s u))
    (back : CDerOn Sg E Ax R (.eqLab b M (h.ssubst π) .stoup M))
    (round : CDerOn Sg E Ax R (.eqLab b (.prod K M)
      (u.ssubst (.pair (.fst .stoup) (π.ssubst (.snd .stoup)))) (π.ssubst t) M')) :
    CDerOn Sg E Ax R (.eqLab b L (.fix s t) (h.ssubst (.fix s u)) M) :=
  Proofs.derive D allowed pure ds dt du dh dp C back round

end Syntax

section Model

open SSA.Designated.SC

variable {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
  {h : CTm T Γ ξ m' (.lab m)} {π : CTm T Γ ξ m (.lab m')}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k m') (.lab m')}

/-- The semantic rule for the five SC observations. No syntactic
substitution premise or rule-set soundness is needed for semantic inputs. -/
theorem onRuns (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (pure : π.Pure) (names : π.KeepsNames M')
    (ds : CValidLab L s K) (dt : CValidLab (.prod K M) t M) (du : CValidLab (.prod K M') u M')
    (dh : CValidLab M' h M) (dp : CValidLab M π M')
    (back : CEqLab (EqSem.poolR T he hi hw hl) M (h.ssubst π) .stoup M)
    (round : CEqLab (EqSem.poolR T he hi hw hl) (.prod K M)
      (u.ssubst (.pair (.fst .stoup) (π.ssubst (.snd .stoup)))) (π.ssubst t) M') :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s u)) M :=
  Proofs.onRuns he hi hw hl pure names ds dt du dh dp back round

end Model

end SSA.LoopRetraction
