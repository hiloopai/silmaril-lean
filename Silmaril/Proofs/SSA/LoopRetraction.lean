module

public import Silmaril.SSA.LoopRetraction.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
import Silmaril.SSA.Refinement.UniformDer.Syntax.Thms

/-!
# Loop simulation with a pure map back

Silmaril proofs of the argument in Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ghost.md`, case (b), at
`160b170496130716d9d78849209f18feb0a1a2ce`.
-/

public section

namespace SSA.LoopRetraction.Proofs

open Designated SepAlg
open Designated.Ref hiding CDerOn StoupRules
open scoped ProdAlg
open Lockset.Ref (CDerOn StoupRules)
open Specified.Ref (OpSpecs)
open SSA.Ref (CRuleD16)

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

section Syntax

variable {I : Interpretation A B W} {T : ThrModel I N}
  {Sg : OpSpecs T} {E : CEffAlg T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
  {h : CTm T Γ ξ m' (.lab m)} {π : CTm T Γ ξ m (.lab m')}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k m') (.lab m')}

theorem cancel (D : Steps R b) {x : CTm T Γ ξ l (.lab m)} {y : CTm T Γ ξ l (.lab m')}
    (dx : CDerOn Sg E Ax R (.lab .part L x M))
    (dh : CDerOn Sg E Ax R (.lab .part M' h M)) (dp : CDerOn Sg E Ax R (.lab .part M π M'))
    (projected : CDerOn Sg E Ax R (.lab .part L (π.ssubst x) M'))
    (back : CDerOn Sg E Ax R (.eqLab b M (.slet π h) .stoup M))
    (loop : CDerOn Sg E Ax R (.eqLab b L y (π.ssubst x) M')) :
    CDerOn Sg E Ax R (.eqLab b L x (.slet y h) M) := by
  have unit : CDerOn Sg E Ax R (.eqLab b L (.slet x .stoup) x M) :=
    .stoupBetaLab D.beta (.sletLab D.slet .part dx (.stoup D.stoup .part)) dx
  have nest : CDerOn Sg E Ax R (.eqLab b L (.slet x (.slet π h)) (.slet (π.ssubst x) h) M) :=
    .stoupBetaLab D.beta (.sletLab D.slet .part dx (.sletLab D.slet .part dp dh))
      (.sletLab D.slet .part projected dh)
  have left := CDerOn.congSletLab D.cong (.reflLab D.refl dx) back
  have right := CDerOn.congSletLab D.cong loop (.reflLab D.refl dh)
  exact .transLab D.trans (.symmLab D.symm (.transLab D.trans left unit))
    (.transLab D.trans nest (.symmLab D.symm right))

theorem composites {R₀ : Bool → CRuleD16 → Prop}
    (H : StoupRules Sg E Ax R) (sub : ∀ b c, R₀ b c → R b c) (no : ¬ R₀ false .roInv)
    (dh : CDerOn Sg E Ax R₀ (.lab .part M' h M))
    (dp : CDerOn Sg E Ax R₀ (.lab .part M π M'))
    {x : CTm T Γ ξ l (.lab m)} {y : CTm T Γ ξ l (.lab m')}
    (dx : CDerOn Sg E Ax R (.lab .part L x M)) (dy : CDerOn Sg E Ax R (.lab .part L y M')) :
    Composites Sg E Ax R L M M' h π x y := by
  exact ⟨dh.ssubstOn_lab_of_noRoInv H sub no id (dp.mono sub),
    dp.ssubstOn_lab_of_noRoInv H sub no id dx, dh.ssubstOn_lab_of_noRoInv H sub no id dy⟩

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
    CDerOn Sg E Ax R (.eqLab b L (.fix s t) (h.ssubst (.fix s u)) M) := by
  have loop : CDerOn Sg E Ax R (.eqLab b L (.fix s u) (π.ssubst (.fix s t)) M') := by
    rcases allowed with unif | ⟨unif, names⟩
    · exact .fixUnif unif pure ds du dt dp round
    · exact .fixUnifN unif pure names ds du dt dp round
  have dx := CDerOn.fix D.fix ds dt
  have dy := CDerOn.fix D.fix ds du
  have bound := CDerOn.transLab D.trans (.stoupBetaLab D.beta (.sletLab D.slet .part dp dh) C.back) back
  exact .transLab D.trans (cancel D dx dh dp C.projected bound loop)
    (.stoupBetaLab D.beta (.sletLab D.slet .part dy dh) C.target)

end Syntax

section Model

open SSA.Designated.SC

variable {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
  {h : CTm T Γ ξ m' (.lab m)} {π : CTm T Γ ξ m (.lab m')}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k m') (.lab m')}

private theorem bindEq {E : EqSem T} {s' : CTm T Γ ξ l (.lab k)} {v w : CTm T Γ ξ k (.lab m)}
    (es : CEqLab E L s s' K) (ev : CEqLab E K v w M) :
    CEqLab E L (v.ssubst s) (w.ssubst s') M := by
  intro γ a q hq D hD hqD
  rw [CTm.den_ssubst, CTm.den_ssubst]
  exact es.slet ev γ a q hq D hD hqD

theorem onRuns (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
    (pure : π.Pure) (names : π.KeepsNames M')
    (ds : CValidLab L s K) (dt : CValidLab (.prod K M) t M) (du : CValidLab (.prod K M') u M')
    (dh : CValidLab M' h M) (dp : CValidLab M π M')
    (back : CEqLab (EqSem.poolR T he hi hw hl) M (h.ssubst π) .stoup M)
    (round : CEqLab (EqSem.poolR T he hi hw hl) (.prod K M)
      (u.ssubst (.pair (.fst .stoup) (π.ssubst (.snd .stoup)))) (π.ssubst t) M') :
    CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (h.ssubst (.fix s u)) M := by
  have loop := CEqLab.fixUnif_poolR he hw hi hl pure names ds du dt dp round
  have dx : CEqLab (EqSem.poolR T he hi hw hl) L (.fix s t) (.fix s t) M :=
    (CEqLab.refl he hw ds).fix (CEqLab.refl he hw dt)
  have cancel := bindEq dx back
  rw [UniformDer.associate] at cancel
  exact ((bindEq loop (CEqLab.refl he hw dh)).trans cancel).symm

end Model

end SSA.LoopRetraction.Proofs
