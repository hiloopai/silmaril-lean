module

public import Silmaril.SSA.KrishnaswamiB387.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Adequacy.Thms

/-!
# Pool observations and RA contexts across revisions

New Silmaril consequences of Neel Krishnaswami's proofs in `ssa-v2`,
`lean/SSA/Thread/PoolShows.lean`, `Std/EqPoolThr.lean` and `RA/PoolAdequacy.lean`.
See `docs/ssa/guides/ssa-krishnaswami-b387.md`.
-/

public section

namespace SSA

open Nom SepAlg
open scoped ProdAlg

namespace Pool

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml X : Type u} [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {sem : Fml → Set (Part 𝔸 W Fml)} {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q]

/-- Fixing the left state's known names recovers the entire earlier comparison,
including the infinite-run clause. -/
theorem ShLeB387.iff_shLe {s t : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} :
    ShLeB387 M sem E s.1 s t ↔ ShLe M sem E s t :=
  ⟨fun h => ⟨h.fin, h.inf⟩, fun h => ⟨h.fin, h.inf⟩⟩

end Pool

namespace RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}
  {Γ : Ctx Std.sigD16} {l : Std.sigD16.LTy} {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
  {r r' : CTmD16 (Std.thrD16 𝔸) Γ l .reg} {P : CAssnD16 (Std.thrD16 𝔸) Γ}

/-- Outer standard equations have equal erased outcomes in every safe RA pool
context. The fifteen laws are proved. Only enabled outer determinism and
uniformity rules require additional evidence. -/
theorem ctxEq_thr_std
    (hDet : R true .det → (Std.poolEqD16 𝔸).DetSound (Std.effSemD16 𝔸))
    (hU : R true .fixUnif → (Std.poolEqD16 𝔸).Unif)
    (h : CDerOnD16 (Std.specsD16 𝔸) (Std.effD16 𝔸) (Std.axD16 𝔸) R (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (Std.thrD16 𝔸).sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  Over.ctxEq_iff.2 (Std.CEqD16.ctxEq_std hDet hU h)

/-- With those two outer rules disabled, either flag gives contextual equality.
The inner rules and all thread and lock laws may be enabled. -/
theorem ctxEq_std_of_noDet_noFixUnif {b : Bool}
    (hDet : ¬ R true .det) (hU : ¬ R true .fixUnif)
    (h : CDerOnD16 (Std.specsD16 𝔸) (Std.effD16 𝔸) (Std.axD16 𝔸) R (.eqReg b L r r' P)) :
    (overT 𝔸).CtxEq (Std.thrD16 𝔸).sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') := by
  cases b
  · exact ctxEq_inner_std Std.teqAt_axD16 h
  · exact ctxEq_thr_std (fun hd => (hDet hd).elim) (fun hu => (hU hu).elim) h

end RAV
end SSA
