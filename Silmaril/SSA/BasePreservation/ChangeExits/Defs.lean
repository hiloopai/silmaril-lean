module

public import Silmaril.SSA.BasePreservation.Abstraction.Thms
public import Silmaril.SSA.RecordSaturation.Thms
public import Silmaril.SSA.BasePreservation.ValueExpansion.Thms
public import Silmaril.SSA.BasePreservation.DiscardName.Thms
public import Silmaril.SSA.BasePreservation.Coarse.Thms

/-! # Testing base equations with permissive exits

New S2 and S7 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.ChangeExits
open Ref SSA.Std Escape BaseStructure RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Saturate a single-location replacement comparison. All exits accept any
argument and heap. Any heap extending the fresh caller input is admitted. -/
def test (s : Site N) : Site.J N :=
  .eqReg (exits (model N) (Addr :: s.Γ) s.l) (RTm.slet (.lam s.r) s.c).wk
    (Standard.statement s.P s.Q s.r).wk (((s.P.star s.F).wk.and Assn.fresh).star .top)

/-- A separate allocation comparison, with permissive exits and no
owned input. Stable under reindexing (including existential witnesses).
The usual base congruence rule has no freshness clause. -/
def Allocation {Γ l} (v : Tm sig .pure Γ (sig.esrc .alloc)) (r t : RTm (model N) (Addr :: Γ) l .reg) : Prop :=
  ∀ {Δ} (σ : Subst Γ Δ), Proven (.eqReg (exits (model N) Δ l)
    ((RTm.op (I := model N) .alloc v r).subst σ) ((RTm.op (I := model N) .alloc v t).subst σ) .emp)

/-- Disjoint edits under sequential region constructors. A label or parallel
node can remain unchanged. Region equations need no assumed congruence at
a parallel node. The reverse value step has an embedded redex. -/
inductive Edit : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | same {Γ l} (r : RTm (model N) Γ l .reg) : Edit r r
  | contract {Γ l} {r t : RTm (model N) Γ l .reg} :
      RootBeta.ValueStep r t → Edit r t
  | expand {Γ l} {u : Reg sig Γ l} {r : RTm (model N) Γ l .reg} :
      RootBeta.ValueStep (Conservativity.Sequential.embed (model N) u) r →
      Edit r (Conservativity.Sequential.embed (model N) u)
  | discard {Γ l} (r : RTm (model N) Γ l .reg) {u : RTm (model N) (Addr :: Γ) l .reg} :
      u = r.wk → Edit (.new u) r
  | unit {Γ l} (P : Assn (model N) (.unit :: Γ)) (r : RTm (model N) (.unit :: Γ) l .reg) :
      Edit (.observe .unit P r) (r.subst₁ .unit)
  | alloc {Γ l} (v : Tm sig .pure Γ (sig.esrc .alloc)) {r t : RTm (model N) (Addr :: Γ) l .reg} :
      Allocation v r t → Edit r t → Edit (.op .alloc v r) (.op .alloc v t)
  | pick {Γ l} {r t : RTm (model N) (Addr :: Γ) l .reg} :
      Edit r t → Edit (.inhale Addr .emp r) (.new t)
  | slet {Γ l k} (x : RTm (model N) Γ l (.lab k)) {r t : RTm (model N) Γ k .reg} :
      Edit r t → Edit (.slet x r) (.slet x t)
  | let_ {Γ l A} (v : Tm sig .pure Γ A) {r t : RTm (model N) (A :: Γ) l .reg} :
      Edit r t → Edit (.let_ v r) (.let_ v t)
  | letpair {Γ l A B} (v : Tm sig .pure Γ (.prod A B)) {r t : RTm (model N) (B :: A :: Γ) l .reg} :
      Edit r t → Edit (.letpair v r) (.letpair v t)
  | case {Γ l A B} (v : Tm sig .pure Γ (.sum A B)) {r t : RTm (model N) (A :: Γ) l .reg}
      {s u : RTm (model N) (B :: Γ) l .reg} :
      Edit r t → Edit s u → Edit (.case v r s) (.case v t u)
  | op {Γ l f} (v : Tm sig .pure Γ (sig.esrc f)) {r t : RTm (model N) (sig.etrg f :: Γ) l .reg} :
      f ≠ .alloc → Edit r t → Edit (.op f v r) (.op f v t)
  | inhale {Γ l A} (P : Assn (model N) (A :: Γ)) {r t : RTm (model N) (A :: Γ) l .reg} :
      Edit r t → Edit (.inhale A P r) (.inhale A P t)
  | exhale {Γ l A} (P : Assn (model N) (A :: Γ)) {r t : RTm (model N) (A :: Γ) l .reg} :
      Edit r t → Edit (.exhale A P r) (.exhale A P t)
  | observe {Γ l A} (P : Assn (model N) (A :: Γ)) {r t : RTm (model N) (A :: Γ) l .reg} :
      Edit r t → Edit (.observe A P r) (.observe A P t)
  | new {Γ l} {r t : RTm (model N) (Addr :: Γ) l .reg} :
      Edit r t → Edit (.new r) (.new t)

end SSA.BasePreservation.ChangeExits
