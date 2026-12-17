module

public import Silmaril.SSA.BasePreservation.JointExits.Defs

/-! # Inversion at an inline observation and release

New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/inline-loss.md`. -/

@[expose] public section

namespace SSA.BasePreservation.JointExits
open Nom Ref SepAlg SSA.Std BaseStructure BaseStructure.Standard
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {l : sig.LTy} {γ : (model N).env Γ} {r : RTm (model N) Γ l .reg}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {H : EffAlg (model N)}
  {q z : N} {w : Heap N}
local notation "Md" => model N
local notation "Addr" => Ty.base Std.SBase.loc

/-- A missing-key exit with arbitrarily fresh representatives. -/
def Drops (c : (Md).T ((Md).lab l)) (w : Heap N) (q : N) : Prop :=
  q ∈ w.dom ∧ ∀ D : Finset N, ∃ B x t, (Md).M.Exits c w B x t ∧ Disjoint B D ∧ q ∉ t.dom

/-- The first instruction frees q. There is no test on the continuation. -/
def StartsFree (r : RTm Md Γ l .reg) (γ : (Md).env Γ) (q : N) : Prop :=
  ∃ (v : Tm sig .pure Γ Addr) (t : RTm Md (.unit :: Γ) l .reg),
    r = .op SEOp.free v t ∧ (Md).val v γ = q

/-- An inline observation with exchangeable footprints immediately frees q.
The prefix may bind arbitrary labels and generate or allocate names. For
these last binders the test must hold outside some finite exception set. -/
inductive Exposes (q z : N) : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → (model N).env Γ → Prop
  | obs {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {U : Assn (model N) (A :: Γ)} {t : RTm (model N) (A :: Γ) l .reg}
      {γ : (model N).env Γ} :
      (∀ x, ((U.fam γ).sat x).Nonempty → StartsFree t (γ, x) q ∧ Offers z ((U.fam γ).sat x)) →
      Exposes q z (.observe A U t) γ
  | new {Γ : Ctx sig} {l : sig.LTy} {t : RTm (model N) (Addr :: Γ) l .reg} {γ : (model N).env Γ}
      (K : Finset N) : (∀ b ∉ K, Exposes q z t (γ, b)) → Exposes q z (.new t) γ
  | alloc {Γ : Ctx sig} {l : sig.LTy} {v : Tm sig .pure Γ (sig.esrc .alloc)} {t : RTm (model N) (Addr :: Γ) l .reg}
      {γ : (model N).env Γ} (K : Finset N) :
      (∀ b ∉ K, Exposes q z t (γ, b)) → Exposes q z (.op .alloc v t) γ
  | slet {Γ : Ctx sig} {l k : sig.LTy} {u : RTm (model N) Γ l (.lab k)}
      {t : RTm (model N) Γ k .reg} {γ : (model N).env Γ} :
      Exposes q z t γ → Exposes q z (.slet u t) γ

end SSA.BasePreservation.JointExits
