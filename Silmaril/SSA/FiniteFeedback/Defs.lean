module

public import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms

/-!
# Finite exits of concurrent feedback

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/equations.md` §§4.6 and
4.14. See `NOTICES/KrishnaswamiSSA` for the pinned calculus. These
definitions use its label syntax and its open-pool observation.
-/

@[expose] public section

namespace SSA.FiniteFeedback

open Nom Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k j : S.LTy}

/-- Run at most `n` rounds of `t`. On exit take the base `s`. If all
`n` rounds return to the loop, continue with `d`. -/
def unroll (s : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod k j) (.lab j))
    (d : CTm T Γ l (.lab j)) : ℕ → CTm T Γ l (.lab j)
  | 0 => d
  | n + 1 => .slet (.pair s (unroll s t d n)) t

/-- Equality of the `Ends` sets at every input of the refined label.
Both sides start with the same known names, table, id, owned part,
optional run token and named environment. Fitting is independent of the
tree. The observer sees the final pool and environment state. -/
def ExitsAt (u v : CTm T Γ l (.lab j)) (J : LTyR T.parts Γ j) : Prop :=
  ∀ γ e, ∀ r ∈ J.at γ e, ∀ (E : Pool.Env 𝔸 W T.Fml (I.lab l)) [MulAction (FinPerm 𝔸) E.Q]
    (D : Finset 𝔸) (q : E.Q) (i : 𝔸) (tbl : Pool.Tbl 𝔸 W T.Fml) (o : Option T.Fml),
    supp γ ∪ supp e ⊆ D → Pool.Start E D tbl i r.1 o q →
    Pool.Fits T.sem (Pool.Cfg.one tbl i (u.den γ e) r.1 o) (E.part q) → ∀ σf qf,
      (Pool.Ends I.Mt T.sem E D (Pool.Cfg.one tbl i (u.den γ e) r.1 o) q σf qf ↔
       Pool.Ends I.Mt T.sem E D (Pool.Cfg.one tbl i (v.den γ e) r.1 o) q σf qf)

end SSA.FiniteFeedback
