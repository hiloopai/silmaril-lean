module

public import Silmaril.SSA.Refinement.RunUniformity.Stall.Thms
public import Silmaril.SSA.Refinement.RunUniformity.Typed.Thms

/-!
# The delay obstruction to outer feedback

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.RunUniformity

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

open Pool.PoolTraces
open Sys.MarkBudget (Bounded Many Stall)

/-- Finite tests only. Each named word may have its own delay bounds,
independent of prefix length. No names or steps need agree across the
different finite witnesses, and the target may use different bounds. -/
def Transfers (M : LTyR T.parts Γ m) (u v : CTm T Γ ξ l (.lab m)) : Prop :=
  ∀ γ x q, q ∈ M.at γ x →
    ∀ (D : Finset A) (E : Pool.Env A W T.Fml (I.lab l)) [MulAction (FinPerm A) E.Q]
      (z : E.Q) (i : A) (U : Tbl A W T.Fml) (o : Option T.Fml),
      supp γ ∪ supp x ⊆ D → Start E D U i q.1 o z →
      Fits T.sem (Cfg.one U i (u.den γ x) q.1 o) (E.part z) →
      ∀ (w : List (Letter E)) f,
        let R := sys I.Mt T.sem (along D (some f : Tail E))
        Bounded R (D, Cfg.one U i (u.den γ x) q.1 o, ⟨z, w, 0⟩) →
          Bounded R (D, Cfg.one U i (v.den γ x) q.1 o, ⟨z, w, 0⟩)

/-- One named schedule. The original input has a uniform delay budget.
Both the source on a single private swap and the projected loop meet
every finite demand, fail every uniform budget and have an internal
path as in `Stall`. Both atoms are known at the common start. -/
def DelayFailure (M : LTyR T.parts Γ m) (u v : CTm T Γ ξ l (.lab m))
    (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∃ γ x q y a b,
    let x' := FinPerm.swap a b • x
    q ∈ M.at γ x ∧ q ∈ M.at γ x' ∧ h.den γ x = Tree.ret y ∧ h.den γ x' = Tree.ret y ∧
    a ∈ supp x ∧ a ∉ supp γ ∪ supp y ∪ supp q.1 ∧ b ∉ supp γ ∪ supp x ∪ supp q.1 ∧
    ∃ (D : Finset A) (E : Pool.Env A W T.Fml (I.lab l)) (_ : MulAction (FinPerm A) E.Q)
      (z : E.Q) (i : A) (U : Tbl A W T.Fml) (o : Option T.Fml),
      insert b (supp γ ∪ supp x ∪ supp q.1) ⊆ D ∧ Start E D U i q.1 o z ∧
      Fits T.sem (Cfg.one U i (u.den γ x) q.1 o) (E.part z) ∧
      ∃ (w : List (Letter E)) (f : _),
        let R := sys I.Mt T.sem (along D (some f : Tail E))
        Bounded R (D, Cfg.one U i (u.den γ x) q.1 o, ⟨z, w, 0⟩) ∧
        ∀ c, c = u.den γ x' ∨ c = v.den γ x →
          let a₀ := (D, Cfg.one U i c q.1 o, (⟨z, w, 0⟩ : Cursor E))
          Many R a₀ ∧ ¬ Bounded R a₀ ∧ Stall R a₀

/-- The target has no infinite internal step sequence from any reachable
pool. This permits bottom and infinitely many observer moves. It is
stronger than requiring each individual instruction to terminate. -/
def InternalAcc (M : LTyR T.parts Γ m) (v : CTm T Γ ξ l (.lab m)) : Prop :=
  ∀ γ x q, q ∈ M.at γ x →
    ∀ (D : Finset A) (E : Pool.Env A W T.Fml (I.lab l)) [MulAction (FinPerm A) E.Q]
      (z : E.Q) (i : A) (U : Tbl A W T.Fml) (o : Option T.Fml),
      supp γ ∪ supp x ⊆ D → Start E D U i q.1 o z →
      Fits T.sem (Cfg.one U i (v.den γ x) q.1 o) (E.part z) →
      let R := sys I.Mt T.sem E
      ∀ a, R.Reach (D, Cfg.one U i (v.den γ x) q.1 o, z) a → Acc (fun y x => R.step x y) a

end SSA.Designated.Ref.RunUniformity
