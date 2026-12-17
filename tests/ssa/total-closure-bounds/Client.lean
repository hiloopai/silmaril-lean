module

import Silmaril.SSA.TotalClosureBounds.Thms

/-! New Silmaril clients for Neel Krishnaswami's total-closure question.
See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Pool.TotalBounds.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

/-- No condition on the exit lockset, invariant or frame in the
standard heap. Check the starts and held levels only on the actual inputs. -/
theorem standard {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr ℕ).parts Γ l} {r : CTm (thr ℕ) Γ ξ l .reg}
    {P J F : CAssn (thr ℕ) Γ} {δ : Fx}
    (ok : ∀ γ q, q ∈ (P.and J).sat γ → q.2 = Obs.none ∨
      ∃ m O, q.2.Allows m O ∧ HeldInv (thr ℕ).lvl q.1 O)
    (fit : ∀ γ q, q ∈ (P.and J).sat γ →
      HasStart (model ℕ).sig ((model ℕ).lab l) (thr ℕ).sem (supp γ ∪ supp q.1) q.1)
    (h : (SSA.Ref.scTotBelow (thr ℕ)).ValidReg L r P)
    (eff : V4b3f8f5b.SC.CEffRegR L r P δ) (ro : δ.ro) (φ : Fx) :
    (SSA.Ref.scTotBelow (thr ℕ)).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  below_roInv_held Heap.w1 thr_noHeld ok fit h eff ro φ

open Example in
/-- The negative result uses a real owned lock and a fitting start. -/
theorem incompatible (ℓ : ℕ) (D : Finset ℕ) :
    HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D (holding ℓ before).1 ∧
    ¬ HeldInv T.lvl (holding ℓ before).1 ∅ ∧
    (SSA.Ref.scTotCl T).ValidReg out done pre ∧
    ¬ (SSA.Ref.scTotCl T).ValidReg goal done start :=
  ⟨fits before, missing_level before, fun γ => SSA.Ref.scTotBelow_validAt_cl (done_below γ),
    closure_counterexample.2.2.2.2.2⟩

end SSA.Pool.TotalBounds.Client

namespace SSA.RunEffects.TotalInvariant.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

/-- G1 separates both closures from threadwise totality at the strengthened
post. Its closed fork/join run finishes with the original cell. -/
theorem forkJoin (l : ℕ) :
    (SSA.Ref.scTotBelow T).ValidReg target parallel start ∧
    (SSA.Ref.scTotCl T).ValidReg target parallel start ∧
    ¬ (scTot T).ValidReg target parallel start ∧
    (cell l 0, Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) ∧
    ∃ D, Pool.Ends (model ℕ).Mt T.sem (Pool.Env.still _ emp) D
      (Pool.Cfg.closed 0 (parallel.den (.unit, l)) (cell l 0)) .unit
      (((Pool.Cfg.closed 0 (Tree.ret ()) (cell l 0)).dropThr 0).putOut 0 () (cell l 0)) .unit := by
  refine ⟨strengthened_below, fun γ => SSA.Ref.scTotBelow_validAt_cl (strengthened_below γ),
    not_total, admits l, ?_⟩
  let D : Finset ℕ := supp ((.unit, l) : (model ℕ).env Γ) ∪ supp (cell l 0)
  exact ⟨insert 0 D, ends l 0 _ (Finset.mem_insert_self ..)
    (Finset.subset_union_left.trans (Finset.subset_insert ..))
    (Finset.subset_union_right.trans (Finset.subset_insert ..))⟩

end SSA.RunEffects.TotalInvariant.Client
