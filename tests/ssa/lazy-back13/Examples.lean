module

import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Independent witness for Neel Krishnaswami's deletion of `LzBack.mono_D` at
35c1ddb8. The observer states are supplied, with no reachability premise.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V35c1ddb8.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty markHeld_empty)
open scoped ProdAlg
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev E : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := R
  part q := q
  move _ B N l acc _ := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ acc = true

abbrev lib := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
abbrev idle : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Unit :=
  ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩
abbrev old : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit R := ⟨idle, emp, emp, ∅, ∅⟩
abbrev target := { old with free := {1} }
abbrev pending : LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit lib.Q :=
  ⟨idle, emp, old, {0}, ∅, [], {0}, emp⟩
abbrev ghost : BkGh ℕ := ⟨∅, id⟩
abbrev bs : List (ℕ × ℕ) := [(0, 1)]
abbrev owns (h : Heap ℕ) := h.dom
abbrev related (D : Finset ℕ) :=
  LzBack M sem E id owns ∅ bs ghost D idle pending.shown pending {0, 1} idle target

private theorem product : BigJoin (idle.part emp) idle.slots emp := by
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  simp [Cfg.slots, Tbl.nil] at hi
  rcases hi with rfl | rfl <;> rfl

private theorem fit : FitsAt sem idle emp emp := by
  have h : FitsAt sem (Cfg.one Tbl.nil 0 (Tree.ret () : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit)
      (emp : R) none) emp emp := fitsAt_one (join_emp emp)
  exact ⟨product, h.agree, h.good, Finset.disjoint_empty_left _⟩

private theorem shown : pending.shown = emp := by
  change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ (emp : R)) = emp
  rw [Finset.sdiff_empty, stripTok_empty, markHeld_empty]

private theorem libPart (f : Finset ℕ) : lib.part { old with free := f } = emp :=
  stripTok_empty _

private theorem idleFixed (π : FinPerm ℕ) : π • idle = idle := by
  have hs : Supports (↑(∅ : Finset ℕ) : Set ℕ) idle := Cfg.supports_iff.mpr
    ⟨Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩, FMap.supports_empty,
      FMap.supports_empty, fun θ _ => NomSepAlg.smul_emp θ, FMap.supports_empty⟩
  exact hs π (by simp)

private theorem invariant : BackInv sem owns ∅ ghost {0} idle pending (lib.part old) emp := by
  have idleSupp (s : Finset ℕ) : Supports (↑s : Set ℕ) idle := fun π _ => idleFixed π
  have empSupp (s : Finset ℕ) : Supports (↑s : Set ℕ) (emp : R) := fun π _ => NomSepAlg.smul_emp π
  have libSupp (s : Finset ℕ) : Supports (↑s : Set ℕ) old := SSA.SC.Pool.LibSt.supports_iff.mpr
    ⟨idleSupp s, empSupp s, empSupp s, Finset.empty_subset _, Finset.empty_subset _⟩
  have he : lib.part old = emp := libPart ∅
  rw [he]
  refine' { prodOk := product, libProd := product,
            libFix := ⟨∅, subset_rfl, libSupp ∅, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
            seenPool := idleSupp _, seenProd := empSupp _, seenEnv := libSupp _,
            conf := ⟨∅, idleSupp ∅, Finset.disjoint_empty_left _⟩,
            libConf := ⟨∅, idleSupp ∅, empSupp ∅, Finset.disjoint_empty_left _⟩, .. }
  all_goals simp [tkn, owns, Tbl.nil, part_emp, FMap.empty]
  exact Finset.notMem_empty 0

private theorem before : related {0} := by
  have hs : bdPerm bs • pending.pool = idle := idleFixed _
  have hp : BackPool (bdPerm bs) idle pending idle := by
    constructor
    · rw [hs]
    · rw [hs]
    · rw [hs]
    · refine ⟨emp, emp, join_emp _, ?_, ?_⟩
      · change BigJoin _ (Finset.filter _ ∅) _
        rw [Finset.filter_empty]
        exact BigJoin.empty
      · rw [NomSepAlg.smul_emp]
        exact join_emp _
  have ht : BackTbl (bdPerm bs) ∅ idle pending idle := by
    constructor <;> intro a <;> rw [hs] <;>
      simp [Tbl.nil, part_emp, FMap.empty]
  have hl : BackLib id {1} ∅ {0} idle old emp target := by
    refine' { rest := join_emp _, prod := product, free := by decide, .. }
    all_goals simp [Tbl.nil, FMap.empty]
  have hpr : Proph bs pending := by
    constructor <;> simp [bs]
  unfold related
  refine ⟨bs, rfl, hpr, hp, ht, hl, invariant, ?_, by decide, ?_⟩
  · intro h _ _
    change ∃ z', Join h (bdPerm bs • (emp : Heap ℕ)) z'
    rw [NomSepAlg.smul_emp]
    exact ⟨_, join_emp _⟩
  · change Fits sem idle (lib.part target)
    rw [libPart]
    exact ⟨emp, fit⟩

/-- Adding just the future name to the source domain invalidates the relation
with this fixed target, although the two configurations still fit. -/
theorem domainGrowth :
    FitsAt sem idle pending.shown emp ∧ FitsAt sem idle (lib.part target) emp ∧
    ({0} : Finset ℕ) ⊆ {0, 1} ∧ related {0} ∧ ¬ related {0, 1} := by
  refine ⟨by rw [shown]; exact fit, by rw [libPart]; exact fit, by decide, before, ?_⟩
  intro h
  have keep := (LzBack.enlarge_iff before (D₁ := {0, 1}) (by decide)).mp h
  exact Finset.notMem_empty 1 (keep (show 1 ∈ target.free ∩ {0, 1} by decide))

end
end SSA.V35c1ddb8.SC.Pool.Examples
