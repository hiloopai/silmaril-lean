module

public import Silmaril.SSA.EqualCeiling.Lower.Thms
public import Silmaril.SSA.EqualCeiling.Locks.Thms
public import Silmaril.SSA.CoherentUnion.Progress.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.EqualCeiling.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ}

open CoherentUnion

variable {ℓ k : A} {R H : F} {Q : PostT A W F X}
  {P : Finset A → Set (X × Part A W F)} {U : Finset A → Set (Part A W F)}

/-- A tree bounding an immediate acquire on the half share and partially
safe there cannot be total on the whole with a second lock held and zero
in the lockset. The numerical ceiling and return post are arbitrary. -/
theorem held_obstruction (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (semFree : ∀ q r, r ∈ sem q → NoHeld r)
    (ne : ℓ ≠ k) (pr : Precise sem R) (ph : Precise sem H) (mem : emp ∈ sem H) (zero : 0 ∈ O)
    {b : Tree (thrSigF A F S).R X}
    (le : LeRet M sem D (acquireN ℓ c) b (cell W ℓ (halfCell false R)))
    (safe : M.SafeDRev sem P U D b (cell W ℓ (halfCell false R))) :
    ¬ M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D b
      (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) m O := by
  intro total
  have split := split_whole (W := W) ne R H
  have low := lower_of_safe_subpart semFree total zero split (noHeld_cell_iff.mpr rfl) safe
  have cmp := beforeReturn_mono hw hm he hi hs le
  let p := cell W ℓ (halfCell false R)
  let g := cell2 W k (LCell.full false H) ℓ (halfCell true R)
  let f := cell2 W k (LCell.full true H) ℓ (halfCell false R)
  let E := Env.still X g
  obtain ⟨K, sub, st⟩ := still_start (X := X) k ℓ H R ℓ p g D
  have blocked : StuckAt M sem E K
      (Cfg.one (tbl2 k H ℓ R) ℓ (beforeReturn (acquireN ℓ c)) p none) PUnit.unit PUnit.unit := by
    rw [beforeReturn, acquireN, Tree.bind_node]
    exact stuckAt_acquire_held (tbl2_lk_right ne.symm H R) (fun _ _ _ _ _ h => h)
  have compat : ∀ q r, (∃ w, Join r (E.part q) w) → ∃ w, Join r f w := by
    rintro q r ⟨_, j⟩
    exact swap_held ne j
  have upper := cmp.stuck E K PUnit.unit ℓ (tbl2 k H ℓ R) none sub st
    (stopOk_empty none) ⟨_, fits_share ne pr ph mem _⟩ PUnit.unit blocked
  exact progress h0 low split rfl compat cmp.valid' sub st ⟨_, fits_share ne pr ph mem _⟩ upper

end SSA.Pool.EqualCeiling.Proofs
