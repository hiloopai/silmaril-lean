module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms

/-! A whole lock at one key cannot mask an enabled environment move. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R R' : F} {p a b : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

variable {T : Tbl A W F} {tk : FMap A F} {out : FMap A (X × Part A W F)}
  {rest p' v : Part A W F}

/-- Recover the action from the split recording a held lock. -/
private theorem retake (held : Held sem ℓ R v p' p) (tab : T.lk.val ℓ = some (R, .free v)) :
    TAct sem T p (.acquire ℓ v) (T.lkIns ℓ (R, .held)) p' := by
  obtain ⟨cl, f, f', h, rfl, j, _, jv, jf⟩ := held
  obtain ⟨mid, join, finish⟩ := join_assoc jv j
  have eq : (cl.setHeld false).setHeld true = cl := LCell.ext rfl h.symm rfl
  exact TAct.acquire ℓ (cl.setHeld false) v rfl jf tab (eq.symm ▸ join) (join_comm finish)

/-- Acquiring a whole lock preserves which environment marks are enabled. -/
theorem moves (held : Held sem ℓ R v p' p) (tab : T.lk.val ℓ = some (R, .held))
    (full : Join a (cell W ℓ (LCell.full false R')) p) (b : Bool) :
    let before : Cfg A S W F X := ⟨T.lkIns ℓ (R, .free v), FMap.single t (c, p), tk, out, rest⟩
    let after : Cfg A S W F X := ⟨T, FMap.single t (d, p'), tk, out, rest⟩
    (∃ w, (sys M sem E).move (D, before, q) b w) ↔
      (∃ w, (sys M sem E).move (D, after, q) b w) := by
  dsimp only
  constructor
  · rintro ⟨_, mv⟩
    let f := fun U : Tbl A W F => U.lkIns ℓ (R, .held)
    let inv := fun U : Tbl A W F => U.lk.val ℓ = some (R, .free v)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ :=
      EMove.one_tbl (f := f) (Inv := inv) (p' := p') (c' := d) (fun _ => rfl)
        (fun U _ _ _ _ _ key join act => by
          have ne := act.lockOf_ne_of_full full join (by simp [show U.lk.val ℓ = _ from key])
          obtain ⟨act', same⟩ := act.lkSet ne (some (R, .held))
          exact ⟨same.trans key, act'⟩)
        (fun U tk out rest g z key fit => by
          let σ : Cfg A S W F X := ⟨U, FMap.single t (c, p), tk, out, rest⟩
          obtain ⟨z', hf, w, _⟩ := (retake held key).fitsAt_thr_lk (σ := σ)
            (by trivial) fit (FMap.val_single_self ..) d
          exact ⟨z', by simpa only [σ, one_setThr] using hf, w⟩)
        (Finset.Subset.refl D) (FMap.val_insert_self ..) mv
    simp only [f, Tbl.lkIns_lkIns, Tbl.lkIns_self tab] at hm
    exact ⟨_, hm⟩
  · rintro ⟨_, mv⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ :=
      EMove.held (c' := c) held (Finset.Subset.refl D) tab mv
    exact ⟨_, hm⟩

end SSA.Refinement.OpenLock.Whole.Proofs
