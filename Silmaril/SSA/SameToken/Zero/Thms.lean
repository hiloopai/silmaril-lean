module

public import Silmaril.SSA.SameToken.Zero.Defs
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
import Silmaril.Proofs.SSA.SameToken.Zero

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.SameToken

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)} {ℓ : A} {R H : F} {p r v : Part A W F}

omit [Infinite A] [Nominal A F] in
/-- An unheld share is exposed when its invariant hides no further share of ℓ. -/
theorem exposed_cell {a : A} {c : LCell F} (free : c.held = false)
    (ok : ¬ ContainsLock sem ℓ c.fml) (tag : a = ℓ → c.fml = R) :
    Exposed sem ℓ R (cell W a c) :=
  Proofs.exposed_cell free ok tag

omit [Infinite A] [Nominal A F] in
theorem retag_cell (ℓ : A) (H : F) (cl : LCell F) :
    retag ℓ H (cell W ℓ cl) = cell W ℓ {cl with fml := H} :=
  Proofs.retag_cell ℓ H cl

variable {X : Type u} {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {lvl : F → ℕ}
  {Q Q' : PostT A W F X} {Sp Sp' : PostP A W F} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {O : Finset ℕ}

/-- If the same tree is total at ceiling zero on two inputs differing only
in the formula of an exposed lock, any return retaining a share of that
lock also meets the other post with the same value and changed formula. -/
theorem zero_meet (rigid : FixedLocks sem) (free : ∀ φ r, r ∈ sem φ → NoHeld r)
    (ne : R ≠ H) (key : ℓ ∈ D) (exp : Exposed sem ℓ R p)
    (left : M.SafeDTotRev True sem lvl Q Sp D c p 0 O)
    (right : M.SafeDTotRev True sem lvl Q' Sp' D c (retag ℓ H p) 0 O) :
    M.SafeDTotRev True sem lvl (fun L K => {y | y ∈ Q L K ∧ ∀ cl, y.2.2.2.1.val ℓ = some cl →
      cl.fml = R ∧ (y.1, retag ℓ H y.2) ∈ Q' L K}) Sp D c p 0 O :=
  Proofs.zero_meet rigid free ne key exp left right

end SSA.Pool.SameToken
