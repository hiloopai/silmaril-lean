module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
public import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRenameRun.Thread.PoolRenameRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolRenameRun.lean
   Revision 4a624ed5280b4ac5e75b33e45f8e074778a19d78. See NOTICES/KrishnaswamiSSA. -/

/-! Renaming a run of an SC pool beside an environment with names. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- The system of a pool beside an environment, with the names known, from the states whose names
are known. -/
theorem renames_sys (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).Renames stSmul Prod.fst (fun s => Known E s.1 s.2.1 s.2.2) :=
  Proofs.renames_sys hE hsem hW

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- **The lemma of (D4), at a pool.**  A run with infinitely many marked moves, from a state whose
names are known, is had with all its new names in an infinite set `F`. -/
theorem Infs.rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q) {F : Set 𝔸} (hF : F.Infinite)
    (h : Infs M sem E D σ q) :
    ((sys M sem E).into
      (Sys.Renamed (sys M sem E) stSmul Prod.fst (D, σ, q) F (sys M sem E).Inf)).Inf (D, σ, q) :=
  Proofs.Infs.rename hE hsem hW hK hF h

/-- The same for a pool that goes on for ever with no move of the environment, or has a thread at
`⊥`. -/
theorem Div.rename_pool (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q) {F : Set 𝔸} (hF : F.Infinite)
    (h : (sys M sem E).Div (D, σ, q)) :
    ((sys M sem E).into
      (Sys.Renamed (sys M sem E) stSmul Prod.fst (D, σ, q) F (sys M sem E).Div)).Div (D, σ, q) :=
  Proofs.Div.rename_pool hE hsem hW hK hF h

/-- What is used of it: a run with infinitely many marked moves through states that know only the
names known at the start and names of `F`. -/
theorem Infs.within (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q) {F : Set 𝔸} (hF : F.Infinite)
    (h : Infs M sem E D σ q) :
    ((sys M sem E).into fun u => (↑u.1 : Set 𝔸) ⊆ ↑D ∪ F).Inf (D, σ, q) :=
  Proofs.Infs.within hE hsem hW hK hF h

end SC.Pool

end SSA

namespace SSA.Pool
export _root_.SSA.SC.Pool (renames_sys)
namespace Infs
export _root_.SSA.SC.Pool.Infs (rename within)
end Infs
namespace Div
export _root_.SSA.SC.Pool.Div (rename_pool)
end Div
end SSA.Pool
