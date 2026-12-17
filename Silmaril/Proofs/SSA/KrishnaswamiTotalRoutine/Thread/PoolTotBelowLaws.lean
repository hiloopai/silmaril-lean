module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiPoolTotLevels.Thread.PoolTotLevels.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolAdequacyTot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotBelowLaws.lean
   Revision 1d6c8bd434038c55485d537832a945dc6a7d673c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TotalRoutineProofs.TotBelow.run_tripleTotal [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {lvl : Fml → ℕ}
    {𝒬 : Set (X × Part 𝔸 W Fml)} {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬)
    {Pre : Set W}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      TotBelow M sem lvl (retPost True 𝒬) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) Pre (Machine.plus 𝒬) := by
  have key : ∀ h ∈ Pre,
      M.withSched.TripleTotal (run (St.init (Tree.forget c))) {h} (Machine.plus 𝒬) := by
    intro h hh
    obtain ⟨D, hD, D₁, w, hD₁, hle, ht⟩ := H h hh
    exact LeRet.run_tripleTotal_below (c' := w) hE hI hW1 hnb h𝒬
      (fun h' hh' => by rw [Set.mem_singleton_iff.1 hh']; exact ⟨D₁, hD.trans hD₁, hle⟩)
      (fun h' hh' => by rw [Set.mem_singleton_iff.1 hh']; exact ⟨D₁, hD.trans hD₁, ht⟩)
  exact ⟨fun h hh => (key h hh).1 h rfl, fun h hh => (key h hh).2 h rfl⟩

end SSA.SC.Pool
