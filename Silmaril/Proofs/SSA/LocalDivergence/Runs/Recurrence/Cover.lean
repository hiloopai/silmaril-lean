module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Pool.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Path
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Count

/-!
# Finite coverage beside arbitrary peers

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F Y : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ ρ : Cfg A S W F Y} {q : E.Q}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
  (hf : FiniteOutcomes M)

namespace Proofs

include hw hp he hs in
/-- The coverage component of Krishnaswami's replacement argument,
with only the finite order available. -/
theorem covers_setThr (hi : M.NoInvent) {t : A} {c d : Tree (thrSigF A F S).R Y} {p : Part A W F}
    {Sp : Finset A → Set (Part A W F)} (cmp : ShowsFinS M sem Sp D c d p)
    (ht : σ.pool.val t = some (c, p)) (k : Known E D σ q) (ok : Sound M sem E (D, σ, q))
    (tok : StopOk sem Sp (σ.tok.val t)) (z : E.Q) (h : Covers M sem E D σ q z) :
    Covers M sem E D (σ.setThr t d p) q z := by
  obtain ⟨g, split, start, fits⟩ := k.split_at hw hp he hi hs ok.here.fits ht
  let peers := (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g, q)
  have changed : JRel sem E (D, σ.setThr t d p, q) (D, Cfg.one σ.toTbl t d p (σ.tok.val t), peers) := by
    obtain ⟨_, _, _, other⟩ := replace_start ht ok.here.fits
    cases split with
    | mk _ side _ sub ids => exact .mk (other d).1 side (other d).2 sub ids
  obtain ⟨_, _, r⟩ := h
  obtain ⟨⟨_, _, v⟩, walk, rel, _, _⟩ := (split_sim_sound hw).reach
    (R := fun a b => JRel sem E a b ∧ a.1 = b.1 ∧ Sound M sem E a) ⟨split, rfl, ok⟩ r
  obtain ⟨_, _, transfer⟩ := cmp.covers _ D peers t _ _ subset_rfl start tok fits v
    ⟨_, _, reach_beside_iff.mpr walk⟩
  obtain ⟨⟨_, _, _⟩, path, rel'⟩ := (merge_sim hw hp).reach (R := fun b a => JRel sem E a b)
    changed (reach_beside_iff.mp transfer)
  cases rel
  cases rel'
  exact ⟨_, _, path⟩

include hw hp he hs hf in
theorem escape_of_covers {w : List (Letter E)} {more : Tail E}
    (cmp : ∀ z,
      Covers M sem (along D more) D σ ⟨q, w, 0⟩ z → Covers M sem (along D more) D ρ ⟨q, w, 0⟩ z)
    (k : Known E D ρ q) (ok : Sound M sem E (D, ρ, q))
    (yes : Infs M sem (along D more) D σ ⟨q, w, 0⟩) (no : ¬ Infs M sem E D ρ q) :
    ∃ v K x, EscapeAt M sem E D ρ q w more v K x :=
  trace_escape hw hp he hs hf k ok (many_of_covers cmp yes)
    (fun win => no ((replay k.env more).inf rfl win))

end Proofs
end SSA.Pool.RunLimit
