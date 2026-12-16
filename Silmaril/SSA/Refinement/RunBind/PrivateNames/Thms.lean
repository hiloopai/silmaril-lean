module

public import Silmaril.SSA.Refinement.RunBind.PrivateNames.Defs
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidLe.Thms
public import Silmaril.SSA.Refinement.StopTransfer.Thms
import Silmaril.Proofs.SSA.Refinement.RunBind.PrivateNames.Criterion

/-! # Private names at a sequencing boundary

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§4, H3 and J4 at `5f29657e`. These Silmaril results characterize
proofs by sequencing and allow refinement of the first program
without restricting the **final** return post. -/

public section

namespace SSA.Refinement.RunBind

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c c' : Tree (thrSigF A F S).R X} {d : X → Tree (thrSigF A F S).R Y}
  {Post : Finset A → Set (Y × Part A W F)} {Sp : Finset A → Set (Part A W F)}

omit [Nominal A X] in
/-- The intermediate test grows with the reservation even if the
requested final post shrinks. -/
theorem resumeAt_mono : Monotone (resumeAt M sem Post Sp d) :=
  fun _ _ sub _ h => ValidRuns.mono h sub

/-- Exact test for the existence of a J4 intermediate assertion. -/
theorem indexed_iff (hw : NomSepAlg.W1 A W) :
    ValidRuns M sem (resumeAt M sem Post Sp d) Sp D c p ↔
      ∃ Mid, ValidRuns M sem Mid Sp D c p ∧
        ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
          ValidRuns M sem Post Sp B (d x) r :=
  Proofs.indexed_iff hw

/-- Exact test for the existence of a J4 intermediate assertion
independent of names outside the initial set and the returned pair.
Whenever one exists a fixed one suffices. -/
theorem independent_iff (hw : NomSepAlg.W1 A W) :
    ValidRuns M sem (fun _ => uniformPost M sem Post Sp d D) Sp D c p ↔
      ∃ Mid, Outbox.Independent D Mid ∧ ValidRuns M sem Mid Sp D c p ∧
        ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
          ValidRuns M sem Post Sp B (d x) r :=
  Proofs.independent_iff hw

/-- Refine the first program using Krishnaswami's H3. The stop post
must grow. The final return post can count private names. -/
theorem bind_of_le (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (hd : FunSupports (↑D : Set A) d) (grow : Monotone Sp)
    (lower : LeSRev M sem Sp D c c' p)
    (first : ValidRuns M sem (fun _ => uniformPost M sem Post Sp d D) Sp D c' p) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p :=
  bind_fixed hw hm he hi hs hd
    (LeSRev.validRuns hw (fun _ _ h => grow h) (fun _ _ _ _ _ _ h => h) lower first)
    (fun _ _ h => h)

/-- On the no-fault domain, reflection of the stop guarantee
suffices. Neither program needs a nodewise safety proof. -/
theorem bind_of_order (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (hd : FunSupports (↑D : Set A) d) (reflects : StopTransfer.Reflects D Sp)
    {tests : Set (Observations.Test A S W F X)} (lower : NoFault.Order M sem tests Sp D c c' p)
    (first : ValidRuns M sem (fun _ => uniformPost M sem Post Sp d D) Sp D c' p) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p :=
  bind_fixed hw hm he hi hs hd
    (StopTransfer.valid_down hw lower (fun _ _ _ _ _ h => h) reflects first)
    (fun _ _ h => h)

end SSA.Refinement.RunBind
