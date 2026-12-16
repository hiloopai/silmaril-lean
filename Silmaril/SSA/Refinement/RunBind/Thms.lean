module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValid.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms
import Silmaril.Proofs.SSA.Refinement.RunBind.Bind

/-!
# Sequencing run-valid concurrent programs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§1.5–1.6 and `safety.md` §1.2 at `5f29657e`. Silmaril proves the
sequencing sketch for his live-stop predicate `Pool.ValidRuns`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/run-bind.md`.
-/

public section

namespace SSA.Refinement.RunBind

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {d : X → Tree (thrSigF A F S).R Y}
  {D K : Finset A} {t : A} {p : Part A W F} {T : Tbl A W F} {o : Option F}
  {Mid : Finset A → Set (X × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

/-- The return and stop posts may depend arbitrarily on the reservation.
Neither unit needs a threadwise safety proof. The continuation starts at
the returned part beside the remaining threads and the original observer. -/
theorem bind (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (hd : FunSupports (↑D : Set A) d) (first : ValidRuns M sem Mid Sp D c p)
    (next : ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
      ValidRuns M sem Post Sp B (d x) r) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p :=
  Proofs.bind hw hm he hi hs hd first next

/-- For a fixed intermediate assertion, check the continuation once per
pair, adding just the names in the pair to the initial reservation. -/
theorem bind_fixed (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (hd : FunSupports (↑D : Set A) d) {P : Set (X × Part A W F)}
    (first : ValidRuns M sem (fun _ => P) Sp D c p)
    (next : ∀ x r, (x, r) ∈ P → ValidRuns M sem Post Sp (D ∪ supp x ∪ supp r) (d x) r) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p :=
  bind hw hm he hi hs hd first fun _ x r sub hx hr h =>
    (next x r h).mono (Finset.union_subset (Finset.union_subset sub hx) hr)

/-- Pass a frame in the return post to the next program. Both pieces
are known at the handoff, even if the frame was not known initially.
The continuation is free to consume it. -/
theorem bind_framePost (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (hd : FunSupports (↑D : Set A) d) {f : Part A W F}
    (first : ValidRuns M sem (Machine.framePostD Mid f) Sp D c p)
    (next : ∀ B x r v, D ⊆ B → supp x ⊆ B → supp r ⊆ B → supp f ⊆ B → Join r f v →
      (x, r) ∈ Mid B → ValidRuns M sem Post Sp B (d x) v) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p :=
  bind hw hm he hi hs hd first fun B x v sub hx hv ⟨r, j, h⟩ =>
    let names := Finset.union_subset_iff.mp ((part_W1 hw _ _ _ j) ▸ hv)
    next B x r v sub hx names.1 names.2 j h

variable {E : Pool.Env A W F Y} [MulAction (FinPerm A) E.Q] {q : E.Q}

/-- At a given start, only W1, support of the composite and namedness
of the two enlarged environments are needed in addition to the run
premises. The global machine laws in `bind` suffice for that namedness. -/
theorem bind_in (hw : NomSepAlg.W1 A W)
    (resume : (E.resume M sem d (fun _ => True)).Named K)
    (beside : (E.beside M sem (fun _ => True)).Named K)
    (first : ValidRuns M sem Mid Sp D c p)
    (next : ∀ B x r, K ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
      ValidRuns M sem Post Sp B (d x) r)
    (sub : D ⊆ K) (st : Start E K T t p o q) (tok : StopOk sem Sp o)
    (sup : Supports (↑K : Set A) (Tree.bind c d))
    (fit : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    {v : Finset A × Cfg A S W F Y × E.Q}
    (hr : (sys M sem E).Reach (K, Cfg.one T t (Tree.bind c d) p o, q) v) :
    OkAt M sem Post Sp t v.1 v.2.1 :=
  Proofs.bind_in hw resume beside first next sub st tok sup fit hr

end SSA.Refinement.RunBind
