module

public import Silmaril.SSA.AtomicStageAdequacy.Pool.Defs
public import Silmaril.SSA.AtomicStageAdequacy.World.Thms
import Silmaril.Proofs.SSA.AtomicStageAdequacy.Pool

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open scoped ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  [Nominal 𝔸 Fml] {Q : Set (X × RA.View 𝔸 × APart 𝔸 Fam Fml)}

/-- Logical witnesses in postRA occupy a physical submemory. -/
theorem postRA_iff {x : X} {V : RA.View 𝔸} {p : Mem 𝔸} :
    (x, V, p) ∈ postRA Q ↔ ∃ t : APart 𝔸 Fam Fml, (x, V, t) ∈ Q ∧ SSA.Sub t.1.1 p :=
  Proofs.SSA.AtomicStageAdequacy.postRA_iff

variable [Nominal 𝔸 X] {sem : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {c : SSA.Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} {PR : Set (RA.View 𝔸 × Mem 𝔸)}

/-- Seed a framed physical world with no initial locks, handles
or protocol shares. -/
theorem bare_world [Nonempty Fml] {V : RA.View 𝔸} {p g m : Mem 𝔸} (hj : Join p g m)
    {K : Finset 𝔸}
    (hk : ∀ D, K ⊆ D → ASafeW sem app (fun _ => Q) (fun _ => ∅) D V c (bare Fam Fml p)) :
    ∃ D d, AGoodW sem app (fun _ => Q) (fun _ => ∅) (bare Fam Fml g) D
      (St.init (Tree.forget c)) (Views.init V) m d (bare Fam Fml m) :=
  Proofs.SSA.AtomicStageAdequacy.bare_world hj hk

/-- Uniform framed worlds give the physical RA pool triple. -/
theorem world_triple
    (hw : ∀ V p g m, (V, p) ∈ PR → Join p g m →
      ∃ D d, AGoodW sem app (fun _ => Q) (fun _ => ∅) (bare Fam Fml g) D
        (St.init (Tree.forget c)) (Views.init V) m d (bare Fam Fml m)) :
    RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) PR (postRA Q) :=
  Proofs.SSA.AtomicStageAdequacy.world_triple hw

/-- A tree safe on each permitted initial holding has the full
partial triple of the physical pool, beside every compatible
memory frame. Safety may require finitely many known names. -/
theorem safe_triple [Nonempty Fml]
    (hs : ∀ V p, (V, p) ∈ PR → ∃ K : Finset 𝔸, ∀ D, K ⊆ D →
      ASafeW sem app (fun _ => Q) (fun _ => ∅) D V c (bare Fam Fml p)) :
    RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) PR (postRA Q) :=
  world_triple fun V p _ _ hp hj =>
    let ⟨_, hk⟩ := hs V p hp
    bare_world hj hk

end Silmaril.SSA.AtomicStageAdequacy
