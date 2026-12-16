module

public import Silmaril.SSA.AtomicStageAdequacy.Pool.Defs
public import Silmaril.SSA.AtomicStageAdequacy.World.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open scoped ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  [Nominal 𝔸 Fml] {Q : Set (X × RA.View 𝔸 × APart 𝔸 Fam Fml)}

/-- Logical witnesses in postRA occupy a physical submemory. -/
theorem postRA_iff {x : X} {V : RA.View 𝔸} {p : Mem 𝔸} :
    (x, V, p) ∈ postRA Q ↔ ∃ t : APart 𝔸 Fam Fml, (x, V, t) ∈ Q ∧ SSA.Sub t.1.1 p := by
  constructor
  · rintro ⟨_, w, τ, ht, r, hj⟩
    exact ⟨(w, τ), ht, r.1, hj.1⟩
  · rintro ⟨t, ht, r, hj⟩
    exact ⟨t.1.2, t.1, t.2, ht, (r, emp), hj, join_comm (join_emp _)⟩

variable [Nominal 𝔸 X] {sem : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {c : SSA.Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X} {PR : Set (RA.View 𝔸 × Mem 𝔸)}

/-- Seed a framed physical world with no initial locks, handles
or protocol shares. -/
theorem bare_world [Nonempty Fml] {V : RA.View 𝔸} {p g m : Mem 𝔸} (hj : Join p g m)
    {K : Finset 𝔸}
    (hk : ∀ D, K ⊆ D → ASafeW sem app (fun _ => Q) (fun _ => ∅) D V c (bare Fam Fml p)) :
    ∃ D d, AGoodW sem app (fun _ => Q) (fun _ => ∅) (bare Fam Fml g) D
      (St.init (Tree.forget c)) (Views.init V) m d (bare Fam Fml m) := by
  let z := bare Fam Fml m
  let D := K ∪ supp (𝔸 := 𝔸) z
  let a : 𝔸 → Fml := fun _ => Classical.arbitrary Fml
  have hg : Join (bare Fam Fml p) (bare Fam Fml g) z := ⟨⟨hj, join_emp _⟩, join_emp _⟩
  have hi : (atExtW sem app).Inv emp z.1 := atInv_emp rfl
  have hw := Good.init a a (hk D Finset.subset_union_left) hi (join_comm (join_emp _)) hg
    rfl rfl Finset.subset_union_right
  exact ⟨D, _, hw⟩

/-- Uniform framed worlds give the physical RA pool triple. -/
theorem world_triple
    (hw : ∀ V p g m, (V, p) ∈ PR → Join p g m →
      ∃ D d, AGoodW sem app (fun _ => Q) (fun _ => ∅) (bare Fam Fml g) D
        (St.init (Tree.forget c)) (Views.init V) m d (bare Fam Fml m)) :
    RPoolTripleV (machW 𝔸 Fam) (St.init (Tree.forget c)) PR (postRA Q) := by
  intro V p g m hp hj
  obtain ⟨D, d, hw⟩ := hw V p g m hp hj
  refine ⟨AGoodW.not_faults (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hw, ?_⟩
  intro B x U n hx F
  obtain ⟨C, y, W, _, t, own, whole, eq, _, hf, hv, _, hj', ⟨r, hr⟩, hq⟩ :=
    framed_exit (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) hw hx F
  exact ⟨C, y, W, own.1.1, whole.1.1, eq, hf, hj'.1.1, hv, postRA_iff.mpr ⟨t, hq, r.1.1, hr.1.1⟩⟩

end Silmaril.Proofs.SSA.AtomicStageAdequacy
