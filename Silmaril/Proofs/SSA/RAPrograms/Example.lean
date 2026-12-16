module

public import Silmaril.SSA.RAPrograms.Initialization.Defs
public import Silmaril.Proofs.SSA.RAPrograms.Divergence
import Silmaril.SSA.KrishnaswamiB387.RA.Adequacy.Thms
import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

public section

namespace SSA.RAF.Program.Proofs

open Nom SepAlg SSA.Std RAV Initialization
open scoped ProdAlg
variable (A : Type) [DecidableEq A] [Infinite A]

theorem hidden_safe : ¬RPoolFaults (overT A).MR (start (hidden A)) .empty ∧
    ¬RPoolDiverges (overT A).MR (start (hidden A)) .empty := by
  have triple := run_tripleTotal_stdB387 (𝔸 := A) (Pre := {emp})
    (fun h => h.1 rfl) (fun h => h.2 rfl) (prog1_derD16 (Ax := fun _ _ _ _ => False) .tot)
    (by intro h hh; obtain rfl := hh; exact ⟨rfl, rfl⟩)
  exact ⟨(triple.1 .zero emp emp emp rfl ((overT A).cur_emp _) (join_emp _)).1,
    (triple.2 emp rfl .zero emp ((overT A).curAt_emp ..)).1⟩

theorem hidden_result {B : Finset A} {x : Val A} {n : Mem A}
    (ex : RPoolExits (overT A).MR (start (hidden A)) .empty B x n) : x = .num 1 := by
  have triple := run_tripleTotal_stdB387 (𝔸 := A) (Pre := {emp})
    (fun h => h.1 rfl) (fun h => h.2 rfl) (prog1_derD16 (Ax := fun _ _ _ _ => False) .tot)
    (by intro h hh; obtain rfl := hh; exact ⟨rfl, rfl⟩)
  obtain ⟨_, y, _, _, e, _, _, _, q, _, post, _⟩ :=
    (triple.1 .zero emp emp emp rfl ((overT A).cur_emp _) (join_emp _)).2 B x n ex
  have equals : q ∈ (isNumD16 (.var .z) 1).sat ((PUnit.unit, y) : (modelD16 A).env [Ty.base SBase.val]) :=
    post.1
  rw [mem_isNumD16, val_var_zD16] at equals
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp e
  have hv : π • x = Val.num 1 := (congrArg Prod.fst he).trans equals.1
  simpa using congrArg (fun z : Val A => π⁻¹ • z) hv

theorem hidden_returns : CompactReturn (start (hidden A)) .empty (fun x _ => x = .num 1) := by
  have triple := Ref.CDerOnD16.run_tripleTotal (𝔸 := A) (Pre := {emp})
    equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h => h.1 rfl) (fun h => h.2 rfl) (prog1_derD16 (Ax := fun _ _ _ _ => False) .tot)
    (by intro h hh; obtain rfl := hh; exact ⟨rfl, rfl⟩)
  obtain ⟨hf, _⟩ := triple.1 emp rfl emp emp (join_emp _)
  obtain ⟨hd, hb⟩ := triple.2 emp rfl emp emp (join_emp _)
  let σ := (start (hidden A)).1
  have hs : Supports (↑(supp (𝔸 := A) σ) : Set A) (run σ) := by
    intro π hπ
    rw [smul_run, smul_eq_of_fixes_supp hπ]
  obtain ⟨_, _, _, ret⟩ := Machine.exists_exit
    (Machine.withSched_noInvent (overT A).sc_noInvent) hs hf hb hd
  obtain ⟨_, _, _, done, _⟩ := Machine.poolExits_of_exits (overT A).sc_equivariant ret
  obtain ⟨B, x, n, hex, _⟩ := rpoolExits_of_poolExits (overT A) (hidden_safe A).1 done
  exact ⟨B, x, n, hex, hidden_result A hex⟩

theorem archive_hidden :
    ¬Faults ∅ (start (hidden A)) (fun _ => .empty) ∧
    ¬Diverges ∅ (start (hidden A)) (fun _ => .empty) ∧
    MayReturn ∅ (start (hidden A)) (fun _ => .empty) (fun x _ => x = .num 1) ∧
    ∀ x, MayReturn ∅ (start (hidden A)) (fun _ => .empty) (fun y _ => y = x) → x = .num 1 := by
  have ag := program_agrees (hidden A)
  have hi : Invariant (fun (x : Val A) (_ : Heap A) => x = .num 1) := by
    rintro π _ _ rfl; rfl
  refine ⟨fun hf => (hidden_safe A).1 (ag.faults.mpr hf), fun hd => (hidden_safe A).2 (ag.diverges.mpr hd),
    (ag.returns _ hi).mp (hidden_returns A), ?_⟩
  intro x hr
  obtain ⟨_, _, _, hex, he⟩ := return_of_archive initial paired_init hr
  exact he ▸ hidden_result A hex

end SSA.RAF.Program.Proofs
