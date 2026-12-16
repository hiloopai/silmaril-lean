module

public import Silmaril.SSA.Refinement.Outbox.Standard
import Silmaril.Proofs.SSA.Refinement.Outbox.Standard

/-! New Silmaril proof of H4 in Neel Krishnaswami's *ssa-v2*.
The support and owned-read arguments adapt Silmaril's earlier
`SSA.JoinInvariant` example to standard formulas. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Outbox.N5

open Nom SepAlg Machine
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

namespace Proofs

/-- Read on a singleton has an actual non-allocating step. -/
private theorem reads (v : Val A) :
    (M).ActStep (Std.readAD16 l) (Heap.single l v) ∅ v (Heap.single l v) := by
  have st := Std.step_read_iffD16.mpr ⟨Std.single_val_self l v, rfl, rfl⟩
  obtain ⟨o, b, hs, hb, hsub, _, hd, he⟩ := step_op_iff.mp st
  cases Tree.ret_inj he
  exact ⟨o, hs, hb, hsub, hd⟩

theorem necessary {P : Set (Resources A)}
    (hs : (M).SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅) D (wide l) (part l (.num 0))) :
    sem (occupied l) ⊆ P := by
  obtain ⟨prec, pc, pp, hpc, hj, hf⟩ := hs.unfold.fork (occupied l) (occupied l) _ rfl
  have he := prec _ _ _ hpc (show part l (.num 0) ∈ sem (occupied l) from ⟨_, rfl⟩)
    ⟨_, join_comm hj⟩ ⟨_, join_comm (join_emp _)⟩
  subst pc
  have ep := join_cancel (join_comm hj) (join_comm (join_emp _))
  subst pp
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have par := (hf a ha).2 _ (join_comm (join_emp (hdl (Heap A) a (occupied l))))
  obtain ⟨Q, p, hdlJoin, cont⟩ := par.unfold.join a _ rfl
  have eqn := hdl_sub ⟨_, hdlJoin⟩
  change (FMap.single a _).val a = _ at eqn
  rw [FMap.val_single_self] at eqn
  have heq : occupied l = Q := congrArg (fun c => c.val) (Option.some.inj eqn)
  subst Q
  have he' := join_cancel hdlJoin (join_comm (join_emp _))
  subst p
  rintro _ ⟨v, rfl⟩
  have after := cont _ ⟨v, rfl⟩ _ (join_comm (join_emp (part l v)))
  let w := Heap.single l v
  obtain ⟨_, step⟩ := after.unfold.base (.inl Std.SEOpD16.read) l _ rfl _ _ (join_emp w)
  obtain ⟨z, hz, last⟩ := step _ _ _ (reads v) (Finset.disjoint_empty_left _)
  have eq := join_cancel hz (join_emp w)
  subst z
  exact last.unfold.ret _ rfl

theorem not_safe :
    ¬ (M).SafeDRev sem (fun _ => {x | x.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (wide l) (part l (.num 0)) := by
  intro hs
  have eq := necessary hs (show part l (.num 1) ∈ sem (occupied l) from ⟨_, rfl⟩)
  change part l (.num 1) = part l (.num 0) at eq
  have bad := congrArg (fun p : Resources A => p.1.val l) eq
  simp [part, Std.statePart, Heap.single_val] at bad

theorem erase : Tree.forget (wide l) = Tree.forget (program l (zero l)) := by
  unfold wide program
  erw [Tree.forget_node (S := (Std.modelD16 A).sig), Tree.forget_node (S := (Std.modelD16 A).sig)]
  rfl

open Pool

local notation "E" => Pool.Env.still PUnit (emp : Resources A)

theorem starts {t : A} (hl : l ∈ D) (ht : t ∈ D) :
    Start E D Tbl.nil t (part l (.num 0)) none .unit ∧
    Fits sem (Cfg.one Tbl.nil t (wide l) (part l (.num 0)) none) emp := by
  refine ⟨start_still (by simp [supp_emp]) ht ?_, ⟨_, fitsAt_one (join_emp _)⟩⟩
  change supp (𝔸 := A) (Heap.single l (.num 0), (emp : Tok A (Std.Fml A))) ⊆ D
  simpa [supp_prod, supp_emp, Heap.supp_single, Val.supp_num] using hl

/-- Transport a concrete return step backwards through pool equivalence. -/
theorem ends {t : A} (hl : l ∈ D) (ht : t ∈ D) :
    Ends M sem E D (Cfg.one Tbl.nil t (wide l) (part l (.num 0)) none) .unit
      (Cfg.oneRet Tbl.nil t .unit (part l (.num 0)) none) .unit := by
  obtain ⟨hs, hf⟩ := starts hl ht
  let c : Code A := Tree.ret .unit
  let p := part l (.num 0)
  let σ := Cfg.one Tbl.nil t c p none
  have fit : Fits sem σ emp := fits_one_iff.mp hf
  apply (observations hl).2.shows.ends E D .unit t Tbl.nil none (Finset.Subset.refl _) hs
    (fun _ => rfl) fit
  obtain ⟨z, hz⟩ := fit
  have h : Step M sem σ emp t ∅ ∅ ((σ.dropThr t).putOut t .unit p) :=
    .ret (FMap.val_single_self ..)
  rw [show (σ.dropThr t).putOut t .unit p = Cfg.oneRet Tbl.nil t .unit p none
    from Cfg.one_dropThr_putOut ..] at h
  refine ⟨rfl, D ∪ ∅ ∪ supp z.1, Relation.ReflTransGen.single (.inl ?_)⟩
  exact .mk hz h (Finset.disjoint_empty_left _)

/-- The reachable end makes the run-post characterization necessary as
well as sufficient. -/
theorem run_iff {P : Set (Resources A)} (hl : l ∈ D) :
    Valid M sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅) D (wide l) (part l (.num 0)) ↔
      part l (.num 0) ∈ P := by
  constructor
  · intro h
    obtain ⟨hs, hf⟩ := starts hl hl
    obtain ⟨_, K, hr⟩ := ends hl hl
    exact (h.returns E D .unit l Tbl.nil none (Finset.Subset.refl _) hs (fun _ => rfl)
      hf K _ .unit hr l .unit _ (FMap.val_single_self ..)).2
  · intro hp
    refine valid_constant (observations hl).1 monotone_const ?_
    apply valid_of_safe monotone_const monotone_const
    exact safeD_retRev (fun π _ => Tree.smul_ret π _) hp

end Proofs
end SSA.Refinement.Outbox.N5
