module

public import Silmaril.SSA.NativeRATotal.Defs
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Defs
import Silmaril.SSA.TotalRuns.Hereditary.Thms
import Silmaril.SSA.Refinement.ClosedOver.Thms
import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

/-! From Neel Krishnaswami's hereditary SC stages to native RA scheduling.
We use the still observer to cover the arbitrary erased frame. -/

public section
namespace SSA.NativeRATotal.Proofs

section Scheduling

open Pool SC.Pool Nom SepAlg RAV
open scoped Pointwise ProdAlg

variable {A W F X Mem : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable (R : Over M Mem) (he : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))
  {c : Tree (thrSigF A F S).R X} {D : Finset A} {Post : PostT A W F X}
  {w g : W} {m : Mem} {V : RA.View A} {C : WithTop ℕ} {O : Finset ℕ}

/-- Extend the reservation to cover the main name, owned part and idle frame. -/
theorem reservation (D : Finset A) (p b : Part A W F) :
    ∃ (i : A) (U : Finset A), D ⊆ U ∧ i ∈ U ∧ supp p ⊆ U ∧ supp b ⊆ U := by
  let i := Classical.choice (inferInstance : Nonempty A)
  refine ⟨i, insert i (D ∪ supp p ∪ supp b), ?_, Finset.mem_insert_self .., ?_, ?_⟩
  · exact Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_insert ..))
  · exact Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_insert ..))
  · exact Finset.subset_union_right.trans (Finset.subset_insert ..)

include he in
theorem progress (ht : TotCl M sem lvl Post (fun _ _ => ∅) D c (w, emp) C O)
    (join : Join w g (R.erase m)) :
    let init := (St.init (Tree.forget c), Views.init V)
    ¬ RPoolDiverges R.MR init m ∧
      (C = ⊤ → O = ∅ → (∀ O' U y, y ∈ Post O' U → O' = ∅) →
        (∀ a w, M.step a w ≠ some ∅) → ¬ RPoolDeadlocks9BA R.MR init m) := by
  let p : Part A W F := (w, emp)
  let b : Part A W F := (g, emp)
  obtain ⟨i, U, sub, root, own, idle⟩ := reservation D p b
  have fit : FitsAt sem (Cfg.one Tbl.nil i c p none) b (R.erase m, emp) := fitsAt_one join
  have start := start_still (X := X) idle root own
  have valid : ValidRuns M sem (fun U => {y | ∃ L, y ∈ Post L U}) (fun _ => ∅) U c p :=
    (ht.validRuns.mono sub).conseq (fun _ _ h => h) (fun _ _ ⟨_, h⟩ => h)
  have pers a := (R.sc_localAct a).persAct
  constructor
  · intro bad
    apply TotalRuns.Hereditary.not_divAt R.sc_w1 pers R.sc_equivariant R.sc_noInvent he
      ht sub start (by intro s; ext x; simp) ⟨_, fit⟩ .unit
    exact (diverges_closed_iff_divAt_runs R.sc_w1 R.sc_equivariant valid fit
      (Finset.empty_subset _) root idle own).1 (bad.diverges R)
  · rintro rfl rfl post nb bad
    apply TotalRuns.Hereditary.not_stuckAt (g := b) R.sc_w1 pers R.sc_equivariant R.sc_noInvent he nb
      ht sub post (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) start ⟨_, fit⟩
    exact stuckAt_of_blocked_closed_runs R.sc_w1 R.sc_equivariant nb valid fit
      (Finset.empty_subset _) root idle own (bad.blocked R)

variable {Pre : Set W} {Q : Set (X × Part A W F)}

include he in
theorem total (nb : ∀ a w, M.step a w ≠ some ∅)
    (h : ∀ w ∈ Pre, ∃ D Post, TotCl M sem lvl Post (fun _ _ => ∅) D c (w, emp) ⊤ ∅ ∧
      ∀ O U y, y ∈ Post O U → y ∈ Q ∧ O = ∅) :
    RPoolTripleTotalV R.MR (St.init (Tree.forget c)) (R.upPre Pre)
      (plusR (R.upQ (fun _ => Q) ∅)) := by
  constructor
  · apply Refinement.ClosedOver.poolTripleV (sem := sem)
    intro w hw
    obtain ⟨D, _, cert, post⟩ := h w hw
    exact ⟨D, cert.validRuns.conseq (fun U y ⟨O, h⟩ => (post O U y h).1) (fun _ _ ⟨_, h⟩ => h)⟩
  · intro V p g m hp hj
    obtain ⟨D, _, cert, post⟩ := h _ hp.1
    obtain ⟨div, dead⟩ := progress R he (V := V) cert (R.erase_join hj)
    exact ⟨div, dead rfl rfl (fun O U y hy => (post O U y hy).2) nb⟩

end Scheduling

section Exit

open Nom SepAlg RAV Machine

variable {A W X Mem : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [NomSepAlg A W] [NomSepAlg A Mem] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] {M : Machine A S W}
  (R : Over M Mem) {σ : St A S X} {V : RA.View A} {m p g : Mem}
  {Pre : Set (RA.View A × Mem)} {Post : Set (X × RA.View A × Mem)}

theorem exists_exit (ht : RPoolTripleTotalV R.MR σ Pre Post)
    (input : (V, p) ∈ Pre) (hj : Join p g m) :
    ∃ B x V' n, RPoolExitsV R.MR (σ, Views.init V) m B x V' n := by
  have safe := (ht.1 V p g m input hj).1
  obtain ⟨nd, nb⟩ := ht.2 V p g m input hj
  have supported : Supports (↑(supp (𝔸 := A) σ) : Set A) (run σ) :=
    fun π h => (smul_run π σ).trans (congrArg run (smul_eq_of_fixes_supp h))
  have nf : ¬ M.withSched.Faults (run σ) (R.erase m) :=
    fun bad => safe (rpoolFaults_of_poolFaults R (poolFaults_of_faults R.sc_equivariant bad))
  obtain ⟨_, _, _, hx⟩ := Machine.exists_exit (Machine.withSched_noInvent R.sc_noInvent)
    supported nf (fun b => nb ((rpoolDeadlocks_iff_blocked R safe).2 b))
    (fun d => nd (rpoolDiverges_of_diverges R safe d))
  obtain ⟨_, _, _, pool, _⟩ := poolExits_of_exits R.sc_equivariant hx
  obtain ⟨_, _, _, ra, _⟩ := rpoolExits_of_poolExits R safe pool
  obtain ⟨_, result⟩ := ra.exitsV
  exact ⟨_, _, _, _, result⟩

end Exit
end SSA.NativeRATotal.Proofs
