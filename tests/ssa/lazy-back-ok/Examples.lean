module

import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms

/-! Independent tests of Neel Krishnaswami's two rest guards. Use the standard
action signature, a permissive observer and a custom token predicate. These
are moves at the observer interface, with no reachability or BackHyp claim.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V292a0645.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok)
open scoped ProdAlg
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev E : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := R
  part q := q
  move _ _ _ _ _ _ := True

abbrev sem (_ : Std.Fml ℕ) : Set R := Set.univ
abbrev Rs (_ : Unit) (_ : R) (_ : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit) := False
abbrev old := SSA.V2a3fbcd1.SC.Pool.Env.rest M sem E ∅ (fun _ => ∅) Rs (fun _ => False)
abbrev now := Env.rest M sem E ∅ (fun _ => ∅) Rs (fun _ => False)
abbrev State := LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit R
abbrev start (sn : Finset ℕ) : State := LzSt.start S Unit emp emp sn

private theorem product (sn : Finset ℕ) :
    BigJoin ((start sn).pool.part emp) (start sn).pool.slots emp := by
  refine SSA.V35c1ddb8.BigJoin.of_all_emp ?_
  intro j hj
  simp [start, LzSt.start, Cfg.slots, Tbl.nil] at hj
  rcases hj with rfl | rfl <;> rfl

/-- The inherited quiet move reports a name without adding it to the history.
The stop guard is vacuous. -/
theorem quietLearn (sn : Finset ℕ) :
    old.move (start sn) ∅ {1} .quiet true (start sn) ∧
    (now.move (start sn) ∅ {1} .quiet true (start sn) ↔ 1 ∈ sn) := by
  have h : old.move (start sn) ∅ {1} .quiet true (start sn) := by
    refine ⟨.inr (.inr ⟨.quiet, .quiet, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩),
      Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
    · exact .env trivial (fun _ he => nomatch he) rfl (product sn)
    · simp [MvLbl.names]
  refine ⟨h, ?_⟩
  rw [Comparison.rest_iff]
  exact ⟨fun ok => ok.2.1 (Finset.mem_singleton_self 1),
    fun seen => ⟨h, Finset.singleton_subset_iff.mpr seen, fun _ _ he => nomatch he⟩⟩

theorem learnedName :
    now.move (start {1}) ∅ {1} .quiet true (start {1}) ∧
    ¬ now.move (start ∅) ∅ {1} .quiet true (start ∅) := by
  rw [(quietLearn {1}).2, (quietLearn ∅).2]
  simp

abbrev Q : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev handle : R := hdl _ 1 Q
abbrev finish : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit := .node (.stop 0 handle)
abbrev before : State := { start ∅ with priv := {1}, env := runTok _ 0 Q, prod := runTok _ 0 Q }
abbrev after : State := { start finish.names with priv := {1} }

/-- The old inherited stop consumes a run token at 0 and supplies a handle
at private key 1. The learned set is empty. -/
theorem privateStop :
    old.move before ∅ ∅ finish false after ∧ ¬ now.move before ∅ ∅ finish false after := by
  constructor
  · refine ⟨.inr (.inr ⟨finish, .node _, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩),
      Finset.disjoint_empty_right _, Finset.disjoint_empty_right _⟩
    · refine .env trivial ?_ ?_ (product finish.names)
      · intro a he
        cases he
        exact Finset.disjoint_empty_left _
      · exact ⟨Tbl.nil, Tbl.nil, .gone 0 Q handle (join_comm (join_emp _)) rfl trivial⟩
    · simp [start, LzSt.start]
  · intro h
    have strip := (Comparison.rest_iff.mp h).2.2 0 handle rfl
    have value := congrArg (fun p : R => p.2.1.val 1) strip
    simp [stripTok, handle, hdl, FMap.single, FMap.without] at value

end
end SSA.V292a0645.SC.Pool.Examples
