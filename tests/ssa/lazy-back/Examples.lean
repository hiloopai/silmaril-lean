module

import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms
import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Independent standard SC examples for Neel Krishnaswami's twelfth pass.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V2a3fbcd1.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty stripTok)
open scoped ProdAlg
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev Q : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev token : R := runTok _ 0 Q
abbrev hidden : R := hdl _ 1 Q
abbrev whole : R := (emp, hidden.2.1, FMap.empty, token.2.2.2)

private theorem strip_empty {β : Type} : (FMap.empty : FMap ℕ β).without {1} = FMap.empty := by
  apply FMap.ext_val
  funext a
  simp [FMap.without, FMap.empty]

private theorem strip_handle : hidden.2.1.without {1} = FMap.empty := by
  apply FMap.ext_val
  funext a
  by_cases h : a = 1 <;> simp [hidden, hdl, FMap.single, FMap.without, FMap.empty, h]

private theorem keep_run : token.2.2.2.without {1} = token.2.2.2 := by
  apply FMap.ext_val
  funext a
  by_cases h : a = 1 <;> simp [token, runTok, FMap.single, FMap.without, h]

/-- All other hypotheses of `part_emp_of_gone` hold. Stripping key 1 hides
a nonempty handle while leaving the run token at 0 visible. -/
theorem hiddenHandle :
    Join emp token token ∧ Join token hidden whole ∧ 0 ∉ ({1} : Finset ℕ) ∧
    Join (markHeld ∅ (stripTok {1} (emp : R))) token (markHeld ∅ (stripTok {1} whole)) ∧
    stripTok {1} hidden ≠ hidden ∧ hidden ≠ emp := by
  have ne : hidden ≠ emp := by
    intro he
    have h := congrArg (fun p : R => p.2.1.val 1) he
    simp [part_emp, hidden, hdl, FMap.single, FMap.empty] at h
  have hide : stripTok {1} hidden = emp := by
    rw [stripTok, strip_handle]
    simp only [hidden, hdl, strip_empty, part_emp]
  refine ⟨join_comm (join_emp _), ?_, by simp, ?_, by rw [hide]; exact Ne.symm ne, ne⟩
  · exact ⟨join_emp _, join_comm (join_emp _), join_emp _, join_emp _⟩
  · have rem : stripTok {1} whole = token := by
      unfold stripTok whole
      rw [strip_handle, strip_empty, keep_run]
      rfl
    rw [markHeld_empty, markHeld_empty, rem]
    have e : stripTok {1} (emp : R) = emp := by simp only [part_emp, stripTok, strip_empty]
    rw [e]
    exact join_comm (join_emp token)

/-- An observer which can keep issuing marked, quiet moves. -/
def watcher : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := Unit
  part _ := emp
  move _ B N l acc _ := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ acc = true

abbrev tree : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit := Tree.ret ()
abbrev initial := (({0} : Finset ℕ), Cfg.one Tbl.nil 0 tree (emp : R) none, (() : watcher.Q))

/-- The infinite-run lift is inhabited even if the return thread is never scheduled. -/
theorem markedRun (gh : BkGh ℕ) :
    FitsAt sem initial.2.1 (watcher.part ()) emp ∧ (bkSys M sem watcher).Inf (initial, gh) := by
  have fit : FitsAt sem initial.2.1 (watcher.part ()) emp := fitsAt_one (join_emp emp)
  have h : (sys M sem watcher).move initial true initial := by
    have m := EMove.mk (D := ({0} : Finset ℕ)) (part := watcher.part)
      (mv := fun q B N l q' => watcher.move q B N l true q')
      (q := ()) (q' := ()) (l := .quiet) (B := ∅) (N := ∅) fit
      ⟨rfl, rfl, rfl, rfl⟩ (Move.quiet rfl) ⟨_, fit⟩ (Finset.disjoint_empty_left _)
    have e : (emp : R).1 = (emp : Heap ℕ) := rfl
    rw [e, NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at m
    exact m
  refine ⟨fit, Sys.Inf.bk ?_ gh⟩
  exact SSA.Sys.Inf.of_seq (f := fun _ => initial) (fun _ => Or.inr ⟨true, h⟩)
    (fun i => ⟨i, le_rfl, h⟩) 0

end
end SSA.V2a3fbcd1.SC.Pool.Examples
