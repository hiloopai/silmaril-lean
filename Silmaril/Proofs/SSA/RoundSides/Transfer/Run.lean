module

public import Silmaril.SSA.RoundSides.Transfer.Defs
import Silmaril.Proofs.SSA.RoundSides.Transfer.Names
import Silmaril.Proofs.SSA.RoundSides.Transfer.Child

/-! Transferring the observer’s fresh lock in Krishnaswami's SC model. -/

namespace SSA.Pool.RoundSides.Transfer.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat
private noncomputable abbrev origin := pos cut start 0
private noncomputable abbrev finish := pos reserved (single (Tree.ret .unit) keyPart) 5

private noncomputable def prefixRun : List (Event Nat (Heap Nat) Formula PUnit × State sig env) :=
  [(.observer (script.line 0).label, pos seen (waiting parent 1 dataPost .running) 1),
   (.observer (script.line 1).label, pos seen (waiting parent 1 dataPost .running) 2),
   (.observer (script.line 2).label, pos seen (waiting parent 1 dataPost (.stopped dataPart)) 3),
   (.thread 0 ∅, pos seen (single load dataPart) 3),
   (.thread 0 ∅, pos seen before 3),
   (.thread 0 {3}, pos reserved forked 3),
   (.thread 3 ∅, pos reserved returned 3)]

private noncomputable def suffixRun : List (Event Nat (Heap Nat) Formula PUnit × State sig env) :=
  [(.observer (script.line 3).label, pos reserved (waiting resume 3 (keyPost 2) .running) 4),
   (.observer (script.line 4).label, pos reserved (waiting resume 3 (keyPost 2) (.stopped keyPart)) 5),
   (.thread 0 ∅, finish)]

private theorem pre : Path machine Std.Fml.sem env origin prefixRun (pos reserved returned 3) ∧
    Ready (pos reserved returned 3) := by
  have r : Ready (pos cut start 0) := ⟨known, _, initial_fit⟩
  have a := observe (D' := seen) r (by decide) allocate ⟨_, running_fit emp parent 1 dataPost⟩
    (by decide) rfl
  have b := observe (D' := seen) a.2 (by decide) (.quiet rfl)
    ⟨_, running_fit dataPart.1 parent 1 dataPost⟩ (Finset.disjoint_empty_left _) (Finset.union_empty _)
  have c := observe (D' := seen) b.2 (by decide) (stop parent 1 dataPost combined data_sat)
    ⟨_, stopped_fit parent 1 dataPost (join_comm combined) data_sat⟩
    (Finset.disjoint_empty_left _) (Finset.union_empty _)
  have d := act (D' := seen) c.2 (take load 1 dataPost dataPart keyPart)
    (Finset.disjoint_empty_left _) (by rw [data_names]; decide)
  have e := read d.2
  have f := fork e.2
  have g := act f.2 ret (Finset.disjoint_empty_left _) (Finset.union_empty _)
  exact ⟨.cons a.1 (.cons b.1 (.cons c.1 (.cons d.1 (.cons e.1 (.cons f.1 (.cons g.1 (.nil _))))))), g.2⟩

private theorem post : Path machine Std.Fml.sem env (pos reserved returned 3) suffixRun finish := by
  have a := observe (D' := reserved) pre.2 (by decide) receive
    ⟨_, running_fit dataPart.1 resume 3 (keyPost 2)⟩ (Finset.disjoint_empty_left _) (Finset.union_empty _)
  have b := observe (D' := reserved) a.2 (by decide) (stop resume 3 (keyPost 2) (join_comm combined) key_sat)
    ⟨_, stopped_fit resume 3 (keyPost 2) combined key_sat⟩
    (Finset.disjoint_empty_left _) (Finset.union_empty _)
  have c := act (D' := reserved) b.2 (take (Tree.ret .unit) 3 (keyPost 2) keyPart dataPart)
    (Finset.disjoint_empty_left _) (by rw [key_names]; decide)
  exact .cons a.1 (.cons b.1 (.cons c.1 (.nil _)))

private theorem joinPath {x y z : State sig env} {l r}
    (h : Path machine Std.Fml.sem env x l y) (k : Path machine Std.Fml.sem env y r z) :
    Path machine Std.Fml.sem env x (l ++ r) z := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a (ih k)

private theorem sides : track (Sides.start {0}) (prefixRun ++ suffixRun) = ⟨{0, 3}, {3}, {2}⟩ := by
  simp [prefixRun, suffixRun, track, advance, Sides.start, Sides.add, Sides.after, Sides.selected,
    MvLbl.made, Lbl.made, script, forked, Cfg.setTok, Cfg.setThr, Cfg.withTbl, withId, Tbl.thIns]

public theorem transfer :
    ∃ es t, Path machine Std.Fml.sem (script.test cut) (cut, start, script.atPos cut 0) es t ∧
      track (Sides.start {0}) es = ⟨{0, 3}, {3}, {2}⟩ ∧
      t.2.1.pool.val 0 = some (Tree.ret .unit, keyPart) ∧ 2 ∈ keys keyPart := by
  exact ⟨_, _, joinPath pre.1 post, sides, FMap.val_single_self _ _, by simp [keyPart]⟩

public theorem child_result :
    ∃ t, (sys machine Std.Fml.sem (script.test cut)).Reach (cut, start, script.atPos cut 0) t ∧
      t.2.1.out.val 3 = some (.unit, dataPart) ∧
      ∀ Post Sp, ¬ OkAt machine Std.Fml.sem Post Sp 0 t.1 t.2.1 := by
  refine ⟨pos reserved returned 3, RoundSides.reach_iff.mpr ⟨_, pre.1⟩, result, ?_⟩
  intro Post Sp ok
  exact (by decide : 3 ≠ 0) (ok.out _ _ _ result).1

end SSA.Pool.RoundSides.Transfer.Proofs
