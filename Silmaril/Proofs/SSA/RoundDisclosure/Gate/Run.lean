module

public import Silmaril.SSA.RoundDisclosure.Gate.Defs
public import Silmaril.SSA.RoundDisclosure.Chain.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Parts
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Names

namespace SSA.Pool.RoundDisclosure.Gate.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

variable (v : Val Nat)

private theorem send : TAct Std.Fml.sem (table v) holder (.release 3 handle) (opened v) (share false) :=
  .release 3 (halfCell true guard) handle rfl combine (FMap.val_insert_self _ _ _) rfl
    (join_emp _) (join_comm (join_emp _))

private theorem give : Step (machine Nat) Std.Fml.sem (initial v) (share false) 0 ∅ ∅ (cut v) := by
  have hit : (initial v).pool.val 0 = some (cycle PUnit.unit, holder) := FMap.val_single_self _ _
  have h := Step.release (M := machine Nat) (g := share false) (κ := fun _ => waiting) hit (send v)
  have update : ((initial v).withTbl (opened v)).setThr 0 waiting (share false) = cut v :=
    one_setThr _ _ _ _ _ _ _ _ _
  erw [update] at h
  exact h

public theorem cut_fits : Fits Std.Fml.sem (cut v) (share false) :=
  (give v).fits (fits v)

public theorem first : ∃ D, Logged (machine Nat) Std.Fml.sem (observer v) [] [release v]
    (reserve, initial v, cursor v 0) (D, cut v, cursor v 0) := by
  obtain ⟨_, fit⟩ := fits v
  exact ⟨_, .step (.refl _) fit (give v) (Finset.disjoint_empty_left _)⟩

public theorem no_receipt (w : Nat) : ¬ (release v).took Std.Fml.sem w :=
  fun h => Finset.notMem_empty w (Turn.received h).1

private theorem takeHandle :
    TAct Std.Fml.sem (opened v) (share false) (.acquire 3 handle) (table v) holder := by
  have free : (opened v).lk.val 3 = some (guard, .free handle) := FMap.val_insert_self _ _ _
  have take := TAct.acquire (sem := Std.Fml.sem) 3 (halfCell false guard) handle rfl
    (join_comm (join_emp (share false))) free (join_comm (join_emp (share true))) (join_comm combine)
  have back : (opened v).lkIns 3 (guard, .held) = table v := by
    simp only [opened, table, Tbl.lkIns, FMap.insert_insert]
  erw [back] at take
  exact take

-- The round may instead reacquire before the observer moves.
public theorem can_return (D : Finset Nat) :
    ∃ D' ts σ, Logged (machine Nat) Std.Fml.sem (observer v) [] ts (D, cut v, cursor v 0)
      (D', σ, cursor v 0) ∧ σ.toTbl = table v ∧ σ.out.val 0 = some (.inr PUnit.unit, holder) := by
  let k : Code Nat Reply := Tree.ret (.inr PUnit.unit)
  let τ := Cfg.one (table v) 0 k holder none
  have hit : (cut v).pool.val 0 = some (waiting, share false) := FMap.val_single_self _ _
  have step := Step.acquire (M := machine Nat) (g := share false) (κ := fun _ => k) hit (takeHandle v)
  have update : ((cut v).withTbl (table v)).setThr 0 k holder = τ := one_setThr _ _ _ _ _ _ _ _ _
  erw [update] at step
  obtain ⟨_, fit⟩ := cut_fits v
  have path := Logged.step (Logged.refl (E := observer v) (D, cut v, cursor v 0)) fit step
    (Finset.disjoint_empty_left _)
  have ready : τ.pool.val 0 = some (k, holder) := FMap.val_single_self _ _
  obtain ⟨_, next⟩ := step.fits ⟨_, fit⟩
  have finish := path.step next (.ret ready) (Finset.disjoint_empty_left _)
  exact ⟨_, _, _, finish, rfl, FMap.val_insert_self _ _ _⟩

private theorem takeHeap :
    TAct Std.Fml.sem (table v) holder (.join 1 (payload v)) ((table v).thDel 1) (collected v) :=
  .join 1 result _ (join_comm combine) (FMap.val_insert_self _ _ _) (collect v)

public theorem chain : Takes Std.Fml.sem (opened v) (share false) (.ent 1) (payload v) :=
  .more .lock (takeHandle v) (.last .thread (takeHeap v))

public theorem access {w : Nat} (hw : w ∈ supp (payload v)) : Access Std.Fml.sem w (opened v) (share false) :=
  .more .lock (takeHandle v) (.hit .thread (takeHeap v) hw)

/-- One literal outside take in the given script. -/
private theorem read {i : Nat} {σ : Cfg Nat (sig Nat) (Heap Nat) (Std.Fml Nat) Reply}
    {D U} {l : Lbl Nat (Heap Nat) (Std.Fml Nat)} (active : (reader v).active i)
    (label : (reader v).line i = ⟨∅, ∅, .node l, some true⟩)
    (plain : l.plain) (fresh : l.new = ∅) (fit : Fits Std.Fml.sem σ ((reader v).frame i))
    (act : TAct Std.Fml.sem σ.toTbl ((reader v).frame i) l U ((reader v).frame (i+1))) :
    ∃ D', Logged (machine Nat) Std.Fml.sem (observer v) [letter v i] []
      (D, σ, cursor v i) (D', σ.withTbl U, cursor v (i+1)) ∧
      Fits Std.Fml.sem (σ.withTbl U) ((reader v).frame (i+1)) := by
  obtain ⟨z, h⟩ := fit
  have next := act.fitsAt_env plain h
  have mv : Move Std.Fml.sem σ ((reader v).frame i) (.node l) (σ.withTbl U) ((reader v).frame (i+1)) :=
    .node (.node plain act) (by rw [fresh]; exact Finset.disjoint_empty_left _)
  have rd := PoolScripts.Read.literal (D := reserve) (allow := fun π => ∀ a ∈ reserve, π a = a)
    (fun _ _ => rfl) active
  rw [label] at rd
  have eq : letter v i = ⟨cursor v i, ∅, .node l, true, cursor v (i+1)⟩ := by
    simp only [letter, PoolScripts.Script.readEvent, label, cursor]
  refine ⟨D ∪ ∅ ∪ supp z.1, ?_, next⟩
  rw [eq]
  exact .move _ (.refl _) (.mk h ⟨rd, rfl⟩ mv next (Finset.disjoint_empty_left _))

public theorem two_moves (D : Finset Nat) :
    ∃ D', Logged (machine Nat) Std.Fml.sem (observer v) [letter v 0, letter v 1] []
      (D, cut v, cursor v 0) (D', (cut v).withTbl ((table v).thDel 1), cursor v 2) := by
  obtain ⟨D₁, get, h⟩ := read v (i := 0) (D := D) (by simp [reader]) rfl trivial rfl
    (cut_fits v) (takeHandle v)
  obtain ⟨D₂, join, _⟩ := read v (i := 1) (D := D₁) (by simp [reader]) rfl trivial rfl h (takeHeap v)
  exact ⟨D₂, get.trans join⟩

end SSA.Pool.RoundDisclosure.Gate.Proofs
