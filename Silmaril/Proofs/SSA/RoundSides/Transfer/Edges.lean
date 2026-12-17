module

public import Silmaril.SSA.RoundSides.Transfer.Defs
public import Silmaril.Proofs.SSA.RoundSides.Transfer.Fit
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! The literal transitions of a donor and a parent in Krishnaswami's SC model. -/

namespace SSA.Pool.RoundSides.Transfer.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat
@[expose] public section

abbrev env := script.test cut

noncomputable abbrev pos (D : Finset Nat) (σ : Config) (i : Nat) : State sig env :=
  (D, σ, script.atPos cut i)

def Ready (s : State sig env) : Prop :=
  Known env s.1 s.2.1 s.2.2 ∧ Fits Std.Fml.sem s.2.1 (env.part s.2.2)

def Edge (s : State sig env) (e : Event Nat (Heap Nat) Formula PUnit) (t : State sig env) :=
  Tick machine Std.Fml.sem env s e t ∧ Ready t

variable {D D' B N : Finset Nat} {σ τ : Config} {i t : Nat}

private theorem edge {s u e} (r : Ready s) (k : Tick machine Std.Fml.sem env s e u)
    (fit : Fits Std.Fml.sem u.2.1 (env.part u.2.2)) : Edge s e u :=
  ⟨k, Known.reach Heap.w1 (RoundSides.reach_iff.mpr ⟨_, .cons k (.nil _)⟩) r.1, fit⟩

theorem observe (r : Ready (pos D σ i)) (active : i < 5)
    (mv : Move Std.Fml.sem σ (script.frame i) (script.line i).label τ (script.frame (i+1)))
    (fit : Fits Std.Fml.sem τ (script.frame (i+1)))
    (fresh : Disjoint (script.line i).made D) (eq : D ∪ (script.line i).learnt = D') :
    Edge (pos D σ i) (.observer (script.line i).label) (pos D' τ (i+1)) := by
  obtain ⟨z, hz⟩ := r.2
  have sub : supp z.1 ⊆ D := Known.supp_whole r.1 hz
  have line := PoolScripts.Read.literal (w := script) (D := cut)
    (allow := fun π => ∀ a ∈ cut, π a = a) (fun _ _ => rfl) active
  have k := Tick.observer (M := machine) (E := env) (D := D) hz line mv fit
    (by rw [Finset.union_eq_left.mpr sub]; exact fresh)
  erw [Finset.union_eq_left.mpr (sub.trans Finset.subset_union_left), eq] at k
  exact edge r k fit

theorem act (r : Ready (pos D σ i))
    (step : Step machine Std.Fml.sem σ (script.frame i) t B N τ)
    (fresh : Disjoint B D) (eq : D ∪ N = D') :
    Edge (pos D σ i) (.thread t B) (pos D' τ i) := by
  obtain ⟨z, hz⟩ := r.2
  have sub : supp z.1 ⊆ D := Known.supp_whole r.1 hz
  have k := Tick.thread (E := env) (D := D) hz step
    (by rw [Finset.union_eq_left.mpr sub]; exact fresh)
  erw [Finset.union_eq_left.mpr (sub.trans Finset.subset_union_left), eq] at k
  exact edge r k (step.fits r.2)

theorem data_sat : dataPart ∈ Std.Fml.sem dataPost := ⟨_, rfl⟩

theorem key_sat : keyPart ∈ Std.Fml.sem (keyPost 2) := rfl

theorem allocate :
    Move Std.Fml.sem start (script.frame 0) (script.line 0).label
      (waiting parent 1 dataPost .running) (script.frame 1) := by
  have j : Join keyPart (script.frame 0) (script.frame 1) :=
    ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩
  have a := TAct.newlock (T := start.toTbl) 2 emptyPost (emp : Resource) (Std.precise _) rfl
    (show (emp : Resource) ∈ Std.Fml.sem emptyPost from rfl) (join_comm (join_emp _)) (join_comm j)
  exact Move.node (.node trivial a) (by simp [Lbl.new])

theorem stop (c : Code) (a : Nat) (Q : Formula) {g p : Resource}
    (j : @Join Resource (NomSepAlg.toSepAlg Nat) p g collected) (sat : p ∈ Std.Fml.sem Q) :
    Move Std.Fml.sem (waiting c a Q .running) (frame dataPart.1 a Q) (.node (.stop a p))
      (waiting c a Q (.stopped p)) g := by
  let σ := waiting c a Q .running
  have run : σ.th.val a = some (Q, .running) := FMap.val_insert_self _ _ _
  have mv := Move.node (σ := σ) (EAct.stop a Q p (addRun a Q) run (.stop a Q p run sat j))
    (Finset.disjoint_empty_left _)
  simpa only [σ, waiting, withId, Cfg.one, Cfg.withTbl, Tbl.thIns, FMap.insert_insert] using mv

noncomputable abbrev single (c : Code) (p : Resource) := Cfg.one locks 0 c p none

theorem erase_empty {V : Type} (a : Nat) : (FMap.empty : FMap Nat V).erase a = FMap.empty := by
  apply FMap.ext_val
  funext b
  by_cases h : b = a <;> simp [h]

theorem take (c : Code) (a : Nat) (Q : Formula) (p g : Resource) :
    Step machine Std.Fml.sem (waiting (Tree.node ⟨.inr .join, a⟩ fun _ => c) a Q (.stopped p))
      g 0 ∅ (supp p) (single c p) := by
  let σ := waiting (Tree.node ⟨.inr .join, a⟩ fun _ => c) a Q (.stopped p)
  have hit : σ.pool.val 0 = some (_, hdl (Heap Nat) a Q) := FMap.val_single_self _ _
  have h : σ.th.val a = some (Q, .stopped p) := FMap.val_insert_self _ _ _
  have st := Step.join (sem := Std.Fml.sem) (M := machine) (g := g) (κ := fun _ => c)
    hit (.join a Q p (join_comm (join_emp _)) h (join_comm (join_emp _)))
  have del : σ.toTbl.thDel a = locks := by
    simp [σ, Cfg.one, withId, locks, Tbl.thDel, Tbl.thIns, Tbl.lkIns, Tbl.nil,
      fmap_erase_insert_self, erase_empty]
  erw [del, one_setThr] at st
  exact st

end
end SSA.Pool.RoundSides.Transfer.Proofs
