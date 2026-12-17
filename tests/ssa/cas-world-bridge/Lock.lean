module

import Silmaril.SSA.CASWorldBridge.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms
import Silmaril.SSA.KrishnaswamiDesignations.RA.GhostBase.Thms

namespace SSA.CASWorldBridge.Client

open Nom SepAlg RAV
open scoped ProdAlg
open Designated.SC.Std

variable {A : Type} [DecidableEq A] [Infinite A]

/-! Neel Krishnaswami's resource-typed lock and join example. -/

private noncomputable abbrev out (A : Type) [DecidableEq A] [Infinite A] :=
  Designated.Ref.postD (I := model A) (T := thr A) (Γ := [])
    (.arr .unit ((Designated.Ref.obsA (thr A) [.unit] ⊤ ∅).star Designated.Ref.Assn.emp) Fx.one)
    PUnit.unit (Obs.obs ⊤ ∅)

private theorem lock_world (G : Mem A) (v : RA.View A) {n : Mem A}
    {c : St A (model A).sig ((model A).lab (.arr .unit)) × Views A}
    (hr : RPoolReaches (overT A).MR
      (St.init (Tree.forget ((dlProg (𝔸 := A)).den PUnit.unit)), Views.init v) G c n) :
    Paired (overT A) (thr A).sem (out A) ⟨.emp, 0⟩ G c n := by
  refine typed_closed (I := model A) (overT A) dlProg_valid (f := ⟨.emp, 0⟩) (Std.Body.mem_sem_emp.mpr rfl)
    (o := Obs.obs ⊤ ∅) ?_ (join_comm (join_emp G)) ((overT A).cur_emp v) hr
  rw [(overT A).erase_emp]
  exact ⟨rfl, rfl⟩

/-- Exhibit the prefix newlock, acquire, fork, with the lock still held. -/
private theorem fork_reachable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {F X B : Type} [Nominal A F] [Nominal A X] [NomSepAlg A B]
    (M : Machine A (S.withView A) B) (m : B) (v : RA.View A)
    {r : Tree (thrSigF A F S).R X} (shape : Pool.Deadlock A S F X r)
    {D : Finset A} (sup : Supports (↑D : Set A) r) :
    ∃ c a l, RPoolReaches M (St.init (Tree.forget r), Views.init v) m c m ∧
      c.1.mode a = some .joinable ∧ c.1.lk.val l = some .held := by
  obtain ⟨R, κ, e, next⟩ := shape
  let s := St.init (Tree.forget r)
  let V := Views.init v
  obtain ⟨l, hl⟩ := (supp s ∪ supp V ∪ supp m : Finset A).exists_notMem
  simp only [Finset.mem_union, not_or] at hl
  have ht := St.tree_init_main ⟨D, Tree.forget_supports sup⟩
  change s.tree Thr.main = some (Tree.forget r) at ht
  have node := Tree.forget_node (𝔸 := A) (S := S) (.inr .newlock) R κ
  rw [e, node] at ht
  let s₁ := (s.setTree Thr.main (Tree.forget (κ l))).setLock l .free
  let V₁ := V.setLock l (V.view Thr.main)
  have h₁ : RPoolStep M (s, V) m {l} (s₁, V₁) m := .newlock ht hl.1.1 hl.1.2 hl.2
  obtain ⟨η, e₁, P, Q, θ, e₂, _⟩ := next l
  have hsup := Tree.supports_node_sub (e ▸ sup) l
  have ht₁ : s₁.tree Thr.main = some (Tree.forget (κ l)) :=
    (St.tree_setLock ..).trans (St.tree_setTree_self (s.main_mem_threads) ⟨_, Tree.forget_supports hsup⟩)
  have node₁ := Tree.forget_node (𝔸 := A) (S := S) (.inr .acquire) l η
  rw [e₁, node₁] at ht₁
  let s₂ := (s₁.setTree Thr.main (Tree.forget (η PUnit.unit))).setLock l .held
  let V₂ := (V₁.setView Thr.main (V₁.view Thr.main ⊔ V₁.lock l)).dropLock l
  have h₂ : RPoolStep M (s₁, V₁) m ∅ (s₂, V₂) m := .acquire ht₁ (FMap.val_insert_self ..)
  have hsup' := Tree.supports_node_sub (e₁ ▸ hsup) PUnit.unit
  have ht₂ : s₂.tree Thr.main = some (Tree.forget (η PUnit.unit)) :=
    (St.tree_setLock ..).trans (St.tree_setTree_self s₁.main_mem_threads ⟨_, Tree.forget_supports hsup'⟩)
  have node₂ := Tree.forget_node (𝔸 := A) (S := S) (.inr .fork) (P, Q) θ
  rw [e₂, node₂] at ht₂
  obtain ⟨a, ha⟩ := (supp s₂ ∪ supp V₂ ∪ supp m : Finset A).exists_notMem
  simp only [Finset.mem_union, not_or] at ha
  have h₃ := RPoolStep.fork (MR := M) (𝒱 := V₂) (m := m) ht₂ ha.1.1 ha.1.2 ha.2
  refine ⟨_, a, l, .step h₁ (.step h₂ (.step h₃ (.refl ..))), St.mode_addThr_self .., ?_⟩
  rw [St.lk_addThr, St.lk_setTree]
  exact FMap.val_insert_self ..

example (G : Mem A) (v : RA.View A) :
    ∃ c a l, RPoolReaches (overT A).MR
      (St.init (Tree.forget ((dlProg (𝔸 := A)).den PUnit.unit)), Views.init v) G c G ∧
      c.1.mode a = some .joinable ∧ c.1.lk.val l = some .held ∧
      Paired (overT A) (thr A).sem (out A) ⟨.emp, 0⟩ G c G := by
  obtain ⟨c, a, l, hr, ha, hl⟩ := fork_reachable (overT A).MR G v
    (dlProg_deadlock PUnit.unit) ((dlProg (𝔸 := A)).supports_den PUnit.unit)
  exact ⟨c, a, l, hr, ha, hl, lock_world G v hr⟩

end SSA.CASWorldBridge.Client
