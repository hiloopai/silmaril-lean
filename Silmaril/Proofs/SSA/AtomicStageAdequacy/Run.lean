module

public import Silmaril.SSA.AtomicStageAdequacy.Read.Thms
public import Silmaril.SSA.MixedSCBounds.Ghost.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
namespace Read
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg SSA.Designated.Ref
open SSA.Designated.RAV.Atomic (interp)
open Silmaril.SSA.AtomicStageAdequacy.Read
open Silmaril.SSA.MixedSCBounds (sc strong observing_step)
open Silmaril.SSA.MixedSafety (read read_some physical auxiliary ghost_step state_w1)
open scoped ProdAlg

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {N : sig.ThrDes} (T : ThrModel (interp 𝔸 Fam) N) (d : 𝔸) (v : Val 𝔸)

private theorem at_main :
    (St.init (Tree.forget ((program T).den (((), d), v)))).tree Thr.main =
      some (SSA.Tree.node (R := (thrSig 𝔸 (gsigW 𝔸 Fam)).R)
        ⟨.inl (.inr (.observe value)), liftW Fam (ptsFam d)⟩ fun _ => Tree.ret v) := by
  rw [St.tree_init_main ⟨_, Tree.forget_supports ((program T).supports_den _)⟩]
  simp only [program, CTm.den, Interpretation.observe, observeT]
  erw [Tree.thrF_node_mk, Tree.bind_node, Tree.forget_node]
  congr 2
  funext z
  erw [Tree.thrF_ret, Tree.ret_bind, Tree.forget_ret]
  change Val 𝔸 at z
  erw [Interpretation.val.eq_1]
  rfl

/-- When the projected heap has an entry at the specified
address, both pools can return the computational argument v
even if the ghost reply u differs.
The observation changes neither the input nor the view. -/
theorem exits {m : Mem 𝔸} {u : Val 𝔸} (V : RA.View 𝔸) (h : SSA.Sub (Heap.single d u) (erase m)) :
    let s := St.init (Tree.forget ((program T).den (((), d), v)))
    RPoolExitsV (machW 𝔸 Fam) (s, Views.init V) m ∅ v V m ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits s (erase m) ∅ v (erase m) := by
  intro s
  let P := liftW Fam (ptsFam d)
  have hr : read P (erase m, emp) = some u := by
    obtain ⟨g, hj⟩ := h
    exact read_some.mpr ⟨liftW_functional (ptsFam_functional d), (g, emp),
      (Heap.single d u, emp), ⟨hj, join_emp _⟩, rfl⟩
  let t := St.init (S := gsigW 𝔸 Fam) (𝔸 := 𝔸) (SSA.Tree.ret v)
  have hd : t.Done v :=
    ⟨Option.some.inj (St.tree_init_main (Tree.finSupp_ret v)), fun _ _ hn => by cases hn⟩
  have ha : (machW 𝔸 Fam).ActStep ⟨.inr (.observe value), (P, V)⟩ m ∅ (u, V) m :=
    (ghost_step (SSA.Ref.TyDen (Std.base 𝔸)) (Atomic.mach 𝔸) (physical Fam) (auxiliary 𝔸 Fam) state_w1).mpr
      ⟨rfl, rfl, rfl, hr⟩
  have hb : (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).ActStep ⟨.inr (.observe value), P⟩ (erase m) ∅ u (erase m) :=
    (observing_step Fam (SSA.Ref.TyDen (Std.base 𝔸)) (strong 𝔸) id).mpr ⟨rfl, rfl, hr⟩
  have ra : RPoolStep (machW 𝔸 Fam) (s, Views.init V) m ∅ (t, Views.init V) m :=
    .base (at_main T d v) ha (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  have ss : (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolStep s (erase m) ∅ t (erase m) :=
    .base (at_main T d v) hb (Finset.disjoint_empty_left _)
  have hx := RPoolExitsV.step ra (.done hd)
  have hy := Machine.PoolExits.step ss (.done hd)
  rw [Finset.union_empty] at hx hy
  exact ⟨hx, hy⟩

/-- Without the entry there is a physical fault on both pools,
despite functionality and the NoCell guard. -/
theorem faults_missing {m : Mem 𝔸} (V : RA.View 𝔸) (h : d ∉ (erase m).dom) :
    let s := St.init (Tree.forget ((program T).den (((), d), v)))
    RPoolFaults (machW 𝔸 Fam) (s, Views.init V) m ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolFaults s (erase m) := by
  intro s
  let P := liftW Fam (ptsFam d)
  have hr : read P (erase m, emp) = none := by
    cases he : read P (erase m, emp) with
    | none => rfl
    | some u =>
      obtain ⟨_, g, p, hj, hp⟩ := read_some.mp he
      have ep : p.1 = Heap.single d u := hp
      exact (h (mem_dom_left (join_comm hj.1) (by simp [ep, Heap.single]))).elim
  have hs : (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolFault s (erase m) := by
    refine .base (at_main T d v) ?_
    change Silmaril.SSA.MixedSCBounds.emit ((read P (erase m, emp)).map _) = none
    rw [hr]
    rfl
  exact ⟨⟨_, _, .refl .., (Silmaril.SSA.MixedSCBounds.sc_below Fam _).poolFault hs⟩,
    ⟨_, _, .refl .., hs⟩⟩

end Read

end Silmaril.Proofs.SSA.AtomicStageAdequacy
