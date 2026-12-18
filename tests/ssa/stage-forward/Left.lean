module
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageReader.Initial.Thms
import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Independent tests on Neel Krishnaswami's SC heap with a marked observer. -/

namespace SSA.Pool.StageForward.Client
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R lib old E F laws J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped Pointwise ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

theorem exitLoop (i : ℕ) : Tree.dagger (body true) i = Tree.ret (.num 0) := by
  rw [Tree.dagger_fix, body, ite_eq_left rfl, Tree.ret_bind]
  rfl

/-- At *every* boundary for the exiting body, one step leaves the principal
pending, without collecting it. The observer can still mark forever. -/
theorem pending {K : Finset ℕ} {T : Tbl ℕ (Heap ℕ) (Std.Fml ℕ)} {a : ℕ} {p : R} {tk : Option (Std.Fml ℕ)}
    {q : lib.Q} {π : FinPerm ℕ} {v : Full S E} {m : C Y}
    (e : StageReader.Next M Std.Fml.sem E Heap.dom J₀ J ∅ ∅ (body true) (body true) id K T 0 a p tk q π v m) :
    let u := (K, Cfg.one T 0 (Tree.dagger (body true) a) p tk, q)
    ∃ v, (sys M Std.Fml.sem lib).step u v ∧ 0 ∉ v.2.1.pool.dom ∧
      v.2.1.out.val 0 = some (.num 0, p) ∧ (sys M Std.Fml.sem lib).Inf v := by
  intro u
  let z := Cfg.one T 0 (Tree.dagger (body true) a) p tk
  let sent := (z.dropThr 0).putOut 0 (.num 0) p
  obtain ⟨w, fits⟩ := e.valid.loop.sound.here.fits
  have ret : z.pool.val 0 = some (Tree.ret (.num 0), p) := by
    unfold z
    rw [exitLoop]
    exact FMap.val_single_self _ _
  let K' := K ∪ ∅ ∪ supp (𝔸 := ℕ) w.1
  have send : (sys M Std.Fml.sem lib).step u (K', sent, q) :=
    EStep.mk (M := M) (part := lib.part) (q := q) fits (.ret ret) (Finset.disjoint_empty_left _)
  have no : 0 ∉ sent.pool.dom := by
    intro h
    obtain ⟨_, eq⟩ := FMap.mem_dom_iff.mp h
    have absent : sent.pool.val 0 = none := FMap.val_erase_self _ _
    rw [absent] at eq
    cases eq
  have out : sent.out.val 0 = some (.num 0, p) := FMap.val_insert_self _ _ _
  obtain ⟨w', fitted⟩ := (e.valid.loop.reach (.step send)).sound.here.fits
  have quiet : lib.move q ∅ ∅ .quiet true q :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ h => nomatch h) rfl e.ready.libProd, rfl, rfl⟩
  refine ⟨_, send, no, out, fun u => ∃ V, u = (V, sent, q), ⟨K', rfl⟩, ?_⟩
  rintro _ ⟨V, rfl⟩
  have mv : (sys M Std.Fml.sem lib).move (V, sent, q) true (V ∪ ∅ ∪ supp (𝔸 := ℕ) w'.1, sent, q) :=
    EMove.mk (part := lib.part) (q := q) (q' := q) fitted quiet (.quiet rfl)
      ⟨_, fitted⟩ (Finset.disjoint_empty_left _)
  exact ⟨_, _, .refl _, mv, _, rfl⟩

theorem left : ¬ Active M Std.Fml.sem lib 0 (D, full true, old) := by
  obtain ⟨v, step, no, _, run⟩ := pending (boundary true)
  exact fun h => no (h v (.step step) run)

/-- F0 needs no guarded simulation at any of these exiting boundaries. -/
theorem externalMarks : (sys M Std.Fml.sem E).Inf (D, full true, ()) := by
  refine external (boundary true) (hyp true) (compare true) subset_rfl hj back zero inside ?_
  intro K T a p tk q π v m _ _ _ _ e live
  obtain ⟨w, step, no, _, run⟩ := pending e
  exact (no (live w (.step step) run)).elim

end
end SSA.Pool.StageForward.Client
