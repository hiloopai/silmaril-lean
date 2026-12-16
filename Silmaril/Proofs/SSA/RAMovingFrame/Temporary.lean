module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {h g w k : WStore A V} {c d : Tree (raSig A V).R X} {s B : Finset A}
  {τ y : A} {U : View A} {z : X}

omit [Infinite A] in
theorem supportsTemporary (hτ : τ ∈ s) (hc : Supports (↑s : Set A) c) :
    Supports (↑s : Set A) (temporary τ c) := by
  intro π fix
  have ht : π τ = τ := fix τ hτ
  unfold temporary
  rw [Tree.smul_node]
  change Tree.node (⟨.fork, π τ⟩ : (raSig A V).Act) (fun y : A => π • joinThen τ (π⁻¹ y) c) = _
  rw [ht]
  congr 1
  funext y
  unfold joinThen
  rw [Tree.smul_node]
  change Tree.node (⟨.join, (π τ, π (π⁻¹ y))⟩ : (raSig A V).Act) (fun _ => π • c) = _
  rw [ht, hc π fix]
  rw [show π (π⁻¹ y) = y from π.toPerm.apply_symm_apply y]

theorem joinCopies (a : h.val.val τ = some (.view U)) (b : h.val.val y = some (.view U))
    (diff : τ ≠ y) (eq : k.val = h.val.put y none) (hc : Tree.FinSupp A c) :
    (raW A V).Step (joinThen τ y c) h ∅ c k := by
  have keep : U ⊔ U = U := View.ext_ts (funext fun _ => max_self _)
  have out : Out τ y joinF h.val () k.val := by
    refine ⟨diff, _, _, _, _, a, b, ⟨U, U, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [eq, keep]
    apply Store.ext_val
    funext x
    by_cases e : x = τ
    · subst x; simp [Store.put_val, diff, a]
    rw [Store.put_val_ne _ _ e]
  let act : (raSig A V).Act := ⟨.join, (τ, y)⟩
  have st : (raMachine A V).Step (joinThen τ y c) h.val ∅ c k.val :=
    Step.node_fin (Tree.finSupp_node_const act hc) (b := ()) (relStep_some ⟨(), _, out⟩)
      ⟨(), _, out, rfl⟩
  obtain ⟨_, same, st'⟩ := st.sub ra_keeps
  rwa [Subtype.ext same] at st'

theorem temporary_inv (st : (raW A V).Step (temporary τ c) h B d k) :
    ∃ y U, B = {y} ∧ y ∉ supp h.val ∧ h.val.val τ = some (.view U) ∧
      k.val = h.val.put y (some (.view U)) ∧ d = joinThen τ y c := by
  obtain ⟨O, b, hs, hm, sub, _, dw, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨cell, _, key, change, bind, fresh, _, put⟩ := newStep_mem
    (fun _ _ _ e fix _ => forkF_fix e fix) hs hm sub dw (Finset.disjoint_empty_right _)
  cases cell with
  | hist => cases change
  | view U =>
    obtain rfl := Option.some.inj change
    exact ⟨b, U, bind, fresh, key, put, eq⟩

private theorem temporary_run (key : h.val.val τ = some (.view U))
    (E : Env A (WStore A V)) (D : Finset A) (q : E.Q) (fit : E.Fits h q) (z : X) :
    ∃ y, y ∉ supp (𝔸 := A) (z, h) ∧
      (raW A V).ARuns E D (temporary τ (Tree.ret z)) h q {y} ∅ (Tree.ret z) h q := by
  obtain ⟨w, j⟩ := fit
  have a := Store.join_val j key
  obtain ⟨t, keep⟩ := (Tree.finSupp_ret z : Tree.FinSupp A (Tree.ret z : Tree (raSig A V).R X))
  let s := insert τ t
  have tree : Supports (↑s : Set A) (temporary (V := V) τ (Tree.ret z)) :=
    supportsTemporary (Finset.mem_insert_self ..)
      (keep.mono (Finset.coe_subset.mpr (Finset.subset_insert ..)))
  obtain ⟨y, fresh⟩ := Infinite.exists_notMem_finset (D ∪ supp w.val ∪ s ∪ supp (𝔸 := A) (z, h))
  simp only [Finset.mem_union, not_or] at fresh
  obtain ⟨⟨⟨nD, nw⟩, ns⟩, nz⟩ := fresh
  have diff : τ ≠ y := by rintro rfl; exact ns (Finset.mem_insert_self ..)
  let u : WStore A V := ⟨w.val.put y (some (.view U)), w.wf.fork a⟩
  let k : WStore A V := ⟨h.val.put y (some (.view U)), h.wf.fork key⟩
  have j' : Join k (E.frame q) u := Store.join_put j (Store.frame_none j nw) _
  have st : (raMachine A V).Step (temporary τ (Tree.ret z)) w.val {y}
      (joinThen τ y (Tree.ret z)) u.val := by
    refine ⟨⟨.fork, τ⟩, _, _, y, rfl, newStep_some a rfl, ⟨y, nw, by simp, rfl⟩, ?_,
      ⟨s, tree, Finset.disjoint_singleton_left.mpr ns⟩, Finset.disjoint_singleton_left.mpr nw, rfl⟩
    change {y} ⊆ supp (𝔸 := A) (y, u.val)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨u', eq, step⟩ := st.sub ra_keeps
  rw [Subtype.ext eq] at step
  have au : u.val.val τ = some (.view U) := (Store.put_val_ne _ _ diff).trans a
  have bu : u.val.val y = some (.view U) := Store.put_val_self ..
  have drop : w.val = u.val.put y none := by
    apply Store.ext_val
    funext t
    by_cases ty : t = y
    · subst t; rw [Store.put_val_self]; exact not_ne_iff.mp fun e => nw (Store.val_ne_none_mem_supp _ e)
    simp [u, Store.put_val, ty]
  have last := joinCopies au bu diff drop (Tree.finSupp_ret z)
  refine ⟨y, nz, ?_⟩
  simpa using ARuns.step (M := raW A V) j step j' (Finset.disjoint_singleton_left.mpr nD)
    (ARuns.step j' last j (Finset.disjoint_empty_left _) (.refl ..))

/-- A temporary fork and join can be postponed until after every finite
environment prefix. Its private name disappears in the nominal outcome. -/
theorem temporary_along (key : h.val.val τ = some (.view U)) (z : X) :
    (raW A V).RefAlong (Tree.ret z) (temporary τ (Tree.ret z)) h := by
  constructor
  · rintro E D q fit N q' _ ⟨B, x, k, ex, rfl⟩
    obtain ⟨rfl, same, state⟩ := ex.of_ret
    subst x; subst k
    have prefixRun := ex.moves_of_ret.runs (M := raW A V) (temporary τ (Tree.ret z))
    obtain ⟨y, fresh, e⟩ := temporary_run key E (D ∪ ∅ ∪ N) q' (ex.fits fit) z
    refine ⟨{y}, z, h, by simpa using (prefixRun.trans e).exits rfl, Res.mk_congr ?_⟩
    intro a ha
    simp [show a ≠ y from fun eq => fresh (eq ▸ ha)]
  · intro E D q _ q' cov
    obtain ⟨_, _, _, _, u⟩ := aCovers_iff.mp cov
    exact ((u.moves_of_ret.2.2.2).runs _).covers
  · intro E D q _ q' dv
    obtain ⟨_, _, _, _, u, tail⟩ := aDivAt_iff.mp dv
    rw [u.of_ret.1] at tail
    exact (ADiv.not_ret tail).elim
  · exact fun _ _ _ _ inf => inf.ret_inf.ainfs _

end Silmaril.Proofs.SSA.RAMovingFrame
