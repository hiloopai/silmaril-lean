module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Observer.Image
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Landing

/-!
# Recover an invariant source input from a projected script return

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit

open Nom Pool SepAlg
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

namespace Proofs

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit.Proofs (hasStart_here restrict_square)
open PoolScripts

variable {v : Site E X} {w : Query v Z}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ) (e : Entry sc J d τ v)

include sq e in
/-- The source post remembers more than target validity alone:
every projected feedback has a preimage paired with that part. -/
private theorem image_post (n : ℕ) :
    ValidRuns (model A).Mt (thr A).sem
      (fun _ => sumPost Set.univ {zp | ∃ x, τ x = zp.1 ∧ (x, zp.2) ∈ J}) (fun _ => ∅)
      v.names (Tree.bind (Tree.rounds c n v.input) (Tree.rmap τ)) v.part := by
  let H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have st := hasStart_here (X := X) e.head e.known e.fit
  have part := (Cfg.supports_thr e.known.pool e.head).2.2
  have rounds := ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n e.base
    (Machine.supports_ret_of_supp e.input) ⟨⟨e.member, st⟩, part⟩
  apply ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem (funSupports_rmap sq.map) e.base rounds
  rintro D (y | x) p ext known mem
  · exact ValidRuns.ret (Machine.supports_ret_inl.mpr (Machine.supports_ret_inl.mp known)) fun _ _ => trivial
  have img := supports_ret_image sq.map (e.base.trans ext) (Machine.supports_ret_inr.mp known)
  exact ValidRuns.ret (Machine.supports_ret_inr.mpr img) fun _ _ => ⟨x, rfl, mem.1.1⟩

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem down {i j : ℕ} (hi : w.word.active i) (hj : j < i) : w.word.active j := by
  rcases w.length with ⟨_, len⟩ | all
  · exact (len j).mpr (hj.trans ((len i).mp hi))
  exact all j

omit [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem stretch {u b : ScriptLimit.Core A (Y ⊕ Z)} (i : ℕ)
    (steps : Steps (model A).Mt (thr A).sem (w.word.frame i) u b) :
    (sys (model A).Mt (thr A).sem (w.word.test v.names)).Reach
      (u.withEnv (w.word.atPos v.names i)) (b.withEnv (w.word.atPos v.names i)) := by
  induction steps with
  | refl => exact .refl _
  | @tail a b _ step ih =>
    obtain ⟨_, _⟩ := a
    obtain ⟨_, _⟩ := b
    cases step with
    | mk fit act fresh => exact ih.trans (Sys.Reach.step (.mk fit act fresh))

include sq e in
theorem preimage (offer : w.offered c τ) {i : ℕ} (hi : w.word.active i)
    {t : A} {z : Z} {p : Owned A} {o : Option (thr A).Fml}
    (label : (w.word.line i).label = .cont t (.inr z) p o) :
    t = v.root ∧ ∃ x, τ x = z ∧ (x, p) ∈ J := by
  let L := w.word.test v.names
  obtain ⟨xs, first, run⟩ := offer
  have play : Play (model A).Mt (thr A).sem w.word v.names (fun π => ∀ a ∈ v.names, π a = a) xs
      (fun _ => 1) := by
    refine ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun i atLine => ?_⟩
    have fix (B : Finset A) := FinPerm.map_eq_of_fixes (π := 1) (B := B) (fun _ _ => rfl)
    simpa only [Line.rename, one_smul, fix] using run i atLine
  have path := play.reach (fun _ h => down hi h)
  rw [first, one_smul] at path
  obtain ⟨b, _, steps, _, mv, _⟩ := run i hi
  have r := path.trans (stretch i steps)
  obtain ⟨tid, _, part⟩ := Cfg.supports_thr e.known.pool e.head
  have start : Start L v.names v.pool.toTbl v.root v.part (v.pool.tok.val v.root) (w.word.atPos v.names 0) :=
    ⟨w.visible.named, tid, Cfg.supports_tbl e.known.pool, part, fun _ h => (Cfg.supports_tok e.known.pool h).2,
      supports_at (i := 0) w.visible.initial⟩
  have alive := ((image_post sq e w.rounds).valid Heap.w1 subset_rfl start (stopOk_empty _)
    (split_fitsD16 e.head e.fit w.frame _)).reach r
  exact alive.here.2.out t _ _ (collected mv label).1

include sq e in
theorem cut_preimage (offer : w.offered c τ) {a : Reply w d τ} (k : Cut a) :
    ∃ x, τ x = k.image ∧ (x, k.part) ∈ J := by
  let π := a.perms (k.pos+1)
  have fix : ∀ i ∈ sc, π i = i := fun i hi => a.play.allowed k.pos k.live i (e.base hi)
  have actual : π • (w.word.line k.pos).label = .cont v.root (.inr k.image) k.part k.token := k.result
  have raw := congrArg (π⁻¹ • ·) actual
  rw [inv_smul_smul, MvLbl.smul_cont] at raw
  obtain ⟨_, x, image, mem⟩ := preimage sq e offer k.live raw
  have m : (π • x, π • (π⁻¹ • k.part)) ∈ J := by
    rw [← sq.leftSupp π fix]
    exact Set.smul_mem_smul_set mem
  rw [smul_inv_smul] at m
  refine ⟨π • x, ?_, m⟩
  rw [← sq.map π fix x, image, smul_inv_smul]

include sq e in
theorem fresh_input (offer : w.offered c τ) {a : Reply w d τ} (k : Cut a) (avoid : Finset A) :
    ∃ x, τ x = k.image ∧ (x, k.part) ∈ J ∧
      Disjoint (supp x \ (sc ∪ supp k.image ∪ supp k.part)) avoid := by
  obtain ⟨x, eq, mem⟩ := cut_preimage sq e offer k
  let F := sc ∪ supp k.image ∪ supp k.part
  obtain ⟨π, fixed, dis⟩ := exists_fresh_perm (supp x \ F) F avoid Finset.sdiff_disjoint
  have fix : ∀ i ∈ sc, π i = i := fun i hi => fixed i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  have img : π • k.image = k.image := smul_eq_of_fixes_supp fun i hi =>
    fixed i (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have own : π • k.part = k.part := smul_eq_of_fixes_supp fun i hi => fixed i (Finset.mem_union_right _ hi)
  have m : (π • x, π • k.part) ∈ J := by
    rw [← sq.leftSupp π fix]
    exact Set.smul_mem_smul_set mem
  rw [own] at m
  refine ⟨π • x, by rw [← sq.map π fix x, eq, img], m, ?_⟩
  rw [Finset.map_sdiff, FinPerm.map_eq_of_fixes fixed] at dis
  rwa [supp_smul]

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
