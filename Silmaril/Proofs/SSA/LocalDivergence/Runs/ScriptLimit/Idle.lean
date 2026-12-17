module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import Silmaril.SSA.NamedRunScripts.Realization.Thms

/-!
# Record a service provided by peers without advancing an idle root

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

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16)
open PoolScripts

variable {v : Site E X} {t : A} {u : (thr A).Tr Y} {p : Owned A} {o : Option (thr A).Fml}

omit [Nominal A Y] in
private theorem skip (h : Stutters u t p o) {T g} {s r : ScriptLimit.Core A Y}
    (begin : s.2 = Cfg.one T t u p o) (st : Steps (model A).Mt (thr A).sem g s r) :
    s.1 ⊆ r.1 ∧ r.2 = Cfg.one T t u p o := by
  induction st with
  | refl => exact ⟨subset_rfl, begin⟩
  | @tail x y _ st ih =>
    obtain ⟨D, σ⟩ := x
    obtain ⟨U, ρ⟩ := y
    obtain ⟨sub, rfl⟩ := ih
    cases st with
    | mk _ act _ =>
      exact ⟨sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), h _ _ _ _ _ _ act⟩

private abbrev Mark (A : Type) [DecidableEq A] [Infinite A] (Y : Type) :=
  MvLbl A (Heap A) (thr A).Fml Y

private def liftLabel (Z : Type) : Mark A Y → Mark A (Y ⊕ Z)
  | .quiet => .quiet
  | .node l => .node l
  | .cont t x p o => .cont t (.inl x) p o

private def liftLine (Z : Type) (l : Line A (Heap A) (thr A).Fml Y) : Line A (Heap A) (thr A).Fml (Y ⊕ Z) :=
  ⟨l.made, l.learnt, liftLabel Z l.label, l.outside⟩

omit [Nominal A Y] [Nominal A Z] in
private theorem move {T g g' ρ} {l : Mark A Y} (b : (thr A).Tr (Y ⊕ Z))
    (mv : Move (thr A).sem (Cfg.one T t u p o) g l ρ g') :
    LRel NoRes (liftLabel Z l) l ∧ ρ = Cfg.one ρ.toTbl t u p o ∧
      Move (thr A).sem (Cfg.one T t b p o) g (liftLabel Z l) (Cfg.one ρ.toTbl t b p o) g' := by
  cases mv with
  | quiet eq => exact ⟨.quiet, rfl, .quiet eq⟩
  | node act dis => exact ⟨.node _, rfl, .node act dis⟩
  | cont out _ _ => cases out

omit [Nominal A Y] [Nominal A Z] in
private theorem pass (h : Stutters u t p o) (b : (thr A).Tr (Y ⊕ Z)) {s r : ScriptLimit.Core A Y}
    {T D g l g'} (eq : s.2 = Cfg.one T t u p o) (sub : D ⊆ s.1)
    (st : Pass (model A).Mt (thr A).sem s g l r g') :
    LRel NoRes (liftLabel Z l.label) l.label ∧ r.2 = Cfg.one r.2.toTbl t u p o ∧
      ∃ U ⊆ r.1, Pass (model A).Mt (thr A).sem (D, Cfg.one T t b p o) g
        (liftLine Z l) (U, Cfg.one r.2.toTbl t b p o) g' := by
  obtain ⟨y, z, steps, before, mv, after, fresh, names⟩ := st
  obtain ⟨more, here⟩ := skip h eq steps
  rw [here] at before mv
  obtain ⟨rel, eq', copy⟩ := move b mv
  have relAt (T) := prel_singleD16 (Rx := NoRes) (Rt := fun _ _ => True) T t p o (w := u) (w' := b) trivial
  have fit := (relAt T).fitsAt before
  rw [eq'] at after
  have done := (relAt r.2.toTbl).fits_iff.mpr after
  refine ⟨rel, eq', D ∪ l.learnt ∪ supp z.1, ?_, _, _, .refl, fit, copy, done,
    fresh.mono_right (Finset.union_subset_union_left (sub.trans more)), rfl⟩
  rw [names]
  exact Finset.union_subset_union_left (Finset.union_subset_union_left (sub.trans more))

omit [Nominal A X] in
theorem idle_stream (h : Stutters u v.root v.part (v.pool.tok.val v.root))
    (head : v.pool.pool.val v.root = some (u, v.part))
    (known : Known E v.names v.pool v.state)
    (sound : Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state))
    (yes : Infs (model A).Mt (thr A).sem E v.names v.pool v.state)
    (c : X → (thr A).Tr (Y ⊕ X)) (τ : X → Z) (n : ℕ) :
    ∃ (w : Query v Z) (side : ℕ → Peers E), w.rounds = n ∧ w.offered c τ ∧
      Reading w (fun _ => True) side ∧ w.word.marked := by
  obtain ⟨g, frame, _, splits⟩ := replace_start head sound.here.fits
  have split := (splits u).1
  rw [Cfg.setThr_self head] at split
  have id := (Cfg.supports_thr known.pool head).1
  have pool : Supports (↑v.names : Set A) (v.pool.sansD16 v.root) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok (Cfg.supports_dropThr known.pool id) id) Tbl.supports_nil
  have hg := Cfg.supports_prod pool (supports_iff_supp.mpr (known.env.supp_part subset_rfl known.state)) frame
  have hj := JRel.mk split frame sound.here.fits subset_rfl (Cfg.ids_of_supportsD16 pool)
  obtain ⟨w, ⟨xs, q, record, live, start⟩, marks⟩ := cut_inf Heap.w1 sound hj rfl yes
  have initD : (xs 0).1 = v.names := congrArg Prod.fst start
  have initS : (xs 0).2 = Cfg.one v.pool.toTbl v.root u v.part (v.pool.tok.val v.root) :=
    congrArg (·.2.1) start
  have initQ : q 0 = (v.pool.sansD16 v.root, g, v.state) := congrArg (·.2.2) start
  have initG : w.frame 0 = g := (record.frame 0).symm.trans (congrArg (·.2.1) initQ)
  let b := Tree.bind (Tree.rounds c n v.input) (Tree.rmap τ)
  let B := fun i => Cfg.one (xs i).2.toTbl v.root b v.part (v.pool.tok.val v.root)
  have shape : ∀ i, (xs i).2 = Cfg.one (xs i).2.toTbl v.root u v.part (v.pool.tok.val v.root) := by
    intro i
    induction i with
    | zero => rw [initS]; rfl
    | succ i ih => exact (pass h b ih subset_rfl (record.pass i (live i))).2.1
  let z : Script A (Heap A) (thr A).Fml (Y ⊕ Z) := ⟨w.frame, fun i => liftLine Z (w.line i), w.active⟩
  let K := fun i => {D : Finset A // D ⊆ (xs i).1}
  have next : ∀ i (D : K i), ∃ U : K (i+1),
      Pass (model A).Mt (thr A).sem (D.val, B i) (z.frame i) (z.line i) (U.val, B (i+1)) (z.frame (i+1)) := by
    intro i D
    obtain ⟨U, sub, path⟩ := (pass h b (shape i) D.property (record.pass i (live i))).2.2
    exact ⟨⟨U, sub⟩, path⟩
  choose f hf using next
  let D : ∀ i, K i := Nat.rec ⟨_, subset_rfl⟩ f
  let L := E.resume (model A).Mt (thr A).sem (Tree.go (fun _ : Z => ⊥)) fun _ => False
  have step : ∀ i, L.move (q i) (z.line i).made (z.line i).learnt (z.line i).label
      ((w.line i).outside.getD false) (q (i+1)) := by
    intro i
    have label := (pass h b (shape i) subset_rfl (record.pass i (live i))).1
    have src := record.source i (live i)
    unfold Source at src
    cases eq : (w.line i).outside <;> rw [eq] at src
    · exact .inl ⟨.thr label src, Bool.false_ne_true⟩
    exact .inr ⟨_, label, src⟩
  have hbot : FunSupports (↑v.names : Set A) (fun _ : Z => (⊥ : (thr A).Tr (Y ⊕ Z))) :=
    fun π _ _ => Tree.smul_bot π
  have hn : L.Named v.names := known.env.resume Heap.w1
    (Ref.Model.mt_persAct (I := model A) localActD16 Heap.w1)
    (Ref.Model.mt_equivariant (I := model A) equivariantD16)
    (Ref.Model.mt_noInvent (I := model A) noInventD16 Heap.w1)
    (thr A).sem_smul hbot.resume subset_rfl (fun _ _ _ e => e)
  have first : Supports (↑v.names : Set A) (q 0) := initQ.symm ▸ supports_pair pool (supports_pair hg known.state)
  have ok : NamedRunScripts.Realizes z v.names L q :=
    ⟨hn, first, record.frame 0, fun i _ => record.frame (i+1), fun i _ => ⟨_, step i⟩⟩
  let req : Query v Z :=
    ⟨n, z, ok.visible (fun i _ => live i), .inr live, initG.symm ▸ frame⟩
  refine ⟨req, q, rfl, ⟨fun i => ((D i).val, B i), ?_, fun i _ => hf i (D i)⟩, ?_, marks⟩
  · change ((xs 0).1, Cfg.one (xs 0).2.toTbl _ _ _ _) = _
    rw [initD, initS]
    rfl
  refine ⟨initG.symm ▸ initQ, fun i _ => live i, fun i _ => record.frame (i+1), fun i _ => step i, ?_⟩
  intro i _ j a r tok
  change liftLabel Z (w.line i).label ≠ _
  cases (w.line i).label <;> simp [liftLabel]

end Proofs
end SSA.Designated.SC.Std.ScriptLimit
