module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Outcomes
import Silmaril.Proofs.SSA.RAMovingFrame.Bind
import Silmaril.Proofs.SSA.RAMovingFrame.Replay

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {Y : Type} [Nominal A Y] {f g : X → Tree (raSig A V).R (Y ⊕ X)}
  {s t u D : Finset A} {shift : Bool}

private theorem across (r : LogRefAt shift c d h) (hk : Logs shift h k)
    (safe : ¬ (raW A V).Faults d k) :
    ¬ (raW A V).Faults c h ∧
      (∀ B z l, (raW A V).Exits c h B z l →
        ∃ m, (raW A V).ExitsTo d k (Res.mk B (z, m)) ∧ Logs shift l m) ∧
      ((raW A V).Diverges c h → (raW A V).Diverges d k) := by
  obtain ⟨C, plain, e⟩ := hk
  obtain ⟨sc, ec, dc⟩ := r.resolve_left (fun bad => safe (tracks_faults e bad))
  refine ⟨sc, ?_, fun dv => tracks_diverges e (dc dv)⟩
  intro B z l ex
  obtain ⟨_, ⟨N, y, a, run, rfl⟩, rel⟩ := ec _ ⟨B, z, l, ex, rfl⟩
  obtain ⟨b, st, p⟩ := tracks_exits e run
  have more : LogOrder shift (Res.mk N (y, a)) (Res.mk N (y, b)) :=
    ⟨N, y, a, b, rfl, rfl, C, plain, p⟩
  obtain ⟨m, eq, lm⟩ := logOrder_rep (logOrder_trans rel more)
  exact ⟨m, ⟨N, y, b, st, eq.symm⟩, lm⟩

variable {I : Set (X × WStore A V)} {z : X}

private theorem roundSafe (hg : FunSupports (↑t : Set A) g)
    (safe : ¬ (raW A V).Faults (Tree.dagger g z) k) : ¬ (raW A V).Faults (g z) k := by
  rw [Tree.dagger_fix] at safe
  exact not_faults_of_bind raW_equivariant hg.resume safe

private theorem nextSafe (hg : FunSupports (↑t : Set A) g)
    (safe : ¬ (raW A V).Faults (Tree.dagger g z) k) {a : X}
    (ex : (raW A V).ExitsTo (g z) k (Res.mk B (Sum.inr a, l))) (dis : Disjoint B t) :
    ¬ (raW A V).Faults (Tree.dagger g a) l := by
  rw [Tree.dagger_fix] at safe
  exact fun err => safe (ex.halts_bind raW_equivariant raW_equivariant.fault hg.resume dis err)

variable (hg : FunSupports (↑t : Set A) g) (size : t ⊆ D)
    (back : ∀ z h B a l, (z, h) ∈ I → (raW A V).Exits (f z) h B (.inr a) l → (a, l) ∈ I)
    (body : ∀ z h, (z, h) ∈ I → LogRefAt shift (f z) (g z) h)

include hg size back body in
private theorem finiteFault {e : Tree (raSig A V).R (Y ⊕ X)}
    (bad : (raW A V).RHalts (fun a w => (raW A V).step a w = none) f D e h) :
    ∀ z k, e = f z → (z, h) ∈ I → Logs shift h k → (raW A V).Faults (Tree.dagger g z) k := by
  induction bad with
  | here bad =>
    rintro z k rfl inv rel
    by_contra safe
    exact (across (body _ _ inv) rel (roundSafe hg safe)).1 bad
  | next ex dis _ ih =>
    rintro z k rfl inv rel
    by_contra safe
    obtain ⟨m, run, lm⟩ := (across (body _ _ inv) rel (roundSafe hg safe)).2.1 _ _ _ ex
    exact nextSafe hg safe run (dis.mono_right size) (ih _ m rfl (back _ _ _ _ _ inv ex) lm)

include hg size back body in
private theorem finiteExit {e : Tree (raSig A V).R (Y ⊕ X)} {y : Y}
    (run : (raW A V).RExits f D e h B y l) :
    ∀ z k, e = f z → (z, h) ∈ I → Logs shift h k → ¬ (raW A V).Faults (Tree.dagger g z) k →
      ∃ p, (raW A V).ExitsTo (Tree.dagger g z) k p ∧ LogOrder shift (Res.mk B (y, l)) p := by
  induction run with
  | @done _ _ l B y ex dis =>
    rintro z k rfl inv rel safe
    obtain ⟨m, e, lm⟩ := (across (body _ _ inv) rel (roundSafe hg safe)).2.1 _ _ _ ex
    have exit := e.bind raW_equivariant raW_noInvent hg.resume (dis.mono_right size)
      ⟨∅, y, m, Exits.ret y m, rfl⟩
    rw [Res.nu_mk, Finset.union_empty, ← Tree.dagger_fix] at exit
    exact ⟨_, exit, B, y, l, m, rfl, rfl, lm⟩
  | @next _ _ _ _ B _ a _ ex dis _ ih =>
    rintro z k rfl inv rel safe
    obtain ⟨m, e, lm⟩ := (across (body _ _ inv) rel (roundSafe hg safe)).2.1 _ _ _ ex
    obtain ⟨p, run, endRel⟩ := ih a m rfl (back _ _ _ _ _ inv ex) lm
      (nextSafe hg safe e (dis.mono_right size))
    refine ⟨Res.nu B p, ?_, ?_⟩
    · rw [Tree.dagger_fix]
      exact e.bind raW_equivariant raW_noInvent hg.resume (dis.mono_right size) run
    · rw [← Res.nu_mk]
      exact logOrder_nu B endRel

include hg size back body in
private theorem infiniteRounds (hf : FunSupports (↑s : Set A) f) (hi : Supports (↑u : Set A) I)
    (ss : s ⊆ D) (su : u ⊆ D) (inv : (z, h) ∈ I) (rel : Logs shift h k)
    (safe : ¬ (raW A V).Faults (Tree.dagger g z) k) (dv : (raW A V).LoopDiverges f D z h) :
    (raW A V).LoopDiverges g D z k := by
  let J := fun z k => ¬ (raW A V).Faults (Tree.dagger g z) k ∧
    ∃ h, (z, h) ∈ I ∧ Logs shift h k ∧ (raW A V).LoopDiverges f D z h
  refine ⟨J, ⟨safe, h, inv, rel, dv⟩, ?_⟩
  rintro a k ⟨sk, h, ia, hk, dv⟩
  have r := across (body _ _ ia) hk (roundSafe hg sk)
  rcases dv.unfold with loop | ⟨B, z', l, ex, dis, rest⟩
  · exact .inl (r.2.2 loop)
  obtain ⟨m, ⟨_, _, _, run, eq⟩, lm⟩ := r.2.1 _ _ _ ex
  obtain ⟨N, z'', m', run', eq', dis'⟩ := run.exists_rep_disjoint raW_equivariant D
  obtain ⟨π, pair, fix, _⟩ := Res.exists_perm_of_mk_eq (eq.trans eq') D dis dis'
  have input : Sum.inr (π • z') = z'' := congrArg Prod.fst pair
  have store : π • m = m' := congrArg Prod.snd pair
  rw [← input, ← store] at run'
  have sk' := nextSafe hg sk ⟨N, _, _, run', rfl⟩ (dis'.mono_right size)
  have iz := back _ _ _ _ _ ia ex
  have iz' : (π • z', π • l) ∈ I := by
    rw [← hi π (fun a ha => fix a (su ha))]
    exact Set.smul_mem_smul_set iz
  exact .inr ⟨N, π • z', π • m, run', dis', sk', π • l, iz', logs_smul π lm,
    rest.smul raW_equivariant hf fix ss⟩

/-- Unrestricted RA bodies, a supported invariant on the implementation,
and fault-top body refinement suffice for one-way loop refinement. -/
theorem logRefAt_dagger (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑t : Set A) g)
    (hi : Supports (↑u : Set A) I)
    (back : ∀ z h B a l, (z, h) ∈ I → (raW A V).Exits (f z) h B (.inr a) l → (a, l) ∈ I)
    (body : ∀ z h, (z, h) ∈ I → LogRefAt shift (f z) (g z) h) (init : (z, h) ∈ I) :
    LogRefAt shift (Tree.dagger f z) (Tree.dagger g z) h := by
  by_cases fault : (raW A V).Faults (Tree.dagger g z) h
  · exact .inl fault
  let D := (s ∪ supp z) ∪ (t ∪ u)
  have zs : s ∪ supp z ⊆ D := Finset.subset_union_left
  have ts : t ⊆ D := Finset.subset_union_left.trans Finset.subset_union_right
  have us : u ⊆ D := Finset.subset_union_right.trans Finset.subset_union_right
  have rel := logs_refl shift h
  refine .inr ⟨?_, ?_, ?_⟩
  · intro err
    have r := Halts.rounds raW_equivariant raW_equivariant.fault hf err zs
    exact fault (finiteFault hg ts back body r z h rfl init rel)
  · rintro _ ⟨_, _, _, ex, rfl⟩
    obtain ⟨_, _, _, run, eq⟩ := ex.rounds raW_equivariant hf zs
    rw [eq]
    exact finiteExit hg ts back body run z h rfl init rel fault
  · intro dv
    have more := infiniteRounds hg ts back body hf hi (Finset.subset_union_left.trans zs) us
      init rel fault (dv.rounds raW_equivariant hf D)
    exact more.diverges raW_equivariant hg ts

end Silmaril.Proofs.SSA.RAMovingFrame
