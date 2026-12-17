module

public import Silmaril.SSA.LoopConversion.Rounds.Defs

/-! Matching entire divergent runs through related round boundaries. -/

public section
universe u
namespace SSA.LoopConversion.Proofs

open Nom SepAlg Machine

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {M : Machine A S W} {s : Finset A} {I : X → W → Prop} {J : Z → W → Prop}
  {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {x : X} {y : Y} {z : Z} {w v r : W}

theorem noNames {e : Tree S.R X} {B : Finset A}
    (a : Acts (StableAct M) e) (run : M.Exits e w B x v) : B = ∅ := by
  induction run with
  | ret => rfl
  | step st _ ih =>
    obtain ⟨_, _, _, b, rfl, step, mem, sub, _, _, rfl⟩ := st
    rw [(a.node.1.preserves step mem sub).1, ih (a.node.2 b), Finset.empty_union]

theorem bind_exit (he : M.Equivariant) {e : Tree S.R X} {k : X → Tree S.R Y}
    (se : Supports (↑s : Set A) e) {t : Finset A} (sk : FunSupports (↑t : Set A) k)
    (ae : Acts (StableAct M) e) (ak : ∀ a, Acts (StableAct M) (k a)) :
    M.Exits (Tree.bind e k) w ∅ y r ↔ ∃ a v, M.Exits e w ∅ a v ∧ M.Exits (k a) v ∅ y r := by
  constructor
  · intro u
    obtain ⟨_, a, v, _, _, _, path, f, _, eq⟩ := u.of_bind he se t
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty eq.symm).1
    rw [noNames ae path] at path
    rw [noNames (ak a) f] at f
    exact ⟨a, v, path, f⟩
  · rintro ⟨_, _, u, f⟩
    simpa using u.bind sk (Finset.disjoint_empty_left _) f

theorem bind_div (he : M.Equivariant) {e : Tree S.R X} {k : X → Tree S.R Y}
    (se : Supports (↑s : Set A) e) {t : Finset A} (sk : FunSupports (↑t : Set A) k)
    (ae : Acts (StableAct M) e) :
    M.Diverges (Tree.bind e k) w ↔
      M.Diverges e w ∨ ∃ a v, M.Exits e w ∅ a v ∧ M.Diverges (k a) v := by
  constructor
  · intro u
    rcases u.of_bind he se t with div | ⟨_, a, v, ex, _, div⟩
    · exact .inl div
    · exact .inr ⟨a, v, noNames ae ex ▸ ex, div⟩
  · rintro (div | ⟨_, _, ex, div⟩)
    · exact div.bind_left he sk
    · exact div.bind_right sk ex (Finset.disjoint_empty_left _)

theorem confined_bind (he : M.Equivariant) {e : Tree S.R X} {k : X → Tree S.R Y}
    (se : Supports (↑s : Set A) e) (hc : Confined M e w) (ak : ∀ a, Acts (StableAct M) (k a))
    (post : ∀ a v, M.Exits e w ∅ a v → ¬ M.Faults (k a) v) :
    Confined M (Tree.bind e k) w := by
  refine ⟨hc.1.bind ak, fun bad => ?_⟩
  rcases Halts.of_bind he he.fault se bad s with bad | ⟨_, a, v, ex, _, bad⟩
  · exact hc.2 bad
  · exact post a v (noNames hc.1 ex ▸ ex) bad

theorem confined_loop (he : M.Equivariant) (a : Body M s I c) (hx : I x w) :
    Confined M (Tree.dagger c x) w := by
  refine ⟨Acts.dagger a.actions x, fun bad => ?_⟩
  have run := Halts.rounds he he.fault a.support bad (Finset.Subset.refl _)
  suffices aux : ∀ e v, M.RHalts (fun u t => M.step u t = none) c (s ∪ supp x) e v →
      ∀ i, e = c i → ¬ I i v from aux _ _ run x rfl hx
  intro e v t
  induction t with
  | here bad => rintro i rfl hi; exact a.safe i _ hi bad
  | next ex _ _ ih =>
    rintro i rfl hi
    exact ih _ rfl (a.next hi (noNames (a.actions i) ex ▸ ex))

variable {R : X → W → Z → W → Prop}

theorem match_exit (he : M.Equivariant) (a : Body M s I c) (b : Body M s J d)
    (rm : RoundMatch M R c d) (rel : R x w z v) (ex : M.Exits (Tree.dagger c x) w ∅ y r) :
    M.Exits (Tree.dagger d z) v ∅ y r := by
  obtain ⟨_, _, _, t, eq⟩ := ex.rounds he a.support (Finset.Subset.refl _)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty eq.symm).1
  suffices aux : ∀ e u B y r, M.RExits c (s ∪ supp x) e u B y r →
      ∀ i j v, e = c i → R i u j v → M.Exits (Tree.dagger d j) v ∅ y r from
    aux _ _ _ _ _ t x z v rfl rel
  have sd : FunSupports (↑s : Set A) (Sum.elim Tree.ret (Tree.dagger d)) :=
    fun π hp t => by cases t with
      | inl y => exact Tree.smul_ret π y
      | inr z => exact b.support.dagger π hp z
  intro e u B y r t
  induction t with
  | done ex _ =>
    rintro i j v rfl h
    have ex' := rm.done h (noNames (a.actions i) ex ▸ ex)
    rw [Tree.dagger_fix]
    simpa using ex'.bind sd (Finset.disjoint_empty_left _) (.ret _ _)
  | next ex _ _ ih =>
    rintro i j v rfl h
    obtain ⟨z, v', ex', r'⟩ := rm.more h (noNames (a.actions i) ex ▸ ex)
    rw [Tree.dagger_fix]
    simpa using ex'.bind sd (Finset.disjoint_empty_left _) (ih _ z v' rfl r')

theorem match_div (he : M.Equivariant) (a : Body M s I c) (b : Body M s J d)
    (rm : RoundMatch M R c d) (rel : R x w z v) (div : M.Diverges (Tree.dagger c x) w) :
    M.Diverges (Tree.dagger d z) v := by
  apply LoopDiverges.diverges he b.support (Finset.Subset.refl s)
  refine ⟨fun j t => ∃ i u, R i u j t ∧ M.LoopDiverges c s i u,
    ⟨x, w, rel, div.rounds he a.support s⟩, ?_⟩
  rintro j t ⟨i, u, h, run⟩
  rcases run.unfold with hd | ⟨_, i', u', ex, _, tail⟩
  · exact .inl (rm.div h hd)
  · obtain ⟨j', t', ex', h'⟩ := rm.more h (noNames (a.actions i) ex ▸ ex)
    exact .inr ⟨∅, j', t', ex', Finset.disjoint_empty_left _, i', u', h', tail⟩

end SSA.LoopConversion.Proofs
