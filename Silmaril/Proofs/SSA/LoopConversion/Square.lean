module

public import Silmaril.SSA.LoopConversion.Square.Defs

/-! Compute the two sides of the open simulation square. -/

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

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

theorem below_iff (L : Bridge M sem) {f g : X → Tree S.R Y}
    (sf : FunSupports (↑s : Set A) f) (sg : FunSupports (↑s : Set A) g)
    (hf : Confined M (f x) w) (hg : Confined M (g x) w) :
    Below M sem s x w (f x) (g x) ↔
      (∀ y v, M.Exits (f x) w ∅ y v → M.Exits (g x) w ∅ y v) ∧
      (M.Diverges (f x) w → M.Diverges (g x) w) := by
  have sup : (↑(s ∪ supp x) : Set A) ⊆ ↑(s ∪ supp x ∪ supp w) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  unfold Below
  rw [leRet_iff L.w1 L.eqv L.noInvent L.formulas L.i0
    ((sf.apply x).mono sup) ((sg.apply x).mono sup) hf hg Finset.subset_union_right]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h y v ex
    obtain ⟨_, _, _, run, eq⟩ := h _ ⟨∅, y, v, ex, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty eq.symm).1
    exact noNames hg.1 run ▸ run
  · rintro h _ ⟨_, y, v, ex, rfl⟩
    obtain rfl := noNames hf.1 ex
    exact ⟨∅, y, v, h y v ex, rfl⟩

theorem conversion_exit (L : Bridge M sem) (k : Conversion M s I J m) (hi : I x w) :
    ∃ z v, M.Exits (m x) w ∅ z v := by
  obtain ⟨_, z, v, ex⟩ := exists_exit L.noInvent (k.support.apply x) (k.safe x w hi)
    (fun ⟨_, _, a, _, _, _, bad⟩ => L.i0 a _ bad) (k.ends x w hi)
  exact ⟨z, v, noNames (k.actions x) ex ▸ ex⟩

omit [Nominal A X] in
theorem unique_exit (hone : M.OneOut (m x) w) {a : Z}
    (ex : M.Exits (m x) w ∅ z v) (ex' : M.Exits (m x) w ∅ a r) :
    z = a ∧ v = r :=
  Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (hone.exits_eq ex ex')).1

theorem prefix_safe (he : M.Equivariant) (k : Conversion M s I J m) (hi : I x w)
    {f : Z → Tree S.R Y} (act : ∀ z, Acts (StableAct M) (f z))
    (nf : ∀ z v, J z v → ¬ M.Faults (f z) v) :
    Confined M (Tree.bind (m x) f) w :=
  confined_bind he (k.support.apply x) ⟨k.actions x, k.safe x w hi⟩ act
    (fun z v ex => nf z v (k.post hi ex))

omit [DecidableEq A] [Infinite A] in
theorem support_bind {f : X → Tree S.R Z} {g : Z → Tree S.R Y}
    (hf : FunSupports (↑s : Set A) f) (hg : FunSupports (↑s : Set A) g) :
    FunSupports (↑s : Set A) (fun x => Tree.bind (f x) g) := by
  simpa using hf.bind hg

omit [Infinite A] in
private theorem tag_support :
    FunSupports (↑s : Set A) (fun z : Z => (Tree.ret (.inr z) : Tree S.R (Y ⊕ Z))) :=
  fun π _ _ => Tree.smul_ret π _

theorem hat_support (k : Conversion M s I J m) :
    FunSupports (↑s : Set A) (hat (Y := Y) m) := by
  intro π hp u
  cases u with
  | inl y => exact Tree.smul_ret π _
  | inr x => exact support_bind k.support tag_support π hp x

omit [Nominal A Y] in
private theorem hat_act (k : Conversion M s I J m) (u : Y ⊕ X) :
    Acts (StableAct M) (hat m u) := by
  cases u with
  | inl y => exact Acts.ret _ _
  | inr x => exact (k.actions x).bind (fun _ => Acts.ret _ _)

theorem square_safe (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m)
    (hi : I x w) : Confined M (Tree.bind (c x) (hat m)) w := by
  refine confined_bind he (a.support.apply x) ⟨a.actions x, a.safe x w hi⟩ (hat_act k) ?_
  rintro (y | i) u ex
  · exact not_faults_ret M
  · exact (prefix_safe he k (a.next hi ex) (fun _ => Acts.ret _ _)
      (fun _ _ _ => not_faults_ret M)).2

theorem square_done (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m) :
    M.Exits (Tree.bind (c x) (hat m)) w ∅ (.inl y) r ↔ M.Exits (c x) w ∅ (.inl y) r := by
  rw [bind_exit he (a.support.apply x) (hat_support k) (a.actions x) (hat_act k)]
  constructor
  · rintro ⟨i | i, u, ex, tail⟩
    · obtain ⟨_, eq, rfl⟩ := (exits_ret_iff M).mp tail
      cases eq
      exact ex
    · obtain ⟨_, _, _, t⟩ := (bind_exit he (k.support.apply i) (tag_support (s := s))
        (k.actions i) (fun _ => Acts.ret _ _)).mp tail
      cases ((exits_ret_iff M).mp t).2.1
  · exact fun ex => ⟨.inl y, r, ex, .ret _ _⟩

theorem square_more (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m) :
    M.Exits (Tree.bind (c x) (hat m)) w ∅ (.inr z) r ↔
      ∃ i u, M.Exits (c x) w ∅ (.inr i) u ∧ M.Exits (m i) u ∅ z r := by
  rw [bind_exit he (a.support.apply x) (hat_support k) (a.actions x) (hat_act k)]
  constructor
  · rintro ⟨i | i, u, ex, tail⟩
    · cases ((exits_ret_iff M).mp tail).2.1
    · obtain ⟨_, _, e, t⟩ := (bind_exit he (k.support.apply i) (tag_support (s := s))
        (k.actions i) (fun _ => Acts.ret _ _)).mp tail
      obtain ⟨_, eq, rfl⟩ := (exits_ret_iff M).mp t
      cases eq
      exact ⟨i, u, ex, e⟩
  · rintro ⟨i, u, ex, e⟩
    exact ⟨.inr i, u, ex, (bind_exit he (k.support.apply i) (tag_support (s := s))
      (k.actions i) (fun _ => Acts.ret _ _)).mpr ⟨z, r, e, .ret _ _⟩⟩

theorem square_div (he : M.Equivariant) (a : Body M s I c) (k : Conversion M s I J m)
    (hi : I x w) : M.Diverges (Tree.bind (c x) (hat m)) w ↔ M.Diverges (c x) w := by
  rw [bind_div he (a.support.apply x) (hat_support k) (a.actions x)]
  refine ⟨?_, .inl⟩
  rintro (div | ⟨i | i, u, ex, div⟩)
  · exact div
  · exact (not_diverges_ret M div).elim
  · rcases (bind_div he (k.support.apply i) (tag_support (s := s)) (k.actions i)).mp div with
      bad | ⟨_, _, _, bad⟩
    · exact (k.ends i u (a.next hi ex) bad).elim
    · exact (not_diverges_ret M bad).elim

end SSA.LoopConversion.Proofs
