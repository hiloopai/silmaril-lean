module

public import Silmaril.Proofs.SSA.StandardResetLoop.Quiet

/-! Read-only observations either have no finite exit or act as a pure return. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y Z : Type} [Nominal ℕ X] [Nominal ℕ Y] [Nominal ℕ Z]
  {c : I.T X} {d : I.T Y} {w : W} {s t u v : Finset ℕ}

def EmptyTest (c : I.T X) (w : W) :=
  ¬ Productive c w ∧ ∀ i D P, Stable D P → ¬ May true c w i P

theorem empty_bind {f : X → I.T Y} (e : EmptyTest c w) (h : FunSupports (↑s : Set ℕ) f) :
    EmptyTest (c.bind f) w := by
  refine ⟨fun p => e.2 _ _ _ (stable_live h) ((productive_bind.mp p).resolve_left e.1),
    fun _ _ _ p q => e.2 _ _ _ (stable_may h p) (may_bind.mp q)⟩

theorem empty_eq {d : I.T X} (h : EmptyTest c w) (k : EmptyTest d w) : Matches c d w :=
  ⟨iff_of_false h.1 k.1,fun i D P p => iff_of_false (h.2 i D P p) (k.2 i D P p)⟩

theorem matches_symm {d : I.T X} (h : Matches c d w) : Matches d c w :=
  ⟨h.1.symm,fun i D P p => (h.2 i D P p).symm⟩

theorem eval_bind {x} {f : X → I.T Y} (e : Matches c (.ret x) w) (s : FunSupports (↑s : Set ℕ) f) :
    Matches (c.bind f) (f x) w := by simpa only [Tree.ret_bind] using prefix_at e s

theorem read_only (s : Supports (↑s : Set ℕ) c) (h : Quiet c w) (e : I.M.RoOut c w) :
    (I.M.Diverges c w ∧ EmptyTest c w) ∨ ∃ x, Matches c (.ret x) w := by
  rcases e.2 with ⟨p,q⟩|⟨x,k,_,l⟩
  · refine .inl ⟨p,h.1,?_⟩
    intro i D P _ f
    obtain ⟨_,_,_,_,m,_⟩ := select f s D
    exact q _ ⟨_,_,_,m,rfl⟩
  right
  refine ⟨x,iff_of_false h.1 (not_ret x),?_⟩
  intro i D P r
  rw [h.2 i D P r,may_ret]
  constructor
  · intro f
    obtain ⟨B,y,v,_,m,t,⟨rfl,q⟩,_⟩ := select (raw_bit f) s D
    obtain ⟨π,e,p,_⟩ := Res.exists_perm_of_mk_eq (l _ ⟨_,_,_,m,rfl⟩) D t (Finset.disjoint_empty_left _)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact r π p _ _ _ q
  intro p
  obtain ⟨_,_,_,m,b⟩ := k
  obtain ⟨_,_,_,m,j,t⟩ := m.exists_rep_disjoint hE D
  obtain ⟨π,e,f,_⟩ := Res.exists_perm_of_mk_eq (b.trans j) D (Finset.disjoint_empty_left _) t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact raw_of_exit m t r (r π f _ _ _ p)

theorem ro_dup {k : X → X → I.T Z}
    (a : (I.M.Diverges c w ∧ EmptyTest c w) ∨ ∃ x, Matches c (.ret x) w)
    (hk : ∀ x, ∃ s : Finset ℕ, FunSupports (↑s : Set ℕ) (k x))
    (l : FunSupports (↑s : Set ℕ) (fun x => c.bind (k x)))
    (r : FunSupports (↑t : Set ℕ) (fun x => k x x)) :
    Matches (c.bind fun x => c.bind (k x)) (c.bind fun x => k x x) w := by
  rcases a with ⟨_,e⟩|⟨x,e⟩
  · exact empty_eq (empty_bind e l) (empty_bind e r)
  exact matches_trans (eval_bind e l) (matches_trans (eval_bind e (hk x).choose_spec)
    (matches_symm (eval_bind e r)))

theorem ro_comm {k : X → Y → I.T Z}
    (a : (I.M.Diverges c w ∧ EmptyTest c w) ∨ ∃ x, Matches c (.ret x) w)
    (b : (I.M.Diverges d w ∧ EmptyTest d w) ∨ ∃ y, Matches d (.ret y) w)
    (hk : ∀ x, ∃ s : Finset ℕ, FunSupports (↑s : Set ℕ) (k x))
    (hj : ∀ y, ∃ t : Finset ℕ, FunSupports (↑t : Set ℕ) (fun x => k x y))
    (l : FunSupports (↑u : Set ℕ) (fun x => d.bind (k x)))
    (r : FunSupports (↑v : Set ℕ) (fun y => c.bind fun x => k x y)) :
    Matches (c.bind fun x => d.bind (k x)) (d.bind fun y => c.bind fun x => k x y) w := by
  rcases a with ⟨_,a⟩|⟨x,a⟩ <;> rcases b with ⟨_,b⟩|⟨y,b⟩
  · exact empty_eq (empty_bind a l) (empty_bind b r)
  · exact matches_trans (empty_eq (empty_bind a l) (empty_bind a (hj y).choose_spec))
      (matches_symm (eval_bind b r))
  · exact matches_trans (eval_bind a l) (empty_eq (empty_bind b (hk x).choose_spec) (empty_bind b r))
  · exact matches_trans (matches_trans (eval_bind a l) (eval_bind b (hk x).choose_spec))
      (matches_symm (matches_trans (eval_bind b r) (eval_bind a (hj y).choose_spec)))

end SSA.StandardResetLoop.Proofs
