module

public import Silmaril.Proofs.SSA.RegionExchange.Loop
public import Silmaril.Proofs.SSA.RegionExchange.Primitive

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

theorem Term.bind {a : Code C M} {k : C.Exit M → Code C L} (p : Term a) (q : Label k) :
    Term (bind a k) := by
  obtain ⟨_, t, f, γ, rfl, rfl⟩ := together p q
  rw [← at_sub]
  exact ⟨_, rfl⟩

theorem E.cover {a b : Code C L} (p : Term a) (q : Term b)
    (d : ∀ h ∈ U, E G a b {h} Q) : E G a b U Q := by
  obtain ⟨_, rfl⟩ := p
  obtain ⟨_, rfl⟩ := q
  exact eq_cls.mpr (.cover fun h hh => eq_cls.mp (d h hh))

variable {s : Code C (.arr B)} {D : Post H (C.Exit (.arr B))}

theorem Moves.cover {t : Code C L} (dt : TypedAt t U Q) (ds : TypedAt s V D)
    (hs : ∀ h ∈ U, Moves G t s {h} V Q D) : Moves G t s U V Q D := by
  refine ⟨dt, ds, fun {_} k {_} hk dk => ?_⟩
  apply E.cover (dt.term.bind (hk.delay ds.term)) (ds.term.bind (hk.start dt.term))
  rintro w ⟨a, b, ha, hb, j⟩
  exact ((hs a ha).eqn k hk dk).conseq (Set.singleton_subset_iff.mpr ⟨a, b, rfl, hb, j⟩)

/-- Induct on a frame-free typing. Its instructions may each have a
local frame and its loops may use arbitrary predicates as invariants. -/
theorem move_term {t : LTm S Γ L P} {ops : Set S.EOp}
    (dt : C.Der false t γ x U Q) (ds : TypedAt s V D) (hu : uses t ⊆ ops)
    (laws : ∀ f ∈ ops, ∀ a (e : (C.contract f a).Ghost) F,
      Moves G (atom C f a) s (star ((C.contract f a).pre e) F) V
        (fun y => star ((C.contract f a).post e y) F) D) :
    Moves G (atC t γ x) s U V Q D := by
  induction dt with
  | stoup => rw [at_id]; exact Moves.pure _ ds
  | fst _ i => rw [at_fst]; exact i hu
  | snd _ i => rw [at_snd]; exact i hu
  | left _ i => rw [at_left]; exact i (Set.subset_union_left.trans hu)
  | right _ i => rw [at_right]; exact i (Set.subset_union_right.trans hu)
  | lam _ i => rw [at_lam]; exact i hu
  | app _ i => rw [at_app]; exact i hu
  | let_ _ i => rw [atC, step (.let_ _ _)]; exact i hu
  | letpair _ i => rw [atC, step (.letpair _ _)]; exact i hu
  | caseL h _ i =>
    rw [atC, step (.caseL _ _ _ h)]
    exact i (Set.subset_union_left.trans hu)
  | caseR h _ i =>
    rw [atC, step (.caseR _ _ _ h)]
    exact i (Set.subset_union_right.trans hu)
  | fix K I _ _ j i =>
    rw [at_fix]
    exact Moves.bind (Moves.loop ds (fun a => i a (Set.subset_union_right.trans hu)) _)
      (label _ _) (fun y => j y (Set.subset_union_left.trans hu))
  | slet K _ _ i j =>
    rw [at_slet]
    exact Moves.bind (i (Set.subset_union_right.trans hu)) (label _ _)
      (fun y => j y (Set.subset_union_left.trans hu))
  | @op Γ L γ Q f v r e F _ i =>
    rw [at_op]
    refine Moves.bind (laws f (hu (Set.mem_insert ..)) _ e F) (label (.lam r) γ) ?_
    intro a
    rw [at_lam]
    exact i a ((Set.subset_insert ..).trans hu)
  | frame _ h => cases h
  | conseq _ p q i => exact (i hu).conseq p q
  | cover d i => exact Moves.cover (typed_cls.mpr (.cover d)) ds (fun h hh => i h hh hu)

/-- Each left primitive passes the whole right derivation first.
Then the induction passes the left derivation through the right one. -/
theorem move_both {t : LTm S Γ L P} {r : Reg S Δ (.arr B)} {δ : C.Env Δ}
    (dt : C.Der false t γ x U Q) (dr : C.Der false r δ .unit V D)
    (h : ∀ f ∈ uses t, ∀ g ∈ uses r, Primitive C G f g) :
    Moves G (atC t γ x) (atC r δ .unit) U V Q D := by
  refine move_term dt (typed_cls.mpr dr) le_rfl (fun f hf a e F => ?_)
  apply Moves.symm
  refine move_term dr (atom_typed f a e F) le_rfl (fun g hg b d F' => ?_)
  exact (move_atom (h f hf g hg) e d F F').symm

end Silmaril.SSA.RegionExchange.Proofs
