module

public import Silmaril.SSA.HandlerChains.Defs
public import Silmaril.SSA.HandlerChains.Walk.Thms

/-! # Factor the two comparisons through a new label

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Proofs
open SSA.Std Ref
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
    {A B : sig.Ty} {l : sig.LTy} {bs : List sig.Ty}
local notation "I" => model N
variable {S : Specs (model N)} {L : LTyR (model N) Γ l}
    {P Q : Assn (model N) (A :: Γ)}
    {p q : Chain N Γ l A (B :: bs)}

private theorem widen {R T : Assn I (B :: Γ)} (h : R.Entails T) : SubD (port T) (port R) :=
  .arr h (Fx.le_refl _)

/-- Discard all interior senders. Keep the right endpoint's last
interface for the comparison that will install the synthesized label. -/
private theorem collect (c : SoundContracts S) (d : Walk S L P p q) :
    D S (.eqReg (LTyR.arr B .top .none).wk p.1 q.1 P) ∧
    Walk S L (least p.1 P) p.2 q.2 ∧
    ∃ R, TypReg (port R).wk p.1 P ∧ D S (.reg .part (port R).wk q.1 P Fx.none) ∧
      D S (.lab .part L (label q.2) (port R)) := by
  change Relation.TransGen _ _ _ at d
  induction d with
  | single e =>
    obtain ⟨R, a, b⟩ := e
    have sem := ValidReg.typ (c.valid a.first)
    exact ⟨a.eqn.narrowEq (.arr (fun _ _ _ => trivial) (Fx.le_refl _)),
      b.restrict (fun _ _ h => h R sem), R, sem, a.last, b.typed.2.1⟩
  | tail _ e ih =>
    obtain ⟨R, a, b⟩ := e
    have eq := (c.valid ih.1).2.2
    have sem : TypReg (port R).wk p.1 P := fun δ =>
      ((ValidReg.typ (c.valid a.first)) δ).of_agree (eq δ).symm
    exact ⟨ih.1.transReg (a.eqn.narrowEq (.arr (fun _ _ _ => trivial) (Fx.le_refl _))),
      ih.2.1.trans (b.restrict (fun _ _ h => h R sem)), R, sem, a.last, b.typed.2.1⟩

/-- A necessary condition for this particular normalization. Equivalence
of entire clients does not generally imply agreement of their senders. -/
theorem head_agree (d : Walk S L P p q) (c : SoundContracts S) : AgreeReg p.1 q.1 P :=
  (c.valid (collect c d).1).2.2

private theorem flip {xs : List sig.Ty} {x y : Chain N Γ l A xs}
    (a : Anchors S x y) : Anchors S y x := by
  induction xs generalizing A with
  | nil => trivial
  | cons _ _ ih => exact ⟨a.1.symm, ih a.2⟩

private theorem typed_union {X Y : Assn I (B :: Γ)} {u : RTm I Γ l (.lab (.arr B))}
    (a : D S (.lab .part L u (port X))) (b : D S (.lab .part L u (port Y))) :
    D S (.lab .part L u (port (X.or Y))) :=
  (a.meet b).subLab (.arr (fun _ _ p => p) (Fx.le_none _))

private theorem factor (c : SoundContracts S) (done : ∀ {X Y : Assn I (B :: Γ)},
    Walk S L X p.2 q.2 → Walk S L Y p.2 q.2 →
    D S (.eqLab L (label p.2) (label q.2) (port (X.or Y))))
    (f : Complete S p.1) (d : Walk S L P p q) (e : Walk S L Q p q) :
    D S (.eqLab L (label p) (cross p q) (port (P.or Q))) ∧
    D S (.lab .part L (cross p q) (port (P.or Q))) ∧
    D S (.eqLab L (cross p q) (label q) (port (P.or Q))) := by
  obtain ⟨ep, dp, X, tx, gx, ux⟩ := collect c d
  obtain ⟨eq, dq, Y, ty, gy, uy⟩ := collect c e
  let H := port ((least p.1 P).or (least p.1 Q))
  let K := port (X.or Y)
  have a := f _ _ (typ_least tx)
  have b := f _ _ (typ_least ty)
  have small : D S (.lab .part H (.lam p.1) (port (P.or Q))) :=
    typed_union ((Der.lam a).narrowLab (widen (fun _ _ h => Or.inl h)))
      ((Der.lam b).narrowLab (widen (fun _ _ h => Or.inr h)))
  have large : D S (.lab .part K (.lam p.1) (port (P.or Q))) :=
    small.narrowLab (widen (fun _ _ h => h.elim (fun v => Or.inl (v X tx)) (fun v => Or.inr (v Y ty))))
  have other : D S (.lab .part K (.lam q.1) (port (P.or Q))) :=
    typed_union ((Der.lam gx).narrowLab (widen (fun _ _ h => Or.inl h)))
      ((Der.lam gy).narrowLab (widen (fun _ _ h => Or.inr h)))
  have suffix := typed_union ux uy
  have senders : D S (.eqLab K (.lam p.1) (.lam q.1) (port (P.or Q))) :=
    RecordSaturation.change_exits large other (.congLam (ep.orEq eq))
  exact ⟨(done dp dq).congSletLab small.reflLab, suffix.sletLab large,
    suffix.reflLab.congSletLab senders⟩

variable {xs : List sig.Ty} {x y : Chain N Γ l A xs}

/-- Independent cuts through stoup congruence, with one sender
admitting semantic typing reconstruction at each depth. -/
theorem combine (c : SoundContracts S) (a : Anchors S x y)
    (d : Walk S L P x y) (e : Walk S L Q x y) :
    D S (.eqLab L (label x) (label y) (port (P.or Q))) := by
  induction xs generalizing A with
  | nil => exact .congLam (d.eqn.orEq e.eqn)
  | cons B bs ih =>
    rcases a with ⟨h | h, t⟩
    · obtain ⟨s, _, u⟩ := factor c (fun b f => ih t b f) h d e
      exact s.transLab u
    · obtain ⟨s, _, u⟩ := factor c (fun b f => ih (flip t) b f) h d.symm e.symm
      exact (s.transLab u).symmLab

/-- Both halves of the new union cut, and a typing of its middle term.
Exchange the endpoints when the known sender is on the right. -/
theorem through_cross (c : SoundContracts S) (f : Complete S p.1) (a : Anchors S p.2 q.2)
    (d : Walk S L P p q) (e : Walk S L Q p q) :
    D S (.eqLab L (label p) (cross p q) (port (P.or Q))) ∧
    D S (.lab .part L (cross p q) (port (P.or Q))) ∧
    D S (.eqLab L (cross p q) (label q) (port (P.or Q))) :=
  factor c (fun b g => combine c a b g) f d e

end SSA.HandlerChains.Proofs
