module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms
public import Mathlib.Basic.Finite.Prod

/-! # Proofs: local extraction from the observation order -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom TObs obs obs_pure_iff obs_vis_iff
  obs_vis_pending_iff obs_vis_next_iff)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Elgot.ITree (Tree vis)
open Silmaril.Isotope.Semantics (encodeValue)

variable {α F : Type} [HasTy F (Ty α)] {le : F → F → Bool}

omit [HasTy F (Ty α)] in
theorem encodeValue_castL {X Y : Ty α} (e : X = Y) (v : CVal α F X) :
    encodeValue _ Y (e ▸ v : CVal α F Y) = encodeValue _ X v := by
  subst e
  rfl

theorem freeMonoid_of_mul_ne_one {X : Type} (x : X) (w : FreeMonoid X) : FreeMonoid.of x * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

/-- **A pending observation at empty history** comes from a request at the
root, of exactly that label and operand. -/
theorem mem_error_one {A : Ty α} {t : RTree α F} {c : CCall α F}
    (h : ((.error c, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) ∈ obs A t) :
    ∃ k, t = vis (Event.call c.generator (encodeValue _ _ c.argument)) k := by
  change TObs A t _ at h
  generalize ho : ((.error c, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) = o at h
  cases h with
  | ret v ht => simp at ho
  | pend f a k ht =>
    simp only [Prod.mk.injEq, Except.error.injEq] at ho
    obtain ⟨rfl, -⟩ := ho
    exact ⟨k, ht⟩
  | step f a k y ht hk =>
    simp only [Prod.mk.injEq] at ho
    exact absurd ho.2.symm (freeMonoid_of_mul_ne_one _ _)

/-- **A return at empty history** comes from a return at the root. -/
theorem mem_ok_one {A : Ty α} {t : RTree α F} {v : CVal α F A}
    (h : ((.ok v, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) ∈ obs A t) :
    t = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _) := by
  change TObs A t _ at h
  generalize ho : ((.ok v, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) = o at h
  cases h with
  | ret v' ht =>
    simp only [Prod.mk.injEq, Except.ok.injEq, and_true] at ho
    subst ho
    exact ht
  | pend f a k ht => simp at ho
  | step f a k y ht hk =>
    simp only [Prod.mk.injEq] at ho
    exact absurd ho.2.symm (freeMonoid_of_mul_ne_one _ _)

theorem forall₂_nil_one {o : FreeMonoid (CEvent α F)}
    (h : List.Forall₂ (EventLe le) (FreeMonoid.toList (1 : FreeMonoid (CEvent α F))) (FreeMonoid.toList o)) : o = 1 := by
  simp only [FreeMonoid.toList_one, List.forall₂_nil_left_iff] at h
  exact FreeMonoid.ext_iff.mpr (by simpa using h)

/-- **Local extraction: a request.** If the left tree requests `f` at `a`,
the right tree requests a label above `f` at the same operand. -/
theorem obsLe_request {A : Ty α} {t t' : RTree α F} {f : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (ht : t = vis (Event.call f (encodeValue _ _ a)) k)
    (h : ObsLe le (obs A t) (obs A t')) :
    ∃ (g : F) (k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      le f g = true ∧ t' = vis (Event.call g (encodeValue _ _ a)) k' := by
  have hm : ((.error ⟨f, a⟩, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) ∈ obs A t := by
    rw [ht]
    exact (obs_vis_pending_iff a k _).mpr rfl
  obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := h _ hm
  have hw' := forall₂_nil_one hw
  subst hw'
  cases r' with
  | ok _ => exact hr.elim
  | error c' =>
    obtain ⟨k', hk'⟩ := mem_error_one ho'
    exact ⟨c'.generator, k', hr.1, by rw [hk', hr.2]⟩

/-- **Local extraction: an exit.** If the left tree returns `v`, so does the
right tree. -/
theorem obsLe_exit {A : Ty α} {t t' : RTree α F} {v : CVal α F A}
    (ht : t = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _)) (h : ObsLe le (obs A t) (obs A t')) :
    t' = pure (encodeValue _ A v) := by
  have hm : ((.ok v, 1) : Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F)) ∈ obs A t := by
    rw [ht]
    exact (obs_pure_iff v _).mpr rfl
  obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := h _ hm
  have hw' := forall₂_nil_one hw
  subst hw'
  cases r' with
  | error _ => exact hr.elim
  | ok v' =>
    have e : v = v' := hr
    subst e
    exact mem_ok_one ho'

/-- **A request is never below an exit.** -/
theorem not_obsLe_request_exit {A : Ty α} {t t' : RTree α F} {f : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (ht : t = vis (Event.call f (encodeValue _ _ a)) k)
    (x : _root_.Silmaril.Isotope.Value (RAtom α F)) (ht' : t' = (pure x : Tree (Event F (RAtom α F)) _)) :
    ¬ ObsLe le (obs A t) (obs A t') := fun h => by
  obtain ⟨g, k', -, h'⟩ := obsLe_request ht h
  rw [ht'] at h'
  exact Silmaril.Elgot.ITree.ret_ne_vis _ _ _ h'

/-- **Local extraction: the successors.** Prefix a reply, match the
exchange, cancel it: the successors at every typed reply are ordered. -/
theorem obsLe_succ (hsig : LabelSig (α := α) le) {A : Ty α} {f g : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (hl : le f g = true)
    (h : ObsLe le (obs A (vis (Event.call f (encodeValue _ _ a)) k)) (obs A (vis (Event.call g (encodeValue _ _ a)) k')))
    (y : CVal α F (instrTrg (τ := Ty α) f)) :
    ObsLe le (obs A (k (encodeValue _ _ y))) (obs A (k' (encodeValue _ _ y))) := by
  have hs := hsig f g hl
  intro ⟨r, w⟩ ho
  have hm : (r, FreeMonoid.of ⟨f, a, y⟩ * w) ∈ obs A (vis (Event.call f (encodeValue _ _ a)) k) :=
    (obs_vis_next_iff a k y r w).mpr ho
  obtain ⟨⟨r'', w''⟩, ho'', hr, hw⟩ := h _ hm
  have ea : encodeValue _ _ a = encodeValue _ (instrSrc (τ := Ty α) g) (hs.1 ▸ a) := (encodeValue_castL hs.1 a).symm
  rw [ea] at ho''
  rcases (obs_vis_iff (A := A) (f := g) (hs.1 ▸ a) k' _).mp ho'' with he | ⟨y', r', w', hk', he⟩
  · simp only [Prod.mk.injEq] at he
    rw [he.2] at hw
    simp at hw
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.forall₂_cons] at hw
    obtain ⟨he', hw'⟩ := hw
    have ey : encodeValue _ _ y = encodeValue _ _ y' := he'.2.2
    rw [← ey] at hk'
    exact ⟨(_, w'), hk', hr, hw'⟩

/-- **Local soundness**, the converse step: related labels at the same
operand and ordered successors give ordered observations. -/
theorem obsLe_vis (hsig : LabelSig (α := α) le) {A : Ty α} {f g : F} {a : CVal α F (instrSrc (τ := Ty α) f)}
    {k k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F} (hl : le f g = true)
    (hk : ∀ y : CVal α F (instrTrg (τ := Ty α) f),
      ObsLe le (obs A (k (encodeValue _ _ y))) (obs A (k' (encodeValue _ _ y)))) :
    ObsLe le (obs A (vis (Event.call f (encodeValue _ _ a)) k)) (obs A (vis (Event.call g (encodeValue _ _ a)) k')) := by
  have hs := hsig f g hl
  have ea : encodeValue _ _ a = encodeValue _ (instrSrc (τ := Ty α) g) (hs.1 ▸ a) := (encodeValue_castL hs.1 a).symm
  intro o ho
  rcases (obs_vis_iff (A := A) (f := f) a k o).mp ho with rfl | ⟨y, r, w, hky, rfl⟩
  · refine ⟨(.error ⟨g, hs.1 ▸ a⟩, 1), ?_, ⟨hl, ea⟩, List.Forall₂.nil⟩
    rw [ea]
    exact (obs_vis_pending_iff _ k' _).mpr rfl
  · obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := hk y _ hky
    have ey : encodeValue _ _ y = encodeValue _ (instrTrg (τ := Ty α) g) (hs.2 ▸ y) := (encodeValue_castL hs.2 y).symm
    refine ⟨(r', FreeMonoid.of ⟨g, hs.1 ▸ a, hs.2 ▸ y⟩ * w'), ?_, hr, ?_⟩
    · rw [ea]
      exact (obs_vis_next_iff _ k' _ r' w').mpr (ey ▸ ho')
    · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
      exact List.Forall₂.cons ⟨hl, ea, ey⟩ hw

/-- **Typed simulations are sound** for the observation order. -/
theorem obsLe_of_typedSim (hsig : LabelSig (α := α) le) {A : Ty α} {S : RTree α F → RTree α F → Prop}
    (hS : TypedLowerSim le A S) {t t' : RTree α F} (h : S t t') : ObsLe le (obs A t) (obs A t') := by
  intro o ho
  change TObs A t o at ho
  induction ho generalizing t' with
  | ret v ht =>
    refine ⟨(.ok v, 1), ?_, rfl, List.Forall₂.nil⟩
    rw [hS.1 _ _ v h ht]
    exact (obs_pure_iff v _).mpr rfl
  | pend f a k ht =>
    obtain ⟨g, k', hl, ht', -⟩ := hS.2 _ _ f a k h ht
    have hs := hsig f g hl
    have ea : encodeValue _ _ a = encodeValue _ (instrSrc (τ := Ty α) g) (hs.1 ▸ a) :=
      (encodeValue_castL hs.1 a).symm
    refine ⟨(.error ⟨g, hs.1 ▸ a⟩, 1), ?_, ⟨hl, ea⟩, List.Forall₂.nil⟩
    rw [ht', ea]
    exact (obs_vis_pending_iff _ k' _).mpr rfl
  | step f a k y ht _ ih =>
    obtain ⟨g, k', hl, ht', hsucc⟩ := hS.2 _ _ f a k h ht
    obtain ⟨⟨r', w'⟩, ho', hr, hw⟩ := ih (hsucc y)
    have hs := hsig f g hl
    have ea : encodeValue _ _ a = encodeValue _ (instrSrc (τ := Ty α) g) (hs.1 ▸ a) :=
      (encodeValue_castL hs.1 a).symm
    have ey : encodeValue _ _ y = encodeValue _ (instrTrg (τ := Ty α) g) (hs.2 ▸ y) :=
      (encodeValue_castL hs.2 y).symm
    refine ⟨(r', FreeMonoid.of ⟨g, hs.1 ▸ a, hs.2 ▸ y⟩ * w'), ?_, hr, ?_⟩
    · rw [ht', ea]
      exact (obs_vis_next_iff _ k' _ r' w').mpr (ey ▸ ho')
    · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
      exact List.Forall₂.cons ⟨hl, ea, ey⟩ hw

/-- **The canonical paired machine**: observation-ordered pairs form a
typed simulation. -/
theorem typedSim_obsLe (hsig : LabelSig (α := α) le) (A : Ty α) :
    TypedLowerSim le A fun u u' => ObsLe le (obs A u) (obs A u') := by
  refine ⟨fun t t' v h ht => obsLe_exit ht h, fun t t' f a k h ht => ?_⟩
  obtain ⟨g, k', hl, ht'⟩ := obsLe_request ht h
  refine ⟨g, k', hl, ht', fun y => ?_⟩
  rw [ht, ht'] at h
  exact obsLe_succ hsig hl h y

/-- **The observation order is the largest typed simulation.** -/
theorem obsLe_iff_typedSim (hsig : LabelSig (α := α) le) {A : Ty α} {t t' : RTree α F} :
    ObsLe le (obs A t) (obs A t') ↔ ∃ S, TypedLowerSim le A S ∧ S t t' :=
  ⟨fun h => ⟨_, typedSim_obsLe hsig A, h⟩, fun ⟨_, hS, h⟩ => obsLe_of_typedSim hsig hS h⟩

section Paired

/-- **Successor closure**: every reachable pair of the paired machine started
at an observation-ordered pair is observation-ordered. -/
theorem preach_obsLe (hsig : LabelSig (α := α) le) {A : Ty α} {p q : RTree α F × RTree α F}
    (hp : PReach le p q) (h : ObsLe le (obs A p.1) (obs A p.2)) : ObsLe le (obs A q.1) (obs A q.2) := by
  induction hp with
  | refl => exact h
  | step f g a k k' y hl ht ht' _ ih =>
    simp only at h
    rw [ht, ht'] at h
    exact ih (obsLe_succ hsig hl h y)

/-- **The left projection** of a reachable pair is reachable on the left. -/
theorem preach_left {p q : RTree α F × RTree α F} (hp : PReach le p q) : Reach p.1 q.1 := by
  induction hp with
  | refl => exact .refl _
  | step f g a k k' y _ ht _ _ ih => exact .step f a k y ht ih

/-- **The right projection** of a reachable pair is reachable on the right,
with the operand and the reply carried along the label's type equations. -/
theorem preach_right (hsig : LabelSig (α := α) le) {p q : RTree α F × RTree α F} (hp : PReach le p q) :
    Reach p.2 q.2 := by
  induction hp with
  | refl => exact .refl _
  | step f g a k k' y hl _ ht' _ ih =>
    have hs := hsig f g hl
    refine .step g (hs.1 ▸ a) k' (hs.2 ▸ y) ?_ ?_
    · rw [ht', encodeValue_castL]
    · rw [encodeValue_castL]
      exact ih

/-- **The left projection is onto** the left reachable states: every state
reachable on the left is the left component of a reachable pair. -/
theorem reach_lift (hsig : LabelSig (α := α) le) {A : Ty α} {t u : RTree α F} (hr : Reach t u) :
    ∀ t', ObsLe le (obs A t) (obs A t') → ∃ u', PReach le (t, t') (u, u') := by
  induction hr with
  | refl => exact fun t' _ => ⟨t', .refl _⟩
  | step f a k y ht _ ih =>
    intro t' h
    obtain ⟨g, k', hl, ht'⟩ := obsLe_request ht h
    rw [ht, ht'] at h
    obtain ⟨u', hu⟩ := ih _ (obsLe_succ hsig hl h y)
    exact ⟨u', .step f g a k k' y hl ht ht' hu⟩

/-- **Finiteness**: the paired machine reachable from a pair is finite when
both sides' reachable sets are. -/
theorem preach_finite (hsig : LabelSig (α := α) le) {t t' : RTree α F} (hf : {u | Reach t u}.Finite)
    (hf' : {u | Reach t' u}.Finite) : {q | PReach le (t, t') q}.Finite :=
  Set.Finite.subset (Set.Finite.prod hf hf') fun _ hq => ⟨preach_left hq, preach_right hsig hq⟩

/-- **Paired exits agree**: at a reachable pair, a left exit is a right exit
with the same payload. -/
theorem preach_exit (hsig : LabelSig (α := α) le) {A : Ty α} {t t' u u' : RTree α F}
    (hp : PReach le (t, t') (u, u')) (h : ObsLe le (obs A t) (obs A t')) {v : CVal α F A}
    (hu : u = (pure (encodeValue _ A v) : Tree (Event F (RAtom α F)) _)) : u' = pure (encodeValue _ A v) :=
  obsLe_exit hu (preach_obsLe hsig hp h)

/-- **Paired requests are paired**: at a reachable pair, a left request is a
right request of a label above it, at the same operand. -/
theorem preach_request (hsig : LabelSig (α := α) le) {A : Ty α} {t t' u u' : RTree α F}
    (hp : PReach le (t, t') (u, u')) (h : ObsLe le (obs A t) (obs A t')) {f : F}
    {a : CVal α F (instrSrc (τ := Ty α) f)} {k : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F}
    (hu : u = vis (Event.call f (encodeValue _ _ a)) k) :
    ∃ (g : F) (k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      le f g = true ∧ u' = vis (Event.call g (encodeValue _ _ a)) k' :=
  obsLe_request hu (preach_obsLe hsig hp h)

end Paired

end Silmaril.Isotope.Bridge.NamedFlat
