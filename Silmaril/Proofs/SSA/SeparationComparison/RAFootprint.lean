module

public import Silmaril.SSA.SeparationComparison.RA.Thms
public import Silmaril.SSA.SeparationComparison.Havoc.Thms

/-! Initialization, room and bound names of release/acquire steps.
The case analysis follows Neel Krishnaswami's `ra_wf_step` (*ssa-v2* §9.4).
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine RA MergeRuns

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {a : (raSig A V).Act} {w w' : Store A V} {B : Finset A} {b : (raSig A V).R a}

omit [Infinite A] [Nominal A V] in
private theorem init_put (hz : HasZero w) {x : A} {c : Option (RA.Cell A V)}
    (ok : ∀ H, c = some (.hist H) → H.msg 0 ≠ none) : HasZero (w.put x c) := by
  intro y H e
  by_cases eq : y = x
  · rw [eq, Store.put_val_self] at e
    exact ok _ e
  · rw [Store.put_val_ne _ _ eq] at e
    exact hz _ _ e

omit [Infinite A] [Nominal A V] in
private theorem init_view (hz : HasZero w) {x : A} {U : View A} :
    HasZero (w.put x (some (.view U))) :=
  init_put hz (fun _ e => by cases e)

omit [Infinite A] [Nominal A V] in
private theorem init_add (hz : HasZero w) {x : A} {H : Hist A V} {t : ℕ} {m : Msg A V}
    (ex : w.val x = some (.hist H)) : HasZero (w.put x (some (.hist (H.add t m)))) := by
  apply init_put hz
  intro K ek
  obtain rfl := RA.Cell.hist.inj (Option.some.inj ek)
  by_cases e : 0 = t
  · simp [e]
  rw [Hist.add_msg_ne _ _ e]
  exact hz _ _ ex

omit [Infinite A] in
private theorem room_put {x : A} {c : RA.Cell A V} : room (w.put x (some c)) ⊆ room w := by
  rintro g ⟨v, j⟩
  refine ⟨_, Store.join_iff.mpr ⟨fun y => ?_, rfl⟩⟩
  by_cases e : y = x
  · subst y
    exact .inr (Store.join_none j (by simp))
  simpa [Store.put_val_ne _ _ e] using (Store.join_iff.mp j).1 y

theorem ra_step_footprint (s : (raMachine A V).Step (Tree.op a) w B (Tree.ret b) w') :
    (HasZero w → HasZero w') ∧ (a.kind ≠ RKind.join → room w' ⊆ room w) ∧
      (B = ∅ ↔ a.kind ≠ RKind.fork ∧ a.kind ≠ RKind.alloc) := by
  obtain ⟨O, z, eq, mem, sub, da, dw, _⟩ := step_op_iff.mp s
  obtain ⟨k, arg⟩ := a
  cases k with
  | read =>
    obtain ⟨τ, x⟩ : A × A := arg
    obtain ⟨rfl, _, _, _, _, _, _, ex, ⟨_, _, _, _, rfl, rfl, _, _, rfl, rfl⟩, rfl⟩ :=
      relStep_mem eq mem sub
    exact ⟨fun hz => init_view (init_put hz (fun _ e => hz _ _ (ex.trans e))),
      fun _ => room_put.trans room_put, by simp⟩
  | write =>
    obtain ⟨τ, x, v⟩ : A × A × V := arg
    obtain ⟨rfl, _, _, _, _, _, _, ex, ⟨_, _, _, rfl, rfl, _, _, rfl, rfl⟩, rfl⟩ :=
      relStep_mem eq mem sub
    exact ⟨fun hz => init_view (init_add hz ex), fun _ => room_put.trans room_put, by simp⟩
  | cas =>
    obtain ⟨τ, x, v, u⟩ : A × A × V × V := arg
    obtain ⟨rfl, _, _, _, _, _, _, ex, ⟨_, _, _, _, _, rfl, rfl, _, _, result⟩, rfl⟩ :=
      relStep_mem eq mem sub
    rcases result with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · exact ⟨fun hz => init_view (init_put hz (fun _ e => hz _ _ (ex.trans e))),
        fun _ => room_put.trans room_put, by simp⟩
    · exact ⟨fun hz => init_view (init_add hz ex), fun _ => room_put.trans room_put, by simp⟩
  | join =>
    obtain ⟨τ, σ⟩ : A × A := arg
    obtain ⟨rfl, _, _, _, _, _, _, _, ⟨_, _, rfl, rfl, rfl, rfl⟩, rfl⟩ := relStep_mem eq mem sub
    exact ⟨fun hz => init_view (init_put hz (fun _ e => by cases e)), fun ne => (ne rfl).elim, by simp⟩
  | alloc =>
    obtain ⟨τ, v⟩ : A × V := arg
    obtain ⟨c, _, _, hc, rfl, _, _, rfl⟩ := newStep_mem
      (fun _ _ _ e h f => allocF_fix e h (smul_eq_of_fixes_supp f)) eq mem sub dw
      (da.mono_right (supp_val_subset_alloc τ v))
    cases c with
    | hist _ => cases hc
    | view U =>
      obtain rfl := Option.some.inj hc
      refine ⟨fun hz => init_put hz ?_, fun _ => room_put, by simp⟩
      intro H he
      obtain rfl := RA.Cell.hist.inj (Option.some.inj he)
      simp
  | fork =>
    obtain ⟨c, _, _, hc, rfl, _, _, rfl⟩ := newStep_mem
      (fun _ _ _ e h _ => forkF_fix e h) eq mem sub dw (Finset.disjoint_empty_right _)
    cases c with
    | hist _ => cases hc
    | view _ =>
      obtain rfl := Option.some.inj hc
      exact ⟨fun hz => init_view hz, fun _ => room_put, by simp⟩
  | ch =>
    obtain rfl := Option.some.inj eq
    rcases mem with e | e <;>
      obtain ⟨v, rfl⟩ := res_eq_empty e sub <;> rw [(Prod.mk.inj v).2] <;>
      exact ⟨id, fun _ => subset_rfl, by simp⟩

theorem zero_reaches {X : Type} [Nominal A X] {c d : Tree (raSig A V).R X}
    (hr : (raMachine A V).Reaches c w d w') (hz : HasZero w) : HasZero w' := by
  induction hr with
  | refl => exact hz
  | step st _ ih =>
    obtain ⟨a, κ, O, b, rfl, eq, mem, sub, ⟨_, hs, da⟩, dw, _⟩ := st
    apply ih
    exact (ra_step_footprint (step_op_iff.mpr ⟨_, b, eq, mem, sub,
      da.mono_right (supp_subset (Tree.supports_node_act hs)), dw, rfl⟩)).1 hz

private theorem nonblock (a : (raSig A V).Act) :
    ∀ w O, (raMachine A V).step a w = some O → O.Nonempty := by
  intro z O eq
  exact Set.nonempty_iff_ne_empty.mpr fun e => ra_not_blocked a z (eq.trans (congrArg some e))

theorem ra_exchange (a b : (raSig A V).Act) {h k : Store A V}
    (j : Join h k w) (ha : (raMachine A V).step a h ≠ none) (hb : (raMachine A V).step b k ≠ none)
    {n : Finset A} (sa : supp a ⊆ n) (sb : supp b ⊆ n) (sw : supp w ⊆ n) :
    (raMachine A V).AgreeNom n (two a b Prod.mk) (two b a fun y x => (x, y)) w :=
  agreeNom_commute_local ra_equivariant ra_noInvent Store.w1 (fun _ _ _ => rfl) sa sb sw
    (ra_localAct a) (ra_localAct b) ha hb j (join_emp w) (nonblock a) (nonblock b)

variable {T X : Type} {El : T → Type} [∀ t, Nominal A (El t)] [Nominal A X]
  {t : T} {Q : Fam A (El t) (Store A V)} {u : El t} {n : Finset A} {r p : Store A V}
  {k : (raSig A V).R a → Tree (ghostSig A (raSig A V) El (Store A V)).R X}

private abbrev liftedRA (a : (raSig A V).Act) : (ghostSig A (raSig A V) El (Store A V)).Act :=
  ⟨.inl a.kind, a.arg⟩

private theorem base_step (w : Store A V) :
    ((raMachine A V).withGhostT El).step (liftedRA a) w = (raMachine A V).step a w :=
  only_step_of trivial w

private theorem base_local : ((raMachine A V).withGhostT El).LocalAct (liftedRA a) :=
  only_localAct_of trivial (localAct_base (ra_localAct a))

private theorem base_safe (h : (raMachine A V).step a r ≠ none) :
    ((raMachine A V).withGhostT El).step (liftedRA a) r ≠ none :=
  fun e => h ((base_step r).symm.trans e)

private theorem base_nb :
    ∀ v O, ((raMachine A V).withGhostT El).step (liftedRA a) v = some O → O.Nonempty :=
  fun v _ e => nonblock _ v _ ((base_step v).symm.trans e)

private theorem base_supp : supp (𝔸 := A) (liftedRA (El := El) a) = supp a := by
  rw [ActSig.supp_act, ActSig.supp_act]
  rfl

private theorem base_noRelease (hn : a.kind ≠ RKind.join) :
    NoRelease ((raMachine A V).withGhostT El) (liftedRA a) := by
  intro w B x w' st
  obtain ⟨O, b, eq, mem, sub, da, dw, _⟩ := step_op_iff.mp st
  rw [base_supp] at da
  exact (ra_step_footprint (step_op_iff.mpr
    ⟨_, b, (base_step w).symm.trans eq, mem, sub, da, dw, rfl⟩)).2.1 hn

theorem ra_commute_havoc (hn : a.kind ≠ RKind.join)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hw : supp w ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p w) (hp : p ∈ Q.sat u) (ok : (raMachine A V).step a r ≠ none) :
    ((raMachine A V).withGhostT El).AgreeNom n
      ((exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => (actT a).bind k)
      ((actT a).bind fun x => (exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => k x) w := by
  exact commute_havoc ra_equivariant ra_noInvent Store.w1 base_local (base_noRelease hn) base_nb
    (by rwa [base_supp]) hq hw hk hd j hp (base_safe ok)

theorem ra_havoc_past
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hw : supp w ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p w) (hp : p ∈ Q.sat u) (ok : (raMachine A V).step a r ≠ none) :
    ((raMachine A V).withGhostT El).AgreeNom n
      ((exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => (actT a).bind fun x =>
        (exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => k x)
      ((actT a).bind fun x => (exhaleT _ t Q).bind fun _ => (inhaleT _ t Q).bind fun _ => k x) w := by
  exact havoc_past ra_equivariant ra_noInvent Store.w1 raw_w2 base_local base_nb
    (by rwa [base_supp]) hq hw hk hd j hp (base_safe ok)

end SSA.SeparationComparison.Proofs
