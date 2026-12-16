module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.History
import Silmaril.Proofs.SSA.RAMovingFrame.Names

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V] {C : Clock A}
  {x τ : A} {U U' M M' : View A} {H K : Hist A V} {w u w' : Store A V}

variable {B : Finset A}

private def MatchReply {Y : Type} [Nominal A Y]
    (C : Clock A) (w' : Store A V) (B : Finset A) (b : Y)
    (step : Option (Set (Res A (Y × Store A V)))) : Prop :=
  ∃ O u', step = some O ∧ Res.mk B (b, u') ∈ O ∧ B ⊆ supp (b, u') ∧ Tracks C w' u'

private theorem matchRel {Y : Type} [Nominal A Y] {b : Y} {R : Store A V → Y → Store A V → Prop}
    (mem : B = ∅ ∧ R w b w') (f : R w b w' → ∃ u', R u b u' ∧ Tracks C w' u') :
    MatchReply C w' B b (relStep R u) := by
  obtain ⟨rfl, h⟩ := mem
  obtain ⟨u', r, e⟩ := f h
  exact ⟨_, u', relStep_some ⟨b, u', r⟩, ⟨b, u', r, rfl⟩, Finset.empty_subset _, e⟩

private theorem matchNew {s : Finset A} {f : Cell A V → Option (Cell A V)}
    {a b : Cell A V} (e : Tracks C w u) (key : u.val τ = some (.view U'))
    (new : f (.view U') = some b) (fresh : x ∉ supp w) (fs : x ∉ s)
    (ab : Cells C x (some a) (some b)) :
    MatchReply C (w.put x (some a)) {x} x (newStep τ s f u) := by
  refine ⟨_, _, newStep_some key new, ⟨x, fun h => fresh (tracks_support e h), fs, rfl⟩,
    ?_, tracks_put e ab⟩
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

private theorem matchReply (e : Tracks C w u) {a : (raSig A V).Act}
    {O : Set (Res A ((raSig A V).Ret a.kind × Store A V))} {b : (raSig A V).Ret a.kind}
    (hs : (raMachine A V).step a w = some O) (hm : Res.mk B (b, w') ∈ O)
    (sub : B ⊆ supp (b, w')) (da : Disjoint B (supp a)) (dw : Disjoint B (supp w)) :
    MatchReply C w' B b ((raMachine A V).step a u) := by
  obtain ⟨k, arg⟩ := a
  cases k with
  | read =>
    obtain ⟨τ, x⟩ := arg
    exact matchRel (relStep_mem hs hm sub) (read_out e)
  | write =>
    obtain ⟨τ, x, v⟩ := arg
    exact matchRel (relStep_mem hs hm sub) (write_out e)
  | cas =>
    obtain ⟨τ, x, v, v'⟩ := arg
    exact matchRel (relStep_mem hs hm sub) (cas_out e)
  | join =>
    obtain ⟨τ, x⟩ := arg
    exact matchRel (relStep_mem hs hm sub) (join_out e)
  | alloc =>
    obtain ⟨τ, v⟩ := arg
    obtain ⟨c, c', key, eq, rfl, fresh, fs, rfl⟩ := newStep_mem
      (fun _ _ _ h hc fix => allocF_fix h hc (smul_eq_of_fixes_supp fix)) hs hm sub dw
      (da.mono_right (supp_val_subset_alloc τ v))
    cases c with
    | hist => cases eq
    | view U =>
      obtain rfl := Option.some.inj eq
      obtain ⟨U', a', h, _⟩ := tracks_view e key
      have plain := tracks_absent e (Store.val_eq_none fresh)
      have empty : History C b (Hist.empty : Hist A V) Hist.empty :=
        ⟨fun e => (by cases e), fun _ => rfl, fun t _ => by rw [plain, plain], fun e => (by cases e)⟩
      have k := history_add empty (t := 0) rfl v h
      rw [C.zero] at k
      exact matchNew e a' rfl fresh fs (.hist k)
  | fork =>
    obtain ⟨c, c', key, eq, rfl, fresh, fs, rfl⟩ := newStep_mem
      (fun _ _ _ h hc _ => forkF_fix h hc) hs hm sub dw (Finset.disjoint_empty_right _)
    cases c with
    | hist => cases eq
    | view U =>
      obtain rfl := Option.some.inj eq
      obtain ⟨U', a', h, _⟩ := tracks_view e key
      exact matchNew e a' rfl fresh fs (.view (tracks_absent e (Store.val_eq_none fresh)) h)
  | ch =>
    obtain rfl := Option.some.inj hs
    rcases hm with yes | no
    · obtain ⟨eq, rfl⟩ := res_eq_empty yes sub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨_, _, rfl, .inl rfl, Finset.empty_subset _, e⟩
    · obtain ⟨eq, rfl⟩ := res_eq_empty no sub
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨_, _, rfl, .inr rfl, Finset.empty_subset _, e⟩

variable {X : Type} [Nominal A X] {c d : Tree (raSig A V).R X}
  {h k l : WStore A V}

/-- Replay all seven ordinary RA actions with identical replies and private names. -/
theorem tracks_step (e : Tracks C h.val k.val) (st : (raW A V).Step c h B d l) :
    ∃ m, (raW A V).Step c k B d m ∧ Tracks C l.val m.val := by
  obtain ⟨a, κ, O, b, rfl, hs, hm, sub, av, dw, rfl⟩ := Step.of_sub st
  obtain ⟨s, hsupp, dis⟩ := av
  have da := dis.mono_right (supp_subset (Tree.supports_node_act hsupp))
  obtain ⟨O', u', hs', hm', sub', e'⟩ := matchReply e hs hm sub da dw
  have run : (raMachine A V).Step (Tree.node a κ) k.val B (κ b) u' :=
    ⟨a, κ, O', b, rfl, hs', hm', sub', ⟨s, hsupp, dis⟩, dw.mono_right (tracks_support e), rfl⟩
  obtain ⟨m, eq, st'⟩ := run.sub ra_keeps
  exact ⟨m, st', eq.symm ▸ e'⟩

/-- All finite prefixes have matching reached trees. -/
theorem tracks_reaches (e : Tracks C h.val k.val) (run : (raW A V).Reaches c h d l) :
    ∃ m, (raW A V).Reaches c k d m ∧ Tracks C l.val m.val := by
  induction run generalizing k with
  | refl => exact ⟨_, .refl .., e⟩
  | step st _ ih =>
    obtain ⟨_, st', e'⟩ := tracks_step e st
    obtain ⟨_, r, f⟩ := ih e'
    exact ⟨_, .step st' r, f⟩

/-- Transport the concrete representative, including its returned value. -/
theorem tracks_exits {z : X} (e : Tracks C h.val k.val) (run : (raW A V).Exits c h B z l) :
    ∃ m, (raW A V).Exits c k B z m ∧ Tracks C l.val m.val := by
  induction run generalizing k with
  | ret => exact ⟨_, .ret .., e⟩
  | step st _ ih =>
    obtain ⟨_, st', e'⟩ := tracks_step e st
    obtain ⟨_, r, f⟩ := ih e'
    exact ⟨_, .step st' r, f⟩

/-- A fault reachable from the implementation is reachable from the specification. -/
theorem tracks_faults (e : Tracks C h.val k.val) (f : (raW A V).Faults c h) :
    (raW A V).Faults c k := by
  obtain ⟨_, _, a, κ, r, rfl, fault⟩ := f
  obtain ⟨_, r', e'⟩ := tracks_reaches e r
  exact ⟨_, _, a, κ, r', rfl, not_ne_iff.mp (fun hn => (tracks_enabled e' a).mpr hn fault)⟩

/-- The replay has no stuttering steps, so even infinite executions transfer. -/
theorem tracks_diverges (e : Tracks C h.val k.val) (dv : (raW A V).Diverges c h) :
    (raW A V).Diverges c k := by
  obtain ⟨I, init, next⟩ := dv
  refine ⟨fun c k => ∃ h, I c h ∧ Tracks C h.val k.val, ⟨h, init, e⟩, ?_⟩
  rintro c k ⟨h, ih, e⟩
  rcases next c h ih with bot | ⟨B, d, l, st, il⟩
  · exact .inl bot
  obtain ⟨m, st', e'⟩ := tracks_step e st
  exact .inr ⟨B, d, m, st', l, il, e'⟩

end Silmaril.Proofs.SSA.RAMovingFrame
