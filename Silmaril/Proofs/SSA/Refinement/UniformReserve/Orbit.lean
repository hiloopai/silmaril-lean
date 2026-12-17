module

public import Silmaril.SSA.Refinement.UniformReserve.History.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-!
# A named observer testing whole prefixes at its marks

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Pool.PoolTraces.History

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {E : Env A W F X}

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s : Finset A × Cfg A S W F X × E.Q}

namespace Proofs

variable [MulAction (FinPerm A) E.Q] {D : Finset A} {r : ℕ → Checkpoint S E}

omit [DecidableEq A] [Infinite A] in
private theorem rename_one : Event.rename (E := E) 1 = id := by
  funext e
  simp only [Event.rename, one_smul, id_eq]
  rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl)]

omit [DecidableEq A] [Infinite A] in
private theorem rename_mul (π ρ : FinPerm A) :
    Event.rename (E := E) (π * ρ) = Event.rename π ∘ Event.rename ρ := by
  funext e
  simp only [Event.rename, Function.comp_apply, mul_smul, Finset.map_map]
  rfl

private def Seen (D : Finset A) (r : ℕ → Checkpoint S E) (word : List (Event E)) : Prop :=
  ∃ n, ∃ π : FinPerm A, (∀ a ∈ D, π a = a) ∧ word = (r n).word.map (Event.rename π)

omit [DecidableEq A] [Infinite A] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem seen_self (n : ℕ) : Seen D r (r n).word :=
  ⟨n, 1, fun _ _ => rfl, by rw [rename_one, List.map_id]⟩

-- As in PoolTraces.History, keep only past events. The new acceptance
-- condition tests membership in an orbit, so future names need no support.
private structure Memory (E : Env A W F X) where
  now : E.Q
  word : List (Event E)

private def watch (D : Finset A) (r : ℕ → Checkpoint S E) : Env A W F X where
  Q := Memory E
  part v := E.part v.now
  move v B N l hit v' := ∃ b, E.move v.now B N l b v'.now ∧
    v'.word = v.word ++ [⟨v.now, B, l, b, v'.now⟩] ∧
    (hit = true → b = true ∧ Seen D r v'.word)

private instance : MulAction (FinPerm A) (watch D r).Q where
  smul π v := ⟨π • v.now, v.word.map (Event.rename π)⟩
  one_smul v := by
    change Memory.mk (1 • v.now) (v.word.map (Event.rename 1)) = v
    rw [one_smul, rename_one, List.map_id]
    rfl
  mul_smul π ρ v := by
    change Memory.mk ((π * ρ) • v.now) (v.word.map (Event.rename (π * ρ))) =
      Memory.mk (π • ρ • v.now) ((v.word.map (Event.rename ρ)).map (Event.rename π))
    rw [mul_smul, List.map_map, rename_mul]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem named (hn : E.Named D) : (watch D r).Named D where
  part π hp v := hn.part π hp v.now
  move π hp v B N l hit v' h := by
    obtain ⟨b, hb, hw, hc⟩ := h
    refine ⟨b, hn.move π hp _ _ _ _ _ _ hb, ?_, ?_⟩
    · change v'.word.map (Event.rename π) = _
      rw [hw, List.map_append]
      rfl
    intro hh
    obtain ⟨hb, n, ρ, hr, he⟩ := hc hh
    refine ⟨hb, n, π * ρ, fun a ha => ?_, ?_⟩
    · change π (ρ a) = a
      rw [hr a ha, hp a ha]
    change v'.word.map (Event.rename π) = _
    rw [he, List.map_map, rename_mul]
  known _ _ _ _ _ _ h := hn.known _ _ _ _ _ _ h.choose_spec.1
  fresh _ _ _ _ _ _ h := hn.fresh _ _ _ _ _ _ h.choose_spec.1
  made s v B N l hit v' hd hv h := by
    obtain ⟨b, hb, hw, _⟩ := h
    have hq : Supports (↑s : Set A) v.now := fun π hπ => congrArg Memory.now (hv π hπ)
    obtain ⟨hq', hl⟩ := hn.made _ _ _ _ _ _ _ hd hq hb
    refine ⟨fun π hp => ?_, hl⟩
    have hs : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
    have hB : B ⊆ s ∪ B ∪ l.given := Finset.subset_union_right.trans Finset.subset_union_left
    have old := hv π (fun a ha => hp a (hs ha))
    have past : v.word.map (Event.rename π) = v.word := congrArg Memory.word old
    have now : π • v.now = v.now := congrArg Memory.now old
    change Memory.mk (π • v'.now) (v'.word.map (Event.rename π)) = Memory.mk v'.now v'.word
    rw [hw, List.map_append, past, List.map_singleton]
    simp only [Event.rename, now, FinPerm.map_eq_of_fixes (fun a ha => hp a (hB ha)), hl π hp, hq' π hp]

private abbrev State (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

private def attach (s : State S E) (w : List (Event E)) : State S (watch D r) :=
  (s.1, s.2.1, ⟨s.2.2, w⟩)

private def extract (u : State S (watch D r)) : Checkpoint S E :=
  ⟨(u.1, u.2.1, u.2.2.now), u.2.2.word⟩

section

omit [∀ k, Nominal A (S.Arg k)]

private theorem attach_step {t : State S E} (w : List (Event E)) (h : (sys M sem E).step s t) :
    (sys M sem (watch D r)).step (attach s w) (attach t w) := by
  cases h with
  | mk hf hs hd => exact .mk hf hs hd

private theorem attach_reach {t : State S E} {w : List (Event E)} (v : List (Event E))
    (h : Along M sem E w s t) :
    (sys M sem (watch D r)).Reach (attach s v) (attach t (v ++ w)) := by
  induction h with
  | refl => rw [List.append_nil]; exact .refl _
  | step _ hs ih => exact ih.trans (.step (attach_step _ hs))
  | move e _ hm ih =>
    rw [← List.append_assoc]
    cases hm with
    | mk hf he hm hf' hd =>
      refine ih.trans (.move (b := false) (.mk hf ?_ hm hf' hd))
      exact ⟨_, he.1, congrArg (fun e => _ ++ [e]) he.2, Bool.noConfusion⟩

private theorem attach_mark {t : State S E} {e : Event E} (v : List (Event E))
    (h : EMove sem E.part (fun q B N l q' =>
      E.move q B N l true q' ∧ e = ⟨q, B, l, true, q'⟩) s t) (seen : Seen D r (v ++ [e])) :
    (sys M sem (watch D r)).move (attach s v) true (attach t (v ++ [e])) := by
  cases h with
  | mk hf he hm hf' hd =>
    exact .mk hf ⟨true, he.1, congrArg (fun e => v ++ [e]) he.2, fun _ => ⟨rfl, seen⟩⟩ hm hf' hd

private theorem attach_inf (hr : Marked M sem s r) :
    (sys M sem (watch D r)).Inf (attach s []) := by
  refine ⟨fun x => ∃ n, attach (r n).state (r n).word = x, ⟨0, by rw [hr.1]⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨w, y, e, hw, he, eq⟩ := hr.2 n
  refine ⟨_, _, attach_reach _ hw, ?_, n + 1, rfl⟩
  rw [eq]
  exact attach_mark _ he (eq ▸ seen_self (D := D) (r := r) (n + 1))

private theorem extract_reach {u v : State S (watch D r)} (hr : (sys M sem (watch D r)).Reach u v) :
    ∃ w, Along M sem E w (extract u).state (extract v).state ∧
      (extract v).word = (extract u).word ++ w := by
  induction hr with
  | refl => exact ⟨[], .refl _, (List.append_nil _).symm⟩
  | tail _ ht ih =>
    obtain ⟨w, hw, he⟩ := ih
    rcases ht with hs | ⟨b, hm⟩
    · cases hs with
      | mk hf hs hd => exact ⟨w, .step hw (.mk hf hs hd), he⟩
    cases hm with
    | @mk G σ τ q q' B N l z hf h hm hf' hd =>
      obtain ⟨a, ha, ha', _⟩ := h
      let e : Event E := ⟨q.now, B, l, a, q'.now⟩
      refine ⟨_, .move e hw (.mk hf ⟨ha, rfl⟩ hm hf' hd), ?_⟩
      change q.word = _ at he
      change q'.word = _
      rw [ha', he, List.append_assoc]

private theorem extract_segment {u v v' : State S (watch D r)} (hr : (sys M sem (watch D r)).Reach u v)
    (hm : (sys M sem (watch D r)).move v true v') :
    Segment M sem (extract u) (extract v') ∧ Seen D r (extract v').word := by
  obtain ⟨w, hw, he⟩ := extract_reach hr
  cases hm with
  | @mk G σ τ q q' B N l z hf h hm hf' hd =>
    obtain ⟨b, hb, hw', hc⟩ := h
    obtain ⟨rfl, hs⟩ := hc rfl
    refine ⟨⟨w, _, _, hw, .mk hf ⟨hb, rfl⟩ hm hf' hd, ?_⟩, hs⟩
    change q.word = _ at he
    exact hw'.trans (congrArg (· ++ [_]) he)

private theorem extract_inf {s' : State S E} (hr : Marked M sem s r)
    (h : (sys M sem (watch D r)).Inf (attach s' [])) :
    ∃ r', Marked M sem s' r' ∧ Matches D r r' := by
  obtain ⟨v, h₀, hv⟩ := inf_iff_marked.mp h
  let r' := fun n => extract (v n).state
  have step (n) : Segment M sem (r' n) (r' (n + 1)) ∧ Seen D r (r' (n + 1)).word := by
    obtain ⟨w, y, e, hw, he, _⟩ := hv n
    apply extract_segment (reach_iff.mpr ⟨w, hw⟩)
    generalize (v (n + 1)).state = z at he ⊢
    cases he with
    | mk hf ha hm hf' hd => exact .mk hf ha.1 hm hf' hd
  have hr' : Marked M sem s' r' := ⟨by unfold r'; rw [h₀]; rfl, fun n => (step n).1⟩
  have seen (n) : Seen D r (r' n).word := by
    cases n with
    | zero => rw [hr'.1]; simpa only [hr.1] using (seen_self (r := r) (D := D) 0)
    | succ n => exact (step n).2
  choose f hf using seen
  have len (n) : (r' n).word.length = (r (f n)).word.length := by
    obtain ⟨_, _, he⟩ := hf n
    rw [he, List.length_map]
  refine ⟨r', hr', f, ?_, ?_, hf⟩
  · apply hr.longer.injective
    change (r (f 0)).word.length = (r 0).word.length
    rw [← len, hr'.1, hr.1]
  · intro i j hij
    apply hr.longer.lt_iff_lt.mp
    change (r (f i)).word.length < (r (f j)).word.length
    rw [← len, ← len]
    exact hr'.longer hij

end

variable {Sp : Finset A → Set (Part A W F)} {G : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {q : E.Q} {a : A} {T : Tbl A W F} {o : Option F}

omit [∀ k, Nominal A (S.Arg k)] in
private theorem watch_div (w : List (Event E)) :
    (sys M sem (watch D r)).Div (attach s w) ↔ (sys M sem E).Div s := by
  have project : ∀ u v, (sys M sem (watch D r)).step u v →
      (sys M sem E).step (extract u).state (extract v).state := by
    rintro _ _ ⟨hf, hs, hd⟩
    exact .mk hf hs hd
  exact ⟨Sys.div_of (R := fun u v => (extract u).state = v)
    (fun _ _ _ h hs => h ▸ ⟨_, project _ _ hs, rfl⟩) (fun _ _ h hb => h ▸ hb) rfl,
    Sys.div_of (R := fun u v => attach u w = v)
      (fun _ _ _ h hs => h ▸ ⟨_, attach_step w hs, rfl⟩) (fun _ _ h hb => h ▸ hb) rfl⟩

omit [∀ k, Nominal A (S.Arg k)] in
private theorem extract_word {t : State S E} {w : List (Event E)}
    (h : (sys M sem (watch D r)).Reach (attach s []) (attach t w)) : Along M sem E w s t := by
  obtain ⟨v, hv, eq⟩ := extract_reach h
  change w = v at eq
  exact eq.symm ▸ hv

omit [∀ k, Nominal A (S.Arg k)] in
/-- Literal finite histories, including autonomous divergence after the
word, require no inclusion hypothesis about infinitely marked runs. -/
theorem finite_inclusion (h : ShowsFinS M sem Sp G c d p)
    (div : ∀ (E : Env A W F X) [MulAction (FinPerm A) E.Q] (q q' : E.Q),
      Start E D T a p o q → Fits sem (Cfg.one T a c p o) (E.part q) →
      DivAt M sem E D (Cfg.one T a c p o) q q' → DivAt M sem E D (Cfg.one T a d p o) q q')
    (hd : G ⊆ D) (start : Start E D T a p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T a c p o) (E.part q)) :
    FiniteInclusion M sem E D (Cfg.one T a c p o) (Cfg.one T a d p o) q := by
  let r : ℕ → Checkpoint S E := fun _ => ⟨(D, Cfg.one T a c p o, q), []⟩
  have st : Start (watch D r) D T a p o ⟨q, []⟩ :=
    ⟨named start.env, start.id, start.tbl, start.part, start.tok,
      fun π hp => congrArg (fun y => Memory.mk y []) (start.state π hp)⟩
  constructor
  · intro w V σ q' hr he
    obtain ⟨_, U, path⟩ := h.ends _ D _ a T o hd st ok fit σ ⟨q', w⟩ ⟨he, V, attach_reach [] hr⟩
    exact ⟨U, extract_word path⟩
  · intro w V σ q' hr
    obtain ⟨U, τ, path⟩ := h.covers _ D _ a T o hd st ok fit ⟨q', w⟩ ⟨V, σ, attach_reach [] hr⟩
    exact ⟨U, τ, extract_word path⟩
  · intro w V σ q' hr dv
    obtain ⟨U, τ, path, endDiv⟩ := div (watch D r) _ ⟨q', w⟩ st fit ⟨V, σ, attach_reach [] hr, (watch_div w).2 dv⟩
    exact ⟨U, τ, extract_word path, (watch_div w).1 endDiv⟩

omit [∀ k, Nominal A (S.Arg k)] in
/-- Transfer every infinite marked path to one target path. Each target
checkpoint matches the entire past under one renaming. -/
theorem marked_inclusion (h : ShowsLeS M sem Sp G c d p)
    (hd : G ⊆ D) (start : Start E D T a p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T a c p o) (E.part q)) :
    MarkedInclusion M sem E D (Cfg.one T a c p o) (Cfg.one T a d p o) q := by
  intro r hr
  have beginWatch : Start (watch D r) D T a p o ⟨q, []⟩ :=
    ⟨named start.env, start.id, start.tbl, start.part, start.tok,
      fun π hp => congrArg (fun y => Memory.mk y []) (start.state π hp)⟩
  exact extract_inf hr (h.infs (watch D r) D _ a T o hd beginWatch ok fit (attach_inf hr))

omit [∀ k, Nominal A (S.Arg k)] in
/-- A path characterization of the four observation tests, quantified
over exactly the same observer starts. -/
theorem shows_iff_coherent : ShowsLeS M sem Sp G c d p ↔
    ∀ (E : Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A) (q : E.Q)
      (a : A) (T : Tbl A W F) (o : Option F), G ⊆ D → Start E D T a p o q →
      StopOk sem Sp o → Fits sem (Cfg.one T a c p o) (E.part q) →
      Inclusion M sem E D (Cfg.one T a c p o) (Cfg.one T a d p o) q := by
  constructor
  · intro h E _ D q a T o hd start ok fit
    exact ⟨(shows_iff.mp h E D q a T o hd start ok fit).1, marked_inclusion h hd start ok fit⟩
  intro h
  constructor
  · rintro E _ D q a T o hd start ok fit τ z ⟨he, D', hr⟩
    obtain ⟨w, hw⟩ := reach_iff.mp hr
    obtain ⟨D'', hh⟩ := (h E D q a T o hd start ok fit).finite.ends _ _ _ _ hw he
    exact ⟨he, D'', reach_iff.mpr ⟨w, hh⟩⟩
  · rintro E _ D q a T o hd start ok fit z ⟨D', τ, hr⟩
    obtain ⟨w, hw⟩ := reach_iff.mp hr
    obtain ⟨D'', τ', hh⟩ := (h E D q a T o hd start ok fit).finite.covers _ _ _ _ hw
    exact ⟨D'', τ', reach_iff.mpr ⟨w, hh⟩⟩
  · rintro E _ D q a T o hd start ok fit z ⟨D', τ, hr, hv⟩
    obtain ⟨w, hw⟩ := reach_iff.mp hr
    obtain ⟨D'', τ', hh, hh'⟩ := (h E D q a T o hd start ok fit).finite.divAt _ _ _ _ hw hv
    exact ⟨D'', τ', reach_iff.mpr ⟨w, hh⟩, hh'⟩
  · intro E _ D q a T o hd start ok fit hi
    obtain ⟨r, hr⟩ := inf_iff_marked.mp hi
    obtain ⟨r', hr', _⟩ := (h E D q a T o hd start ok fit).marked r hr
    exact inf_iff_marked.mpr ⟨r', hr'⟩

end Proofs

end SSA.Pool.PoolTraces.History
