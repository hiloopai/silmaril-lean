module

public import Silmaril.SSA.MemoryDialects.Ladder.Defs
import Silmaril.SSA.MemoryDialects.History.Thms
import Silmaril.SSA.MemoryDialects.Simulation.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Coherence
import Silmaril.Proofs.SSA.MemoryDialects.Projection

/-! Inclusions on common finite observations. Completion at the first race is
monotone in feasible prefixes and returned endpoints. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects

variable {V O S : Type} {M N : Observations V O} {p : RacePolicy}
  {es pre : List (Event V)} {e f : Event V} {o : O}

private theorem scan (before after : List (Event V)) (safe : ¬ Race p before)
    (bad : Race p (before ++ after)) :
    ∃ pre e tail, before ++ after = pre ++ e :: tail ∧ FirstRace p pre e := by
  induction after generalizing before with
  | nil => simp [safe] at bad
  | cons e tail ih =>
    by_cases here : Race p (before ++ [e])
    · exact ⟨before, e, tail, rfl, safe, here⟩
    · simpa using ih (before ++ [e]) here (by simpa using bad)

theorem firstRace_iff : Race p es ↔ ∃ pre e tail, es = pre ++ e :: tail ∧ FirstRace p pre e := by
  constructor
  · exact scan [] es ((raceFree_iff ..).mp rfl)
  · rintro ⟨pre, e, tail, rfl, _, bad⟩
    simpa using bad.append tail

private theorem ordered_last (es : List (Event V)) (h : ∀ a w seen,
    ordered p a w seen [e] = ordered p a w seen [f]) (a w seen) :
    ordered p a w seen (es ++ [e]) = ordered p a w seen (es ++ [f]) := by
  induction es generalizing seen with
  | nil => exact h a w seen
  | cons x xs ih => cases x <;> simp [ordered, ih]

private theorem read_change (t a : Nat) (v w : V) (es : List (Event V)) :
    raceFree p (es ++ [.cell t a (.read v)]) = raceFree p (es ++ [.cell t a (.read w)]) := by
  have tail (xs : List (Event V)) (b x seen) :
      ordered p b x seen (xs ++ [.cell t a (.read v)]) =
        ordered p b x seen (xs ++ [.cell t a (.read w)]) :=
    ordered_last (p := p) (e := .cell t a (.read v)) (f := .cell t a (.read w)) xs (fun _ _ _ => rfl) b x seen
  induction es with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [raceFree, ih, tail]

private theorem same_first (same : SameRequest e f) (first : FirstRace p pre e) :
    FirstRace p pre f := by
  cases same with
  | exact => exact first
  | read t a v w =>
    refine ⟨first.1, ?_⟩
    by_contra no
    have ok := (raceFree_iff ..).mpr no
    rw [← read_change t a v w] at ok
    exact (raceFree_iff ..).mp ok first.2

theorem triggers_race (hit : M.triggers p es) : Race p es := by
  obtain ⟨before, issued, shown, after, rfl, same, _, first⟩ := hit
  exact firstRace_iff.mpr ⟨_, _, _, rfl, same_first same first⟩

theorem completed_mono (sub : M.Included N) (h : M.completed p es o) : N.completed p es o := by
  rcases h with ok | ⟨pre, issued, shown, tail, eq, same, feasible, first⟩
  · exact .inl (sub.2 es o ok)
  · exact .inr ⟨pre, issued, shown, tail, eq, same, sub.1 _ feasible, first⟩

private theorem split_path {m : Semantics.Operational.Labelled S (Event V) O} {s z : S}
    (run : m.Path s es z) (xs ys : List (Event V)) (eq : es = xs ++ ys) :
    ∃ mid, m.Path s xs mid ∧ m.Path mid ys z := by
  induction run generalizing xs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_, .nil _, .nil _⟩
  | silent step _ ih =>
    obtain ⟨_, head, tail⟩ := ih _ eq
    exact ⟨_, .silent step head, tail⟩
  | visible step run ih =>
    cases xs with
    | nil => simp only [List.nil_append] at eq; subst ys; exact ⟨_, .nil _, .visible step run⟩
    | cons e xs =>
      obtain ⟨rfl, he⟩ := List.cons.inj eq
      obtain ⟨_, head, tail⟩ := ih _ he
      exact ⟨_, .visible step head, tail⟩

private theorem append_path {m : Semantics.Operational.Labelled S (Event V) O} {s z mid : S}
    (run : m.Path s pre mid) (tail : m.Path mid es z) : m.Path s (pre ++ es) z := by
  induction run with
  | nil => exact tail
  | silent step _ ih => exact .silent step (ih tail)
  | visible step _ ih => exact .visible step (ih tail)

theorem promote (closed : ∀ xs ys, M.feasible (xs ++ ys) → M.feasible xs)
    (h : M.completed .writes es o) : M.completed .conflicts es o := by
  rcases h with ok | ⟨pre, issued, shown, rest, rfl, same, reachable, first⟩
  · exact .inl ok
  by_cases earlier : Race .conflicts pre
  · obtain ⟨xs, x, tail, rfl, atX⟩ := firstRace_iff.mp earlier
    exact .inr ⟨xs, x, x, tail ++ shown :: rest, by simp, .exact _,
      closed _ (tail ++ [issued]) (by simpa using reachable), atX⟩
  · exact .inr ⟨pre, issued, shown, rest, rfl, same, reachable, earlier, first.2.writes_subset⟩

variable [DecidableEq V] {s s' : World V}

theorem sc_le_tso (s : World V) : (scObs s).Included (tsoObs s) := by
  constructor
  · rintro es ⟨z, path⟩
    exact ⟨_, embed_path path⟩
  · exact fun es z path => ⟨z.embed, embed_path path, fun _ => rfl, rfl⟩

theorem tso_le_ra (s : World V) : (tsoObs s).Included (raObs s) := by
  constructor
  · rintro es ⟨b, path⟩
    obtain ⟨_, _, run, empty⟩ := drain_path path
    obtain ⟨_, replay, _⟩ := tso_to_ra run empty
    exact ⟨_, replay⟩
  · rintro es _ ⟨_, path, empty, rfl⟩
    exact tso_to_ra path empty

private theorem ra_closed (xs ys : List (Event V)) (h : (raObs s).feasible (xs ++ ys)) :
    (raObs s).feasible xs := by
  obtain ⟨_, path⟩ := h
  obtain ⟨_, pre, _⟩ := split_path path xs ys rfl
  exact ⟨_, pre⟩

/-- A racing load need not have the same reply. Its request is enabled in SC. -/
private theorem match_request {r r' : Silmaril.SSA.MemoryDialects.History.State V}
    (valid : History.Valid r) (rel : History.Endpoint r s) (step : History.Step r e r') :
    ∃ f s', SCStep s f s' ∧ SameRequest e f := by
  cases step with
  | sync ok => exact ⟨_, _, .sync (rel.1 ▸ ok), .exact _⟩
  | @direct s' t a k drains act =>
    cases act with
    | cell live typed effect =>
      have miss := History.direct_miss valid drains typed effect
      obtain ⟨_, see⟩ := rel.2 a
      rw [← History.source_empty see miss] at effect
      exact ⟨_, _, .cell (rel.1 ▸ live) (rel.1 ▸ typed) effect, .exact _⟩
  | @write t x live typed mapped =>
    obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp ((History.mapped valid rel _).trans mapped)
    exact ⟨_, s.put x.addr x.value, .cell (rel.1 ▸ live)
      (by simp [Access.accepts, ← rel.1, typed]) (by simp [Access.effect, ha]), .exact _⟩
  | @read t a v src live typed see =>
    have mapped : (r.base.heap a).isSome := by
      generalize hv : some v = val at see
      cases see with
      | initial => simp [← hv]
      | message mem eq => subst a; exact (valid.typed _ mem).1
    obtain ⟨w, ha⟩ := Option.isSome_iff_exists.mp ((History.mapped valid rel _).trans mapped)
    exact ⟨.cell t a (.read w), s.put a w, .cell (rel.1 ▸ live)
      (by simp [Access.accepts, ← rel.1, typed]) (by simp [Access.effect, ha]), .read ..⟩

omit [DecidableEq V] in
private theorem recombine {g : Event V} (ef : SameRequest e f) (eg : SameRequest e g) :
    SameRequest f g := by
  cases ef with
  | exact => exact eg
  | read => cases eg <;> exact .read ..

private theorem trigger_sc (hit : (raObs s).triggers .conflicts es) :
    (scObs s).triggers .conflicts es := by
  obtain ⟨pre, issued, shown, rest, eq, same, ⟨_, path⟩, first⟩ := hit
  obtain ⟨_, prefixRun, tail⟩ := split_path path pre [issued] rfl
  obtain ⟨mid, prefixSC, rel⟩ := raceFree_ra prefixRun first.1
  cases tail with
  | silent bad => exact False.elim bad
  | visible step _ =>
    obtain ⟨f, last, issue, matchReq⟩ := match_request (History.reachable_valid prefixRun) rel step
    exact ⟨pre, f, shown, rest, eq, recombine matchReq same,
      ⟨last, append_path prefixSC (.visible issue (.nil _))⟩, same_first matchReq first⟩

theorem full_ra_iff : (raObs s).completed .conflicts es s' ↔ fullUB s es s' := by
  constructor
  · rintro (⟨r, path, endpoint⟩ | hit)
    · by_cases bad : Race .conflicts es
      · obtain ⟨pre, e, tail, rfl, first⟩ := firstRace_iff.mp bad
        apply Or.inr
        apply trigger_sc
        exact ⟨pre, e, e, tail, rfl, .exact _, ra_closed _ tail ⟨r, by simpa using path⟩, first⟩
      · obtain ⟨last, run, rel⟩ := raceFree_ra path bad
        exact .inl ((History.Endpoint.unique (History.reachable_valid path) rel endpoint) ▸ run)
    · exact .inr (trigger_sc hit)
  · exact fun h => completed_mono (tso_le_ra s) (completed_mono (sc_le_tso s) h)

theorem full_tso_iff : (tsoObs s).completed .conflicts es s' ↔ fullUB s es s' :=
  ⟨fun h => full_ra_iff.mp (completed_mono (tso_le_ra s) h), completed_mono (sc_le_tso s)⟩

theorem ww_ra_le_full (h : (raObs s).completed .writes es s') : fullUB s es s' :=
  full_ra_iff.mp (promote ra_closed h)

theorem allows_tso_ra {prefixes : List (Event V) → Prop}
    {result : Semantics.Operational.Outcome (Heap V)}
    (h : allows (tso V) p prefixes s.embed es result) :
    allows (ra V) p prefixes (History.initial s) es result := by
  rcases h with ⟨bad, legal, ub⟩ | ⟨legal, b, path, empty, done, out⟩
  · obtain ⟨feasible, race⟩ := checked_ub_iff.mp ub
    exact .inl ⟨bad, legal, checked_ub_iff.mpr ⟨(tso_le_ra s).1 _ feasible, race⟩⟩
  · obtain ⟨r, run, eq, heap⟩ := tso_to_ra path empty
    exact .inr ⟨legal, r, run, eq ▸ done, _, heap, out⟩

variable {prefixes : List (Event V) → Prop} {result : Semantics.Operational.Outcome (Heap V)}

private theorem sc_ub (admits : AdmitsRequests prefixes) {bad : List (Event V)}
    (legal : prefixes bad) (run : (raObs s).feasible bad) (race : Race .conflicts bad) :
    ∃ xs, prefixes xs ∧ checked (sc V) .conflicts s xs .ub := by
  have hit : (raObs s).triggers .conflicts bad := by
    obtain ⟨pre, e, tail, rfl, first⟩ := firstRace_iff.mp race
    exact ⟨pre, e, e, tail, rfl, .exact _, ra_closed _ tail (by simpa using run), first⟩
  obtain ⟨pre, issued, shown, tail, rfl, same, path, first⟩ := trigger_sc hit
  exact ⟨_, admits _ _ _ _ same legal, checked_ub_iff.mpr ⟨path, first.2⟩⟩

theorem allows_ra_full (admits : AdmitsRequests prefixes)
    (h : allows (ra V) p prefixes (History.initial s) es result) :
    allows (sc V) .conflicts prefixes s es result := by
  rcases h with ⟨bad, legal, ub⟩ | ⟨legal, r, path, done, heap, ref, out⟩
  · obtain ⟨feasible, race⟩ := checked_ub_iff.mp ub
    apply Or.inl
    apply sc_ub admits legal feasible
    cases p with
    | writes => exact race.writes_subset
    | conflicts => exact race
  by_cases bad : Race .conflicts es
  · exact .inl (sc_ub admits legal ⟨r, path⟩ bad)
  obtain ⟨last, run, rel⟩ := raceFree_ra path bad
  have eq : last = ⟨heap, r.base.control⟩ :=
    History.Endpoint.unique (History.reachable_valid path) rel ⟨rfl, ref⟩
  subst last
  exact .inr ⟨legal, _, run, done, out⟩

end Silmaril.Proofs.SSA.MemoryDialects
