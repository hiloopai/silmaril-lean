module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Thms
public import Silmaril.Calculi.Forth.Typed.Interpretation.Elgot

/-! Legal-input observations of paths, open traces and handled computations. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory Elgot
open Typed (Shape)

variable {T : Type} {X : Signature T} (m : Model X (sig (T := T))) {i o : Shape T}
  (a b : Arrow .general X i o)

theorem treePaths_eq (T : Type) : treePaths T = paths T :=
  congrArg (Observation.mk (paths T).Result) (funext fun d => funext fun _ => funext fun _ =>
    funext fun p => Set.ext fun ⟨s, e⟩ => and_congr_right fun _ =>
      Institution.Exit.observed_iff d.system (d.system.start p.code s) e)

theorem paths_le (h : m.Sat (paths T) ⟨i, o, .le a b⟩) : m.Sat (operational T) ⟨i, o, .le a b⟩ :=
  fun ⟨s, y⟩ hx => @h (s, .returned y) hx

theorem finite_of_paths {s : Sentence .general X} (h : m.Sat (paths T) s) : m.Sat (operational T) s := by
  rcases s with ⟨_, _, ⟨p, q⟩ | ⟨p, q⟩⟩
  · exact Set.Subset.antisymm (paths_le m p q h.subset) (paths_le m q p h.superset)
  · exact paths_le m p q h

theorem not_blocked (he : Typed.Open.Enabled m.target.typing m.target.policy m.target.system.spec)
    (s : m.target.system.Store) : (s, .blocked) ∉ m.behavior (paths T) a := by
  rintro ⟨hs, _, _, run, stuck⟩
  obtain ⟨f⟩ := (a.map m.names).typed
  exact Typed.Open.prefix_not_stuck m.target.checked m.target.preserves he (Typed.Open.start f hs) run stuck

theorem finite_not_diverged (p : Arrow .finite X i o) (s : m.target.system.Store) :
    (s, .diverged) ∉ m.behavior (paths T).finite p := by
  rintro ⟨_, h⟩
  obtain ⟨f⟩ := (p.map m.names).expands rfl
  exact f.not_mayDiverge (rules := m.target.system.rules) s (Denotation.mayDiverge_iff.mpr h)

/-- An enabled finite program has at least one terminal reply on every legal input. -/
theorem finite_exists (he : Typed.Open.Enabled m.target.typing m.target.policy m.target.system.spec)
    (p : Arrow .finite X i o) (s : m.target.system.Store)
    (hs : Typed.Open.StoreOK m.target.typing m.target.policy i s) :
    ∃ r, (s, r) ∈ m.behavior (operational T).finite p := by
  obtain ⟨f⟩ := (p.map m.names).expands rfl
  obtain ⟨r, hr⟩ := (f.bounded (rules := m.target.system.rules) m.target.preserves s hs).exec he
  exact ⟨r, hs, hr⟩

theorem finite_paths_le (he : Typed.Open.Enabled m.target.typing m.target.policy m.target.system.spec)
    (p q : Arrow .finite X i o) (h : m.Sat (operational T).finite ⟨_, _, .le p q⟩) :
    m.Sat (paths T).finite ⟨_, _, .le p q⟩
  | (s, .returned r), hr => @h (s, r) hr
  | (s, .blocked), hb => (not_blocked m p.include he s hb).elim
  | (s, .diverged), hd => (finite_not_diverged m p s hd).elim

theorem finite_paths_iff (he : Typed.Open.Enabled m.target.typing m.target.policy m.target.system.spec)
    (s : Sentence .finite X) : m.Sat (paths T).finite s ↔ m.Sat (operational T).finite s := by
  refine ⟨fun h => (Model.include_sat _ m s).mp (finite_of_paths m ((Model.include_sat _ m s).mpr h)), ?_⟩
  rcases s with ⟨_, _, ⟨p, q⟩ | ⟨p, q⟩⟩
  · exact fun h => Set.Subset.antisymm (finite_paths_le m he p q h.subset) (finite_paths_le m he q p h.superset)
  · exact finite_paths_le m he p q

universe v
variable {n : Type → Type v} [Monad n] [LawfulMonad n] [Iterate n] [LawfulElgotMonad n]

abbrev Handler (n : Type → Type v) :=
  Effects.HandlerM n m.target.system.sig.Atom m.target.system.sig.Op m.target.system.World

/-- Restrict only the initial reply. The handler need not satisfy the policy. -/
def handled (h : Handler m n) (p : Arrow .general X i o) :
    m.target.ReplyAt i → n m.target.system.Reply :=
  fun x => (Institution.elgotSemantics m.target.system.sig m.target.system.rules h).map
    (Institution.arrow (p.map m.names).code) x.val

noncomputable def treeAt := handled m Denotation.request a

theorem traces_le_iff : m.Sat (traces T) ⟨i, o, .le a b⟩ ↔
    ∀ x, ITree.TraceLE (treeAt m a x) (treeAt m b x) :=
  ⟨fun h x tr ht => (@h (x.val, tr) ⟨x.property, ht⟩).2,
    fun h ⟨x, tr⟩ ⟨hx, ht⟩ => ⟨hx, h ⟨x, hx⟩ tr ht⟩⟩

theorem finite_le_of_traces (h : m.Sat (traces T) ⟨i, o, .le a b⟩) :
    m.Sat (operational T) ⟨i, o, .le a b⟩ :=
  fun ⟨s, _⟩ ⟨hs, ret⟩ => ⟨hs, Denotation.returns_iff.mp (Institution.returns_mono
    ((traces_le_iff m a b).mp h ⟨.ok s, hs⟩) (Denotation.returns_iff.mpr ret))⟩

theorem traces_eq_iff : m.Sat (traces T) ⟨i, o, .eq a b⟩ ↔ treeAt m a = treeAt m b :=
  ⟨fun h => funext fun x => ((traces_le_iff m a b).mp h.subset x).antisymm
      ((traces_le_iff m b a).mp h.superset x),
    fun h => Set.ext fun ⟨x, tr⟩ => and_congr_right fun hx =>
      iff_of_eq (congrArg (ITree.HasTrace · tr) (congrFun h ⟨x, hx⟩))⟩

theorem fold_at (h : Handler m n) (x : m.target.ReplyAt i) :
    ITree.Interpret.fold (Denotation.eventHandler h) (treeAt m a x) = handled m h a x :=
  congrFun (Institution.fold_arrow _ m.target.system.rules h (a.map m.names).code) x.val

open scoped Elgot.Nondet in
/-- Exact possible replies for any handler universe. Matching primitives
suffices when the observation preserves pure, bind and iteration. -/
private theorem observed_ambient (h : Handler m n) (φ : ForspElgot.IterHom n SetM)
    (agree : (fun p st => φ.map (h p st)) = Denotation.relational m.target.system.spec)
    (x : m.target.ReplyAt i) (r : m.target.system.Reply) :
    r ∈ₘ φ.map (handled m h a x) ↔ (x.val, r) ∈ (m.target.ambient.map (a.map m.names).hom).rel := by
  have e := congrFun (Institution.map_arrow _ m.target.system.rules h φ (a.map m.names).code) x.val
  rw [agree] at e
  exact iff_of_eq (congrArg (fun z => r ∈ₘ z) e)

open scoped Elgot.Nondet in
/-- Every observed reply has a typed witness. This includes faulting stores. -/
theorem observed_handled (h : Handler m n) (φ : ForspElgot.IterHom n SetM)
    (agree : (fun p st => φ.map (h p st)) = Denotation.relational m.target.system.spec)
    (x : m.target.ReplyAt i) (r : m.target.system.Reply) :
    r ∈ₘ φ.map (handled m h a x) ↔ ∃ y : m.target.ReplyAt o, y.val = r ∧ (x, y) ∈ (meaning m a).rel :=
  (observed_ambient m a h φ agree x r).trans
    ⟨fun run => ⟨⟨r, m.target.closed _ x r run⟩, rfl, run⟩, fun ⟨_, eq, run⟩ => eq ▸ run⟩

open scoped Elgot.Nondet in
/-- Instantiate the larger handler universe with the open request tree. -/
theorem observed_tree (x : m.target.ReplyAt i) (r : m.target.system.Reply) :
    r ∈ₘ ITree.Interpret.fold (Denotation.eventHandler (Denotation.relational m.target.system.spec))
      (treeAt m a x) ↔ ∃ y : m.target.ReplyAt o, y.val = r ∧ (x, y) ∈ (meaning m a).rel :=
  observed_handled m a Denotation.request (Institution.foldHom _ (Denotation.relational m.target.system.spec))
    (funext fun p => funext fun st => ITree.Interpret.fold_trigger (m := SetM)
      (E := Denotation.Event m.target.system.sig.Atom m.target.system.sig.Op m.target.system.World)
      (Denotation.eventHandler (Denotation.relational m.target.system.spec)) (Denotation.Event.prim p st)) x r

theorem handled_eq (h : Handler m n) (eq : m.Sat (traces T) ⟨i, o, .eq a b⟩) :
    handled m h a = handled m h b := by
  funext x
  rw [← fold_at, ← fold_at, (traces_eq_iff m a b).mp eq]

/-- This universe contains the open request monad, which witnesses the converse. -/
theorem traces_eq_iff_all_handlers :
    m.Sat (traces T) ⟨i, o, .eq a b⟩ ↔ ∀ (n : Type → Type 1) [Monad n] [LawfulMonad n]
      [Iterate n] [LawfulElgotMonad n] (h : Handler m n), handled m h a = handled m h b :=
  ⟨fun eq _ _ _ _ _ h => handled_eq m a b h eq,
    fun eq => (traces_eq_iff m a b).mpr (eq _ Denotation.request)⟩

theorem paths_eq_of_traces (eq : m.Sat (traces T) ⟨i, o, .eq a b⟩) : m.Sat (paths T) ⟨i, o, .eq a b⟩ := by
  rw [← treePaths_eq]
  exact Set.ext fun ⟨s, e⟩ => and_congr_right fun hs => iff_of_eq (congrArg
    (Institution.Exit.observed m.target.system · e) (congrFun ((traces_eq_iff m a b).mp eq) ⟨.ok s, hs⟩))

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
