module

public import Silmaril.Calculi.ForspMetaTree.Tree
public import Silmaril.Calculi.ForspElgot.ITree.Thms
public import Silmaril.Calculi.ForspMeta.Thms
public import Silmaril.Calculi.ForspTyped.Defs
import Silmaril.Proofs.Calculi.ForspMetaTree.Operational
import Silmaril.Proofs.Calculi.ForspMetaTree.Tree

/-! # Unbounded self-interpretation with open primitive requests -/

public section
namespace Silmaril.Calculi.ForspMetaTree
open Forsp Elgot
open ForspITree (Outcome Event denote)
open ForspTyped.Partial (result)
open ForspElgot (denoteConfig eventHandler)

universe u v
variable {S D P W : Type}

@[simp] theorem decode_encode (o : Outcome S D P W) : decode (encode o) = some o :=
  Proofs.decodeEncode o

@[simp] theorem decode_result (o : Outcome S D P W) :
    ForspMeta.decode (result (encode o)) = some (result o) := rfl

variable [DecidableEq S] (g : Rules S W) (c : ListConfig S D P W)

/-- On deterministic replies the forwarding handler is exactly the one
used by `runHost`. This also covers malformed requests. -/
theorem forward_id (h : ListHandler S D P W) :
    forward (m := Id) g h = ForspMeta.handler g h :=
  Proofs.forwardId g h

/-- After one quotation the executable code and bindings are fixed. -/
theorem load_interpreter (h : ListHandler S D P W) :
    Runs ForspMeta.rules (graph (ForspMeta.handler g h)) 1 (start c)
      (.more (.start interpreter ForspMeta.bindings [.data (.result (.more c))] ())) :=
  run_more_iff.mpr rfl

/-! ## Open trees -/

/-- Even before decoding, every return is a normal host return with one
encoded outcome. The forwarding fold preserves all guest requests. -/
theorem hide_eq_map :
    hide g c = Functor.map (f := ITree.Tree (Event S D P W)) encode (denote g c) :=
  Proofs.hidden g c

/-- Equality in the weak tree model, including infinite behavior. -/
theorem internal_eq : internal g c = denote g c :=
  Proofs.equalTrees g c

/-- Any lawful implementation with a portable primitive interface can
be interpreted by quoting the list view of its configuration. -/
theorem internal_view (A : Carriers) [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]
    [DecidableEq A.S] [LawfulEnv A.S A.Value A.E] [LawfulStack A.Value A.K]
    (rules : Rules A.S A.W) (cfg : A.Config) :
    internal rules (cfg.view id) = ForspITree.denoteStored A rules cfg := by
  rw [internal_eq, ForspITree.denoteStored_view]

/-- Self-interpretation preserves and reflects open program equivalence. -/
theorem equiv_iff (d : ListConfig S D P W) :
    internal g c = internal g d ↔ denote g c = denote g d := by rw [internal_eq, internal_eq]

/-- At a quotation boundary, suffix execution composes on successful stores. -/
theorem internal_append {xs : List (Obj S D P)} (hx : ForspTyped.Partial.Boundary g.quote xs)
    (ys : List (Obj S D P)) (st : ListStore S D P W) :
    internal g ⟨.code (.list (xs ++ ys)), st, []⟩ =
      ITree.bind (internal g ⟨.code (.list xs), st, []⟩)
        (ForspElgot.after (fun s => internal g ⟨.code (.list ys), s, []⟩)) := by
  simp only [internal_eq]
  exact ForspElgot.tree_append g hx ys st

variable (spec : PrimSpec S D P W)

/-- All finite guest prefixes, observed up to silent transitions. -/
theorem reaches_iff (t : ForspITree.Tree S D P W) :
    ForspITree.Reaches spec (internal g c) t ↔
      ∃ n r, Runs g spec n c r ∧ ForspITree.residual g r = t := by
  rw [internal_eq, ForspITree.reaches_iff]

theorem returns_iff (o : Outcome S D P W) :
    ForspITree.Returns spec (internal g c) o ↔ ∃ n, Runs g spec n c (result o) := by
  rw [internal_eq, ForspITree.returns_iff]

theorem mayBlock_iff :
    ForspITree.MayBlock spec (internal g c) ↔ ∃ n d, Runs g spec n c (.more d) ∧ Stuck g spec d := by
  rw [internal_eq, ForspITree.mayBlock_iff]

theorem mayDiverge_iff :
    ForspITree.MayDiverge spec (internal g c) ↔ Diverges g spec c := by
  rw [internal_eq, ForspITree.mayDiverge_iff]

/-! ## Finite outcomes on the actual host machine -/

/-- No determinism, totality or finite branching assumption. -/
theorem host_runs_iff (o : HostOutcome S D P W) :
    (∃ i, Runs ForspMeta.rules (ForspMeta.liftPrim g spec) i (start c) (result o)) ↔
      ∃ v, (∃ n, Runs g spec n c (result v)) ∧ o = encode v :=
  Proofs.finite g spec c o

theorem runHost_iff (h : ListHandler S D P W) (o : HostOutcome S D P W) :
    (∃ i, runHost g h i c = result o) ↔
      ∃ v, (∃ n, run g h n c = result v) ∧ o = encode v :=
  Proofs.executable g c h o

/-- Any observer that waits for the guest to finish can be composed
with the host decoder, including an inner interpreter's own observer. -/
theorem observes_iff {Y : Type} (h : ListHandler S D P W) (obs : ListResult S D P W → Option Y)
    (live : ∀ d, obs (.more d) = none) (y : Y) :
    (∃ i, (ForspMeta.decode (runHost g h i c)).bind obs = some y) ↔
      ∃ n, obs (run g h n c) = some y :=
  Proofs.observes g c h obs live y

/-- With a total deterministic handler, infinite guest and raw host
executions coincide. No forwarding fold is needed to observe this. -/
theorem host_diverges_iff (h : ListHandler S D P W) :
    Diverges ForspMeta.rules (graph (ForspMeta.handler g h)) (start c) ↔
      Diverges g (graph h) c :=
  Proofs.diverges g c h

/-- The unbounded interpreter never returns on the self-application loop. -/
theorem omega_diverges :
    Diverges ForspMeta.rules (graph (ForspMeta.handler Reference.rules Reference.handler))
      (start (Reference.start Examples.omega)) :=
  (host_diverges_iff _ _ _).mpr Examples.omega_diverges

/-- On related inputs a simply typed guest has a unique finite host
outcome. The decoded environment and stack represent its typed denotation. -/
theorem typed_adequacy {Γ Δ : ForspTyped.Ctx} {s t : ForspTyped.Shape}
    (p : ForspTyped.Code Γ s Δ t) {b : Reference.Value} {st : Reference.State}
    {x : ForspTyped.Env Γ × s.Meaning} (hb : ForspTyped.Relabel p.erase b)
    (hx : ForspTyped.Related Γ s x st) :
    ∃ out, ForspTyped.Silent st.world out.world ∧ ForspTyped.Related Δ t (p.denote x) out ∧
      ∀ o, (∃ i, runHost Reference.rules Reference.handler i ⟨.code b, st, []⟩ = result o) ↔
        o = encode (.ok out) :=
  Proofs.typed p hb hx

/-! ## Complete Elgot interpretations -/

section
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (h : GuestHandler m S D P W)

/-- The same equality holds for the chosen iteration of every lawful
complete Elgot monad, without an assumption about unique fixed points. -/
theorem denoteConfig_start :
    denoteConfig ForspMeta.rules (forward g h) (start c) = encode <$> denoteConfig g h c :=
  Proofs.execute g h c

/-- Two layers of the same unbounded interpreter compose. -/
theorem denoteConfig_twice :
    denoteConfig ForspMeta.rules (forward ForspMeta.rules (forward g h)) (start (start c)) =
      (fun v => encode (encode v)) <$> denoteConfig g h c := by
  rw [denoteConfig_start, denoteConfig_start, Functor.map_map]

theorem fold_internal :
    ITree.Interpret.fold (eventHandler h) (internal g c) = denoteConfig g h c := by
  rw [internal_eq, ForspElgot.fold_denote]

/-- The value observation pops one stack item, retaining the residual
store and a possible fault in the state-and-exception monad. -/
theorem fold_value (b : Obj S D P) (st : ListStore S D P W) :
    ITree.Interpret.fold (eventHandler h)
      (internal g ⟨.code b, st, []⟩ >>= pure ∘ ForspElgot.valueResult) =
      (ForspElgot.denoteValue g h b).run.run st := by
  rw [internal_eq, ForspElgot.fold_denoteValue]

end

/-- Simulation by a span of state spaces. A joint computation at each
state projects to both loop bodies. Iteration preserves the result map. -/
theorem iter_of_span {m : Type u → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    {A B C D X : Type u} (f : A → m (B ⊕ A)) (k : C → m (D ⊕ C)) (l : X → A) (r : X → C)
    (j : B → D) (span : ∀ x, ∃ z : m (B ⊕ X),
      Sum.map id l <$> z = f (l x) ∧ Sum.map j r <$> z = k (r x)) (x : X) :
    iter k (r x) = j <$> iter f (l x) :=
  Proofs.iterSpan f k l r j span x

end Silmaril.Calculi.ForspMetaTree
