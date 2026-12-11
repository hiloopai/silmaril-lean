module

public import Silmaril.Calculi.ForspITree.Observe
public import Silmaril.Calculi.ForspTyped.Partial.Thms
public import Mathlib.Logic.Small.Basic
import Silmaril.Proofs.Calculi.ForspITree.Finite
import Silmaril.Proofs.Calculi.ForspITree.Infinite
import Silmaril.Proofs.Calculi.ForspITree.Small
import Silmaril.Proofs.Calculi.ForspITree.Storage

/-! # The unbounded request semantics of Forsp -/

public section
namespace Silmaril.Calculi.ForspITree
open Forsp Elgot
open ForspTyped.Partial (result)

variable {S D P W A : Type}

/-- Even though the library quantifies over reply types, every Forsp
request has the same small response type. This instance enables Elgot folds. -/
instance : Small.{0} (ITree.Tree (Event S D P W) A) := Proofs.smallTree

/-! ## Observation and sequencing -/

variable {spec : PrimSpec S D P W}

@[simp] theorem returns_ret {a b : A} : Returns spec (ITree.ret a) b ↔ a = b :=
  Proofs.returnsRet

theorem returns_vis {p : P} {s : ListStore S D P W} {a : A}
    {k : Reply S D P W → ITree.Tree (Event S D P W) A} :
    Returns spec (ITree.vis (.prim p s) k) a ↔ ∃ r, spec p s r ∧ Returns spec (k r) a :=
  Proofs.returnsVis

@[simp] theorem not_returns_bottom {a : A} : ¬ Returns spec ITree.diverge a :=
  Proofs.noReturnsBottom

/-- Observing Kleisli composition gives relational composition. -/
theorem returns_bind {B : Type} {t : ITree.Tree (Event S D P W) A}
    (f : A → ITree.Tree (Event S D P W) B) (v : B) :
    Returns spec (t >>= f) v ↔ ∃ x, Returns spec t x ∧ Returns spec (f x) v :=
  Proofs.returnsBind f v

/-! ## Operational correspondence -/

variable [DecidableEq S] {g : Rules S W} {c : ListConfig S D P W}
variable {r : ListResult S D P W} {v : Outcome S D P W}

theorem denote_unfold (g : Rules S W) (c : ListConfig S D P W) :
    denote g c = (body g c >>= Sum.elim ITree.ret (denote g)) :=
  Proofs.unfoldTree g c

/-- The empty primitive relation admits precisely the local steps. -/
theorem silent_step (h : Step g (fun _ _ _ => False) c r) : denote g c = residual g r :=
  Proofs.silentStep h

theorem force_prim (p : P) (rest : Obj S D P) (st : ListStore S D P W)
    (frames : List (Obj S D P × Env S D P)) :
    denote g ⟨.force (.prim p) rest, st, frames⟩ =
      ITree.vis (.prim p st) (fun a => residual g (Forsp.resume rest frames a)) :=
  Proofs.forcePrim p rest st frames

theorem body_iff : Returns spec (body g c) (classify r) ↔ Step g spec c r :=
  Proofs.bodyIff g spec c r

theorem blocked_body_iff : Blocked spec (body g c) ↔ Stuck g spec c :=
  Proofs.stuckIff

/-- Finite paths preserve exactly the set of residual trees. The weak
model forgets the number of silent steps. -/
theorem reaches_iff {t : Tree S D P W} :
    Reaches spec (denote g c) t ↔ ∃ n r, Runs g spec n c r ∧ residual g r = t :=
  Proofs.pathIff

/-- All successful and exceptional outcomes, with their entire stores. -/
theorem returns_iff : Returns spec (denote g c) v ↔ ∃ n, Runs g spec n c (result v) :=
  Proofs.returnsIff

theorem mayBlock_iff :
    MayBlock spec (denote g c) ↔ ∃ n d, Runs g spec n c (.more d) ∧ Stuck g spec d :=
  Proofs.blockIff

theorem mayDiverge_iff : MayDiverge spec (denote g c) ↔ Diverges g spec c :=
  Proofs.divergesIff

/-- A silent loop takes no primitive replies, even under the empty relation. -/
theorem bottom_iff : denote g c = ITree.diverge ↔ Diverges g (fun _ _ _ => False) c :=
  Proofs.bottomIff

/-! ## Independence of storage representation -/

section
variable (B : Carriers) [EnvOps B.S B.Value B.E] [StackOps B.Value B.K]
    [DecidableEq B.S] [LawfulEnv B.S B.Value B.E] [LawfulStack B.Value B.K]

/-- With portable requests and replies, the list view preserves the entire tree. -/
theorem denoteStored_view (rules : Rules B.S B.W) (cfg : B.Config) :
    denoteStored B rules cfg = denote rules (cfg.view id) :=
  Proofs.storageView B rules cfg

/-- A list configuration can be loaded into any lawful implementation, including arrays. -/
theorem denoteStored_load (rules : Rules B.S B.W) (cfg : ListConfig B.S B.D B.P B.W) :
    denoteStored B rules cfg.load = denote rules cfg := by
  rw [denoteStored_view, Config.view_load]

end

/-! ## Least fixed point for untyped code -/

theorem code_iff {b : Obj S D P} {st : ListStore S D P W} :
    Returns spec (code g b st) v ↔ ForspTyped.Partial.denote g spec b st v :=
  returns_iff.trans ForspTyped.Partial.adequacy.symm

theorem code_observations (g : Rules S W) (spec : PrimSpec S D P W) (b : Obj S D P) :
    (fun st v => Returns spec (code g b st) v) = ForspTyped.Partial.denote g spec b :=
  funext fun _ => funext fun _ => propext code_iff

/-- At a quotation boundary the suffix sees the prefix's successful
store. A fault short-circuits with its own store. -/
theorem code_append {xs : List (Obj S D P)} (hx : ForspTyped.Partial.Boundary g.quote xs)
    (ys : List (Obj S D P)) :
    (fun st v => Returns spec (code g (.list (xs ++ ys)) st) v) =
      ForspTyped.Partial.seq (fun st v => Returns spec (code g (.list xs) st) v)
        (fun st v => Returns spec (code g (.list ys) st) v) := by
  rw [code_observations, code_observations, code_observations, ForspTyped.Partial.denote_append hx]

end Silmaril.Calculi.ForspITree
