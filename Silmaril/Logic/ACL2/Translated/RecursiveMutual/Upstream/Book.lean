module

public import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Thms
public import Silmaril.Logic.ACL2.Recursive.Admitted.Defs
public import Silmaril.Logic.ACL2.Books.Defs
import Silmaril.Logic.ACL2.Recursive.Admitted.Thms
import Silmaril.Logic.ACL2.Books.Thms

@[expose] public section

/-!
SIL-EVENS and SIL-ODDS enter the existing world interface in one checked world-extension step, a
`World.Extension` (not a `Book`/`Event` constructor), and a following toy book uses both names.

- **Admission:** `admitted` is the block lowered from the pinned translated bodies, with the
  certificate accepted for both members (`accepted`). Its world (`mutualWorld`) is the single
  `Block.extendWorld` extension of the initial world: both names are declared together
  (`atomic`), and both defining equations are in it.
- **Model:** the admitted interpretation, with SIL-EVENS and SIL-ODDS interpreted by `evensTotal` and
  `oddsTotal` (`worldModel_interpret`), is a model of `mutualWorld` (`world_models`). There, each
  member's value on a proper list is what guarded execution of its translated body, run once,
  returns (`world_guarded`). That is single-body agreement (`evens_guarded`, `odds_guarded`, via
  `RecursiveGuards.guarded_agrees`), not the activation closure `mutual_activations`. The world has
  no guard table, so guards stay with the translated interpretation.
- **Following book:** `(defun sil-skip (x) (sil-odds (cons nil x)))` and the theorem
  `(equal (sil-skip x) (sil-evens x))`, derived from SIL-SKIP's definition and the block's SIL-ODDS
  equation (`skipEvens_from_equations`: from the expanded world's defining equations alone). The
  development from the initial world is checked and has a model whose reduct is the admitted
  one.
- **Rejected edit, scoped to this adapter and these lowered bodies:** no `AdmittedBlock` has the
  edited block (`stuck_not_admitted`), and neither edited member lowers on its own through the
  shared lowering (`stuck_members_alone`). So these translated edited bodies give no
  `AdmittedBlock` world, partial or complete. The bare `Block.extendWorld` API remains ungated and
  still builds an unadmitted extension from the edited block; hand-written bodies are not covered.

Requirements and limits: the model results need a `CdrSize` for the carrier (here `objectCdrSize`);
the world has no guard table; and translated blocks are lowered over `Signature.empty`. Here the block
enters the initial world; `Upstream/After.lean` moves it past a preceding book with `Block.mapOld`.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream

open Standard Guards Source

/-! One atomic admission. -/

def admitted : Recursive.AdmittedBlock World.initial where
  block := block
  fresh _ := rfl
  argument := measureArgument
  certificate := blockCertificate
  accepted := accepted

def mutualWorld : World := admitted.world

def evensSymbol : mutualWorld.signature.Symbol 1 := block.symbol evensSelf
def oddsSymbol : mutualWorld.signature.Symbol 1 := block.symbol oddsSelf

/-- The initial world declares neither name; the one admitted extension declares both. -/
theorem atomic :
    World.initial.signature.arity evensName = none ∧ World.initial.signature.arity oddsName = none ∧
      mutualWorld.signature.arity evensName = some 1 ∧ mutualWorld.signature.arity oddsName = some 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem equations_mem :
    block.equation evensSelf ∈ mutualWorld.presentation.equations ∧
      block.equation oddsSelf ∈ mutualWorld.presentation.equations :=
  ⟨admitted.equation_mem evensSelf, admitted.equation_mem oddsSelf⟩

theorem initial_models : World.initial.Models oldModel :=
  World.valid_bare _ _ fun _ ⟨_, _, _, body, _⟩ => nomatch body

/-- The admitted interpretation, from #8162's admission evidence. -/
def worldModel : Model mutualWorld.signature := terminates.model

/-- The world model is the intended admitted interpretation: it interprets SIL-EVENS and SIL-ODDS
by #8162's `evensTotal` and `oddsTotal`, and restricts to the initial model. -/
theorem worldModel_interpret (args : Fin 1 → Object) :
    worldModel.interpret evensSymbol args = evensTotal args ∧
      worldModel.interpret oddsSymbol args = oddsTotal args :=
  ⟨rfl, rfl⟩

theorem worldModel_reduct : worldModel.reduct block.inclusion = oldModel := terminates.model_reduct

theorem world_models : mutualWorld.Models worldModel := by
  have models := admitted.models (M := oldModel) objectCdrSize initial_models
  exact models

/-- In the world model, each member's value on a proper list is what guarded execution of its
translated body returns. -/
theorem world_guarded (x : Object) (h : x.trueListp = true) :
    guarded interpretation guards (fun _ => x) evensB =
        some (worldModel.interpret evensSymbol (fun _ => x)) ∧
      guarded interpretation guards (fun _ => x) oddsB =
        some (worldModel.interpret oddsSymbol (fun _ => x)) :=
  ⟨evens_guarded (fun _ => x) h, odds_guarded (fun _ => x) h⟩

/-! A following toy book that uses both admitted names. -/

/-- SIL-ODDS's defining body as a term. -/
theorem odds_term : (block.body oddsSelf).toTerm block =
    .ite (.consp (.var 0)) (.app (block.symbol evensSelf) (fun _ => .cdr (.var 0))) .nil := by
  change Term.ite _ (Term.app _ _) _ = _
  congr 2
  funext i
  rcases i with ⟨_ | n, bound⟩
  · rfl
  · change n + 1 < 1 at bound
    omega

def skipName : Name := ⟨"ACL2", "SIL-SKIP"⟩
def skipEvensName : Name := ⟨"ACL2", "SIL-SKIP-IS-SIL-EVENS"⟩

/-- `(defun sil-skip (x) (sil-odds (cons nil x)))`. -/
def skipBody : Term mutualWorld.signature 1 := .app oddsSymbol (fun _ => .cons .nil (.var 0))

theorem skipFresh : mutualWorld.Fresh skipName := ⟨rfl, rfl⟩

def skipWorld : World := mutualWorld.define skipFresh skipBody

def toSkip : mutualWorld.signature ⟶ skipWorld.signature := Signature.addInclusion skipFresh.1 1

def skipSymbol : skipWorld.signature.Symbol 1 := mutualWorld.signature.addSymbol skipName 1

/-- `(equal (sil-skip x) (sil-evens x))`. -/
def skipEvens : Sentence skipWorld.signature :=
  .eq (.app skipSymbol (fun _ => .var (0 : Fin 1))) (.app (toSkip.symbol evensSymbol) (fun _ => .var 0))

theorem skipEvensProof : skipWorld.Provable skipEvens := by
  have skipDef : skipWorld.Provable (.eq (.app skipSymbol .var)
      (.app (toSkip.symbol oddsSymbol) (fun _ => .cons .nil (.var (0 : Fin 1))))) :=
    .hyp (Or.inl ⟨1, skipSymbol, _, mutualWorld.presentation.define_body_new skipFresh.1 skipBody, rfl⟩)
  have eta : (Term.var : Fin 1 → Term skipWorld.signature 1) = fun _ => .var 0 :=
    funext fun i => congrArg Term.var (Fin.ext (only_x0 i))
  rw [eta] at skipDef
  have oddsEq : skipWorld.Provable ((block.equation oddsSelf).map toSkip) :=
    .hyp (Or.inl (Presentation.equations_map (mutualWorld.presentation.defineHom skipFresh.1 skipBody)
      (admitted.equation_mem oddsSelf)))
  rw [Recursive.Block.equation, odds_term] at oddsEq
  have unfold := Derives.subst (fun _ => (Term.cons .nil (.var 0) : Term skipWorld.signature 1)) oddsEq
  let body : Term skipWorld.signature 2 :=
    .ite (.var 0) (.app (toSkip.symbol evensSymbol) (fun _ => .var 1)) .nil
  let lhs : Fin 2 → Term skipWorld.signature 1 :=
    Fin.cases (.consp (.cons .nil (.var 0))) fun _ => .cdr (.cons .nil (.var 0))
  let rhs : Fin 2 → Term skipWorld.signature 1 := Fin.cases .truth fun _ => .var 0
  have reduce := Derives.congr (Γ := skipWorld.presentation.equations ∪ skipWorld.theorems) body lhs rhs
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact .conspCons _ _
      · exact .cdrCons _ _)
  exact skipDef.trans (unfold.trans (reduce.trans (.ifTruth _ _)))

/-- The theorem follows from the defining equations of the expanded world alone: SIL-SKIP's and the
block's. No named theorem is assumed. -/
theorem skipEvens_from_equations : Derives skipWorld.presentation.equations skipEvens :=
  ((Book.cons (.defun skipFresh skipBody) (.nil _)).checked
    (admitted.checked (World.checked_bare _))).discharge skipEvensProof

def bookWorld : World := skipWorld.addTheorem skipEvensName ⟨rfl, rfl⟩ skipEvens skipEvensProof

def book : Book mutualWorld bookWorld :=
  .cons (.defun skipFresh skipBody) (.cons (.defthm ⟨rfl, rfl⟩ skipEvens skipEvensProof) (.nil _))

/-- The development from the initial world: the admitted block, then the book. -/
def development : World.initial.Extension bookWorld := admitted.extension.comp book.extension

theorem development_checked : bookWorld.Checked :=
  book.checked (admitted.checked (World.checked_bare _))

/-- The development has a model, extending the admitted interpretation. -/
theorem development_model :
    ∃ N : Model bookWorld.signature, bookWorld.Models N ∧
      N.reduct book.extension.presentation.signature = worldModel := by
  have expand := admitted.book_expand book (M := oldModel) objectCdrSize initial_models
  exact expand

/-! The edited clique gives no admitted world. -/

def stuckBlock : Recursive.Block World.initial.signature where
  members := stuckMembers
  fresh _ := rfl
  body f := stuckArity f ▸ (if f.val = evensStuckName then evensStuckLowered else oddsStuckLowered)

/-- No `AdmittedBlock` is the edited clique: its certificate would have to accept SIL-ODDS-STUCK's
lowered body, which no certificate does (`stuck_rejected`). This concerns the adapter's gate only;
the bare `Block.extendWorld` still accepts `stuckBlock`. -/
theorem stuck_not_admitted (a : Recursive.AdmittedBlock World.initial) : a.block ≠ stuckBlock := by
  obtain ⟨blk, fresh, arg, cert, acc⟩ := a
  rintro (rfl : blk = stuckBlock)
  have accepts := acc (k := 1) ⟨oddsStuckName, rfl⟩
  have rejects := (stuck_rejected arg (cert ⟨oddsStuckName, rfl⟩)).2.1
  exact Bool.false_ne_true (rejects.symm.trans accepts)

/-- Neither edited member lowers alone through the shared lowering: each body calls the other, which
is then neither a member nor in `Signature.empty`. So these translated bodies give no one-member
block either. A hand-written one-member block is not ruled out. -/
theorem stuck_members_alone :
    Translated.Recursive.lowerBody (Signature.empty.add evensStuckName 1) evensStuckB = none ∧
      Translated.Recursive.lowerBody (Signature.empty.add oddsStuckName 1) oddsStuckB = none :=
  ⟨rfl, rfl⟩

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
