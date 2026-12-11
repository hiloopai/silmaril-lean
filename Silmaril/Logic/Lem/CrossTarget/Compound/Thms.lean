module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Compound

/-! # From matched symbols to open terms, universal closure and target entailment -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Compound
open Core Elaboration

variable {l r : World} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Renaming preserves the whole left runtime, including unmatched symbols. -/
theorem rename_eq (pairs : List (Pair l r)) (types : l.types = r.types) :
    letI := l.types
    (l.runtime.sum (r.runtimeAt types.symm)).reduct (rename pairs) = l.runtime :=
  Proofs.rename_eq pairs types

/-- Every saved expansion preserves the entire body in the designated runtime. -/
theorem expand_value {w : World} {s : Scheme} (b : Body w.frag s) (passes : Nat) (keep : List Key) :
    letI := w.types
    (expand w b passes keep).value w.runtime = b.value w.runtime :=
  Proofs.expand_value b passes keep

/-- Arbitrary result types and arbitrary assignments in the common context. -/
theorem agree (pairs : List (Pair l r)) (types : l.types = r.types)
    (x : Term l.frag Γ a) (y : Term r.frag Γ a) (k : Nat) {keep : List Key}
    (h : (expand l x k keep).map (rename pairs) = (expand r y k keep).map Hom.right) :
    Agree types x y :=
  Proofs.agree pairs types x y k h

theorem aligned (pairs : List (Pair l r)) (types : l.types = r.types)
    (p : Sentence l.frag) (q : Sentence r.frag) (k : Nat) {keep : List Key}
    (h : ((expand l p.body k keep).map (rename pairs)).close = ((expand r q.body k keep).map Hom.right).close) :
    Aligned types p q :=
  Proofs.aligned pairs types p q k h

theorem Aligned.holds_iff {types : l.types = r.types} {p q} (ok : Aligned types p q) :
    p.holds (Development.runtime l) ↔ q.holds (Development.runtime r) :=
  Proofs.holds_iff ok

variable {ss : Sources} {manual : Bool} {b : Linked ss manual} {k : Key}

/-- Both target translations of the actual named obligations have the
same validity under their respective linked contracts. -/
theorem Aligned.targetsOf {h : Spine .hol ss} {i : Spine .isabelle ss} {types : h.world.types = i.world.types}
    {x : Shallow.NamedObligation h.development k} {y : Shallow.NamedObligation i.development k}
    (ok : Aligned types x.claim.sentence y.claim.sentence) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj (Development.adapted h.development)).Entails ∅ (HOL4.FromLem.Family.sentence V x.claim.sentence) ↔
      (Development.isabelle.I.obj (Development.adapted i.development)).Entails ∅ (ToIsabelle.translate y.claim.sentence) :=
  (Development.obligation_target_iff x ((Development.toHOL4 V).ρ.app _) (Development.hol4_expansive V _)).symm.trans
    (ok.holds_iff.trans (Development.obligation_target_iff y (Development.toIsabelle.ρ.app _)
      (Development.isabelle_expansive _)))

theorem Aligned.targets {types : (world b.hol).types = (world b.isa).types}
    {x : Shallow.NamedObligation b.hol.development k} {y : Shallow.NamedObligation b.isa.development k}
    (ok : Aligned types x.claim.sentence y.claim.sentence) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj b.hol.signature).Entails ∅ (HOL4.FromLem.Family.sentence V x.claim.sentence) ↔
      (Development.isabelle.I.obj b.isa.signature).Entails ∅ (ToIsabelle.translate y.claim.sentence) :=
  Aligned.targetsOf (h := .standard b.hol) (i := .standard b.isa) (x := x) (y := y) ok V

/-- Transfer entailment from any indexed family of aligned premises,
even when the two links use different combined policies. -/
theorem Aligned.entailsOf {ι : Type*} {h : Spine .hol ss} {i : Spine .isabelle ss} {types : h.world.types = i.world.types}
    {ps : ι → Sentence h.world.frag} {qs : ι → Sentence i.world.frag} {p q}
    (premises : ∀ j, Aligned types (ps j) (qs j)) (goal : Aligned types p q) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj (Development.adapted h.development)).Entails
      (HOL4.FromLem.Family.sentence V '' Set.range ps) (HOL4.FromLem.Family.sentence V p) ↔
    (Development.isabelle.I.obj (Development.adapted i.development)).Entails
      (ToIsabelle.translate '' Set.range qs) (ToIsabelle.translate q) :=
  Proofs.entailsOf premises goal V

theorem commonContext_iff {F G : Fragment} {x : Sentence F} {y : Sentence G} :
    CommonContext x y ↔ telescope x = telescope y :=
  Proofs.commonContext_iff

/-- Recover both named source occurrences and a common typed
assignment space. Their Boolean results can still differ. -/
theorem MatchBinders.atSource {h : Spine .hol ss} {i : Spine .isabelle ss}
    (m : MatchBinders h.development.obligations i.development.obligations)
    (ok : Spine.SelectionChecks h i manual)
    {k kind ts n e} (src : InSources h.source.inputs k (.claim kind ts n e))
    (hol : selected .hol (claimTargets kind ts)) (isa : selected .isabelle (claimTargets kind ts)) :
    ∃ a : Shallow.NamedObligation h.development (k ++ [n.val]),
    ∃ b : Shallow.NamedObligation i.development (k ++ [n.val]),
      a.claim.source = e ∧ b.claim.source = e ∧ a.claim.kind = kind ∧ b.claim.kind = kind ∧
      sameScope a.claim.scope b.claim.scope ∧ a.claim.body.params = b.claim.body.params ∧
      a.claim.body.locals = b.claim.body.locals ∧ CommonContext a.claim.sentence b.claim.sentence :=
  Proofs.binders_atSource m ok src hol isa

/-- Use the existing checked dependency chain to supply a single named pair. -/
theorem binding {u : World} (ok : AgreesOn u l r) {key s} {x : l.frag.Const s} {y : r.frag.Const s}
    {c : u.frag.Const s} (found : u.lookup key = some ⟨s, c⟩)
    (left : l.lookup key = some ⟨s, x⟩) (right : r.lookup key = some ⟨s, y⟩) :
    HEq (l.runtime s x) (r.runtime s y) :=
  Proofs.binding ok found left right

/-- Agreement of closed bodies identifies the symbols they denote at
every assignment of the common scheme's type parameters. -/
theorem symbols_agree {types : l.types = r.types} {s}
    {x : Body l.frag s} {y : Body r.frag s} {a : l.frag.Const s} {b : r.frag.Const s}
    (left : l.runtime s a = @Term.value _ l.types _ _ l.runtime x)
    (right : r.runtime s b = @Term.value _ r.types _ _ r.runtime y) (ok : Agree types x y) :
    HEq (l.runtime s a) (r.runtime s b) :=
  Proofs.symbols_agree left right ok

/-- Both local comparisons and cross-target agreement of the retranslated
bodies imply agreement of the registered symbols themselves. -/
theorem compared {types : l.types = r.types} {key s} {x : Body l.frag s} {y : Body r.frag s}
    (left : Compared l key x) (right : Compared r key y) (ok : Agree types x y) :
    HEq (l.runtime s left.symbol) (r.runtime s right.symbol) :=
  symbols_agree left.value.2 right.value.2 ok

variable {types : (world b.hol).types = (world b.isa).types}

/-- If both developments use distinct labels, the named comparison
is of this very source occurrence, with its two frozen namespaces. -/
theorem Named.atSource {kind ts path n e} (src : InSources b.hol.source.inputs path (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts))
    (l : (b.hol.development.obligations.map (·.key)).Nodup)
    (r : (b.isa.development.obligations.map (·.key)).Nodup)
    (q : Named b types (path ++ [n.val])) :
    q.hol.claim.source = e ∧ q.isa.claim.source = e ∧ q.hol.claim.kind = kind ∧ q.isa.claim.kind = kind ∧
      sameScope q.hol.claim.scope q.isa.claim.scope :=
  Proofs.atSource src h i l r q

/-- Compare target entailment from any indexed family of actual named
premises. Each premise may use its own expansions and certified pairs. -/
theorem Named.entails {ι : Type*} {keys : ι → Key} (ps : (i : ι) → Named b types (keys i))
    (q : Named b types k) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj b.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' Set.range (fun i => (ps i).hol.claim.sentence))
      (HOL4.FromLem.Family.sentence V q.hol.claim.sentence) ↔
    (Development.isabelle.I.obj b.isa.signature).Entails
      (ToIsabelle.translate '' Set.range (fun i => (ps i).isa.claim.sentence))
      (ToIsabelle.translate q.isa.claim.sentence) :=
  Aligned.entailsOf (h := .standard b.hol) (i := .standard b.isa) (fun j => (ps j).aligned) q.aligned V

end Silmaril.Logic.Lem.CrossTarget.Compound
