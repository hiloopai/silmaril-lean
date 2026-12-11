module

import all Silmaril.Logic.Lem.Shallow.Sized.History.Link
import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed.Targets
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
meta import Lean.Util.CollectAxioms

/-! # An all-width lemma and a fixed assertion in the same checked history -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed
open Elaboration Shallow.Sized

variable {t : Surface.Target} {ss : Sources} (b : History.Linked t ss) (I : Language.Basis b.world.types)
    (seed : Option Publication)

/-- Claim-only files need no nonlocal symbols. Supply the local
traces in the order of the actual scheduler. -/
private def Pieces {reg exp : Registry} {w v : World} {hooks : Hooks w.rules w.types} {fs : List Surface.File}
    (c : History.Chain t reg w hooks fs exp v) (eq : v = b.world) : Prop :=
  match c with
  | .nil .. => True
  | .next p _ file rest =>
    let i := eq ▸ rest.extension
    (Selection.mk t seed).scope reg p.file file.name = fileScope reg w p.file file.name ∧
    (∃ a : Language.Trace t {} file.jobs {}, Visits b I i (Symbols.empty _) (Symbols.empty w)
      file.path a file.code (file.goals.map (History.Goal.map i))) ∧ Pieces rest eq

private theorem assemble {reg exp : Registry} {w : World} {hooks : Hooks w.rules w.types} {fs : List Surface.File}
    (c : History.Chain t reg w hooks fs exp b.world) (h : Pieces b I seed c rfl) :
    ∃ tree, Files b I seed (Symbols.empty _) (Symbols.empty w) c tree := by
  cases c with
  | nil => exact ⟨_, .nil⟩
  | next p picked file rest =>
    unfold Pieces at h
    obtain ⟨scope, ⟨a, visited⟩, more⟩ := h
    obtain ⟨tree, valid⟩ := assemble rest more
    have layout : Layout t ((Selection.mk t seed).scope reg p.file file.name) p.file.decls
        (outline file).finalScope file.jobs := by rw [scope]; exact file.trace.selected.property
    obtain ⟨block⟩ := (Whole.block_iff rfl).mp layout
    let first : FileTree ⟨t, seed⟩ reg {} p.file (outline file) {} :=
      ⟨⟨file.named, file.fresh, file.ready⟩, block, a⟩
    exact ⟨.cons first tree, .next scope visited valid⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Mixed

namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Tests
open Core
open scoped Shallow
set_option maxRecDepth 16000

private def files := lem_files% ["bounds.lem" => "lemma p : forall f v. (f : vector bool ''n -> bool) v assert yes : true"]

noncomputable section
private def b := lem_standard% files .hol with Standard.fullPredicates including_sizes
attribute [local irreducible] b
private def goal := lem_size_goal% b ["Bounds", "p"]

private def unpack {w} : Shallow.Sized.History.Goal w → Option (Σ u, Shallow.Sized.Claim u × Elaboration.Extension u w)
  | .family q i => some ⟨_, q, i⟩
  | .fixed .. | .conditional .. => none

private abbrev entry := (unpack goal).get (by lem_rfl)
private abbrev q := entry.2.1
private abbrev cut := entry.2.2

private abbrev schema := Schema.ofFamily {} q
private abbrev N : Numeric.Ty 0 1 := .vector .bool (.var 0)
private abbrev V (w : Nat) : Ty 0 := Numeric.Vector.vec .bool w
private def span (x y : Nat) : Surface.Span := ⟨⟨"bounds.lem", x, 1, x+1⟩, ⟨"bounds.lem", y, 1, y+1⟩⟩
private def idAt (x y : Nat) (name : String) : Surface.Path := ⟨⟨span x y, name⟩, []⟩
private abbrev X : Surface.Expr := ⟨span 23 24, .ident (idAt 23 24 "f")⟩
private abbrev Y : Surface.Expr := ⟨span 52 53, .ident (idAt 52 53 "v")⟩
private def boolAt (x : Nat) : Surface.Ty := ⟨span x (x+4), .app (idAt x (x+4) "bool") []⟩
private def ty : Surface.Ty :=
  let len := ⟨span 39 42, Surface.TypeNode.length ⟨span 39 42, .var "n"⟩⟩
  let dom := ⟨span 27 42, Surface.TypeNode.app (idAt 27 33 "vector") [boolAt 34, len]⟩
  ⟨span 27 50, .arrow dom (boolAt 46)⟩
private abbrev src := Surface.ExprNode.app ⟨span 22 51, .typed X ty⟩ Y

-- Reconstruct the exact parsed annotation and both locals at each assignment.
private def size (ν : schema.Index) : Nat := ν.val (Fin.cast (show 1 = _ by lem_rfl) 0)
private abbrev params : Numeric.Source.Params := ⟨[], ["n"]⟩
private abbrev locals : Shallow.Sized.Domains params := [("f", N.arr .bool), ("v", N)]
private abbrev Γ (w : Nat) := Numeric.Source.Meaning.context (s := Shallow.Sized.signature params)
  (fun _ => w) locals
private abbrev want (w : Nat) : Demand := ⟨[], ["f", "v"], Γ w, .bool, [("n", w)], false⟩

private theorem shape (ν : schema.Index) : schema.demand ν = want (size ν) := by lem_rfl
private theorem body (ν : schema.Index) : schema.matrix ν = src := by lem_rfl

private def expected (F : Fragment) (w : Nat) : Sentence F :=
  ⟨0, 2, Γ w, .app (a := V w) (.var 0) (.var 1)⟩
private theorem issued (ν : schema.Index) : q.groundAt (b.operations cut) ν.val = expected _ (size ν) := by lem_rfl
private theorem annotation (w : Nat) : Patterns.Annotation q.scope [] [("n", w)] ty (.arr (V w) .bool) := by
  have eq : ((Numeric.Source.lowerTypeIn q.scope params 8 ty).toOption.map Subtype.val) = some (N.arr .bool) := by lem_rfl
  obtain ⟨u, _, eq⟩ := Option.map_eq_some_iff.mp eq
  exact .inr ⟨N.arr .bool, .inl (eq ▸ u.property), rfl⟩

private abbrev W := entry.1
private abbrev G : Store := {}
private abbrev C (w : Nat) (e : Surface.ExprNode) (a : Ty 0) :=
  Expression.Tree G.lookup q.scope [] (Step W ((want w).forms G q.scope)) ["f", "v"] (Γ w) e a

private def decorated (w : Nat) : C w src .bool :=
  .app (ps := []) (a := V w) (.form ⟨.inr (.inl (.inl (.inl (.typed (annotation w))))), fun cs => cs 0⟩
    (fun _ => .var (i := 0) rfl rfl)) (.var (i := 1) rfl rfl)

private def term (w : Nat) : (want w).Term G q.scope src :=
  ⟨(decorated w).mapForms Step.forget, (fun _ => trivial), trivial⟩

private def emission (f : Symbols G W) (w : Nat) : Emission (term w) f := ⟨decorated w, rfl⟩

private structure Compiled (f : Symbols G W) (c : Demand) (e : Surface.ExprNode) (s : Sentence W.frag) where
  term : c.Term G q.scope e
  emit : Emission term f
  boolean : c.type = .bool
  same : ⟨_, _, c.ctx, boolean ▸ emit.code⟩ = s
  primitive (D : TypeModel) (M : @Model D W.frag) (I : Inputs D) :
    M.reduct W.data = Data.model → M.reduct W.lists = Lists.model → emit.Realized I M

private def build (f : Symbols G W) (n : Nat) {c e s}
    (d : c = want n) (b : e = src) (h : s = expected W.frag n) : Compiled f c e s := by
  subst c e s
  refine ⟨term _, emission f _, rfl, rfl, ?_⟩
  intro D M I hd hl
  exact ⟨hd, hl, ⟨fun _ => rfl, fun _ => trivial⟩, trivial⟩

private def compiled (f : Symbols G W) (ν : schema.Index) :
    Compiled f (schema.demand ν) (schema.matrix ν) (q.groundAt (b.operations cut) ν.val) :=
  build f _ (shape ν) (body ν) (issued ν)

private def symbols : Symbols G W := Symbols.empty W

private def terms : schema.Terms := fun ν => (compiled symbols ν).term
private def code : schema.Code terms symbols := fun ν => (compiled symbols ν).emit

private theorem matched : Matches b G schema q.key cut code.ground goal := by
  have shape : goal = .family q cut := by lem_rfl
  rw [shape]
  exact .family q cut _ (fun ν => (compiled symbols ν).same)

private theorem realized (I : Inputs b.world.types) (ν : schema.Index) :
    (code ν).Realized I ((Development.runtime b.world).reduct cut.hom).terms :=
  (compiled symbols ν).primitive _ _ _ (by lem_rfl) (by lem_rfl)

-- The predicate that ignores its empty vector and returns false refutes the lemma.
private theorem counterexample : ¬goal.curried b := by
  have eq : goal.curried b = (∀ (n : Nat) (_ : TyEnv 0) (f : (Fin n → Bool) → Bool) (v : Fin n → Bool),
    f v = true) := by lem_rfl
  exact fun h => Bool.noConfusion (eq.mp h 0 Fin.elim0 (fun _ => false) Fin.elim0)

theorem independent (I : Inputs b.world.types) :
    schema.Judges ∧ ¬schema.Holds terms I ((symbols.after cut).read b.world.runtime) :=
  ⟨schema.judges_iff.mpr ⟨terms⟩, fun h => counterexample ((matched.curried I (realized I)).mpr h)⟩

theorem refuted : ¬goal.Targets b :=
  let I := Inputs.unused b.world.types
  fun h => (independent I).2 ((matched.targets I (realized I)).mp h)

private def positive : List (Numeric.Constraint schema.closure.params.sizes.length) :=
  [.le (.lit 1) (.var (Fin.cast (show 1 = _ by lem_rfl) 0))]

-- Checking only positive widths would discard the counterexample at zero.
-- The domain is populated and all those matrices typecheck, but neither
-- justification allows the restriction.
theorem cannotDropZero :
    (∃ ν, Numeric.Satisfies positive ν) ∧ (∀ ν, Typable G schema.closure ν) ∧
      ¬ (Observed G schema.closure positive ∨ Necessary G schema.closure positive) := by
  have ok : ∀ ν, Typable G schema.closure ν :=
    fun ν => schema.judges_iff.mpr ⟨terms⟩ ⟨ν, Shallow.Sized.unrestricted ν⟩
  refine ⟨⟨fun _ => 1, ?_⟩, ok, ?_⟩
  · intro c h; cases List.mem_singleton.mp h; exact Nat.le_refl _
  · rintro (h | h)
    · exact List.cons_ne_nil _ _ h.empty
    · exact Nat.not_succ_le_zero _ (h _ (ok (fun _ => 0)) _ List.mem_cons_self)

-- Necessity alone would be vacuous on a nowhere-typable matrix.
example {g ns k e} (s : Schema g ns k e) (none : ∀ ν, ¬ Typable g s.closure ν) : ¬ s.Judges :=
  fun ok => (s.exists_typable ok).elim none

example {g ns k e} (s : Schema g ns k e) : s.ranges ≠ [.le (.lit 1) (.lit 0)] := by
  intro eq
  obtain ⟨ν, hv⟩ := s.populated
  exact Nat.not_succ_le_zero _ ((eq ▸ hv) _ List.mem_cons_self)

-- Changing only the keyword cannot turn this schema into a test.
example (u : Store) : ¬ JobTyped .hol G (.claim q.key q.scope .assertion q.source) u := schema.no_assertion

private abbrev yes : Surface.Expr := ⟨span 67 71, .lit (.bool true)⟩
private abbrev fixed := Elaboration.Job.claim ["Bounds", "yes"] q.scope .assertion yes
private abbrev family := Elaboration.Job.claim q.key q.scope q.kind q.source
private abbrev closed : Demand := matrix [] ⟨[], Fin.elim0⟩
private def literal : closed.Term G q.scope yes.val := ⟨.bool, trivial⟩
private def checkYes : Elaboration.Checked W q.scope [] [] Fin.elim0 yes.val .bool := ⟨.bool true, .bool⟩
private def emitYes : Emission literal symbols := ⟨.bool, rfl⟩
private def items : Language.Trace .hol G [family, fixed] G :=
  .cons (.sized schema terms) (.cons (.claim (ds := ⟨[], Fin.elim0⟩) (.written .closed .nil) rfl literal) (.nil _))

private def path : Shallow.Sized.History.Route [family, fixed] [fixed] := .family (schema.indexed _) (.keep rfl .done)
private def ordinary : Elaboration.Code W [fixed] W := .claim (.concrete checkYes) (.done W)
private def suffix : Elaboration.Extension W b.world :=
  (show W = b.world by lem_rfl) ▸ .id W
private def fixedGoals : List (Shallow.Sized.History.Goal b.world) :=
  (Mixed.issued ordinary).map (fun r => .fixed (r.map suffix)) ++ []

theorem actual : b.files.jobs = [family, fixed] ∧ b.files.goals = goal :: fixedGoals := by
  constructor <;> lem_rfl

theorem mixed (I : Language.Basis b.world.types) :
    Mixed.Visits b I suffix symbols symbols path items ordinary b.files.goals := by
  rw [actual.2]
  refine .family code ?_ ?_ (.keep _ (.concrete emitYes trivial rfl ?_) .done)
  · have eq : ordinary.extension.comp suffix = cut := by lem_rfl
    rw [eq]
    exact matched
  · exact fun ν => (compiled symbols ν).primitive _ _ _ (by lem_rfl) (by lem_rfl)
  · exact ⟨by lem_rfl, by lem_rfl, trivial⟩

private abbrev seed := some b.policy.rules.initialTypes
private abbrev S := (Selection.mk .hol seed).scope [] (files.val[0]'(by decide +kernel)) "Bounds"
private theorem pieces (I : Language.Basis b.world.types) : Mixed.Pieces b I seed b.files rfl := by
  have eq : Mixed.Pieces b I seed b.files rfl =
    (S = S ∧ (∃ x : Language.Trace .hol G [family, fixed] G,
      Mixed.Visits b I suffix symbols symbols path x ordinary b.files.goals) ∧ True) := by lem_rfl
  exact eq.mpr ⟨rfl, ⟨items, mixed I⟩, trivial⟩

private def basis : Language.Basis b.world.types :=
  let I := Inputs.unused b.world.types
  {external := {tokens := I.tokens}, ops := I.ops}

private theorem exactFiles : b.parsed.val = files.val := by lem_rfl

-- The false claim imposes no model existence requirement on the source judgment.
theorem realizedDevelopment :
    ∃ d : Language.Development ⟨.hol, seed⟩ [] G b.exports G, d.inputs = files.val ∧
      (∃ A B, d.Models basis A B (Mixed.statements b b.files.goals)) ∧ ¬b.Targets :=
  (Mixed.assemble b basis seed b.files (pieces basis)).elim fun tree h =>
    ⟨Mixed.development b tree, exactFiles, ⟨_, _, h.sound.2.1⟩,
      fun ok => refuted (ok goal (by rw [actual.2]; exact List.mem_cons_self))⟩

private def yesGoal := lem_size_goal% b ["Bounds", "yes"]

theorem observed (v : Destination) :
    Mixed.targetStatements b v = [(["Bounds", "p"], False), (["Bounds", "yes"], True)] := by
  have order : b.files.goals = [goal, yesGoal] := by lem_rfl
  have no : ¬goal.Holds b := fun h => refuted ((goal.targets_iff b).mpr h)
  have ok : yesGoal.Holds b := yesGoal.viaCurried b (P := ∀ _ : TyEnv 0, true = true) (fun _ => rfl) (by lem_rfl)
  simp only [Mixed.targetStatements_eq, order, Mixed.statements, List.map_cons, List.map_nil, no, ok]
  lem_rfl

theorem swapped (I : Language.Basis b.world.types) :
    ¬Mixed.Visits b I suffix symbols symbols path items ordinary (fixedGoals ++ [goal]) := by
  intro h
  have eq := h.sites.trans (mixed I).sites.symm
  rw [actual.2, List.map_cons, matched.site] at eq
  cases (List.cons.inj eq).1

end

namespace Assertions
open Elaboration

private abbrev k := ["M", "head"]
private abbrev ns : Namespace := .mk [] [("head", k)] []
private abbrev profile : Numeric.Class.Qualified :=
  ⟨⟨⟨[], ["n"]⟩, [.le (.lit 1) (.var 0)], .arr (.vector .bool (.var 0)) .bool⟩, []⟩
private abbrev g : Store := {numeric := [.signature k profile]}
private abbrev p : Surface.Path := ⟨⟨default, "head"⟩, []⟩
private abbrev singleton : Surface.Expr := ⟨default, .vector [⟨default, .lit (.bool true)⟩]⟩
private abbrev test : Surface.Expr := ⟨default, .app ⟨default, .ident p⟩ singleton⟩

private theorem one : Numeric.Satisfies profile.plain.scheme.ranges (fun _ => 1) := by
  intro c h; cases List.mem_singleton.mp h; exact Nat.le_refl _

-- Marking this same profile rigid disables plain call observations,
-- even with no dictionary requirements.
example : Plain g k profile.plain.profile := ⟨List.not_mem_nil, rfl, rfl, rfl, profile, rfl, rfl, rfl⟩
example : ¬ Plain {g with rigidModes := [k]} k profile.plain.profile := fun h => h.1 List.mem_cons_self

private def useHead : Qualified.Form g ns [] []
    ⟨[], Fin.elim0, .ident p, .arr (Numeric.Vector.vec .bool 1) .bool⟩ Fin.elim0 :=
  .call (ps := []) (ls := []) (p := p) (.family k profile rfl _ one Fin.elim0)
    (.inl rfl) rfl (.value rfl) (fun i => i.elim0)

-- The written vector selects a concrete instance of a constrained family.
theorem fixedWidth : JobTyped .hol g (.claim ["M", "test"] ns .assertion test) g := by
  refine .claim (ds := ⟨[], Fin.elim0⟩) (.written .closed .nil) rfl ?_
  refine .app (a := Numeric.Vector.vec .bool 1)
    (.form (.inr (.inr useHead)) (fun i => i.elim0)) (.form (.inr (.inl (.inl (.inr .literal)))) ?_)
  exact Fin.cases .bool (fun i => i.elim0)

theorem zero : ¬ Numeric.Satisfies profile.plain.scheme.ranges (fun _ => 0) :=
  fun h => Nat.not_succ_le_zero _ (h _ List.mem_cons_self)

example : ¬ Closure g ns .assertion test [] ⟨["a"], Fin.elim0⟩ test.val :=
  fun h => List.cons_ne_nil _ _ h.assertion.2

end Assertions

run_cmd do
  for n in [``Call.exact_iff, ``Known.observed, ``Observed.admits, ``Schema.admits, ``Schema.judges_iff,
      ``Schema.typable_iff, ``Schema.exists_typable, ``cannotDropZero, ``Mixed.emitted_iff, ``Matches.original,
      ``Matches.induced, ``Matches.targets, ``Matches.curried, ``independent, ``refuted,
      ``Mixed.Visits.sites, ``Mixed.Visits.ready, ``Mixed.Files.sound, ``Mixed.family_iff, ``Mixed.Files.targets,
      ``realizedDevelopment, ``observed, ``swapped, ``JobTyped.assertion, ``Schema.no_assertion,
      ``Assertions.fixedWidth, ``Assertions.zero] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Tests
