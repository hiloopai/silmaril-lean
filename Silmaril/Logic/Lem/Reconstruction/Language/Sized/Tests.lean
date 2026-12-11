module

import all Silmaril.Logic.Lem.Shallow.Sized.History.Link
import Silmaril.Logic.Lem.Reconstruction.Language.Sized.Thms
import Silmaril.Logic.Lem.Reconstruction.Language.Empty
meta import Lean.Util.CollectAxioms

/-! # The same source predicate at every width, false already at width zero -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Tests
open Core
open scoped Shallow
set_option maxRecDepth 16000

private def files := lem_files% ["bounds.lem" => "lemma p : forall f v. (f : vector bool ''n -> bool) v"]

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

private def size (ν : schema.Index) : Nat := ν.val (Fin.cast (show 1 = _ by lem_rfl) 0)
private abbrev params : Numeric.Source.Params := ⟨[], ["n"]⟩
private abbrev locals : Shallow.Sized.Domains params := [("f", N.arr .bool), ("v", N)]
private abbrev Γ (w : Nat) := Numeric.Source.Meaning.context (s := Shallow.Sized.signature params)
  (fun _ => w) locals
private abbrev want (w : Nat) : Demand := ⟨[], ["f","v"], Γ w, .bool, [("n", w)], false⟩

private theorem shape (ν : schema.Index) : schema.demand ν = want (size ν) := by lem_rfl
private theorem body (ν : schema.Index) : schema.matrix ν = src := by lem_rfl

private def expected (F : Fragment) (w : Nat) : Sentence F :=
  ⟨0, 2, Γ w, .app (a := V w) (.var 0) (.var 1)⟩
private theorem issued (ν : schema.Index) : q.groundAt (b.operations cut) ν.val = expected _ (size ν) := by lem_rfl
private theorem annotation (w : Nat) : Patterns.Annotation q.scope [] [("n",w)] ty (.arr (V w) .bool) := by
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

private def compiled (f : Symbols G W) (ν : schema.Index) :
    Compiled f (schema.demand ν) (schema.matrix ν) (q.groundAt (b.operations cut) ν.val) := by
  rw [shape ν, body ν, issued ν]
  refine ⟨term _, emission f _, rfl, rfl, ?_⟩
  intro D M I hd hl
  exact ⟨hd, hl, ⟨fun _ => rfl, fun _ => trivial⟩, trivial⟩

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

end

run_cmd do
  for n in [``Call.exact_iff, ``Schema.admits, ``Schema.judges_iff, ``Matches.original,
      ``Matches.induced, ``Matches.targets, ``Matches.curried, ``independent, ``refuted] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Tests
