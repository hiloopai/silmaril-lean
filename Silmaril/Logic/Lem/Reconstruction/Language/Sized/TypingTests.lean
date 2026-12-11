module

import all Silmaril.Logic.Lem.Shallow.Notation
import Silmaril.Logic.Lem.Reconstruction.Language.Jobs
meta import Lean.Util.CollectAxioms

/-! # A vector literal restricts a lemma without an imported family -/

namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.TypingTests
open Core
open scoped Shallow

private def files := lem_files% ["one.lem" => "lemma p : forall f. (f : vector bool ''n -> bool) [|true|]"]
private abbrev g : Store := {}
private def file := files.val[0]'(by decide +kernel)
private def claim? : Surface.DeclNode → Option Surface.Expr
  | .claim .lemma _ ⟨_, "p"⟩ e => some e
  | _ => none
private def e := (claim? (file.decls[0]'(by decide +kernel)).val).get (by lem_rfl)
private abbrev ns := Numeric.Source.initial
private def m := ((Shallow.Sized.matrix ns 10 e).toOption).get (by lem_rfl)

private abbrev params : Numeric.Source.Params := ⟨[], ["n"]⟩
private abbrev predTy : params.Ty := .arr (.vector .bool (.var 0)) .bool
private abbrev Γ (w : Nat) : Ctx 0 1 := Numeric.Source.Meaning.context
  (s := Shallow.Sized.signature params) (fun _ => w) [("f", predTy)]
private abbrev want (w : Nat) : Demand := ⟨[], ["f"], Γ w, .bool, [("n", w)], false⟩
private abbrev V (w : Nat) : Ty 0 := Numeric.Vector.vec .bool w

section
variable {ps ls : List String} {ws : List (String × Nat)} {γ : Ctx ps.length ls.length}
private abbrev J (ws) (γ : Ctx ps.length ls.length) := Judges g ns ps (forms g ns ps ws false) ls γ

private def Shape (ws : List (String × Nat)) (γ : Ctx ps.length ls.length) (a : Ty ps.length) :
    Surface.ExprNode → Prop
  | .app f x => ∃ b, J ws γ f.val (.arr b a) ∧ J ws γ x.val b
  | .typed f _ => J ws γ f.val a
  | .ident p => p.rest = [] → ∀ i, ls.finIdxOf? p.root.val = some i → a = γ i
  | .vector xs => ∃ b, a = Numeric.Vector.vec b xs.length
  | _ => True

-- Both annotation rules preserve the child type. A simple local name
-- cannot denote a global, a dictionary application, a rigid mode or a field path.
private theorem invert {a x} (h : J ws γ x a) : Shape ws γ a x := by
  cases h with
  | app f x => exact ⟨_, f, x⟩
  | typed _ f => exact f
  | var _ eq => intro _ _ heq; rw [Option.some.inj (eq.symm.trans heq)]
  | global _ free _ _ _ => intro _ _ eq; rw [free] at eq; cases eq
  | form op cs =>
    rcases op with pat | ((atom | vec) | recd | bind) | qual
    · cases pat with
      | input _ i _ => cases i <;> trivial
      | function _ _ i _ => cases i <;> trivial
    · cases atom <;> try trivial
      exact cs 0
    · cases vec <;> try trivial
      exact ⟨_, rfl⟩
    · cases recd <;> try trivial
      case split i =>
        cases i with
        | value h => intro rest; rw [rest] at h; cases h
        | field => trivial
    · cases bind <;> trivial
    · cases qual with
      | call _ _ free _ _ | rigid _ free _ => intro _ _ eq; rw [free] at eq; cases eq
  | _ => trivial
end

private def slot : Fin m.params.sizes.length := Fin.cast (show 1 = _ by lem_rfl) 0
private theorem shape (ν) : demandAt m ν = want (ν slot) := by lem_rfl

-- Inspect the parsed matrix without manufacturing replacement spans.
private def annotation : Surface.ExprNode → Option params.Ty
  | .app ⟨_, .typed ⟨_, .ident ⟨⟨_, "f"⟩, []⟩⟩ ty⟩ ⟨_, .vector [⟨_, .lit (.bool true)⟩]⟩ =>
    (Numeric.Source.lowerTypeIn ns params 8 ty).toOption.map Subtype.val
  | _ => none

private theorem parsed : annotation m.body.val = some predTy := by lem_rfl

private theorem exactWidth (w) {src} (read : annotation src = some predTy) :
    (want w).Judges g ns src ↔ w = 1 := by
  unfold annotation at read
  split at read
  next ty _ _ =>
    constructor
    · intro h
      obtain ⟨a, f, x⟩ := invert h
      have fn : Ty.arr a .bool = .arr (V w) .bool := invert (invert f) rfl 0 rfl
      obtain ⟨b, eq⟩ := invert x
      have v : V w = Numeric.Vector.vec b 1 := (Ty.arr.inj fn).1.symm.trans eq
      exact congrFun (eq_of_heq (Ty.named.inj v).2.1) 0
    · intro eq; subst w
      obtain ⟨u, _, eq⟩ := Option.map_eq_some_iff.mp read
      have typed : Patterns.Annotation ns [] [("n", 1)] ty (.arr (V 1) .bool) :=
        .inr ⟨predTy, .inl (eq ▸ u.property), rfl⟩
      refine .app (ps := []) (a := V 1) (.form (.inr (.inl (.inl (.inl (.typed typed))))) ?_)
        (.form (.inr (.inl (.inl (.inr .literal)))) ?_)
      · exact fun _ => .var (i := 0) rfl rfl
      · exact Fin.cases .bool (fun i => i.elim0)
  next => contradiction

private def ranges : List (Numeric.Constraint m.params.sizes.length) := [.eq (.var slot) (.lit 1)]

private theorem satisfies (ν) : Numeric.Satisfies ranges ν ↔ ν slot = 1 :=
  ⟨fun h => h _ List.mem_cons_self, fun h _ hc => by cases List.mem_singleton.mp hc; exact h⟩

theorem typable (ν) : Typable g m ν ↔ ν slot = 1 := by
  rw [Typable, shape]
  exact exactWidth _ parsed

private theorem logical : Surface.ClaimKind.lemma ≠ .assertion := by intro eq; cases eq

private def one : Schema g ns .lemma e :=
  Schema.ofTyping logical m ranges (fun ν h => (satisfies ν).mpr ((typable ν).mp h))
    ⟨fun _ => 1, (satisfies _).mpr rfl⟩

theorem accepted : JobTyped .hol g (.claim ["One", "p"] ns .lemma e) g :=
  .sized one (fun i => (typable i.val).mpr ((satisfies i.val).mp i.property))

theorem noAssertion (u : Store) : ¬ JobTyped .hol g (.claim ["One", "p"] ns .assertion e) u := one.no_assertion

theorem noCalls : ¬ Observed g m ranges := fun h => List.cons_ne_nil _ _ h.empty

theorem tooWide : ¬ (Schema.all (g := g) logical m).Judges := fun h =>
  Nat.zero_ne_one ((typable (fun _ => 0)).mp (h ⟨_, Shallow.Sized.unrestricted _⟩))

run_cmd do
  for n in [``typable, ``accepted, ``noAssertion, ``noCalls, ``tooWide] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.TypingTests
