module

import Silmaril.Logic.Lem.Numeric.Shallow.Matrix
import Silmaril.Logic.Lem.Numeric.Shallow.Canonical

/-! # Closed compilation of the parsed matrix and a boundary on universal truth -/

namespace Silmaril.Logic.Lem.Numeric.Matrix

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) (U : Core.TypeModel)

-- Compile the whole body, including both operations, with the generic
-- substitution. Neither target interprets a nominal matrix or vector.
private theorem readCell : sc.Readable (linked ht).prepared.types U :=
  fun _ _ _ => ⟨trivial, trivial⟩

example (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    Scheme.hol4Code (readCell ht U) v stem (Scheme.eliminate (byRow _)) (@Core.Data.model U) =
      (cell ht).atModel (carriers ht) := by
  rw [Scheme.hol4Code_eq, Scheme.eliminate_eq, byRow_value, value ht]

example :
    Scheme.isabelleCode (readCell ht U) (Scheme.eliminate (byRow _)) (@Core.Data.model U) =
      (cell ht).atModel (carriers ht) := by
  rw [Scheme.isabelleCode_eq, Scheme.eliminate_eq, byRow_value, value ht]

-- Normalizing the whole translated function retains the parsed export.
example {G : Core.Fragment} {N : @Core.Model U G}
    (D : @Pattern.Includes U _ _ N (@Core.Data.model U))
    (L : @Pattern.Includes U _ _ N (@Core.Lists.model U)) :
    Scheme.nativeCode (readCell ht U) (Scheme.eliminateCanonical D.hom L.hom (byRow _)) N =
      (cell ht).atModel (carriers ht) := by
  rw [Scheme.eliminateCanonical_eq, byRow_value, value ht]

end Silmaril.Logic.Lem.Numeric.Matrix

namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (Term Hom)
private abbrev B : Core.Ty 0 := vec .bool 0
private abbrev Γ := ((show Core.Ctx 0 0 from Fin.elim0).push (.arr B .bool)).push B
private abbrev U := Core.TypeModel.unit

-- For every predicate p on empty vectors, p xs implies p [].
private def sentence : Core.Sentence Scheme.initial := Id.run do
  let test : Term Scheme.initial Γ (.arr B .bool) := .var 1
  let cond := (Core.Data.cond (Γ := Γ) .bool).map (Hom.left (G := fragment))
  let nil := (Vector.empty (Γ := Γ) .bool).map (Hom.right (F := Core.Data.fragment))
  return ⟨0, 2, Γ, .app (.app (.app cond (.app test (.var 0))) (.app test nil)) (.bool true)⟩

private theorem empty_true : sentence.holds ⟨types U, Scheme.initialModel U⟩ := by
  intro δ ρ
  let xs : Fin 0 → Bool := ρ (0 : Fin 2)
  let p : (Fin 0 → Bool) → Bool := ρ (1 : Fin 2)
  change (if p xs then p Fin.elim0 else true) = true
  have eq : xs = Fin.elim0 := funext fun i => i.elim0
  rw [eq]; cases p Fin.elim0 <;> rfl

-- At width zero [] encodes as identity. Constant true is a new
-- inhabitant that an unrestricted target predicate can distinguish.
private def lowered := Inline.sentence data.withVectors sentence

example : ¬lowered.holds ⟨U, @Core.Data.model U⟩ := by
  intro h
  let ρ : @Core.Env _ _ U Fin.elim0 lowered.ctx :=
    Fin.cases (fun _ => true) (Fin.cases (fun f => f false) (fun i => i.elim0))
  exact Bool.noConfusion (show false = true from h Fin.elim0 ρ)

-- Use the ordinary Core data and list models. No target symbol is
-- needed for a bit or a vector.
local instance : Core.TypeModel := U
private abbrev N : Core.Model Elaboration.World.initial.frag := Elaboration.World.initial.model
private def D : @Pattern.Includes U _ _ N (@Core.Data.model U) := ⟨Hom.left, rfl⟩
private def L : @Pattern.Includes U _ _ N (@Core.Lists.model U) := ⟨Hom.right, rfl⟩

private def impl : Inline.On Elaboration.World.initial.frag (Lem.ToHOL.refs sentence.body) :=
  fun r _ => (data.withVectors r).map D.hom

private theorem correct (δ : Core.TyEnv 0) : impl.Sound (Scheme.initialModel U) N δ :=
  fun r _ => (Inline.Sound.map (Inline.Sound.withVectors (data_sound U U)) D.hom D.agrees) δ r

private theorem inputs (δ : Core.TyEnv 0) (i : Fin 2) : (relation U U δ (sentence.ctx i)).readable :=
  Fin.cases trivial (Fin.cases ⟨trivial, trivial⟩ (fun j => j.elim0)) i

private def fixed := Inline.canonical D.hom L.hom sentence impl

example (v : HOL4.FromLem.Family.Supply) :
    HOL4.FromLem.Family.family.holds ⟨U, N⟩ (HOL4.FromLem.Family.sentence v fixed) :=
  (Inline.canonical_hol4_iff D L sentence impl inputs correct v).mpr empty_true

example : (ToIsabelle.translate fixed).holds (ToIsabelle.expand ⟨U, N⟩) :=
  (Inline.canonical_isabelle_iff D L sentence impl inputs correct).mpr empty_true

-- The same term handles lists, pairs and vectors of vectors. A
-- width-one noncanonical function ignores the supplied selector.
private abbrev packed : Core.Ty 0 := .list (.prod (vec B 1) bit)

example : letI := U
    let ts := [(fun _ => fun _ => true, false)]
    (((normalize D.hom L.hom packed).value N Fin.elim0 ts).map (fun x => (x.1 id false, x.2))) =
      [(false, false)] := rfl

private abbrev A : Ty 1 1 := .vector (.param 0) (.var 0)
private abbrev I : Scheme 1 1 := ⟨[], .arr (.arr A .bool) (.arr A .bool)⟩

-- Compare p xs with p (xs.[0 .. n]) at every width, also when
-- p distinguishes noncanonical functions in the target.
private def pass (slice : Bool) : I.Body Scheme.initial :=
  let xs : Expr _ [] _ A := .leaf fun _ _ => .var 0
  let ys := xs.slice (.lit 0) (.var 0) (.var 0)
    (fun _ _ => Nat.zero_add _) (fun _ _ => le_rfl)
  .lam (.lam (.app (.leaf (a := .arr A .bool) fun _ _ => .var 1) (if slice then ys else xs)))

private theorem pass_eq : I.denote (Scheme.initialModel U) (pass false) =
    I.denote (Scheme.initialModel U) (pass true) := by
  funext ν ok δ p xs
  exact congrArg p (funext fun i => congrArg xs (Fin.ext (Nat.zero_add _).symm))

private theorem pass_read : I.Readable U U := fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, trivial⟩
private def out (b : Bool) := Scheme.eliminateCanonical D.hom L.hom (pass b)

example (v : HOL4.FromLem.Family.Vocabulary 1) :
    ∀ ν ok, HOL4.FromLem.Family.family.holds ⟨U, N⟩
      (HOL4.FromLem.Basic.comparison v (out false ν ok) (out true ν ok)) :=
  (Scheme.eliminateCanonical_hol4_iff D L pass_read v (pass false) (pass true)).mpr pass_eq

example : ∀ ν ok, ToIsabelle.family.holds ⟨U, N⟩ (ToIsabelle.comparison (out false ν ok) (out true ν ok)) :=
  (Scheme.eliminateCanonical_isabelle_iff D L pass_read (pass false) (pass true)).mpr pass_eq

end Silmaril.Logic.Lem.Numeric.Vector.Church
