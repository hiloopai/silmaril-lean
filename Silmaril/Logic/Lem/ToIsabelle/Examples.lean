module

public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.Lem.Core.Notation
public import Silmaril.Logic.Isabelle.Derivation.Thms

@[expose] public section

namespace Silmaril.Logic.Lem.ToIsabelle.Examples

open Core Isabelle
open scoped Silmaril.Logic.Lem.Core

variable {T : Core.TypeModel}

/-! ## Polymorphic definition and a subsequent use -/

abbrev keepScheme : Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) (.param 0))⟩

inductive Sym : Scheme → Type where
  | keep : Sym keepScheme

def base : Fragment := ⟨fun _ => Empty⟩
def extra : Fragment := ⟨Sym⟩

def keep : Term base Fin.elim0 keepScheme.body := .lam (.lam (.var 1))

def defs : Definitions base extra
  | _, .keep => keep

def selected : Term (base.sum extra) (Fin.elim0 : Ctx 0 0) .bool :=
  lem_app% (.global ⟨keepScheme, Sum.inr Sym.keep, fun _ => .bool⟩) [.bool true, .bool false]

example : (fits keep).checked.term = .lam (.app 0 []) (.lam (.app 1 []) (.bvar 1)) := rfl

example : (Declaration.equation defs keepScheme Sym.keep).formula =
    .trueprop (HOLLight.Tm.equal (.arr (.app 0 []) (.arr (.app 1 []) (.app 0 [])))
      (.const (.user 0 [])) (.lam (.app 0 []) (.lam (.app 1 []) (.bvar 1)))) := rfl

example : (fits selected).checked.term =
    .app (.app (.const (.user 0 [])) HOLLight.Tm.truth) HOLLight.Tm.falsity := rfl

theorem keep_defined (N : Table T base) :
    (Declaration.equation defs keepScheme Sym.keep).valid (extend defs N) :=
  ((extension_iff defs N _).mp rfl).2 _ _

theorem selected_value (N : Table T base) :
    value (extend defs N) selected Fin.elim0 = ULift.up true := by
  rw [value_eq, decode_extend]
  rfl

theorem selected_valid (N : Table T base) :
    (translate selected.close).valid (extend defs N) := by
  intro δ
  apply ((fits selected).valid_iff _ δ).mpr
  rw [decode_extend]; exact fun _ => rfl

theorem true_fits : (frame selected).Fits 0 (.bool true : Term (base.sum extra) Fin.elim0 .bool) :=
  ⟨fun i => i.elim0, by simp [Lem.ToHOL.domains], by simp [Frame.links, Lem.ToHOL.refs]⟩

/-- Compare the instantiated application with true, in the same signature. -/
theorem agrees (N : Table T base) (δ : TyEnv 0) :
    Pure.Valid (Isabelle.HOL.expand ((frame selected).model (decodeTable (extend defs N)) δ))
      ((fits selected).equation true_fits) := by
  apply ((fits selected).valid_equation_iff _ δ true_fits).mpr
  rw [decode_extend]; exact fun _ => rfl

/-! ## Proof transfer through Pure universal elimination -/

abbrev predScheme : Scheme := ⟨0, .arr .bool .bool⟩

inductive Predicate : Scheme → Type where
  | p : Predicate predScheme

def preds : Fragment := ⟨Predicate⟩

def pred {d : Nat} {Γ : Ctx 0 d} : Term preds Γ (.arr .bool .bool) :=
  .global ⟨predScheme, Predicate.p, Fin.elim0⟩

def premise : Term preds (fun _ : Fin 1 => Ty.bool (n := 0)) .bool :=
  .app pred (.var 0)

def result : Term preds (Fin.elim0 : Ctx 0 0) .bool :=
  .app pred (.bool true)

theorem result_fits : (frame premise).Fits 0 result := fits result

/-- Instantiate the universally quantified predicate at the HOL term for true. -/
def specialize :
    Derivation.Proof (Isabelle.HOL.axioms.obj (frame premise).sig)
      (Set.range fun _ : Unit => (fits premise).sentence) [] [] result_fits.sentence.val :=
  Derivation.Proof.allE (p := .trueprop (.app (.const (.user 0 [])) (.bvar 0)))
    HOLLight.HasType.truth (.premise (fits premise).sentence ⟨(), rfl⟩)

theorem specialized : (Core.plain.room preds).Entails {premise.close} result.close := by
  have h := entails_of_derives (fun _ : Unit => fits premise) result_fits specialize.derives
  intro M hm; apply h M
  rintro _ ⟨_, rfl⟩; exact hm _ rfl

def constantPred (b : Bool) : Core.Interpretation preds where
  types := TypeModel.unit
  terms := fun _ c => match c with | .p => fun _ _ => b

theorem premise_satisfiable : premise.close.holds (constantPred true) := fun _ _ => rfl

theorem conclusion_refutable : ¬ result.close.holds (constantPred false) :=
  fun h => Bool.false_ne_true (h Fin.elim0 (fun i => i.elim0))

/-! ## Same carrier, different points -/

abbrev pointScheme : Scheme := ⟨1, .param 0⟩

inductive Point : Scheme → Type where
  | get : Point pointScheme

def points : Fragment := ⟨Point⟩

def pointModel : @Model TypeModel.unit points
  | _, .get, δ => (δ 0).point

def point (i : Fin 2) : Term points Fin.elim0 (.param i) :=
  .global ⟨pointScheme, Point.get, fun _ => .param i⟩

def twoBools : TyEnv 2 := fun i => ⟨Bool, i.val == 1⟩

/-- A single polymorphic constant can return different results at two
arguments with the same underlying Boolean carrier. -/
theorem different_points :
    value (encodeTable pointModel) (point 0) twoBools ≠
      value (encodeTable pointModel) (point 1) twoBools := by
  simp only [value_eq, decodeTable_encodeTable]
  exact Bool.false_ne_true

end Silmaril.Logic.Lem.ToIsabelle.Examples
