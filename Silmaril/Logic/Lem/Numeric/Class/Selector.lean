module

public import Silmaril.Logic.Lem.Numeric.Class.Defs
public import Silmaril.Logic.Lem.Classes.Dictionary.Thms
public import Silmaril.Logic.Lem.Numeric.Link.Symbols
public import Silmaril.Logic.Lem.Elaboration.World.Thms

/-! # A projection family interpreted on every dictionary at every width -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Classes
open Core (TypeModel TyEnv Val Model Hom Term Ctx)
open Elaboration (World Primitives)
variable {n d : Nat} (ts : Fin d → Core.Ty n) (j : Fin d)
  {a : Core.Ty n} (eq : a = Dictionary.type ts)

def project : Term Core.Data.fragment Fin.elim0 (.arr a (ts j)) :=
  eq.symm ▸ (.lam (Dictionary.project (Hom.id _) (.var 0) j) :
    Term Core.Data.fragment Fin.elim0 (.arr (Dictionary.type ts) (ts j)))

variable {D : TypeModel}

def select (δ : TyEnv n) : @Val n D δ (.arr a (ts j)) :=
  eq.symm ▸ (fun x => Dictionary.get (ts := ts) δ x j)

theorem project_correct (δ : TyEnv n) :
    (project ts j eq).value (@Core.Data.model D) δ = select ts j eq δ := by
  cases eq
  funext x
  exact Dictionary.project_eval Core.Data.model δ (Core.Env.push (fun i => i.elim0) x) (Hom.id _) rfl (.var 0) j

namespace Header
variable (c : Header) (i : c.Index)

def code : Core.Definitions Core.Data.fragment (c.selector i).fragment
  | _, .mk ν _ => project (fun j => (c.type j).erase ν) i (erase_dictionary _ ν)

def meaning : @Model D (c.selector i).fragment
  | _, .mk ν _, δ => select (fun j => (c.type j).erase ν) i (erase_dictionary _ ν) δ

theorem selector_correct : (c.code i).model (@Core.Data.model D) = c.meaning i := by
  funext sc sym δ
  cases sym
  exact project_correct _ _ (erase_dictionary _ _) δ

def batch (w : World) : Primitives w where
  frag := (c.selector i).fragment
  symbolEq := (c.selector i).symbolEq
  families := [(c.key i, ⟨0, 1, c.selector i, Hom.id _⟩)]
  names _ := none
  fresh _ _ h := nomatch h
  unique _ _ _ h := nomatch h
  reference := @meaning w.types c i
  implementation := letI := w.types; (c.code i).model Core.Data.model
  correct := @selector_correct w.types c i
  abstractModel := fun [_] => c.meaning i

end Header
end Silmaril.Logic.Lem.Numeric.Class
