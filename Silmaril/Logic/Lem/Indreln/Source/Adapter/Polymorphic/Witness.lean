module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Witness

/-! # Realizing a fixed witness layout at every type assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
open Core Generation
variable {n m : Nat} {s : Shape n m} {D : TypeModel}

/-- Closed field types have the same values at every assignment. -/
theorem field_eq (h : Fixed s) (δ : TyEnv n) (k : Fin s.count) :
    @Env _ _ D δ (s.ctor k).locals.types = @Env _ _ D Fin.elim0 ((layout s).ctor k).locals.types :=
  Proofs.field_eq h D δ k

variable {fields : Fin s.count → Type} {i : Fin m}

theorem from_to (t : Tree s fields i) : fromLayout (toLayout t) = t := Proofs.from_to t

theorem to_from (t : Tree (layout s) fields i) : toLayout (fromLayout t) = t := Proofs.to_from t

def fixedTree (h : Fixed s) (δ : TyEnv n) (i : Fin m) :
    s.value D δ i ≃ (layout s).value D Fin.elim0 i :=
  let rename : s.value D δ i ≃ Tree (layout s) (fun k => @Env _ _ D δ (s.ctor k).locals.types) i :=
    ⟨toLayout, fromLayout, from_to, to_from⟩
  rename.trans (Equiv.cast (congrArg (fun f => Tree (layout s) f i) (funext (field_eq h δ))))

/-- Propose nullary heads and inhabited trees from a preliminary
link. The final link checks the layout again in its actual scope. -/
def layouts {E w scope rs rules} (b : Linked E w scope rs rules) : Option Layouts :=
  if (witnessNames rs).isEmpty then some []
  else if Fixed (shape b.block) then
    register (layout (shape b.block)) (fun i => (rs.get i).witness.map fun x => nullary scope.path x.val)
  else none

/-- Reuse the existing allocation and its full comparison of constructor
heads, fields and recursive children. Witness-free groups need only the
result carriers, even when a rule binds a value of parameter type. -/
def realizeIn (ls : Layouts) {old} (ok : ls.Realizes old D) (results : Results D) : Realizer D :=
  fun {_ scope rs _} b =>
    if no : ∀ i, ¬HasW rs i then some ⟨results, fun _ i hw => (no i hw).elim⟩
    else if h : Fixed (shape b.block) then
      let pick i := ls.carrierOver scope.path (witnessName rs i) ok i (layout (shape b.block))
      if present : ∀ i, HasW rs i → (pick i).isSome then
        some ⟨results, fun δ i hw =>
          ((fixedTree h δ i).trans ((pick i).get (present i hw) Fin.elim0)).trans
            (Equiv.cast ((nullary_val _ _ Fin.elim0).trans (nullary_val _ _ δ).symm))⟩
      else none
    else none

def realize (ls : Layouts) (base : TypeModel := .unit) : Realizer (ls.types base) :=
  realizeIn ls (ls.uniform_realizes base (types_agree ls base)) (ls.results base)

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
