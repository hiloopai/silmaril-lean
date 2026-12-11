module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Body
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Symbols

/-! # Simultaneous functions with rigid type and length parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core
open Numeric.Class (Need)
open Numeric.Source (Params)

variable {k : Nat} {qualified : Bool}

/-- An unqualified family has no hidden inputs. -/
abbrev Hidden (qualified : Bool) (α : Type) : Type := if qualified then α else Unit

/-- The arrow and the order of its class constraints belong to the member.
The rigid parameters and their allowed assignments belong to the group. -/
structure Header (k : Nat) (qualified : Bool := true) where
  params : Params
  ranges : List (Numeric.Constraint params.sizes.length)
  name : Fin k → String
  dom : Fin k → params.Ty
  cod : Fin k → params.Ty
  first : (i : Fin k) → Hidden qualified (Need ⟨params, ranges, .arr (dom i) (cod i)⟩)
  rest : (i : Fin k) → Hidden qualified (List (Need ⟨params, ranges, .arr (dom i) (cod i)⟩))

namespace Header

def bare (ps : Params) (ranges : List (Numeric.Constraint ps.sizes.length))
    (name : Fin k → String) (dom cod : Fin k → ps.Ty) : Header k false :=
  ⟨ps, ranges, name, dom, cod, fun _ => (), fun _ => ()⟩

variable (h : Header k qualified) (i : Fin k)

abbrev Index := {ν // Numeric.Satisfies h.ranges ν}
abbrev plain : Numeric.Source.Signature := ⟨h.params, h.ranges, .arr (h.dom i) (h.cod i)⟩
abbrev needs : List (Need (h.plain i)) :=
  match qualified, h with
  | true, h => h.first i :: h.rest i
  | false, _ => []

abbrev spec : Numeric.Class.Qualified := ⟨h.plain i, h.needs i⟩
abbrev Input := Fin (h.spec i).needs.length
def need (d : h.Input i) := (h.spec i).needs.get d

/-- Never infer a predicate from the erased dictionary type or from a
coincidence of two widths at a particular assignment. -/
structure Route (j : Fin k) where
  pick : h.Input j → h.Input i
  nominal : ∀ d, (h.need i (pick d)).key = (h.need j d).key
  layout : ∀ d, (h.need i (pick d)).dict = (h.need j d).dict

def bareRoute (h : Header k false) (i j : Fin k) : h.Route i j :=
  ⟨Fin.elim0, fun d => d.elim0, fun d => d.elim0⟩

theorem key_injective (unique : ((h.spec i).needs.map Need.key).Nodup) :
    Function.Injective (fun d => (h.need i d).key) := by
  apply List.nodup_ofFn.mp
  change (List.ofFn (Need.key ∘ (h.spec i).needs.get)).Nodup
  rwa [← List.map_ofFn, List.ofFn_get]

theorem route_comp {j l} (r : h.Route i j) (s : h.Route j l) (t : h.Route i l)
    (unique : Function.Injective (fun d => (h.need i d).key)) (d) :
    r.pick (s.pick d) = t.pick d := unique ((r.nominal _).trans ((s.nominal d).trans (t.nominal d).symm))

abbrev Local := Fin k ⊕ h.Input i

def entry : h.Local i → String × h.params.Ty
  | .inl j => (h.name j, (h.plain j).scheme.body)
  | .inr d => (h.need i d).slot

/-- Numeric dictionary lookup counts from outside every user binder. -/
def positions : List (h.Local i) :=
  (List.finRange k).map .inl ++ (List.finRange _).reverse.map .inr

def initial : Numeric.Source.Locals (h.plain i) := (h.positions i).map (h.entry i)

def position (j : Fin (h.initial i).length) : h.Local i :=
  (h.positions i).get (j.cast (List.length_map _))

variable (v : h.Index)

theorem at_position (j : Fin (h.initial i).length) :
    Numeric.Source.ctx (h.initial i) v.val j = (h.entry i (h.position i j)).2.erase v.val := by
  rw [Numeric.Source.ctx_get]
  unfold initial at j
  simp [initial, position, List.get_eq_getElem]

def domains : Ctx h.params.types.length (h.spec i).needs.length :=
  fun d => (h.need i d).dict.erase v.val

def sig : Signature h.params.types.length k :=
  match qualified, h, v with
  | true, h, v =>
    ⟨fun j => (h.first j).dict.erase v.val,
     fun j => (Numeric.Class.Qualified.arrows (h.rest j) (h.plain j).scheme.body).erase v.val⟩
  | false, h, v => ⟨fun j => (h.dom j).erase v.val, fun j => (h.cod j).erase v.val⟩

theorem lowered : ctx (h.sig v) i = (h.spec i).lower.scheme.body.erase v.val := by
  cases qualified <;> rfl

private theorem erase {s : Numeric.Source.Signature} (ds : List (Need s)) (a : s.params.Ty)
    (ν : Numeric.Assignment s.params.sizes.length) :
    (Numeric.Class.Qualified.arrows ds a).erase ν =
      Ty.arrows (fun j => (ds.get j).dict.erase ν) (a.erase ν) := by
  induction ds with
  | nil => rfl
  | cons d _ ih => exact congrArg (Ty.arr (d.dict.erase ν)) ih

theorem arrows : ctx (h.sig v) i = Ty.arrows (h.domains i v) ((h.plain i).scheme.body.erase v.val) :=
  (h.lowered i v).trans (erase (h.spec i).needs _ v.val)

def Route.ren {h : Header k qualified} {i j} (v : h.Index) (r : h.Route i j) : Indreln.Binders.Ren (h.domains j v) (h.domains i v) :=
  fun d => ⟨r.pick d, congrArg (fun a => a.erase v.val) (r.layout d)⟩

/-- Each assignment has a disjoint copy of the ordinary mutual symbols. -/
def fragment : Fragment := ⟨fun σ => (u : h.Index) × (h.sig u).Symbol σ⟩

def slice : Hom (h.sig v).fragment h.fragment := fun _ c => ⟨v, c⟩

def includeMember : Hom (h.spec i).lower.scheme.fragment h.fragment
  | _, .mk ν ok => ⟨⟨ν, ok⟩, congrArg (Scheme.mk _) (h.lowered i ⟨ν, ok⟩) ▸ .fn i⟩

def family : Numeric.Family h.fragment := ⟨_, _, (h.spec i).lower.scheme, h.includeMember i⟩

def instances : Family.Instances h.fragment (h.sig v) := fun j => ((h.sig v).function j).map (h.slice v)

def symbolEq : h.fragment.SymbolEq
  | _, ⟨a, x⟩, ⟨b, y⟩ =>
    if eq : a = b ∧ (h.sig a).slot x = (h.sig b).slot y then
      some ⟨by cases eq.1; rw [eq_of_heq ((h.sig a).eq_slot x y eq.2)]⟩
    else none

end Header
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
