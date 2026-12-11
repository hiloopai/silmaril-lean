module

import Silmaril.Logic.Lem.Core.Notation
public import Silmaril.Logic.Lem.Library.Adapter.Literals

/-! # Installing a resolved library symbol by a conservative definition extension -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

inductive Symbol where
  | failwith
  | scalar (e : Scalar.External)
  | boolean (o : Boolean.Op)

namespace Symbol

def key : Symbol → Key
  | .failwith => ["Assert_extra", "failwith"]
  | .scalar e => e.key
  | .boolean o => o.key

def scheme : Symbol → Scheme
  | .failwith => Scalar.failScheme
  | .scalar e => e.scheme
  | .boolean o => ⟨0, o.ty⟩

def meaning (base : TypeModel) : (e : Symbol) → (δ : TyEnv e.scheme.arity) →
    @Val _ (Scalar.types base) δ e.scheme.body
  | .failwith, δ => fun _ => (δ (0 : Fin 1)).point
  | .scalar e, δ => e.meaning base δ
  | .boolean .neg, _ => Bool.not
  | .boolean (.bin b), _ => (Boolean.Op.bin b).result

def body : (e : Symbol) → Body fragment e.scheme
  | .failwith => .global (F := fragment) ⟨_, Sum.inl Scalar.Sym.failwith, Ty.param⟩
  | .scalar e => e.term.map Hom.left
  | .boolean .neg => .global (F := fragment) ⟨_, Sum.inr (Boolean.Sym.op .neg), Fin.elim0⟩
  | .boolean (.bin b) => .global (F := fragment) ⟨_, Sum.inr (Boolean.Sym.op (.bin b)), Fin.elim0⟩

theorem eval (e : Symbol) (base : TypeModel) (δ : TyEnv e.scheme.arity) :
    letI := Scalar.types base
    e.body.value (model base) δ = e.meaning base δ := by
  let _ := Scalar.types base
  cases e with
  | failwith => rfl
  | scalar e => exact (Term.eval_map Hom.left (model base) δ e.term _).trans (e.eval base δ _)
  | boolean o => cases o <;> rfl

/-- The published key denotes the specified mathematical operation. -/
def Realized (e : Symbol) (base : TypeModel) (v : Frame) : Prop :=
  ∃ (hd : v.types = Scalar.types base) (c : v.frag.Const e.scheme),
    v.lookup e.key = some ⟨e.scheme, c⟩ ∧
      ∀ δ, v.runtimeAt hd _ c δ = e.meaning base δ

private theorem runtime_extend (w : World) {D : TypeModel} (h : w.types = D)
    (k : Key) (s : Scheme) (t : Body w.frag s) :
    (w.extend k s t).runtimeAt h = @Definitions.extend D _ _ (define t) (w.runtimeAt h) := by
  cases h; rfl

private theorem realizeBody {w : World} {base : TypeModel} (hd : w.types = Scalar.types base)
    (e : Symbol) (u : Body w.frag e.scheme)
    (law : ∀ δ, @Term.value _ (Scalar.types base) _ _ (w.runtimeAt hd) u δ = e.meaning base δ) :
    e.Realized base (w.extend e.key e.scheme u).frame := by
  refine ⟨hd, Sum.inr Single.fresh, ite_eq_left rfl, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (runtime_extend w hd e.key e.scheme u) _) _) δ).trans (law δ)

theorem realize {w : World} {base : TypeModel} {hd : w.types = Scalar.types base} (i : Imports base w hd) (e : Symbol) :
    letI := Scalar.types base
    e.Realized base (w.extend e.key e.scheme (e.body.map i.hom)).frame := by
  let _ := Scalar.types base
  exact realizeBody hd e _ fun δ => (i.eval δ e.body _).trans (e.eval base δ)

/-- Boolean equations only need the world's conditional. No scalar-carrier
transport occurs when reducing the body of a previous Bool definition. -/
def booleanBody : (o : Boolean.Op) → Body Data.fragment (boolean o).scheme
  | .neg => .lam (lem_app% (Data.cond .bool) [.var 0, .bool false, .bool true])
  | .bin b =>
    let f := (Boolean.Op.bin b).result
    .lam (.lam (lem_app% (Data.cond .bool) [.var 1,
      lem_app% (Data.cond .bool) [.var 0, .bool (f true true), .bool (f true false)],
      lem_app% (Data.cond .bool) [.var 0, .bool (f false true), .bool (f false false)]]))

theorem booleanBody_eval (o : Boolean.Op) (base : TypeModel) (δ : TyEnv 0) :
    letI := Scalar.types base
    (booleanBody o).value Data.model δ = (boolean o).meaning base δ := by
  cases o with
  | neg => funext x; cases x <;> rfl
  | bin b => funext x y; cases x <;> cases y <;> rfl

private theorem data_hom (w : World) {r D} (hr : w.rules = some r) (h : w.types = D) :
    letI := D; (w.dataIncludes hr h).hom = w.data := by cases h; rfl

theorem realizeBoolean (w : World) {r base} (hr : w.rules = some r) (hd : w.types = Scalar.types base)
    (o : Boolean.Op) :
    (boolean o).Realized base (w.extend o.key _ ((booleanBody o).map w.data)).frame := by
  let _ := Scalar.types base
  rw [← data_hom w hr hd]
  exact realizeBody hd (.boolean o) _ fun δ =>
    ((w.dataIncludes hr hd).eval δ (booleanBody o) _).trans (booleanBody_eval o base δ)

/-- The declared operation instantiated at the types of an actual use. -/
def instanceValue {n : Nat} (e : Symbol) (base : TypeModel)
    (args : Fin e.scheme.arity → Ty n) (δ : TyEnv n) :
    @Val _ (Scalar.types base) δ (e.scheme.body.subst args) :=
  letI := Scalar.types base
  cast (congrArg HOL.Pointed.carrier (e.scheme.body.denote_subst args δ).symm)
    (e.meaning base (fun i => (args i).denote δ))

end Symbol
end Silmaril.Logic.Lem.Library.Adapter
