module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms
public import Silmaril.Logic.Lem.Numeric.Link.Family

/-! # Numeric families of curried Lem constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype
open Core
variable {H : Header}

def Header.symbolic (H : Header) (i : H.Index) : Template H.params H.lengths :=
  .named (H.head i) NumExpr.var Numeric.Ty.param

def Field.symbolic : Field H → Template H.params H.lengths
  | .atom a => a.val
  | .member i => H.symbolic i
  | .prod x y => .prod x.symbolic y.symbolic
  | .list x => .list x.symbolic

theorem Field.erase_symbolic (a : Field H) (ν : Sizes H.lengths) :
    a.symbolic.erase ν = a.type ν := by
  induction a <;> simp only [symbolic, type, Numeric.Ty.erase, *]
  rfl

def Template.arrows {n l} : {k : Nat} → (Fin k → Template n l) → Template n l → Template n l
  | 0, _, r => r
  | _+1, as, r => .arr (as 0) (arrows (fun j => as j.succ) r)

theorem Template.erase_arrows {n l k} (as : Fin k → Template n l) (r : Template n l)
    (ν : Sizes l) : (arrows as r).erase ν = Ty.arrows (fun j => (as j).erase ν) (r.erase ν) := by
  induction k <;> simp only [arrows, Numeric.Ty.erase, Ty.arrows, *]

namespace Group
variable (G : Group H) (i : H.Index) (c : G.Tag i)

def ctorScheme : Numeric.Scheme H.params H.lengths :=
  ⟨[], Template.arrows (fun j => (G.field i c j).symbolic) (H.symbolic i)⟩

theorem erase_ctorScheme (ν : Sizes H.lengths) : (G.ctorScheme i c).body.erase ν = G.ctorTy ν i c := by
  simp only [ctorScheme, Template.erase_arrows, Field.erase_symbolic]
  rfl

def ctorFamily : Numeric.Family G.fragment where
  arity := H.params
  lengths := H.lengths
  scheme := G.ctorScheme i c
  hom
    | _, .mk ν _ => (G.erase_ctorScheme i c ν).symm ▸ Sym.op ν i c .ctor

theorem ctorFamily_symbol (ν : Sizes H.lengths) (ok : Numeric.Satisfies (G.ctorScheme i c).ranges ν) :
    HEq ((G.ctorFamily i c).symbol ν ok) (Sym.op (G := G) ν i c .ctor) :=
  eqRec_heq (φ := fun a => G.Sym ⟨H.params, a⟩) (G.erase_ctorScheme i c ν).symm (Sym.op ν i c .ctor)

private theorem model_congr {n} {D : TypeModel} {F : Fragment} (M : @Model D F) (δ : TyEnv n)
    {a b : Ty n} (e : a = b) {u : F.Const ⟨n, a⟩} {v : F.Const ⟨n, b⟩} (eq : HEq u v) :
    HEq (M _ u δ) (M _ v δ) := by cases e; cases eq; rfl

theorem ctorFamily_eval {D : TypeModel} (h : G.Realizes D) (ν : Sizes H.lengths)
    (ok : Numeric.Satisfies (G.ctorScheme i c).ranges ν) (δ : TyEnv H.params) :
    HEq (h.model _ ((G.ctorFamily i c).symbol ν ok) δ)
      (Curried.curry δ _ _ (h.make ν δ i c)) :=
  model_congr h.model δ (G.erase_ctorScheme i c ν) (G.ctorFamily_symbol i c ν ok)

end Group
end Silmaril.Logic.Lem.Datatype
