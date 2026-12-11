module

public import Silmaril.Logic.Lem.Datatype.Indexed.Defs

/-! # Unfolding an indexed constructor with its actual Core payload -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels
open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
variable (L : Labels G heads) (I : TypeModel)

def atomEquiv (a : H.Atom) (v : HOL.Pointed) : L.Value I (.atom a) v ≃ v.carrier where
  toFun | ⟨.atom .., x⟩ => x
  invFun x := ⟨.atom a, x⟩
  left_inv := by rintro ⟨t, x⟩; cases t; rfl
  right_inv _ := rfl

def pairEquiv {a b} (u : Context heads a) (v : Context heads b) :
    L.Value I (.prod a b) (u, v) ≃ L.Value I a u × L.Value I b v where
  toFun | ⟨.pair x y, p⟩ => (⟨x, p.1⟩, ⟨y, p.2⟩)
  invFun p := ⟨.pair p.1.1 p.2.1, (p.1.2, p.2.2)⟩
  left_inv := by rintro ⟨t, x⟩; cases t; rfl
  right_inv _ := rfl

def manyEquiv {a} (v : Context heads a) :
    L.Value I (.list a) v ≃ Σ n, Fin n → L.Value I a v where
  toFun | ⟨.many n xs, vs⟩ => ⟨n, fun j => ⟨xs j, vs j⟩⟩
  invFun p := ⟨.many p.1 (fun j => (p.2 j).1), fun j => (p.2 j).2⟩
  left_inv := by rintro ⟨t, x⟩; cases t; rfl
  right_inv _ := rfl

/-- Each possible input has its own subtree and payload. -/
def powerEquiv (d : Input) {a} (u : Context heads a) :
    L.Value I (.power d a) u ≃ (d.Index → L.Value I a u) where
  toFun | ⟨.power _ xs, vs⟩ => fun j => ⟨xs j, vs j⟩
  invFun f := ⟨.power d (fun j => (f j).1), fun j => (f j).2⟩
  left_inv := by rintro ⟨t, x⟩; cases t; rfl
  right_inv _ := rfl

def wrapEquiv (w : Positive.Wrapper) {a} (u : Context heads a) :
    L.Value I (.wrap w a) u ≃ w.Applied (L.Value I a u) where
  toFun | ⟨.wrapped _ t xs, vs⟩ => ⟨t, fun j => ⟨xs j, vs j⟩⟩
  invFun x := ⟨.wrapped w x.1 (fun j => (x.2 j).1), fun j => (x.2 j).2⟩
  left_inv := by rintro ⟨t, x⟩; cases t; rfl
  right_inv _ := rfl

def nodeEquiv (i : H.Index) (q : Instance (heads i)) :
    L.Value I (.member i) q ≃
      Σ c : G.Tag i, (j : G.Slot i c) → L.Value I (L.form i c j) ((L.slot i c j).context I q) where
  toFun | ⟨.node _ c xs, vs⟩ => ⟨c, fun j => ⟨xs j, vs j⟩⟩
  invFun p := ⟨.node i p.1 (fun j => (p.2 j).1), fun j => (p.2 j).2⟩
  left_inv := by rintro ⟨t, x⟩; cases t; rfl
  right_inv _ := rfl

abbrev self (p : TypeCtor) (ν : Sizes p.numArity) : Ty p.arity := .named p ν .param

def args (i : H.Index) (ν : Sizes (heads i).numArity) (c : G.Tag i) (j : G.Slot i c) :
    Ty (heads i).arity := (L.slot i c j).template.erase ν

namespace Realizes
variable {L I} (h : L.Realizes I)

def fieldEquiv {p : TypeCtor} (q : Instance p) : {s : Field H} → (a : Label heads p s) →
    a.Ready I → L.Value I a.form (a.context I q) ≃ @Val _ I q.2 (a.template.erase q.1)
  | _, .atom _, _ => L.atomEquiv I _ _
  | _, .child i _ _, _ => Equiv.cast (h.carrier i _ _).symm
  | _, .prod x y, r => (L.pairEquiv I _ _).trans ((fieldEquiv q x r.1).prodCongr (fieldEquiv q y r.2))
  | _, .list x, r =>
    ((L.manyEquiv I _).trans List.equivSigmaTuple.symm).trans (fieldEquiv q x r).listEquivOfEquiv
  | _, .power d x, r =>
    (L.powerEquiv I d _).trans ((d.equiv I q.1 q.2).arrowCongr (fieldEquiv q x r))
  | _, .wrap w _ ws x, r =>
    ((L.wrapEquiv I w _).trans (Positive.Polynomial.Layer.congr (fieldEquiv q x r.2))).trans
      (Label.unpack q w ws x r.1).symm

variable (i : H.Index) (q : Instance (heads i))

/-- The result sort and every slot can have different parameter counts. -/
def out : @Val _ I q.2 (self (heads i) q.1) ≃
    Σ c : G.Tag i, @Curried.Args _ I _ q.2 (L.args i q.1 c) :=
  ((Equiv.cast (h.carrier i q.1 q.2)).trans (L.nodeEquiv I i q)).trans
    (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun j => h.fieldEquiv q (L.slot i c j) (h.ready i c j))

end Realizes
end Silmaril.Logic.Lem.Datatype.Indexed.Labels
