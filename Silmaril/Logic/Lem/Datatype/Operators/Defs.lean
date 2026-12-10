module

public import Silmaril.Logic.Lem.Datatype.Model.Defs

/-! # Core symbols for ordered construction, matching and record operations -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype
open Core

namespace Payload

variable {n k : Nat}

/-- A single product field remains one argument. The empty tuple uses a dummy
Boolean, which is never exposed as an argument of a nullary constructor. -/
def type : {k : Nat} → (Fin k → Ty n) → Ty n
  | 0, _ => .bool
  | 1, ts => ts 0
  | _+2, ts => .prod (ts 0) (type (fun j => ts j.succ))

variable {I : TypeModel} (δ : TyEnv n)

def equiv : {k : Nat} → (ts : Fin (k+1) → Ty n) → Curried.Args δ ts ≃ Val δ (type ts)
  | 0, ts => Equiv.piUnique (fun (i : Fin 1) => Val δ (ts i))
  | _+1, ts => (Fin.consEquiv (fun i => Val δ (ts i))).symm.trans
      ((Equiv.refl _).prodCongr (equiv (fun j => ts j.succ)))

def encode : {k : Nat} → (ts : Fin k → Ty n) → Curried.Args δ ts → Val δ (type ts)
  | 0, _, _ => false
  | _+1, ts, xs => equiv δ ts xs

def decode : {k : Nat} → (ts : Fin k → Ty n) → Val δ (type ts) → Curried.Args δ ts
  | 0, _, _ => fun i => i.elim0
  | _+1, ts, x => (equiv δ ts).symm x

end Payload

namespace Group
variable {H : Header} (G : Group H) (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i)

abbrev payload := Payload.type (G.args ν i c)
abbrev ctorTy := Ty.arrows (G.args ν i c) (H.self ν i)

inductive Op : Ty H.params → Type where
  | ctor : Op (G.ctorTy ν i c)
  | literal (nullary : (G.layout i c).arity = 0) : Op (H.self ν i)
  | make : Op (.arr (G.payload ν i c) (H.self ν i))
  | test : Op (.arr (H.self ν i) .bool)
  | select : Op (.arr (H.self ν i) (G.payload ν i c))
  | get (j : G.Slot i c) : Op (.arr (H.self ν i) (G.args ν i c j))
  | set (j : G.Slot i c) : Op (.arr (H.self ν i) (.arr (G.args ν i c j) (H.self ν i)))

inductive Sym : Scheme → Type where
  | op (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) {a : Ty H.params}
      (o : G.Op ν i c a) : Sym ⟨H.params, a⟩

def fragment : Fragment := ⟨G.Sym⟩

variable {G ν i c} {n d : Nat} {Γ : Ctx n d} {a : Ty H.params}

def Op.ref (o : G.Op ν i c a) (σ : Fin H.params → Ty n) : Ref G.fragment n :=
  ⟨_, .op ν i c o, σ⟩

def Op.term (o : G.Op ν i c a) (σ : Fin H.params → Ty n) : Term G.fragment Γ (a.subst σ) :=
  .global (o.ref σ)

namespace Realizes
variable {I : TypeModel} (h : G.Realizes I)

def evalOp (δ : TyEnv H.params) : {a : Ty H.params} → G.Op ν i c a → Val δ a
  | _, .ctor => Curried.curry δ _ _ (h.make ν δ i c)
  | _, .literal hz => h.make ν δ i c (fun j => (j.cast hz).elim0)
  | _, .make => fun y => h.make ν δ i c (Payload.decode δ _ y)
  | _, .test => h.test ν δ i c
  | _, .select => fun x => Payload.encode δ _ (h.select ν δ i c x)
  | _, .get j => fun x => h.select ν δ i c x j
  | _, .set j => h.update ν δ i c j

def model : Model G.fragment
  | _, .op _ _ _ o, δ => h.evalOp δ o

end Realizes
end Group
end Silmaril.Logic.Lem.Datatype
