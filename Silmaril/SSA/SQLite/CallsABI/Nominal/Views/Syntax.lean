module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Thms

/-! The two views of a typed λ_iter body use the same operation identities.
Pure operations are parameters typed over the body's permitted local sorts.
Only the source body's admitted sites can be effectful call symbols.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal.Dialect

def mapType {α β : Type} (f : α → β) : _root_.SSA.Ty α → _root_.SSA.Ty β
  | .base t => .base (f t)
  | .unit => .unit
  | .zero => .zero
  | .prod x y => .prod (mapType f x) (mapType f y)
  | .sum x y => .sum (mapType f x) (mapType f y)

def includeType (d : Dialect) : _root_.SSA.Ty d.body.Sort → _root_.SSA.Ty (d.Sort .typed) :=
  mapType (fun t => ⟨.atom t.val, decide_eq_true t.property⟩)

def projectType (d : Dialect) : (v : View) →
    _root_.SSA.Ty (d.Sort .typed) → _root_.SSA.Ty (d.Sort v)
  | .typed => id
  | .voidPtr => mapType (fun t => ⟨t.val.voidPtr, void_local t.property⟩)

structure PureOps (d : Dialect) where
  Op : Type
  src : Op → _root_.SSA.Ty (d.Sort .typed)
  trg : Op → _root_.SSA.Ty (d.Sort .typed)

abbrev iterSig (d : Dialect) (ops : PureOps d) (v : View) : _root_.SSA.Sig where
  Base := d.Sort v
  POp := ops.Op
  EOp := Site d.body
  psrc op := d.projectType v (ops.src op)
  ptrg op := d.projectType v (ops.trg op)
  esrc site := d.projectType v (d.includeType (site.decl.sig.src site.wf))
  etrg site := d.projectType v (d.includeType (site.decl.sig.trg site.wf))

abbrev Term (d : Dialect) (wf : d.WF) (ops : PureOps d) (v : View) :=
  _root_.SSA.Tm (d.iterSig ops v) .imp
    [d.projectType v (d.includeType (d.body.self.sig.src wf.1.2.2.2.1))]
    (d.projectType v (d.includeType (d.body.self.sig.trg wf.1.2.2.2.1)))

variable {d : Dialect} {ops : PureOps d}

def voidVar {Γ : _root_.SSA.Ctx (d.iterSig ops .typed)} {A : (d.iterSig ops .typed).Ty} :
    _root_.SSA.Var Γ A → _root_.SSA.Var (S := d.iterSig ops .voidPtr)
      (Γ.map (d.projectType .voidPtr)) (d.projectType .voidPtr A)
  | .z => .z
  | .s x => .s (voidVar x)

/-- Project typed syntax forward. No unrestricted inverse exists. -/
def voidTm {Γ : _root_.SSA.Ctx (d.iterSig ops .typed)} {A : (d.iterSig ops .typed).Ty}
    {ε : _root_.SSA.Eff} : _root_.SSA.Tm (d.iterSig ops .typed) ε Γ A →
      _root_.SSA.Tm (d.iterSig ops .voidPtr) ε (Γ.map (d.projectType .voidPtr))
        (d.projectType .voidPtr A)
  | .var v => .var (voidVar v)
  | .pop op a => @_root_.SSA.Tm.pop (d.iterSig ops .voidPtr) _ _ op (voidTm a)
  | .eop site a => @_root_.SSA.Tm.eop (d.iterSig ops .voidPtr) _ site (voidTm a)
  | .let_ a c => .let_ (voidTm a) (voidTm c)
  | .unit => .unit
  | .pair a c => .pair (voidTm a) (voidTm c)
  | .letpair a c => .letpair (voidTm a) (voidTm c)
  | .inl a => .inl (voidTm a)
  | .inr a => .inr (voidTm a)
  | .case a l r => .case (voidTm a) (voidTm l) (voidTm r)
  | .abort a => .abort (voidTm a)
  | .iter a c => .iter (voidTm a) (voidTm c)

def voidTerm {wf : d.WF} (term : d.Term wf ops .typed) : d.Term wf ops .voidPtr :=
  voidTm term

end Silmaril.SSA.SQLite.CallsABI.Nominal.Dialect
