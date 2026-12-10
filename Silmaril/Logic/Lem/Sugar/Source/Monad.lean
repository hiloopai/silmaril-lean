module

public import Silmaril.Logic.Lem.Elaboration.Signature.Defs
public import Silmaril.Logic.Lem.Core.Thms

/-! # The module signature required by Lem's do notation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source
open Core Elaboration

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d}

/-- A unary type operator after transparent alias expansion. -/
def applyT (t : Ty 1) (a : Ty n) := t.subst fun _ => a

def bindTy (t : Ty 1) (a b : Ty n) :=
  Ty.arr (applyT t a) (.arr (.arr a (applyT t b)) (applyT t b))

def returnScheme (t : Ty 1) : Scheme := ⟨1, .arr (.param 0) t⟩

def bindScheme (t : Ty 1) (reversed : Bool) : Scheme :=
  ⟨2, if reversed then bindTy t (.param 1) (.param 0) else bindTy t (.param 0) (.param 1)⟩

/-- The final expression is already monadic. The checker requires return
even though the translation never inserts it. -/
structure MonadInfo (F : Fragment) where
  t : Ty 1
  ret : F.Const (returnScheme t)
  reversed : Bool
  bind : F.Const (bindScheme t reversed)

def MonadInfo.ref (m : MonadInfo F) (a b : Ty n) : Ref F n :=
  ⟨_, m.bind, if m.reversed then args₂ b a else args₂ a b⟩

theorem MonadInfo.ref_type (m : MonadInfo F) (a b : Ty n) :
    (m.ref a b).type = bindTy m.t a b := by
  rcases m with ⟨t, ret, rev, bind⟩
  cases rev <;> simp [ref, Ref.type, bindScheme, bindTy, applyT, Ty.subst, Ty.subst_comp] <;>
    exact ⟨rfl, rfl, rfl⟩

def MonadInfo.op (m : MonadInfo F) (a b : Ty n) : Term F Γ (bindTy m.t a b) :=
  (m.ref a b).term (m.ref_type a b)

def monadInfo (t : Ty 1) (ret bind : Entry F) : Option (MonadInfo F) := do
  let ⟨s, c⟩ := ret
  let ⟨u, f⟩ := bind
  if h : s = returnScheme t then
    if g : u = bindScheme t false then some ⟨t, h ▸ c, false, g ▸ f⟩
    else if g : u = bindScheme t true then some ⟨t, h ▸ c, true, g ▸ f⟩
    else none
  else none

/-- Module lookup is independent of local value shadowing. The supplied type
table must return only unary type constructors with no numeric parameters. -/
def lookupMonad (w : World) (ns : Namespace) (typeOf : Key → Option (Ty 1))
    (path : Surface.Path) : Option (MonadInfo w.frag) := do
  let md := (← ns.moduleAt (components path)).val
  let t ← typeOf (md.identity ++ ["t"])
  let ret ← w.lookup (← md.values.lookup "return")
  let bind ← w.lookup (← md.values.lookup "bind")
  monadInfo t ret bind

end Silmaril.Logic.Lem.Sugar.Source
