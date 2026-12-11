module

public import Silmaril.Logic.Lem.Recursion.Iteration.Defs
public import Silmaril.Logic.Lem.Recursion.NatMatch.Check

/-! # Original curried clauses and independent tail steps -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration
open Core Indreln.Binders
variable {F : Fragment} {n : Nat} {d a : Ty n}

abbrev endo (a : Ty n) := Ty.arr a a
abbrev iter (a : Ty n) := endo (endo a)
abbrev countdown (a : Ty n) := Ty.arr .nat (iter a)

inductive Kind where
  | bounded | unbounded

def Kind.type (a : Ty n) : Kind → Ty n
  | .bounded => countdown a
  | .unbounded => iter a

abbrev inputs (d a : Ty n) := ((one d).push (endo a)).push a
abbrev Base (F : Fragment) (d t : Ty n) := Term F ((one t).push d) t
abbrev More (F : Fragment) (d a : Ty n) := Term F (((one .nat).push (countdown a)).push d) (countdown a)

inductive Arms (F : Fragment) (d a : Ty n) : Kind → Type where
  | bounded (zero : Base F d (countdown a)) (succ : More F d a) : Arms F d a .bounded
  | unbounded (body : Base F d (iter a)) : Arms F d a .unbounded

/-- Only the dictionary, transformation and current state can occur
in these two terms, even under further binders. -/
structure Kernel (F : Fragment) (d a : Ty n) where
  stop : Term F (inputs d a) .bool
  next : Term F (inputs d a) a

abbrev outer (d a : Ty n) := (((((one .nat).push (countdown a)).push d).push .nat).push (endo a)).push a
abbrev inner (d a : Ty n) := (((one (iter a)).push d).push (endo a)).push a

def keepB : Ren (inputs d a) (outer d a) :=
  Fin.cases ⟨0, rfl⟩ (Fin.cases ⟨1, rfl⟩ (Fin.cases ⟨3, rfl⟩ fun i => i.elim0))

def keepU : Ren (inputs d a) (inner d a) :=
  Fin.cases ⟨0, rfl⟩ (Fin.cases ⟨1, rfl⟩ (Fin.cases ⟨2, rfl⟩ fun i => i.elim0))

def zero : Base F d (countdown a) := .lam (.lam (.lam (.var 0)))

def Kernel.succ (p : Kernel F d a) (g : Hom Data.fragment F) : More F d a :=
  let call : Term F (outer d a) a := .app (.app (.app (.var 4) (.var 5)) (.var 1)) (rename keepB p.next)
  .lam (.lam (.lam (.app (.app (.app ((Data.cond a).map g) (rename keepB p.stop)) (.var 0)) call)))

def Kernel.body (p : Kernel F d a) (g : Hom Data.fragment F) : Base F d (iter a) :=
  let call : Term F (inner d a) a := .app (.app (.var 3) (.var 1)) (rename keepU p.next)
  .lam (.lam (.app (.app (.app ((Data.cond a).map g) (rename keepU p.stop)) (.var 0)) call))

variable {I : TypeModel} (M : Model F) (δ : TyEnv n) (dm : Val δ d) (f : Val δ (endo a))

def Kernel.loop (p : Kernel F d a) : Loop (Val δ a) :=
  let env := fun x => (((emptyEnv δ).push dm).push f).push x
  ⟨fun x => p.stop.eval M δ (env x), fun x => p.next.eval M δ (env x)⟩

def small {t : Ty n} (z : Base F d t) (h : Val δ t) := z.eval M δ (((emptyEnv δ).push h).push dm)

def large (c : More F d a) (h : Val δ (countdown a)) (j : Nat) :=
  c.eval M δ ((((emptyEnv δ).push (a := .nat) j).push h).push dm) (j+1)

/-- Evaluate the original checked term at an arbitrary recursive oracle. -/
def Arms.unfold : {k : Kind} → Arms F d a k → Val δ (k.type a) → Val δ (k.type a)
  | _, .bounded z c, h => fun (j : Nat) => match j with
    | 0 => small M δ dm z h (0 : Nat)
    | j+1 => large M δ dm c h j
  | _, .unbounded u, h => small M δ dm u h

def Kernel.step (p : Kernel F d a) : (k : Kind) → Val δ (k.type a) → Val δ (k.type a)
  | .bounded, h => fun (j : Nat) f x => match j with
    | 0 => x
    | j+1 => let L := p.loop M δ dm f; if L.stop x then x else h j f (L.next x)
  | .unbounded, h => fun f x => let L := p.loop M δ dm f; if L.stop x then x else h f (L.next x)

variable {k : Kind}

def Arms.Validates (e : Arms F d a k) (p : Kernel F d a) : Prop :=
  ∀ δ dm h, e.unfold M δ dm h = p.step M δ dm k h

def Arms.Valid (e : Arms F d a k) (N : Model (F.sum (Spine.decl (.arr d (k.type a))))) : Prop :=
  ∀ δ dm, let h := N _ (.inr .fresh) δ dm
    h = e.unfold (N.reduct Hom.left) δ dm h

def Kind.Supply : Kind → Type
  | .bounded => Unit
  | .unbounded => ForallNat

def Kernel.solution (p : Kernel F d a) : (k : Kind) → k.Supply → Val δ (k.type a)
  | .bounded, _ => fun n f => (p.loop M δ dm f).bounded n
  | .unbounded, q => fun f => (p.loop M δ dm f).complete q (fun _ => (a.denote δ).point)

def Kernel.table (p : Kernel F d a) (s : k.Supply) : Model (Spine.decl (.arr d (k.type a)))
  | _, .fresh => fun δ dm => p.solution M δ dm k s

end Silmaril.Logic.Lem.Recursion.Iteration
