module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Thms

/-! # Specialize the exported closure in a later Lem file -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Core Elaboration Library.Collections Pattern.Partial.Linked

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs}
  (c : Verified p inc b) (a : Ty 0)

def mono : Scheme := ⟨0, (rel a).arr (a.arr (set a))⟩
abbrev useCtx := (Ctx.push Fin.elim0 (rel a)).push a

def specialized : Term b.world.frag (useCtx a) ((cmpTy a).arr (.arr .bool (mono a).body)) :=
  (Ref.mk downQ.lower c.code.ref.symbol (fun _ => a)).term rfl

def useBody (e : Term b.world.frag (useCtx a) (cmpTy a)) (d : Term b.world.frag (useCtx a) .bool) :
    Body b.world.frag (mono a) :=
  .lam (.lam (lem_app% (specialized c a) [e, d, .var 1, .var 0]))

structure Consumer (key : Key) where
  eqD : Term b.world.frag (useCtx a) (cmpTy a)
  setD : Term b.world.frag (useCtx a) .bool
  code : Checked b key (useBody c a eqD setD)

/-- Recover the two actual dictionary terms. Their types, the callee,
its type argument, and both explicit arguments must match the saved body. -/
def Verified.consumer? (key : Key) : Option (Consumer c a key) := do
  let v ← Shallow.value? b key (mono a)
  if saved : (b.world.bodyAt v.key).isSome then
    let .lam _ (.lam _ (.app (.app (.app (.app _ e) d) _) _)) := (Directives.Linker.beta (v.saved saved)).erase
      | none
    let eqD ← e.check (useCtx a) (cmpTy a)
    let setD ← d.check (useCtx a) .bool
    return ⟨eqD, setD, ← check? b key (useBody c a eqD setD)⟩
  none

variable {c a} {key : Key} (u : Consumer c a key)
  (s : @Val _ p.types Fin.elim0 (rel a)) (x : @Val _ p.types Fin.elim0 a)

def useEnv : @Env _ _ p.types Fin.elim0 (useCtx a) :=
  letI := p.types
  ((Recursion.emptyEnv Fin.elim0).push s).push x

theorem Consumer.applies :
    letI := p.types
    let ρ := useEnv s x
    u.code.ref.apply Fin.elim0 s x = c.code.ref.apply (fun _ => a.denote Fin.elim0)
      (u.eqD.eval (model p b) Fin.elim0 ρ) (u.setD.eval (model p b) Fin.elim0 ρ) s x := by
  let _ := p.types
  erw [← u.code.ref.saved_eq u.code.saved, congrFun (u.code.agrees _ _) Fin.elim0]
  exact congrFun (congrFun (congrFun (congrFun
    (eq_of_heq (Ref.eval_term ⟨_, c.code.ref.symbol, fun _ => a⟩ rfl _ _ (useEnv s x))) _) _) s) x

theorem Consumer.mem (lib : Client.Schemas.Imports p b)
    (fin : (endpoints (p.carriers.elts Fin.elim0 (a.prod a) s)).Finite) (y : @Val _ p.types Fin.elim0 a) :
    y ∈ p.carriers.elts Fin.elim0 a (u.code.ref.apply Fin.elim0 s x) ↔
      reaches (p.carriers.elts Fin.elim0 (a.prod a) s) y x := by
  erw [u.applies]
  exact c.mem lib (fun _ => @Ty.denote _ p.types Fin.elim0 a) _ _ s x y fin

/-- The later Boolean client needs no cardinality or dictionary premise. -/
theorem Consumer.bool_mem (v : Consumer c .bool key) (lib : Client.Schemas.Imports p b)
    (r : @Val _ p.types Fin.elim0 (rel .bool)) (x y : Bool) :
    y ∈ p.carriers.elts Fin.elim0 .bool (v.code.ref.apply Fin.elim0 r x) ↔
      reaches (p.carriers.elts Fin.elim0 (.prod .bool .bool) r) y x :=
  v.mem r x lib (Set.toFinite (α := Bool) _) y

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
