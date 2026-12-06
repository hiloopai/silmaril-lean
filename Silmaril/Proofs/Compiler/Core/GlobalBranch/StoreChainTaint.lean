module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open Core CoreAdapter

private theorem storeTaint (s : Taint.Scope) (expand : Path → Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p : Path) (b : Body) (e : Taint.Env) (g : Sym) (z : Int) (o : Taint.Output)
    (checked : storeValue g b = some z) (h : Taint.walkWith s expand n p e b = some o) :
    o.env = e ∧ o.deps.data = [] ∧ o.deps.ctrl = [] ∧
      (e g.key = some [] → o.deps.addr = []) := by
  unfold storeValue at checked
  split at checked
  · split at checked
    swap
    · contradiction
    rename_i shape
    rcases n with _ | _ | _ | n
    · simp [Taint.walkWith] at h
    · simp [Taint.walkWith] at h
    · simp [Taint.walkWith,Taint.pureWith] at h
    · simp only [Taint.walkWith,Taint.pureWith,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
        Option.bind_eq_some_iff] at h
      obtain ⟨id,_,addr,ha,he⟩ := h
      cases Option.some.inj he
      refine ⟨rfl,?_,rfl,?_⟩
      · simp [cartesian]
      · intro clean
        rw [shape.1,clean] at ha
        cases Option.some.inj ha
        simp [cartesian]
  · contradiction

private theorem discardTaint (pat : Pattern Sym) (h : discardUnit pat = true) (e : Taint.Env) (xs : Taint.Atoms) :
    Taint.bind e xs pat = e := by
  unfold discardUnit at h
  split at h
  · simp [Taint.bind]
  · contradiction

theorem taintFoldProof {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (s : Taint.Scope)
    (expand : Path → Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p₀ : Path) (e : Taint.Env) (o : Taint.Output)
    (h : Taint.walkWith s expand (n+c.stores.length) p₀ e source = some o) :
    ∃ tail, Taint.walkWith s expand n (p₀ ++ c.readerPath) e c.reader.source = some tail ∧
      o.env = tail.env ∧ o.atoms = tail.atoms ∧ o.deps.ctrl = tail.deps.ctrl ∧
      o.deps.data = tail.deps.data ∧ (e p.global.name.key = some [] → o.deps.addr = tail.deps.addr) := by
  induction c generalizing p₀ o with
  | ending r =>
    exact ⟨o,by simpa [Spine.stores,Spine.reader,Spine.readerPath,r.source_eq] using h,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | @store lhs rhs _ _ _ _ ann pat z discard checked _ _ _ _ _ _ rest ih =>
    simp only [Spine.stores,List.length_cons,List.length_map,Nat.add_succ,Taint.walkWith,
      Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨left,hl,right,hr,eq⟩ := h
    obtain ⟨env,data,ctrl,addr⟩ := storeTaint s expand _ _ lhs e p.global.name z left checked hl
    rw [discardTaint pat discard,env] at hr
    obtain ⟨t,ht,ie,ia,ic,id,iad⟩ := ih _ _ hr
    cases Option.some.inj eq
    refine ⟨t,?_,ie,ia,?_,?_,?_⟩
    · simpa [Spine.reader,Spine.readerPath,child,List.append_assoc] using ht
    · simpa [Taint.append,ctrl] using ic
    · simpa [Taint.append,data] using id
    · intro clean
      simpa [Taint.append,addr clean] using iad clean

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
