module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

open Core CoreAdapter
open Preexec.ActionMap (Deps Table)

/-- Lists represent `Pset.elements`: ascending, with each ID once. Traversal
constructs them from empty/singleton seeds and normalized unions. -/
abbrev Atoms := List Nat
abbrev Env := (Digest × Nat) → Option Atoms

@[expose] def union (xs ys : Atoms) : Atoms := (xs ++ ys).eraseDups.mergeSort (· ≤ ·)

@[expose] def put (env : Env) (s : Sym) (xs : Atoms) : Env := fun k =>
  if k = s.key then some xs else env k

/-- `do_taint_globs` installs the empty set at the global key; it does not
collect the initializer's dependency lists. Missing names still fail. -/
def globals (xs : List Sym) : Env := xs.foldl (fun e s => put e s []) (fun _ => none)

@[expose] def bind (env : Env) (xs : Atoms) : Pattern Sym → Env
  | .mk _ (.base (some s, _)) => put env s xs
  | .mk _ (.base (none, _)) => env
  | .mk _ (.ctor _ ps) => ps.foldl (fun e p => bind e xs p) env
termination_by p => sizeOf p

structure Scope where
  source : Continuation.Scope
  childIds : Nat → Option (List Nat)
  /-- Table in scope at the taint pass (before reader order promotion). -/
  actions : Table
  /-- Scoped pure inline expansion at this occurrence. This is independent
  of effect inlining; the actual translated/SSA lookup is an input. -/
  pureInline : TypedProfile.Pure → Option TypedProfile.Pure

@[expose] def Scope.ids (s : Scope) (p : Path) : Option (List Nat) := do
  let xs ← s.childIds (← s.source.uid p)
  xs.mapM (fun i => return (← s.actions i).id)

structure Value where
  env : Env
  atoms : Atoms

@[expose] def values {α : Type} (f : Env → α → Option Value) (e : Env) (xs : List α) : Option Value :=
  xs.foldlM (fun a x => do
    let b ← f a.env x
    return ⟨b.env,union a.atoms b.atoms⟩) ⟨e,[]⟩

/-- The relevant pure clauses of `do_taint_pe`. Constructor patterns
receive the entire scrutinee set, not componentwise taints. -/
@[expose] def pureAt (s : Scope) : Nat → Env → TypedProfile.Pure → Option Value
  | 0, _, _ => none
  | n+1, e, pe@(.mk _ _ node) => do
    let go := pureAt s n
    match node with
    | .sym x => return ⟨e,← e x.key⟩
    | .val _ | .undef .. | .error .. => return ⟨e,[]⟩
    | .call .. | .impl _ => go e (← s.pureInline pe)
    | .ctor _ ps | .memop _ ps => values go e ps
    | .not p | .convInt _ p => go e p
    | .op _ l r => values go e [l,r]
    | .if_ c l r => values go e [c,l,r]
    | .let_ pat rhs body =>
      let a ← go e rhs
      go (bind a.env a.atoms pat) body
    | .case_ p cs =>
      let a ← go e p
      let bound := cs.foldl (fun b c => bind b a.atoms c.1) a.env
      values go bound (cs.map Prod.snd)
    | _ => none

@[expose] def append (a b : Deps) : Deps := ⟨a.addr ++ b.addr,a.data ++ b.data,a.ctrl ++ b.ctrl⟩

structure Output where
  env : Env
  atoms : Atoms
  deps : Deps

@[expose] def noDeps : Deps := ⟨[],[],[]⟩

@[expose] def gather {α : Type} (f : Env → α → Option Output) (e : Env) (xs : List α) : Option Output :=
  xs.foldlM (fun a x => do
    let b ← f a.env x
    return ⟨b.env,union a.atoms b.atoms,append a.deps b.deps⟩) ⟨e,[],noDeps⟩

/-- Source-driven scalar slice of `do_taint_e`. It does not evaluate guard
activity. The singleton emission lookup names the intermediate load/store;
arm IDs are separately looked up through the scoped cache and map. -/
@[expose] def walk (s : Scope) : Nat → Path → Env → Body → Option Output
  | 0, _, _, _ => none
  | n+1, p, e, .mk _ node => do
    let go := walk s n
    let pe := pureAt s n
    match node with
    | .pure rhs =>
      let a ← pe e rhs
      return ⟨a.env,a.atoms,noDeps⟩
    | .action (.mk _ (.mk _ _ act)) =>
      match act with
      | .load (.mk _ _ (.val (.ctype _))) (.mk _ _ (.sym ptr)) _ =>
        let id ← s.source.leaf p
        return ⟨e,[id],⟨cartesian (← e ptr.key) [id],[],[]⟩⟩
      | .store _ (.mk _ _ (.val (.ctype _))) (.mk _ _ (.sym ptr)) rhs _ =>
        let id ← s.source.leaf p
        let a ← pe e rhs
        return ⟨a.env,[],⟨cartesian (← a.env ptr.key) [id],cartesian a.atoms [id],[]⟩⟩
      | _ => none
    | .sseq pat l r | .wseq pat l r =>
      let a ← go (child p 0) e l
      let b ← go (child p 1) (bind a.env a.atoms pat) r
      return ⟨b.env,b.atoms,append a.deps b.deps⟩
    | .if_ c l r =>
      let ta ← pe e c
      let a ← go (child p 0) ta.env l
      let b ← go (child p 1) a.env r
      let ids := (← s.ids (child p 0)) ++ (← s.ids (child p 1))
      let d := append a.deps b.deps
      return ⟨b.env,union a.atoms b.atoms,{d with ctrl := cartesian ta.atoms ids ++ d.ctrl}⟩
    | .case_ c bs =>
      let a ← pe e c
      let bound := bs.foldl (fun b c => bind b a.atoms c.1) a.env
      let jobs := bs.zipIdx
      let b ← gather (fun st ((_,body),i) => go (child p i) st body) bound jobs
      let ids ← jobs.mapM (fun (_,i) => s.ids (child p i))
      return ⟨b.env,b.atoms,{b.deps with ctrl := cartesian a.atoms ids.flatten ++ b.deps.ctrl}⟩
    | .let_ pat rhs body =>
      let a ← pe e rhs
      go (child p 0) (bind a.env a.atoms pat) body
    | .bound body => go (child p 0) e body
    | .save .. | .run .. => go (child p 0) e (← s.source.expansion p)
    | .unseq bs | .nd bs => gather (fun st (b,i) => go (child p i) st b) e bs.zipIdx
    | _ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint
