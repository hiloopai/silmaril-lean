module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Namespace.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower

@[expose] public section

/-! # Declared locals: production lowering of the declarations, with fresh names

This is the first stage toward `Task.lowerD` (declared locals, `DFn`). It covers the lowering of
the declarations `let x_k: T;`, `k = 2, …, nl + 1`, at any source locations.

* **Name freshness.** `localName_not_reserved`: no `x_k` is a reserved word.
  `lowerEntry_treeSign_ns`: the function-entry namespace of `treeSign t` holds `x_1`, `x_0` and
  the reserved words. So `fresh_entry`: every declared name `x_k`, `k ≥ 2`, is fresh there.
* **One declaration** (`lowerAt_typedDecl`). Production `lowerAt` on the typed declaration of a
  fresh name emits no code. `Namespace.add` keeps the name, so the local is allocated as `x_k`
  itself at `tval t`, and `x_k` is bound to it. The state is `declStep`.
* **The declarations in order** (`mapM_typedDecls`, `declsFrom_*`). With distinct, fresh names,
  production `lowerWith` maps them to empty code and the state `declsFrom st (tval t) ks`. That
  state's namespace, bindings and allocated locals are the declared ones (most recent first) in
  front of `st`'s.
* **From the function entry** (`mapM_dDecls_entry`). For the declarations `x_2, …, x_{nl+1}`:
  * the allocated locals, in declaration order, are `x_{2+j} : tval t` for `j < nl`, which is
    `dLocals f`'s shape;
  * every `x_k` with `k < 2 + nl` is bound to itself.

  These are what the located driver (`lowerModule_boundModuleAstAt_of`) and the later writes and
  read need.
* `declShaped_of_reloc`: a statement relocation-equal to the decompiler's declaration
  `(DStmt.decl k).wax t` is `DeclShaped t k`.

**Not covered here:** the elaboration of the declarations, and writes and reads of declared
locals (the next stage), and `Task.lowerD` itself. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- No `x_k` is a reserved word. -/
theorem localName_not_reserved (k : Nat) : Convert.localName k ∉ Lower.reservedWords :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.localName_not_reserved k

/-- The function-entry namespace of `treeSign t`. -/
theorem lowerEntry_treeSign_ns (t : Silmaril.Wasm.IntType) :
    (Fragment.lowerEntry none (treeSign t).params).ns.existing =
      (Convert.localName 1, 1) :: (Convert.localName 0, 1) :: Lower.reservedWords.map (·, 1) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.lowerEntry_treeSign_ns t

/-- Every declared name is fresh in the function-entry namespace. -/
theorem fresh_entry (t : Silmaril.Wasm.IntType) (nl : Nat) :
    ∀ k ∈ dDeclIdx nl,
      (Fragment.lowerEntry none (treeSign t).params).ns.existing.lookup (Convert.localName k) =
        none :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.fresh_entry t nl

/-- **Lowering one typed declaration** of a fresh name. -/
theorem lowerAt_typedDecl (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (n : Nat) (t : Silmaril.Wasm.IntType) (k : Nat) (x : Ident) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (hhs : Lower.Hints.isEmpty hints = true)
    (hfresh : st.ns.existing.lookup (Convert.localName k) = none) :
    ((Lower.lowerAt lanes (n + 1)
        (typedDeclAt (.mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info hints))).run
        T).run st = .ok ([], declStep st (Convert.localName k) (tval t)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.lowerAt_typedDecl lanes T st n t k x info hints
    hx hhs hfresh

theorem declsFrom_ns (ty : Target.TValType) (ks : List Nat) (st : Lower.LState) :
    (declsFrom st ty ks).ns.existing =
      ks.reverse.map (fun k => (Convert.localName k, 1)) ++ st.ns.existing :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.declsFrom_ns ty ks st

theorem declsFrom_locals (ty : Target.TValType) (ks : List Nat) (st : Lower.LState) :
    (declsFrom st ty ks).locals =
      ks.reverse.map (fun k => (Convert.localName k, Convert.localName k)) ++ st.locals :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.declsFrom_locals ty ks st

theorem declsFrom_allocated (ty : Target.TValType) (ks : List Nat) (st : Lower.LState) :
    (declsFrom st ty ks).allocated =
      ks.reverse.map (fun k => (some (Convert.localName k), ty)) ++ st.allocated :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.declsFrom_allocated ty ks st

/-- **Lowering the typed declarations** of distinct fresh names, in order. -/
theorem mapM_typedDecls (lanes : List Lower.LowerLane) (T : Typing) (t : Silmaril.Wasm.IntType)
    (ks : List Nat) (ds : List (Instr Loc)) (st : Lower.LState)
    (hds : List.Forall₂ (DeclShaped t) ks ds) (hnd : ks.Nodup)
    (hfr : ∀ k ∈ ks, st.ns.existing.lookup (Convert.localName k) = none) :
    (((ds.map typedDeclAt).mapM (Lower.lowerWith lanes)).run T).run st =
      .ok (ds.map (fun _ => []), declsFrom st (tval t) ks) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.mapM_typedDecls lanes T t ks ds st hds hnd hfr

/-- **The declarations `x_2, …, x_{nl+1}` from the function entry.** -/
theorem mapM_dDecls_entry (lanes : List Lower.LowerLane) (T : Typing) (t : Silmaril.Wasm.IntType)
    (nl : Nat) (ds : List (Instr Loc)) (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds) :
    (((ds.map typedDeclAt).mapM (Lower.lowerWith lanes)).run T).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ds.map (fun _ => []),
        declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl)) ∧
    (declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t)
        (dDeclIdx nl)).allocated.reverse =
      (List.range nl).map (fun j => (some (Convert.localName (2 + j)), tval t)) ∧
    ∀ k, k < 2 + nl →
      (declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t)
        (dDeclIdx nl)).locals.lookup (Convert.localName k) = some (Convert.localName k) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.mapM_dDecls_entry lanes T t nl ds hds

/-- **A relocated declaration** is `DeclShaped`. -/
theorem declShaped_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Nat) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((DStmt.decl k).wax t)) : DeclShaped t k j :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower.declShaped_of_reloc l t k j h

end Silmaril.Wasm.Wax.Full.Decompile.Param
