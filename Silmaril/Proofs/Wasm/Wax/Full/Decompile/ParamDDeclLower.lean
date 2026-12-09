module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Namespace.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEntry
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTreeLowerCompose
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: lowering of the declared locals' declarations

See `Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Thms` for the statements.
* Freshness: `localName_not_reserved` compares the first two characters (`x_`) with every reserved
  word; `lowerEntry_treeSign_ns` evaluates the entry namespace by `decide +kernel`.
* `lowerAt_typedDecl` unfolds the lowering's `let_ pats none` arm once (`lowerAt` at `n + 1` is
  `lowerDescWith` by `rfl`).
* `mapM_typedDecls` is by induction on the declarations, carrying freshness through `declStep`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem localName_take (k : Nat) : (Convert.localName k).toList.take 2 = ['x', '_'] := by
  simp [Convert.localName, String.toList_append]
  rfl

theorem reserved_take : ∀ w ∈ Lower.reservedWords, w.toList.take 2 ≠ ['x', '_'] := by
  decide

theorem localName_not_reserved (k : Nat) : Convert.localName k ∉ Lower.reservedWords := by
  intro h
  exact reserved_take _ h (localName_take k)

/-- The function-entry namespace of `treeSign t`: the two parameters, then the reserved words. -/
theorem lowerEntry_treeSign_ns (t : Silmaril.Wasm.IntType) :
    (Fragment.lowerEntry none (treeSign t).params).ns.existing =
      (Convert.localName 1, 1) :: (Convert.localName 0, 1) :: Lower.reservedWords.map (·, 1) := by
  simp only [treeSign, ParamOpTreeEntry.localName_zero, ParamOpTreeEntry.localName_one]
  cases t <;> decide +kernel

/-- **Lowering one typed declaration** of a fresh name: no code; the name is allocated
unrenamed and bound to itself. -/
theorem lowerAt_typedDecl (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (n : Nat) (t : Silmaril.Wasm.IntType) (k : Nat) (x : Ident) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (hhs : Lower.Hints.isEmpty hints = true)
    (hfresh : st.ns.existing.lookup (Convert.localName k) = none) :
    ((Lower.lowerAt lanes (n + 1)
        (typedDeclAt (.mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info hints))).run
        T).run st = .ok ([], declStep st (Convert.localName k) (tval t)) := by
  rw [show Lower.lowerAt lanes (n + 1)
      (typedDeclAt (.mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info hints)) =
      (do
        let code ← Lower.lowerDescWith lanes (Lower.lowerAt lanes n)
          (typedDeclAt (.mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info hints))
        Lower.liftE (Lower.attachHintsLast (← read).info.remap hints code)) from rfl]
  unfold Lower.lowerDescWith
  cases t <;>
  simp [typedDeclAt, Instr.desc, hx, Lower.allocLocal, Lower.bindName, Lower.Namespace.add,
    hfresh, Lower.valType, Convert.numType, declStep, tval, Lower.liftE, Lower.attachHintsLast,
    hhs, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
    MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, monadLift, MonadLift.monadLift, liftM,
    get, getThe, MonadStateOf.get, StateT.get,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.forIn_cons, List.forIn_nil]

theorem declsFrom_ns (ty : Target.TValType) :
    ∀ (ks : List Nat) (st : Lower.LState), (declsFrom st ty ks).ns.existing =
      ks.reverse.map (fun k => (Convert.localName k, 1)) ++ st.ns.existing
  | [], _ => rfl
  | k :: ks, st => by simp [declsFrom, declsFrom_ns ty ks, declStep]

theorem declsFrom_locals (ty : Target.TValType) :
    ∀ (ks : List Nat) (st : Lower.LState), (declsFrom st ty ks).locals =
      ks.reverse.map (fun k => (Convert.localName k, Convert.localName k)) ++ st.locals
  | [], _ => rfl
  | k :: ks, st => by simp [declsFrom, declsFrom_locals ty ks, declStep]

theorem declsFrom_allocated (ty : Target.TValType) :
    ∀ (ks : List Nat) (st : Lower.LState), (declsFrom st ty ks).allocated =
      ks.reverse.map (fun k => (some (Convert.localName k), ty)) ++ st.allocated
  | [], _ => rfl
  | k :: ks, st => by simp [declsFrom, declsFrom_allocated ty ks, declStep]

theorem lookup_names_none (x : Nat) :
    ∀ (ks : List Nat), x ∉ ks →
      (ks.map (fun k => (Convert.localName k, 1))).lookup (Convert.localName x) = none
  | [], _ => rfl
  | k :: ks, h => by
    have hne : Convert.localName x ≠ Convert.localName k := fun he =>
      h (by rw [Param.DResolveP.localName_inj he]; simp)
    simp only [List.map_cons, List.lookup_cons, beq_false_of_ne hne]
    exact lookup_names_none x ks (fun hm => h (by simp [hm]))

/-- **Lowering the typed declarations**, each of a name fresh in the namespace, in order: no
code, and the lowering state `declsFrom st (tval t) ks`. -/
theorem mapM_typedDecls (lanes : List Lower.LowerLane) (T : Typing) (t : Silmaril.Wasm.IntType) :
    ∀ (ks : List Nat) (ds : List (Instr Loc)) (st : Lower.LState),
      List.Forall₂ (DeclShaped t) ks ds → ks.Nodup →
      (∀ k ∈ ks, st.ns.existing.lookup (Convert.localName k) = none) →
      (((ds.map typedDeclAt).mapM (Lower.lowerWith lanes)).run T).run st =
        .ok (ds.map (fun _ => []), declsFrom st (tval t) ks)
  | [], [], st, .nil, _, _ => by simp [declsFrom, ReaderT.run, StateT.run, pure, ReaderT.pure,
      StateT.pure, Except.pure]
  | k :: ks, d :: ds, st, .cons hd hrest, hnd, hfr => by
    obtain ⟨x, info, hints, rfl, hx, hhs⟩ := hd
    have h1 := lowerAt_typedDecl lanes T st 99999 t k x info hints hx hhs (hfr k (by simp))
    have hnd' := List.nodup_cons.mp hnd
    have h2 := mapM_typedDecls lanes T t ks ds (declStep st (Convert.localName k) (tval t)) hrest
      hnd'.2 (fun k' hk' => by
        have hne : Convert.localName k' ≠ Convert.localName k := fun he =>
          hnd'.1 (by rw [← Param.DResolveP.localName_inj he]; exact hk')
        simp only [declStep, List.lookup_cons, beq_false_of_ne hne]
        exact hfr k' (by simp [hk']))
    simp only [ReaderT.run, StateT.run] at h1 h2
    simp only [List.map_cons, List.mapM_cons, ReaderT.run, StateT.run, bind, ReaderT.bind,
      StateT.bind, Except.bind, Lower.lowerWith, Lower.dispatchFuel]
    rw [show (100000 : Nat) = 99999 + 1 from rfl, h1]
    simp only
    rw [h2]
    rfl

theorem lookup_map_one_none (a : String) :
    ∀ (l : List String), a ∉ l → (l.map (·, 1)).lookup a = none
  | [], _ => rfl
  | w :: l, h => by
    have hne : a ≠ w := fun he => h (by simp [he])
    simp only [List.map_cons, List.lookup_cons, beq_false_of_ne hne]
    exact lookup_map_one_none a l (fun hm => h (by simp [hm]))

theorem dDeclIdx_nodup (nl : Nat) : (dDeclIdx nl).Nodup :=
  (List.nodup_range).map (fun _ _ h => by omega)

theorem mem_dDeclIdx {nl k : Nat} : k ∈ dDeclIdx nl ↔ 2 ≤ k ∧ k < 2 + nl := by
  simp only [dDeclIdx, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨k - 2, by omega, by omega⟩

/-- Every declared name is fresh in the function-entry namespace of `treeSign t`. -/
theorem fresh_entry (t : Silmaril.Wasm.IntType) (nl : Nat) :
    ∀ k ∈ dDeclIdx nl,
      (Fragment.lowerEntry none (treeSign t).params).ns.existing.lookup (Convert.localName k) =
        none := by
  intro k hk
  have h2 := (mem_dDeclIdx.mp hk).1
  rw [lowerEntry_treeSign_ns]
  have h0 : Convert.localName k ≠ Convert.localName 0 := fun he =>
    by have := Param.DResolveP.localName_inj he; omega
  have h1 : Convert.localName k ≠ Convert.localName 1 := fun he =>
    by have := Param.DResolveP.localName_inj he; omega
  simp only [List.lookup_cons, beq_false_of_ne h0, beq_false_of_ne h1]
  exact lookup_map_one_none _ _ (localName_not_reserved k)

theorem lookup_self_mem (x : Nat) (rest : List (String × String)) :
    ∀ (ks : List Nat), x ∈ ks →
      ((ks.map fun k => (Convert.localName k, Convert.localName k)) ++ rest).lookup
        (Convert.localName x) = some (Convert.localName x)
  | [], h => by simp at h
  | k :: ks, h => by
    by_cases he : Convert.localName x = Convert.localName k
    · simp only [List.map_cons, List.cons_append, List.lookup_cons, he, beq_self_eq_true]
    · simp only [List.map_cons, List.cons_append, List.lookup_cons, beq_false_of_ne he]
      exact lookup_self_mem x rest ks (by
        rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl he
        · exact h)

theorem lookup_self_not_mem (x : Nat) (rest : List (String × String)) :
    ∀ (ks : List Nat), x ∉ ks →
      ((ks.map fun k => (Convert.localName k, Convert.localName k)) ++ rest).lookup
        (Convert.localName x) = rest.lookup (Convert.localName x)
  | [], _ => rfl
  | k :: ks, h => by
    have hne : Convert.localName x ≠ Convert.localName k := fun he =>
      h (by rw [Param.DResolveP.localName_inj he]; simp)
    simp only [List.map_cons, List.cons_append, List.lookup_cons, beq_false_of_ne hne]
    exact lookup_self_not_mem x rest ks (fun hm => h (by simp [hm]))

/-- **The declarations from the function entry**: no code; the allocated locals, in declaration
order, are `x_2, …, x_{nl+1}` at `tval t`; and every local `x_k`, `k < 2 + nl`, is bound to
itself. -/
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
        (dDeclIdx nl)).locals.lookup (Convert.localName k) = some (Convert.localName k) := by
  refine ⟨mapM_typedDecls lanes T t _ ds _ hds (dDeclIdx_nodup nl) (fresh_entry t nl), ?_, ?_⟩
  · rw [declsFrom_allocated, Param.TreeLowerComposeP.entry_alloc]
    simp [dDeclIdx, List.map_reverse]
  · intro k hk
    rw [declsFrom_locals]
    by_cases h2 : 2 ≤ k
    · exact lookup_self_mem k _ _ (List.mem_reverse.mpr (mem_dDeclIdx.mpr ⟨h2, hk⟩))
    · rw [lookup_self_not_mem k _ _ (fun hm => h2 (mem_dDeclIdx.mp (List.mem_reverse.mp hm)).1)]
      exact lowerEntry_treeSign_lookup t ⟨k, by omega⟩

/-- **A relocated declaration.** A statement equal up to locations to the decompiler's
declaration `(DStmt.decl k).wax t` is `DeclShaped t k`. -/
theorem declShaped_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Nat) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((DStmt.decl k).wax t)) : DeclShaped t k j := by
  have hh := Param.BoundModuleRelocP.hints_of_reloc (d := .let_ [(some (Convert.ident
    (Convert.localName k)), some (Convert.numType (.int t)))] none) h
  obtain ⟨d, info, hints⟩ := j
  simp only [DStmt.wax, Convert.mk, Instr.noLoc, relocInstr] at h
  injection h with hd _ _
  cases d <;> simp only [relocDesc, reduceCtorEq] at hd
  rename_i ps init
  injection hd with hps hinit
  cases init with
  | some _ => simp [relocOptInstr] at hinit
  | none =>
    rcases ps with _ | ⟨⟨n, ty⟩, _ | ⟨_, _⟩⟩ <;> simp at hps
    rcases n with _ | x <;> rcases ty with _ | ty <;> simp at hps
    obtain ⟨hx, hty⟩ := hps
    refine ⟨x, info, hints, ?_, ?_, hh⟩
    · cases t <;> cases ty <;> simp_all [relocValType, Convert.numType]
    · simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hx

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDDeclLower
