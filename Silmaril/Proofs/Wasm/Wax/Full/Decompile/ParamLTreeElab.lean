module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeCode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production elaboration of `LTree` operands

The `OpTree` proof (`ParamOpTreeElabEntry.elabAt_shaped`), with leaves over any of `n` locals.
The leaf step is `elabAt_get_local` for the leaf's binding from `LocalsTypedN`. The node step
reuses the generic `elabAt_binOp_num`/`elabAt_binOp_int` and the store lemmas (`find_bounds`,
`merge_inv`, `inv_widen`, `inv_make`). None of these depend on the leaf type. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem cell_range {n : Nat} (e : LTree n) (c : Nat) :
    c ≤ e.cell c ∧ e.cell c < c + e.leaves := by
  induction e generalizing c with
  | «local» k => simp [LTree.cell, LTree.leaves]
  | bin o a b iha ihb =>
    have := iha c
    simp only [LTree.cell, LTree.leaves]; omega

theorem typedAt_cells {n : Nat} {e : LTree n} {i : Instr Loc} (h : e.Shaped i) (c : Nat) :
    (e.typedAt i c).info.cells = #[e.cell c] := by
  cases h <;> rfl

theorem localsTypedN_transfer {s : State} {t : IValType} {n : Nat} (h : LocalsTypedN s t n)
    (hd : StoreDesc s.store) (st' : Store) (hsize : s.store.nodes.size ≤ st'.nodes.size)
    (hagree : ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]?) :
    LocalsTypedN { s with store := st' } t n := by
  intro k
  obtain ⟨l, hl, hlt, hu⟩ := h k
  have hc : (l.cell : Nat) < s.store.nodes.size := lt_size_of_get _ _ _ hlt
  refine ⟨l, hl, ?_, hu⟩
  show st'.get l.cell = _
  rw [← get_prefix s.store st' hd l.cell hc (Nat.lt_of_lt_of_le hc hsize)
    (fun i hi => (hagree i (Nat.lt_of_le_of_lt hi hc)).symm)]
  exact hlt

/-- **Production elaboration of a shaped `LTree`.** -/
theorem elabAt_shapedL (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {m : Nat} {e : LTree m} {i : Instr Loc}
    (hsh : e.Shaped i) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTypedN s t m → StoreDesc s.store →
      ∃ st', ((elabAt cfg (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  induction hsh with
  | «local» k x info hints hx =>
    intro n _ s hs hd
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype t)).2, ?_, ?_, inv_make _ _ hd, ?_⟩
    · rw [ParamOpTreeElab.elabAt_get_local cfg n x info hints env s l t hl hlt hu]
      rfl
    · simp [Store.make, LTree.leaves]
    · intro j hj
      simp only [Store.make]
      rw [Array.getElem?_push_lt hj, ← Array.getElem?_eq_getElem hj]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [LTree.depth] at hn; omega⟩
    simp only [LTree.depth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha k (by omega) s hs hd
    have hs1 := localsTypedN_transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb k (by omega) { s with store := st1 } hs1 hi1.1
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ t (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.leaves)
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ t hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ t hi2 (b.cell (s.store.nodes.size + a.leaves))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := typedAt_cells ha s.store.nodes.size
    have hcb := typedAt_cells hb (s.store.nodes.size + a.leaves)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.leaves)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size t hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.leaves)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have num := fun (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul) =>
      ParamOpTreeElab.elabAt_binOp_num cfg (k + 1) op ia ib info hints env s _ _ _ _ _ _ t hop ht
        hA hca hB hcb hta htb
    have int := fun (hop : IntCheckOp op.desc) =>
      ParamOpTreeElabInt.elabAt_binOp_int cfg (k + 1) op ia ib info hints env s _ _ _ _ _ _ t hop
        ht hA hca hB hcb hta htb
    simp only [LTree.typedAt, LTree.leaves]
    cases o <;> simp [Convert.intBinOp] at hop
    all_goals first
      | (refine ⟨_, int ?_, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
         · rw [← hop]; trivial
         · rw [hmi.2.1]; omega)
      | exact ⟨st2, num (by simp [← hop]), by omega, hi12, hagree⟩

/-- `StoreInv` on the elaborated store gives the typing facts the lowering consumes. -/
theorem typedInt_of_storeInvL (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat) {m : Nat}
    (e : LTree m) (i : Instr Loc) (c : Nat)
    (hs : e.Shaped i) (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩)
    (hbase : base ≤ c) (hsize : c + e.leaves ≤ T.store.nodes.size) :
    e.TypedInt T t i c := by
  induction hs generalizing c with
  | «local» k x info hints hx => trivial
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    have hsizeA : c + a.leaves ≤ T.store.nodes.size := by
      simp only [LTree.leaves] at hsize ⊢; omega
    have hsizeB : c + a.leaves + b.leaves ≤ T.store.nodes.size := by
      simpa [LTree.leaves, Nat.add_assoc] using hsize
    refine ⟨?_, ?_, ?_⟩
    · have hc : (a.typedAt ia c).info.cells = #[a.cell c] := by cases ha <;> rfl
      simp only [Typing.valType?, Typing.types, hc]
      have hr := cell_range a c
      have hfb := find_bounds T.store base ⟨Convert.numType (.int t), none⟩ hi
        (a.cell c) (by omega) (by omega)
      cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, Convert.numType]
    · exact iha c hbase hsizeA
    · exact ihb (c + a.leaves) (by omega) hsizeB

/-- **Production lowering of a typed `LTree`**: its post-order text code `e.tcode t`, from any
lowering state binding every `x_k`, `k < m`, to itself. The state is unchanged. -/
theorem lowerAt_typedAt_codeL (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType) {m : Nat}
    (hloc : ∀ k : Fin m,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val)) :
    ∀ (n : Nat) (e : LTree m) (i : Instr Loc) (c : Nat), e.depth < n → e.Shaped i →
    e.TypedInt T t i c → e.NoHints i →
    ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (e.tcode t, st) := by
  intro n
  induction n with
  | zero => intro e _ _ hd; omega
  | succ n ih =>
    intro e i c hd hs hty hh
    cases hs with
    | «local» k x info hints hx =>
      have hw' : st.locals.lookup x.desc = some (Convert.localName k.val) := hx ▸ hloc k
      simp only [LTree.NoHints] at hh
      simp only [LTree.typedAt, Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints,
        Lower.attachHintsLast, hh]
      simp [ReaderT.run, StateT.run, read, MonadReader.read,
        MonadReaderOf.read, ReaderT.read, readThe, Lower.liftE, pure, ReaderT.pure,
        StateT.pure, StateT.get, Except.pure, Except.bind, bind, ReaderT.bind,
        StateT.bind, StateT.get, get, getThe, MonadStateOf.get, liftM, monadLift,
        MonadLift.monadLift, MonadLiftT.monadLift, hw', LTree.tcode]
    | bin o a b op ia ib info hints hop ha hb =>
      obtain ⟨hv, hta, htb⟩ := hty
      obtain ⟨hh, hha, hhb⟩ := hh
      simp only [LTree.depth] at hd
      have ea := ih a ia c (by omega) ha hta hha
      have eb := ih b ib (c + a.leaves) (by omega) hb htb hhb
      simp only [ReaderT.run, StateT.run] at ea eb
      simp only [LTree.typedAt, Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints,
        Lower.attachHintsLast, hh]
      have hbo := ParamOpTreeCode.binop_intBinOp o op.desc hop t
      cases t <;>
      simp_all [ReaderT.run, StateT.run, read, MonadReader.read,
        MonadReaderOf.read, ReaderT.read, readThe, Lower.liftE, pure, ReaderT.pure,
        StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind,
        Lower.operandType, LTree.tcode, ival]

/-- A body equal up to locations to a rotation-free `e.wax` is shaped as `e`. -/
theorem shaped_of_reloc (l : Loc) {m : Nat} (e : LTree m) (he : e.NoRot) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l e.wax) : e.Shaped i := by
  induction e generalizing i with
  | «local» k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, LTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i x
    exact .local k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | bin o a b iha ihb =>
    obtain ⟨h1, h2, ha, hb⟩ := he
    obtain ⟨d, info, hints⟩ := i
    cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
      (cases d <;> simp [relocInstr, relocDesc, LTree.wax, binBody, Convert.intBinOp, Convert.mk,
        Instr.noLoc, Instr.ofDesc] at h) <;>
      (rename_i op ia ib
       have hop := congrArg Located.desc h.1.1
       simp only [relocLocated, Convert.L, Located.noLoc] at hop
       exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ha ia h.1.2.1)
         (ihb hb ib h.1.2.2))

/-- A body equal up to locations to a rotation-free `e.wax` carries no hints. -/
theorem noHints_of_reloc (l : Loc) {m : Nat} :
    ∀ (e : LTree m) (i : Instr Loc), e.NoRot →
      relocInstr l i = relocInstr l e.wax → e.NoHints i
  | .local k, .mk d li h, _, H => Param.BoundModuleRelocP.hints_of_reloc (i := .mk d li h) H
  | .bin o a b, .mk d li h, ⟨h1, h2, ha, hb⟩, H => by
    have hh := Param.BoundModuleRelocP.hints_of_reloc (i := .mk d li h)
      (d := (LTree.bin o a b).wax.desc) (by
        rw [H]; cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    have H' := H
    cases o <;> try (first | exact absurd rfl h1 | exact absurd rfl h2)
    all_goals
      simp only [LTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc, relocInstr] at H'
      injection H' with hd _ _
      revert hd
      cases d <;> intro hd <;> simp only [relocDesc, reduceCtorEq] at hd
      injection hd with _ hA hB
      exact ⟨hh, noHints_of_reloc l a _ ha hA, noHints_of_reloc l b _ hb hB⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab
