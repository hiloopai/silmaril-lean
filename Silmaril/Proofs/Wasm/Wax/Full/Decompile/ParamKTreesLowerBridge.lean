module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBodyElab

@[expose] public section

/-! # Proofs: from elaboration's typed tree to `KTree.LowTyped` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

variable {t : Silmaril.Wasm.IntType}

theorem isEmpty_of_relocHints (l : Loc) (h : Hints) (e : relocHints l h = relocHints l {}) :
    Lower.Hints.isEmpty h = true := by
  obtain ⟨b, f, g⟩ := h
  simp only [relocHints, Option.map_none, Hints.mk.injEq, Option.map_eq_none_iff] at e
  simp [Lower.Hints.isEmpty, e.1, e.2.1, e.2.2]

theorem noHints_of_reloc (l : Loc) {c : KTree t} {i : Instr Loc} (hs : c.Shaped i)
    (h : relocInstr l i = relocInstr l c.wax) : c.NoHints i := by
  induction hs with
  | param k x info hints hx =>
    simp only [relocInstr, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Instr.mk.injEq] at h
    exact isEmpty_of_relocHints l hints h.2.2
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    simp only [KTree.wax, binBody, hop, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr,
      relocDesc, Instr.mk.injEq, InstrDesc.binOp.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, iha h.1.2.1, ihb h.1.2.2⟩
  | rot o a b m finfo fhints ia ib info hints hrot hm ha hb iha ihb =>
    have hbody : (KTree.bin o a b).wax =
        Convert.method (if o == .rotl then "rotl" else "rotr") a.wax [b.wax] := by
      rcases hrot with rfl | rfl <;> rfl
    rw [hbody] at h
    simp only [Convert.method, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
      relocInstrs, Instr.mk.injEq, InstrDesc.call.injEq, InstrDesc.structGet.injEq,
      List.cons.injEq] at h
    exact ⟨iha h.1.1.1.1, ihb h.1.2.1⟩
  | lit b lo lop li lc => cases t <;> trivial
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    simp only [KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
      relocInstrs, Instr.mk.injEq, InstrDesc.call.injEq, List.cons.injEq] at h
    exact ⟨isEmpty_of_relocHints l hints h.2.2, iha h.1.2.1, ihb h.1.2.2.1⟩

theorem valType_typedAt (T : Typing) (base : Nat) (hi : StoreInv T.store base (kVal t))
    {c : KTree t} {i : Instr Loc} (hs : c.Shaped i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + c.cellCount ≤ T.store.nodes.size) :
    T.valType? (c.typedAt i k) = some (ival t) := by
  have hr := KTree.cell_range c k
  have hfb := find_bounds T.store base (kVal t) hi (c.cell k) (by omega) (by omega)
  simp only [Typing.valType?, Typing.types, KTree.typedAt_cells hs k]
  cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, kVal, Convert.numType]

theorem natAbs_eq (z : Int) (h : z < 0) : z.natAbs = (-z).toNat := by omega

theorem natAbs_eq' (z : Int) (h : ¬ z < 0) : z.natAbs = z.toNat := by omega

theorem litTyped_i32 (b : BitVec 32) (lo lop li : Loc) (k : Nat) :
    litTypedOf (litCoreAt b.toInt lo lop li) k =
      typedIntLit b ⟨.neg, lop⟩ (annot #[k] lo) (annot #[k] li) {} {} := by
  unfold litCoreAt typedIntLit typedIntLeaf
  by_cases hb : b.toInt < 0
  · simp [hb, litTypedOf, natAbs_eq _ hb]
  · simp [hb, litTypedOf, natAbs_eq' _ hb]

theorem litTyped_i64 (b : BitVec 64) (lo lop li lc : Loc) (k : Nat) :
    litTypedOf (.mk (.cast (litCoreAt b.toInt lo lop li) (.ascribed .i64)) lc {}) k =
      typedI64Lit b ⟨.neg, lop⟩ (annot #[k] lo) (annot #[k] li) (annot #[k + 1] lc) {} {}
        {} := by
  unfold litCoreAt typedI64Lit typedI64Inner typedI64Leaf
  by_cases hb : b.toInt < 0
  · simp [hb, litTypedOf, natAbs_eq _ hb]
  · simp [hb, litTypedOf, natAbs_eq' _ hb]

/-- A cell of the subtree's range holds `ival t`'s value type. -/
theorem valType_cell (T : Typing) (base : Nat) (hi : StoreInv T.store base (kVal t)) (c : Nat)
    (hb : base ≤ c) (hc : c < T.store.nodes.size) (s : InstrDesc Annot) (lo : Loc) (h : Hints) :
    T.valType? (.mk s (annot #[c] lo) h) = some (ival t) := by
  have hfb := find_bounds T.store base (kVal t) hi c hb hc
  have hcells : (Instr.mk s (annot #[c] lo) h : TypedInstr).info.cells = #[c] := rfl
  simp only [Typing.valType?, Typing.types, hcells]
  cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, kVal, Convert.numType]

theorem lowTyped_typedAt (T : Typing) (base : Nat) (hi : StoreInv T.store base (kVal t))
    {c : KTree t} {i : Instr Loc} (hs : c.Shaped i) (hh : c.NoHints i) (k : Nat)
    (hbase : base ≤ k) (hsize : k + c.cellCount ≤ T.store.nodes.size) :
    KTree.LowTyped T t c (c.typedAt i k) := by
  induction hs generalizing k with
  | param k' x info hints hx =>
    exact .param k' x _ hints hx hh
  | lit b lo lop li lc =>
    cases t with
    | i32 =>
      simp only [KTree.cellCount, litCells] at hsize
      show KTree.LowTyped T .i32 (.lit b) (litTypedOf (litCoreAt b.toInt lo lop li) k)
      erw [litTyped_i32]
      refine .lit32 b _ _ _ {} {} rfl rfl ?_
      unfold typedIntLeaf
      split <;> exact valType_cell T base hi k hbase (by omega) _ _ _
    | i64 =>
      simp only [KTree.cellCount, litCells] at hsize
      show KTree.LowTyped T .i64 (.lit b)
        (litTypedOf (.mk (.cast (litCoreAt b.toInt lo lop li) (.ascribed .i64)) lc {}) k)
      erw [litTyped_i64]
      refine .lit64 b _ _ _ _ {} {} {} rfl rfl rfl ?_
      unfold typedI64Leaf
      split <;> exact valType_cell T base hi k hbase (by omega) _ _ _
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    obtain ⟨hh, hha, hhb⟩ := hh
    simp only [KTree.cellCount] at hsize
    exact .bin o a b op _ _ _ hints hop hh (valType_typedAt T base hi ha k hbase (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cellCount) (by omega) (by omega))
  | rot o a b m finfo fhints ia ib info hints hrot hm ha hb iha ihb =>
    obtain ⟨hha, hhb⟩ := hh
    simp only [KTree.cellCount] at hsize
    have hop : Convert.intBinOp o = none := by rcases hrot with rfl | rfl <;> rfl
    exact .rot o a b m _ _ _ _ {} {} hop hm rfl
      (valType_typedAt T base hi ha k hbase (by omega))
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cellCount) (by omega) (by omega))
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    obtain ⟨hh, hha, hhb⟩ := hh
    simp only [KTree.cellCount] at hsize
    obtain ⟨fd, fl⟩ := f
    simp only at hf
    subst hf
    exact .call j a b fl _ _ chints hints _ _ rfl hh
      (iha hha k hbase (by omega)) (ihb hhb (k + a.cellCount) (by omega) (by omega))

/-- The parser's located body has empty hints. -/
theorem noHints_of_body (c : KTree t) (ib : Instr Loc) (hsh : c.Shaped ib)
    (h : relocInstrs Loc.dummy [ib] = [c.wax]) : c.NoHints ib := by
  simp only [relocInstrs, List.cons.injEq, and_true] at h
  exact noHints_of_reloc Loc.dummy hsh (by rw [h, KTree.relocInstr_dummy_wax c])

/-- **The elaboration premise of the whole profile.** -/
theorem ktreesElabsTo_of_depth (fs : List (String × KFn)) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999) :
    KTreesElabsTo fs := by
  intro T0 T1 Ls hlen hB y hy
  have hz := KTreesBodyElab.mem_zip_of_mem_zipIdx_zip fs Ls 0 y hy
  have hmem : y.1.1 ∈ fs := (List.of_mem_zip hz).1
  obtain ⟨ib, st, hbody, hsh, hel, hsz, hinv, -⟩ :=
    kfnElabs_all (Lower.funcRefsOf (ktreesAstAt fs T0 T1 Ls) false) fs T0 T1 Ls hlen hB hcalls hd
      y hy
  have hh : y.1.1.2.2.NoHints ib :=
    noHints_of_body _ ib hsh (hbody ▸ hB _ hz)
  refine ⟨_, st, hel, lowTyped_typedAt ⟨st, _⟩ 3 hinv hsh hh 3 le_rfl ?_⟩
  show 3 + _ ≤ st.nodes.size
  omega

theorem depth_le_elabDepth (c : KTree t) : c.depth ≤ c.elabDepth := by
  induction c with
  | param _ => simp [KTree.depth, KTree.elabDepth]
  | lit _ => simp [KTree.depth, KTree.elabDepth]
  | bin _ a b iha ihb => simp only [KTree.depth, KTree.elabDepth]; omega
  | call _ a b iha ihb => simp only [KTree.depth, KTree.elabDepth]; omega

/-- **Compile-back of the profile**, from bounds alone. -/
theorem pipeline_ktreesMod_of_depth (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  pipeline_ktreesMod_of_elabsTo fs hlen hnd hcalls
    (fun p hm => by
      have := depth_le_elabDepth p.2.2; have := hd p hm
      simp only [Lower.dispatchFuel]; omega)
    (ktreesElabsTo_of_depth fs hcalls fun p hm => Nat.le_succ_of_le (hd p hm))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge
