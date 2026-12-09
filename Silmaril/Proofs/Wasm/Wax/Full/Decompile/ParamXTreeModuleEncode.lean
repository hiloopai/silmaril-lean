module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms
public import Silmaril.Wasm.Binary.Core.Modules

@[expose] public section

/-! # Proofs: the production encoder on the whole module `xtreesModL fs`

Generic envelope facts first (`encSection`, `encList`/`encVec`, `encName`), then one lemma per
entry kind (type, function, export, code), then the four section bodies of `xtreesModL fs`,
then the data-count admission and the bind chain of `encodeModuleWith?`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-! ## Sums -/

theorem le_sum_map {α : Type} (g : α → Nat) {x : α} :
    ∀ {xs : List α}, x ∈ xs → g x ≤ (xs.map g).sum
  | _ :: xs, .head _ => by simp
  | _ :: xs, .tail _ h => by
    have := le_sum_map g h
    simp only [List.map_cons, List.sum_cons]
    omega

theorem mul_length_le_sum_map {α : Type} (g : α → Nat) (c : Nat) (h : ∀ a, c ≤ g a) :
    ∀ xs : List α, c * xs.length ≤ (xs.map g).sum
  | [] => by simp
  | a :: xs => by
    have := mul_length_le_sum_map g c h xs
    have := h a
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem sum_map_le {α : Type} (g g' : α → Nat) :
    ∀ xs : List α, (∀ a ∈ xs, g a ≤ g' a) → (xs.map g).sum ≤ (xs.map g').sum
  | [], _ => by simp
  | a :: xs, h => by
    have := sum_map_le g g' xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_const {α : Type} : ∀ (xs : List α) (c : Nat), (xs.map fun _ => c).sum = c * xs.length
  | [], _ => by simp
  | _ :: xs, c => by
    have := sum_map_const xs c
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-! ## Envelope -/

theorem encU32_ok {n : Nat} (h : n < 2 ^ 32) : encU32 n = .ok (encU n) := by
  simp only [encU32, h, ↓reduceIte]
  rfl

theorem encU_small {n : Nat} (h : n < 128) : encU n = [UInt8.ofNat n] := by
  rw [encU.eq_1]
  simp [h]

theorem encSection_ok {n : UInt8} {c : Nat} {body : List UInt8} (hc : c ≠ 0)
    (h : body.length < 2 ^ 32) :
    encSection n c body = .ok ([n] ++ encU body.length ++ body) := by
  simp only [encSection, hc, ↓reduceIte, encU32_ok h, ok_bind, pure_ok]

theorem encSection_ok_any {n : UInt8} {c : Nat} {body : List UInt8}
    (h : body.length < 2 ^ 32) : ∃ out, encSection n c body = .ok out := by
  by_cases hc : c = 0
  · subst hc
    exact ⟨[], rfl⟩
  · exact ⟨_, encSection_ok hc h⟩

theorem encList_le {α : Type} (f : α → Except String (List UInt8)) (g : α → Nat) :
    ∀ xs : List α, (∀ a ∈ xs, ∃ b, f a = .ok b ∧ b.length ≤ g a) →
      ∃ bs, encList f xs = .ok bs ∧ bs.length ≤ (xs.map g).sum
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: xs, h => by
    obtain ⟨b, hb, lb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs, lbs⟩ := encList_le f g xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨b ++ bs, ?_, ?_⟩
    · simp only [encList, hb, hbs, ok_bind, pure_ok]
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega

theorem encVec_le {α : Type} (f : α → Except String (List UInt8)) (g : α → Nat)
    (xs : List α) (hlen : xs.length < 2 ^ 32)
    (h : ∀ a ∈ xs, ∃ b, f a = .ok b ∧ b.length ≤ g a) :
    ∃ bs, encList f xs = .ok bs ∧ encVec f xs = .ok (encU xs.length ++ bs) ∧
      bs.length ≤ (xs.map g).sum ∧ (encU xs.length ++ bs).length ≤ 5 + (xs.map g).sum := by
  obtain ⟨bs, hbs, lbs⟩ := encList_le f g xs h
  refine ⟨bs, hbs, ?_, lbs, ?_⟩
  · simp only [encVec, encU32_ok hlen, hbs, ok_bind, pure_ok]
  · have := encU_length_le_five hlen
    simp only [List.length_append]
    omega

theorem utf8_length (s : String) : s.toUTF8.data.toList.length = s.utf8ByteSize := by
  rw [Array.length_toList]
  simp

theorem encName_eq (s : String) (h : s.utf8ByteSize < 2 ^ 32) :
    encName s = .ok (encU s.utf8ByteSize ++ s.toUTF8.data.toList) ∧
      (encU s.utf8ByteSize ++ s.toUTF8.data.toList).length ≤ s.utf8ByteSize + 5 := by
  have hl := utf8_length s
  refine ⟨?_, ?_⟩
  · simp only [encName, hl, encU32_ok h, ok_bind, pure_ok]
  · have := encU_length_le_five h
    simp only [List.length_append, hl]
    omega

theorem encIdx_length_le {k : IndexKind} (x : Idx k) : (encIdx x).length ≤ 5 :=
  encU_length_le_five x.value.isLt

/-- The generic lemma over a mapped and indexed list, the shape of `bfnMod`'s functions and
exports. -/
theorem encList_zipIdx_le {α γ β : Type} (f : β → Except String (List UInt8)) (h : γ → α)
    (F : α × Nat → β) (g : γ → Nat) :
    ∀ (xs : List γ) (k : Nat), (∀ c ∈ xs, ∀ i, ∃ b, f (F (h c, i)) = .ok b ∧ b.length ≤ g c) →
      ∃ bs, encList f (((xs.map h).zipIdx k).map F) = .ok bs ∧ bs.length ≤ (xs.map g).sum
  | [], _, _ => ⟨[], rfl, by simp⟩
  | c :: xs, k, hx => by
    obtain ⟨b, hb, lb⟩ := hx c (List.mem_cons_self ..) k
    obtain ⟨bs, hbs, lbs⟩ :=
      encList_zipIdx_le f h F g xs (k + 1) (fun x hm i => hx x (List.mem_cons_of_mem _ hm) i)
    refine ⟨b ++ bs, ?_, ?_⟩
    · simp only [List.map_cons, List.zipIdx_cons, encList, hb, hbs, ok_bind, pure_ok]
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega

/-! ## Entries -/

theorem encList_valType_nums : ∀ l : List NumType,
    encList encValType (l.map ValType.num) = .ok (l.map numTypeByte)
  | [] => rfl
  | v :: l => by
    simp only [List.map_cons, encList, encValType_num, encList_valType_nums l, ok_bind, pure_ok,
      List.singleton_append]

theorem encRecType_sigRec (s : NumSig) (h : s.1.length < 2 ^ 32) :
    encRecType (sigRec s) =
      .ok ([0x60] ++ (encU s.1.length ++ s.1.map numTypeByte) ++
        (encU 1 ++ [numTypeByte s.2])) := by
  have h1 : encVec encValType [ValType.num s.2] = .ok (encU 1 ++ [numTypeByte s.2]) := by
    simp only [encVec, List.length_singleton, encU32_ok (show 1 < 2 ^ 32 by decide), encList,
      encValType_num, ok_bind, pure_ok, List.append_nil]
  have hp : encVec encValType (s.1.map ValType.num) =
      .ok (encU s.1.length ++ s.1.map numTypeByte) := by
    simp only [encVec, List.length_map, encU32_ok h, encList_valType_nums, ok_bind, pure_ok]
  show encFuncType ⟨s.1.map (.num ·), [.num s.2]⟩ = _
  simp only [encFuncType, hp, h1, ok_bind, pure_ok]

theorem encRecType_sigRec_le (s : NumSig) (h : s.1.length < 2 ^ 32) :
    ∃ b, encRecType (sigRec s) = .ok b ∧ b.length ≤ xTypeEntryBound s := by
  refine ⟨_, encRecType_sigRec s h, ?_⟩
  have := encU_length_le_five h
  have h1 : (encU 1).length = 1 := by rw [encU_small (by decide)]; rfl
  simp only [List.length_append, List.length_map, List.length_singleton, h1, xTypeEntryBound]
  omega

theorem encExport_func_le (nm : String) (x : FuncIdx) (h : nm.utf8ByteSize < 2 ^ 32) :
    ∃ b, encExport ⟨nm, .func x⟩ = .ok b ∧ b.length ≤ xExportEntryBound nm := by
  obtain ⟨hn, ln⟩ := encName_eq nm h
  refine ⟨(encU nm.utf8ByteSize ++ nm.toUTF8.data.toList) ++ ([0x00] ++ encIdx x), ?_, ?_⟩
  · simp only [encExport, hn, ok_bind, pure_ok]
  · have := encIdx_length_le x
    simp only [List.length_append, List.length_singleton] at ln ⊢
    simp only [xExportEntryBound]
    omega

/-- One code entry: production's locals-count guard, the locals premise, the expression of
`XTreeEncode`, then the `encU32` payload guard. -/
theorem encCode_xfn_le (f : XFnL) (ti : TypeIdx) (hlen : f.locals.length < 2 ^ 32)
    (hloc : ∃ lb, encLocals (f.locals.map ValType.num) = .ok lb ∧ lb.length ≤ localsBound f.locals)
    (hws : xsetsEncOk f.sets = true) (hb : f.body.encOk = true)
    (hsize : localsBound f.locals + xsetsBound f.sets + xBound f.body + 1 < 2 ^ 32) :
    ∃ b, encCode (Func.mk ti (f.locals.map ValType.num) f.toB.code) = .ok b ∧
      b.length ≤ xCodeEntryBound f := by
  obtain ⟨lb, hl, ll⟩ := hloc
  obtain ⟨is, his, lis⟩ := encInstrs_xfn_bound f hws hb
  have he : encExpr f.toB.code = .ok (is ++ [0x0B]) := by
    simp only [encExpr, his, ok_bind, pure_ok]
  have hpay : (lb ++ (is ++ [0x0B])).length < 2 ^ 32 := by
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨_, encCode_eq_of_parts (f := Func.mk ti (f.locals.map ValType.num) f.toB.code) hl he
    (by simpa using hlen) hpay, ?_⟩
  have := encU_length_le_five hpay
  simp only [List.length_append, List.length_singleton] at this hpay ⊢
  simp only [xCodeEntryBound]
  omega

/-! ## The four sections of `xtreesModL fs` -/

theorem xtreesModL_types (fs : List (String × XFnL)) :
    (xtreesModL fs).types = fs.map fun p => sigRec p.2.sig := by
  simp only [xtreesModL, bfnMod, List.map_map]
  rfl

theorem xtreesModL_funcs (fs : List (String × XFnL)) :
    (xtreesModL fs).funcs = ((fs.map fun p => (p.1, p.2.toB)).zipIdx 0).map fun (p, i) =>
      Func.mk ⟨Convert.idx i⟩ (p.2.locals.map ValType.num) p.2.code := rfl

theorem xtreesModL_exports (fs : List (String × XFnL)) :
    (xtreesModL fs).exports = ((fs.map fun p => (p.1, p.2.toB)).zipIdx 0).map fun (p, i) =>
      (⟨p.1, .func (fidx i)⟩ : Export) := rfl

theorem xtreesModL_types_length (fs : List (String × XFnL)) :
    (xtreesModL fs).types.length = fs.length := by
  simp [xtreesModL_types]

theorem xtreesModL_funcs_length (fs : List (String × XFnL)) :
    (xtreesModL fs).funcs.length = fs.length := by
  simp [xtreesModL_funcs]

theorem xtreesModL_exports_length (fs : List (String × XFnL)) :
    (xtreesModL fs).exports.length = fs.length := by
  simp [xtreesModL_exports]

theorem encList_map_le {α γ : Type} (f : α → Except String (List UInt8)) (h : γ → α)
    (g : γ → Nat) :
    ∀ xs : List γ, (∀ c ∈ xs, ∃ b, f (h c) = .ok b ∧ b.length ≤ g c) →
      ∃ bs, encList f (xs.map h) = .ok bs ∧ bs.length ≤ (xs.map g).sum
  | [], _ => ⟨[], rfl, by simp⟩
  | c :: xs, hx => by
    obtain ⟨b, hb, lb⟩ := hx c (List.mem_cons_self ..)
    obtain ⟨bs, hbs, lbs⟩ :=
      encList_map_le f h g xs (fun x hm => hx x (List.mem_cons_of_mem _ hm))
    refine ⟨b ++ bs, ?_, ?_⟩
    · simp only [List.map_cons, encList, hb, hbs, ok_bind, pure_ok]
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega

/-- The type-section body. -/
theorem typeSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hsig : ∀ p ∈ fs, p.2.sig.1.length < 2 ^ 32) :
    ∃ bs, encVec encRecType (xtreesModL fs).types = .ok bs ∧ bs.length ≤ xModTypeBound fs := by
  rw [xtreesModL_types]
  obtain ⟨bs, hbs, lbs⟩ := encList_map_le encRecType (fun p : String × XFnL => sigRec p.2.sig)
    (fun p => xTypeEntryBound p.2.sig) fs (fun p hp => encRecType_sigRec_le p.2.sig (hsig p hp))
  refine ⟨encU fs.length ++ bs, ?_, ?_⟩
  · simp only [encVec, List.length_map, encU32_ok hlen, hbs, ok_bind, pure_ok]
  · have := encU_length_le_five hlen
    simp only [List.length_append, xModTypeBound]
    omega

/-- The function-section body: one type index per function. -/
theorem funcSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32) :
    ∃ bs, encVec (fun f : Func => pure (encIdx f.type)) (xtreesModL fs).funcs = .ok bs ∧
      bs.length ≤ xModFuncBound fs := by
  rw [xtreesModL_funcs]
  obtain ⟨bs, hbs, lbs⟩ := encList_zipIdx_le (fun f : Func => pure (encIdx f.type))
    (fun p : String × XFnL => (p.1, p.2.toB))
    (fun x => Func.mk ⟨Convert.idx x.2⟩ (x.1.2.locals.map ValType.num) x.1.2.code) (fun _ => 5) fs 0
    (fun _ _ i => ⟨_, rfl, encIdx_length_le _⟩)
  refine ⟨encU fs.length ++ bs, ?_, ?_⟩
  · simp only [encVec, List.length_map, List.length_zipIdx, encU32_ok hlen, hbs, ok_bind]
    rfl
  · have := encU_length_le_five hlen
    have h5 := sum_map_const fs 5
    simp only [List.length_append, xModFuncBound]
    omega

/-- The export-section body: every function under its name. -/
theorem exportSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hnames : ∀ p ∈ fs, p.1.utf8ByteSize < 2 ^ 32) :
    ∃ bs, encVec encExport (xtreesModL fs).exports = .ok bs ∧
      bs.length ≤ xModExportBound fs := by
  rw [xtreesModL_exports]
  obtain ⟨bs, hbs, lbs⟩ := encList_zipIdx_le encExport
    (fun p : String × XFnL => (p.1, p.2.toB))
    (fun x => (⟨x.1.1, .func (fidx x.2)⟩ : Export)) (fun p => xExportEntryBound p.1) fs 0
    (fun p hp i => encExport_func_le p.1 (fidx i) (hnames p hp))
  refine ⟨encU fs.length ++ bs, ?_, ?_⟩
  · simp only [encVec, List.length_map, List.length_zipIdx, encU32_ok hlen, hbs, ok_bind,
      pure_ok]
  · have := encU_length_le_five hlen
    simp only [List.length_append, xModExportBound]
    omega

/-- The code-section body. -/
theorem codeSection (fs : List (String × XFnL)) (hlen : fs.length < 2 ^ 32)
    (hlocs : ∀ p ∈ fs, p.2.locals.length < 2 ^ 32)
    (hloc : ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals)
    (henc : xModEncOk fs = true)
    (hsize : ∀ p ∈ fs, localsBound p.2.locals + xsetsBound p.2.sets + xBound p.2.body + 1 < 2 ^ 32) :
    ∃ bs, encVec encCode (xtreesModL fs).funcs = .ok bs ∧ bs.length ≤ xModCodeBound fs := by
  rw [xtreesModL_funcs]
  have hok : ∀ p ∈ fs, xsetsEncOk p.2.sets = true ∧ p.2.body.encOk = true := by
    intro p hp
    have := List.all_eq_true.1 henc p hp
    simpa using this
  obtain ⟨bs, hbs, lbs⟩ := encList_zipIdx_le encCode
    (fun p : String × XFnL => (p.1, p.2.toB))
    (fun x => Func.mk ⟨Convert.idx x.2⟩ (x.1.2.locals.map ValType.num) x.1.2.code)
    (fun p => xCodeEntryBound p.2) fs 0
    (fun p hp i => encCode_xfn_le p.2 _ (hlocs p hp) (hloc p hp) (hok p hp).1 (hok p hp).2
      (hsize p hp))
  refine ⟨encU fs.length ++ bs, ?_, ?_⟩
  · simp only [encVec, List.length_map, List.length_zipIdx, encU32_ok hlen, hbs, ok_bind,
      pure_ok]
  · have := encU_length_le_five hlen
    simp only [List.length_append, xModCodeBound]
    omega

/-! ## The data-count admission -/

theorem flatMap_attach_dataIdxs (l : List Instr) :
    (l.attach.flatMap fun i => Instr.dataIdxs i.val) = l.flatMap Instr.dataIdxs := by
  simp

mutual
theorem xtree_dataIdxs : ∀ a : XTree, a.code.flatMap Instr.dataIdxs = []
  | .local _ | .int _ _ | .flt _ _ => by simp [XTree.code, Instr.dataIdxs]
  | .tee _ a | .eqz _ a | .funop _ _ a | .iun _ _ a | .cvt _ a => by
    simp [XTree.code, Instr.dataIdxs, xtree_dataIdxs a]
  | .bin _ _ a b | .fbin _ _ a b | .icmp _ _ a b | .fcmp _ _ a b => by
    simp [XTree.code, Instr.dataIdxs, xtree_dataIdxs a, xtree_dataIdxs b]
  | .sel a b c => by
    simp [XTree.code, Instr.dataIdxs, xtree_dataIdxs a, xtree_dataIdxs b, xtree_dataIdxs c]
  | .block _ e => by
    simp only [XTree.code, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [Instr.dataIdxs, flatMap_attach_dataIdxs, xtree_dataIdxs e]
  | .ite _ c a b => by
    simp only [XTree.code, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, xtree_dataIdxs c, List.nil_append]
    rw [Instr.dataIdxs, flatMap_attach_dataIdxs, flatMap_attach_dataIdxs, xtree_dataIdxs a,
      xtree_dataIdxs b]
    rfl
  | .call _ args => by
    simp [XTree.code, Instr.dataIdxs, xtrees_dataIdxs args]

theorem xtrees_dataIdxs : ∀ as : List XTree, (XTree.codes as).flatMap Instr.dataIdxs = []
  | [] => rfl
  | a :: as => by simp [XTree.codes, xtree_dataIdxs a, xtrees_dataIdxs as]
end

theorem xfn_dataIdxs (f : XFnL) : f.toB.code.flatMap Instr.dataIdxs = [] := by
  have hs : ∀ ws : List (Nat × XTree), (ws.flatMap xsetCode).flatMap Instr.dataIdxs = [] := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [xsetCode, xtree_dataIdxs, Instr.dataIdxs, ih]
  simp [XFnL.toB, hs, xtree_dataIdxs]

/-- The encoder's data-count admission holds: no code of `xtreesModL fs` mentions a data
index. -/
theorem xtreesModL_encode_admitted (fs : List (String × XFnL)) :
    ((true && !(xtreesModL fs).data.isEmpty) ||
      (codesDataIdxs ((xtreesModL fs).funcs.map fun f => (f.locals, f.body))).isEmpty) = true := by
  rw [xtreesModL_funcs]
  simp only [codesDataIdxs, Expr.dataIdxs, List.zipIdx_map, List.map_map]
  refine Bool.or_eq_true_iff.2 (Or.inr ?_)
  simp only [List.isEmpty_iff, List.flatMap_eq_nil_iff]
  intro c hc
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
  exact List.flatMap_eq_nil_iff.1 (xfn_dataIdxs x.1.2)

/-! ## Guards derived from the section bounds -/

theorem length_lt_of_type (fs : List (String × XFnL)) (h : xModTypeBound fs < 2 ^ 32) :
    fs.length < 2 ^ 32 := by
  have := mul_length_le_sum_map (fun p : String × XFnL => xTypeEntryBound p.2.sig) 8
    (fun p => by simp [xTypeEntryBound]) fs
  simp only [xModTypeBound] at h
  omega

theorem sig_lt_of_type (fs : List (String × XFnL)) (h : xModTypeBound fs < 2 ^ 32) :
    ∀ p ∈ fs, p.2.sig.1.length < 2 ^ 32 := by
  intro p hp
  have := le_sum_map (fun p : String × XFnL => xTypeEntryBound p.2.sig) hp
  simp only [xModTypeBound, xTypeEntryBound] at h this
  omega

theorem func_le_type (fs : List (String × XFnL)) : xModFuncBound fs ≤ xModTypeBound fs := by
  have := mul_length_le_sum_map (fun p : String × XFnL => xTypeEntryBound p.2.sig) 8
    (fun p => by simp [xTypeEntryBound]) fs
  simp only [xModFuncBound, xModTypeBound]
  omega

theorem names_lt_of_export (fs : List (String × XFnL)) (h : xModExportBound fs < 2 ^ 32) :
    ∀ p ∈ fs, p.1.utf8ByteSize < 2 ^ 32 := by
  intro p hp
  have := le_sum_map (fun p : String × XFnL => xExportEntryBound p.1) hp
  simp only [xModExportBound, xExportEntryBound] at h this
  omega

theorem entry_lt_of_code (fs : List (String × XFnL)) (h : xModCodeBound fs < 2 ^ 32) :
    ∀ p ∈ fs, xCodeEntryBound p.2 < 2 ^ 32 := by
  intro p hp
  have := le_sum_map (fun p : String × XFnL => xCodeEntryBound p.2) hp
  simp only [xModCodeBound] at h this
  omega

/-! ## The module -/

theorem encodeModule_ok (fs : List (String × XFnL)) (htype : xModTypeBound fs < 2 ^ 32)
    (hexport : xModExportBound fs < 2 ^ 32) (henc : xModEncOk fs = true)
    (hloc : ∀ p ∈ fs, ∃ lb, encLocals (p.2.locals.map .num) = .ok lb ∧
      lb.length ≤ localsBound p.2.locals)
    (hcode : xModCodeBound fs < 2 ^ 32) :
    ∃ bs, encodeModule? (xtreesModL fs) = .ok bs := by
  have hlen := length_lt_of_type fs htype
  have hentry := entry_lt_of_code fs hcode
  obtain ⟨tyb, hty, lty⟩ := typeSection fs hlen (sig_lt_of_type fs htype)
  obtain ⟨fnb, hfn, lfn⟩ := funcSection fs hlen
  obtain ⟨exb, hex, lex⟩ := exportSection fs hlen (names_lt_of_export fs hexport)
  obtain ⟨co, hco, lco⟩ := codeSection fs hlen
    (fun p hp => by have := hentry p hp; simp only [xCodeEntryBound, localsBound] at this; omega)
    hloc henc
    (fun p hp => by have := hentry p hp; simp only [xCodeEntryBound] at this; omega)
  have hfl := func_le_type fs
  obtain ⟨s1, g1⟩ := encSection_ok_any (n := 1) (c := (xtreesModL fs).types.length)
    (show tyb.length < 2 ^ 32 by omega)
  obtain ⟨s3, g3⟩ := encSection_ok_any (n := 3) (c := (xtreesModL fs).funcs.length)
    (show fnb.length < 2 ^ 32 by omega)
  obtain ⟨s7, g7⟩ := encSection_ok_any (n := 7) (c := (xtreesModL fs).exports.length)
    (show exb.length < 2 ^ 32 by omega)
  obtain ⟨s10, g10⟩ := encSection_ok_any (n := 10) (c := (xtreesModL fs).funcs.length)
    (show co.length < 2 ^ 32 by omega)
  have him : encVec encImport (xtreesModL fs).imports = .ok (encU 0 ++ []) := rfl
  have hme : encVec encMemory (xtreesModL fs).memories = .ok (encU 0 ++ []) := rfl
  have htg : encVec (fun t : TagType => pure (encTagType t)) (xtreesModL fs).tags =
      .ok (encU 0 ++ []) := rfl
  have hgl : encVec encGlobal (xtreesModL fs).globals = .ok (encU 0 ++ []) := rfl
  have hda : encVec encData (xtreesModL fs).data = .ok (encU 0 ++ []) := rfl
  have hdc : encU32 (xtreesModL fs).data.length = .ok (encU 0) := rfl
  have htb : encVec (encTableWith encExpr) (xtreesModL fs).tables = .ok (encU 0 ++ []) := rfl
  have hel : encVec encElem (xtreesModL fs).elems = .ok (encU 0 ++ []) := rfl
  have g2 : encSection 2 (xtreesModL fs).imports.length (encU 0 ++ []) = .ok [] := rfl
  have g4 : encSection 4 (xtreesModL fs).tables.length (encU 0 ++ []) = .ok [] := rfl
  have g5 : encSection 5 (xtreesModL fs).memories.length (encU 0 ++ []) = .ok [] := rfl
  have g13 : encSection 13 (xtreesModL fs).tags.length (encU 0 ++ []) = .ok [] := rfl
  have g6 : encSection 6 (xtreesModL fs).globals.length (encU 0 ++ []) = .ok [] := rfl
  have g8 : encSection 8 (if (xtreesModL fs).start.isSome then 1 else 0)
      (encStart (xtreesModL fs).start) = .ok [] := rfl
  have g9 : encSection 9 (xtreesModL fs).elems.length (encU 0 ++ []) = .ok [] := rfl
  have g12 : encSection 12 (if (true && !(xtreesModL fs).data.isEmpty) = true then 1 else 0)
      (encU 0) = .ok [] := rfl
  have g11 : encSection 11 (xtreesModL fs).data.length (encU 0 ++ []) = .ok [] := rfl
  unfold encodeModule? encodeModuleWith?
  simp only [xtreesModL_encode_admitted fs, ↓reduceIte]
  simp only [hty, him, hfn, hme, htg, hgl, hex, hco, hda, hdc, htb, hel, ok_bind,
    g1, g2, g3, g4, g5, g13, g6, g7, g8, g9, g12, g10, g11]
  exact ⟨_, rfl⟩

/-- The encoder guard follows from the typing check. -/
theorem xModEncOk_of_xtypesOkL (fs : List (String × XFnL)) (h : xtypesOkL fs = true) :
    xModEncOk fs = true := by
  simp only [xModEncOk, List.all_eq_true, Bool.and_eq_true]
  intro p hp
  have hp' := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp'
  refine ⟨?_, XTree.encOk_of_ty? _ _ _ _ hp'.2⟩
  simp only [xsetsEncOk, List.all_eq_true]
  intro w hw
  exact encOk_of_xsetOk _ _ _ w (hp'.1 w hw)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode
