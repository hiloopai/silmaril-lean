module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexCodec
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLength

/-! # Combinator simulation lemmas for VEX → Ghidra codec translation

Proves the pure-op and memory-op execution helpers, the `VexEmitCRel` invariant,
and simulation lemmas for all `EmitC` combinators (`emitTrunc64to32`, `emitTrunc64to8`,
`emitIte`, `emitBitTest`, `emitParity8`, `emitArchCond`, `emitLazyCond`, `commitFlags`)
covering all 5 supported LibVEX lazy-flag recipes (`COPY`, `SUBQ`, `LOGICB`, `LOGICL`, `SHRQ`).
-/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Codec (Layout State)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.VexGhidra.VexToGhidra

/-! ## Pure and memory-backed operation execution for `Codec.PCode` -/

/-- Execute straight-line pure (`.unary` / `.binary`) `Codec.Op`s without touching memory. -/
def runPureOpsC : List Codec.Op → Codec.Scratch → Except Codec.Fault Codec.Scratch
  | [], s => .ok s
  | .unary op dst a :: rest, s => do
    unless op.widths dst.size a.size do throw .badWidth
    let v := op.eval dst.size a.size (← s.read a)
    runPureOpsC rest (← s.write dst v)
  | .binary op dst a b :: rest, s => do
    unless op.widths dst.size a.size b.size do throw .badWidth
    let v := op.eval a.size (← s.read a) (← s.read b)
    runPureOpsC rest (← s.write dst v)
  | _, _ => .error .unsupported

/-- Execute straight-line non-branching `Codec.Op`s (`.unary`, `.binary`, `.LOAD_RAM`, `.STORE_RAM`). -/
def runMemOpsC (l : Layout) : List Codec.Op → Codec.Scratch → State → Except Codec.Fault (Codec.Scratch × State)
  | [], s, caller => .ok (s, caller)
  | .unary op dst a :: rest, s, caller => do
    unless op.widths dst.size a.size do throw .badWidth
    let v := op.eval dst.size a.size (← s.read a)
    runMemOpsC l rest (← s.write dst v) caller
  | .binary op dst a b :: rest, s, caller => do
    unless op.widths dst.size a.size b.size do throw .badWidth
    let v := op.eval a.size (← s.read a) (← s.read b)
    runMemOpsC l rest (← s.write dst v) caller
  | .LOAD_RAM dst addr :: rest, s, caller => do
    unless dst.size == 1 && addr.size == 8 do throw .badWidth
    let (v, caller) ← Codec.load l caller (← s.read addr)
    runMemOpsC l rest (← s.write dst v) caller
  | .STORE_RAM addr src :: rest, s, caller => do
    unless addr.size == 8 do throw .badWidth
    let caller ← Codec.store l caller (← s.read addr) src.size (← s.read src)
    runMemOpsC l rest s caller
  | _, _, _ => .error .unsupported

theorem runPureOpsC_append {xs ys : List Codec.Op} {s s1 : Codec.Scratch}
    (hx : runPureOpsC xs s = .ok s1) :
    runPureOpsC (xs ++ ys) s = runPureOpsC ys s1 := by
  induction xs generalizing s with
  | nil => cases hx; rfl
  | cons op rest ih =>
    cases op with
    | unary u dst a =>
      simp only [List.cons_append, runPureOpsC] at hx ⊢
      cases hw : u.widths dst.size a.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : s.read a with
        | error e => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hwr : s.write dst (u.eval dst.size a.size va) with
          | error e => simp [hwr] at hx
          | ok s' => simp only [hwr] at hx ⊢; exact ih hx
    | binary b dst a c =>
      simp only [List.cons_append, runPureOpsC] at hx ⊢
      cases hw : b.widths dst.size a.size c.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : s.read a with
        | error e => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrc : s.read c with
          | error e => simp [hrc] at hx
          | ok vc =>
            simp only [hrc] at hx ⊢
            cases hwr : s.write dst (b.eval a.size va vc) with
            | error e => simp [hwr] at hx
            | ok s' => simp only [hwr] at hx ⊢; exact ih hx
    | LOAD_RAM _ _ | STORE_RAM _ _ | CBRANCH _ _ | BRANCH _ | RETURN _ => cases hx

theorem runMemOpsC_of_pure {l : Layout} {xs : List Codec.Op} {sc sc' : Codec.Scratch} {s : State}
    (h : runPureOpsC xs sc = .ok sc') :
    runMemOpsC l xs sc s = .ok (sc', s) := by
  induction xs generalizing sc with
  | nil => cases h; rfl
  | cons op rest ih =>
    cases op with
    | unary u dst a =>
      simp only [runPureOpsC] at h; simp only [runMemOpsC]
      cases hw : u.widths dst.size a.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at h ⊢
        cases hr : sc.read a with
        | error e => simp [hr] at h
        | ok va =>
          simp only [hr] at h ⊢
          cases hwr : sc.write dst (u.eval dst.size a.size va) with
          | error e => simp [hwr] at h
          | ok s' => simp only [hwr] at h ⊢; exact ih h
    | binary b dst a c =>
      simp only [runPureOpsC] at h; simp only [runMemOpsC]
      cases hw : b.widths dst.size a.size c.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at h ⊢
        cases hra : sc.read a with
        | error e => simp [hra] at h
        | ok va =>
          simp only [hra] at h ⊢
          cases hrc : sc.read c with
          | error e => simp [hrc] at h
          | ok vc =>
            simp only [hrc] at h ⊢
            cases hwr : sc.write dst (b.eval a.size va vc) with
            | error e => simp [hwr] at h
            | ok s' => simp only [hwr] at h ⊢; exact ih h
    | LOAD_RAM _ _ | STORE_RAM _ _ | CBRANCH _ _ | BRANCH _ | RETURN _ => cases h

theorem runMemOpsC_append {l : Layout} {xs ys : List Codec.Op} {sc sc1 : Codec.Scratch} {s s1 : State}
    (hx : runMemOpsC l xs sc s = .ok (sc1, s1)) :
    runMemOpsC l (xs ++ ys) sc s = runMemOpsC l ys sc1 s1 := by
  induction xs generalizing sc s with
  | nil => cases hx; rfl
  | cons op rest ih =>
    cases op with
    | unary u dst a =>
      simp only [List.cons_append, runMemOpsC] at hx ⊢
      cases hw : u.widths dst.size a.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : sc.read a with
        | error e => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hwr : sc.write dst (u.eval dst.size a.size va) with
          | error e => simp [hwr] at hx
          | ok sc' => simp only [hwr] at hx ⊢; exact ih hx
    | binary b dst a c =>
      simp only [List.cons_append, runMemOpsC] at hx ⊢
      cases hw : b.widths dst.size a.size c.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : sc.read a with
        | error e => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrc : sc.read c with
          | error e => simp [hrc] at hx
          | ok vc =>
            simp only [hrc] at hx ⊢
            cases hwr : sc.write dst (b.eval a.size va vc) with
            | error e => simp [hwr] at hx
            | ok sc' => simp only [hwr] at hx ⊢; exact ih hx
    | LOAD_RAM dst addr =>
      simp only [List.cons_append, runMemOpsC] at hx ⊢
      cases hw : (dst.size == 1 && addr.size == 8) with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : sc.read addr with
        | error e => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hld : Codec.load l s va with
          | error e => simp [hld] at hx
          | ok p =>
            rcases p with ⟨v, s'⟩
            simp only [hld] at hx ⊢
            cases hwr : sc.write dst v with
            | error e => simp [hwr] at hx
            | ok sc' => simp only [hwr] at hx ⊢; exact ih hx
    | STORE_RAM addr src =>
      simp only [List.cons_append, runMemOpsC] at hx ⊢
      cases hw : (addr.size == 8) with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : sc.read addr with
        | error e => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrs : sc.read src with
          | error e => simp [hrs] at hx
          | ok vs =>
            simp only [hrs] at hx ⊢
            cases hst : Codec.store l s va src.size vs with
            | error e => simp [hst] at hx
            | ok s' => simp only [hst] at hx ⊢; exact ih hx
    | CBRANCH _ _ | BRANCH _ | RETURN _ => cases hx

theorem executeOpsC_mem_append {l : Layout} {ft : Nat} {xs ys : List Codec.Op}
    {sc sc1 : Codec.Scratch} {s s1 : State}
    (hx : runMemOpsC l xs sc s = .ok (sc1, s1)) :
    Codec.executeOps l ft (xs ++ ys) sc s = Codec.executeOps l ft ys sc1 s1 := by
  induction xs generalizing sc s with
  | nil => cases hx; rfl
  | cons op rest ih =>
    cases op with
    | unary u dst a =>
      simp only [runMemOpsC] at hx; simp only [List.cons_append, Codec.executeOps]
      cases hw : u.widths dst.size a.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : sc.read a with
        | error e => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hwr : sc.write dst (u.eval dst.size a.size va) with
          | error e => simp [hwr] at hx
          | ok sc' => simp only [hwr] at hx ⊢; exact ih hx
    | binary b dst a c =>
      simp only [runMemOpsC] at hx; simp only [List.cons_append, Codec.executeOps]
      cases hw : b.widths dst.size a.size c.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : sc.read a with
        | error e => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrc : sc.read c with
          | error e => simp [hrc] at hx
          | ok vc =>
            simp only [hrc] at hx ⊢
            cases hwr : sc.write dst (b.eval a.size va vc) with
            | error e => simp [hwr] at hx
            | ok sc' => simp only [hwr] at hx ⊢; exact ih hx
    | LOAD_RAM dst addr =>
      simp only [runMemOpsC] at hx; simp only [List.cons_append, Codec.executeOps]
      cases hw : (dst.size == 1 && addr.size == 8) with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hr : sc.read addr with
        | error e => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx ⊢
          cases hld : Codec.load l s va with
          | error e => simp [hld] at hx
          | ok p =>
            rcases p with ⟨v, s'⟩
            simp only [hld] at hx ⊢
            cases hwr : sc.write dst v with
            | error e => simp [hwr] at hx
            | ok sc' => simp only [hwr] at hx ⊢; exact ih hx
    | STORE_RAM addr src =>
      simp only [runMemOpsC] at hx; simp only [List.cons_append, Codec.executeOps]
      cases hw : (addr.size == 8) with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx ⊢
        cases hra : sc.read addr with
        | error e => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx ⊢
          cases hrs : sc.read src with
          | error e => simp [hrs] at hx
          | ok vs =>
            simp only [hrs] at hx ⊢
            cases hst : Codec.store l s va src.size vs with
            | error e => simp [hst] at hx
            | ok s' => simp only [hst] at hx ⊢; exact ih hx
    | CBRANCH _ _ | BRANCH _ | RETURN _ => cases hx

theorem runMemOpsC_noReturn {l : Layout} {xs : List Codec.Op} {sc sc' : Codec.Scratch} {s s' : State}
    (hx : runMemOpsC l xs sc s = .ok (sc', s')) :
    ∀ op ∈ xs, match op with | .RETURN _ => False | _ => True := by
  induction xs generalizing sc s with
  | nil => intro _ h; cases h
  | cons op rest ih =>
    intro o ho
    cases op with
    | unary u dst a =>
      simp only [runMemOpsC] at hx
      cases hw : u.widths dst.size a.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx
        cases hr : sc.read a with
        | error _ => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx
          cases hwr : sc.write dst (u.eval dst.size a.size va) with
          | error _ => simp [hwr] at hx
          | ok sc1 =>
            simp only [hwr] at hx
            rcases List.mem_cons.mp ho with rfl | htl
            · trivial
            · exact ih hx o htl
    | binary b dst a c =>
      simp only [runMemOpsC] at hx
      cases hw : b.widths dst.size a.size c.size with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx
        cases hra : sc.read a with
        | error _ => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx
          cases hrc : sc.read c with
          | error _ => simp [hrc] at hx
          | ok vc =>
            simp only [hrc] at hx
            cases hwr : sc.write dst (b.eval a.size va vc) with
            | error _ => simp [hwr] at hx
            | ok sc1 =>
              simp only [hwr] at hx
              rcases List.mem_cons.mp ho with rfl | htl
              · trivial
              · exact ih hx o htl
    | LOAD_RAM dst addr =>
      simp only [runMemOpsC] at hx
      cases hw : (dst.size == 1 && addr.size == 8) with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx
        cases hr : sc.read addr with
        | error _ => simp [hr] at hx
        | ok va =>
          simp only [hr] at hx
          cases hld : Codec.load l s va with
          | error _ => simp [hld] at hx
          | ok p =>
            rcases p with ⟨v, s1⟩
            simp only [hld] at hx
            cases hwr : sc.write dst v with
            | error _ => simp [hwr] at hx
            | ok sc1 =>
              simp only [hwr] at hx
              rcases List.mem_cons.mp ho with rfl | htl
              · trivial
              · exact ih hx o htl
    | STORE_RAM addr src =>
      simp only [runMemOpsC] at hx
      cases hw : (addr.size == 8) with
      | false => simp [hw, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hx
      | true =>
        simp only [hw, ↓reduceIte, Except.bind, bind] at hx
        cases hra : sc.read addr with
        | error _ => simp [hra] at hx
        | ok va =>
          simp only [hra] at hx
          cases hrs : sc.read src with
          | error _ => simp [hrs] at hx
          | ok vs =>
            simp only [hrs] at hx
            cases hst : Codec.store l s va src.size vs with
            | error _ => simp [hst] at hx
            | ok s1 =>
              simp only [hst] at hx
              rcases List.mem_cons.mp ho with rfl | htl
              · trivial
              · exact ih hx o htl
    | CBRANCH _ _ | BRANCH _ | RETURN _ => cases hx

theorem stepC_of_noReturn {i : Codec.Instr} {l : Layout} {r : Codec.Regs} {s : State}
    (hnr : ∀ op ∈ i.ops, match op with | .RETURN _ => False | _ => True) :
    i.step l r s = Codec.executeOps l (i.pc + i.size) i.ops ⟨r, []⟩ s := by
  unfold Codec.Instr.step
  split
  · rename_i heq
    have hmem : Codec.Op.RETURN .RIP ∈ i.ops := by rw [heq]; simp
    exact False.elim (hnr _ hmem)
  · rfl

theorem runPureOpsC_nil (s : Codec.Scratch) : runPureOpsC [] s = .ok s := by rfl

theorem runMemOpsC_nil (l : Layout) (s : Codec.Scratch) (caller : State) :
    runMemOpsC l [] s caller = .ok (s, caller) := by rfl

theorem runMemOpsC_load_ram {l : Layout} {dst addr : Codec.Varnode} {rest : List Codec.Op}
    {s s1 : Codec.Scratch} {caller caller1 : State} {a v : Nat}
    (hd : dst.size = 1) (ha : addr.size = 8)
    (hr : s.read addr = .ok a)
    (hld : Codec.load l caller a = .ok (v, caller1))
    (hwr : s.write dst v = .ok s1) :
    runMemOpsC l (.LOAD_RAM dst addr :: rest) s caller = runMemOpsC l rest s1 caller1 := by
  simp [runMemOpsC, hd, ha, hr, hld, hwr, Except.bind, bind]

theorem runMemOpsC_store_ram {l : Layout} {addr src : Codec.Varnode} {rest : List Codec.Op}
    {s : Codec.Scratch} {caller caller1 : State} {a v : Nat}
    (ha : addr.size = 8)
    (hra : s.read addr = .ok a) (hrs : s.read src = .ok v)
    (hst : Codec.store l caller a src.size v = .ok caller1) :
    runMemOpsC l (.STORE_RAM addr src :: rest) s caller = runMemOpsC l rest s caller1 := by
  simp [runMemOpsC, ha, hra, hrs, hst, Except.bind, bind]

theorem runPureOpsC_unary (op : Codec.Unary) (v : Nat) {dst a : Codec.Varnode} {rest : List Codec.Op}
    {s s1 : Codec.Scratch} {va : Nat}
    (hr : s.read a = .ok va)
    (hwr : s.write dst v = .ok s1)
    (hw : op.widths dst.size a.size = true)
    (hv : op.eval dst.size a.size va = v) :
    runPureOpsC (.unary op dst a :: rest) s = runPureOpsC rest s1 := by
  simp [runPureOpsC, hw, hr, hv, hwr, Except.bind, bind]

theorem runPureOpsC_binary (op : Codec.Binary) (v : Nat) {dst a b : Codec.Varnode}
    {rest : List Codec.Op} {s s1 : Codec.Scratch} {va vb : Nat}
    (hra : s.read a = .ok va) (hrb : s.read b = .ok vb)
    (hwr : s.write dst v = .ok s1)
    (hw : op.widths dst.size a.size b.size = true)
    (hv : op.eval a.size va vb = v) :
    runPureOpsC (.binary op dst a b :: rest) s = runPureOpsC rest s1 := by
  simp [runPureOpsC, hw, hra, hrb, hv, hwr, Except.bind, bind]

theorem scratchC_write_u {s : Codec.Scratch} {off n v : Nat}
    (hmod : off % 8 = 0) (hn : n = 1 ∨ n = 4 ∨ n = 8) :
    s.write (.u off n) v = .ok { s with temps := (off, n, v) :: s.temps } := by
  have hmem : n ∈ [1, 4, 8] := by rcases hn with rfl | rfl | rfl <;> decide
  have hm : (off % 8 == 0) = true := by simp [hmod]
  simp [Codec.Scratch.write, hm, hmem]

theorem scratchC_read_u_eq {s : Codec.Scratch} {off n v : Nat} :
    ({ s with temps := (off, n, v) :: s.temps } : Codec.Scratch).read (.u off n) = .ok v := by
  simp [Codec.Scratch.read, pure, Except.pure]

theorem scratchC_read_u_ne {s : Codec.Scratch} {off off' n n' v : Nat} (hne : off ≠ off') :
    ({ s with temps := (off', n', v) :: s.temps } : Codec.Scratch).read (.u off n) = s.read (.u off n) := by
  simp [Codec.Scratch.read, show (off' == off) = false from beq_false_of_ne (Ne.symm hne)]

theorem scratchC_read_u_ne_regs (r1 r2 : Codec.Regs) {ts : List (Nat × Nat × Nat)}
    {off off' n n' v : Nat} (hne : off ≠ off') :
    (Codec.Scratch.mk r1 ((off', n', v) :: ts)).read (.u off n) = (Codec.Scratch.mk r2 ts).read (.u off n) := by
  simp [Codec.Scratch.read, show (off' == off) = false from beq_false_of_ne (Ne.symm hne)]

theorem scratchC_read_k {s : Codec.Scratch} {n v : Nat} (hn : n = 1 ∨ n = 4 ∨ n = 8) (hv : v < Codec.modulus n) :
    s.read (.k n v) = .ok v := by
  have hmem : n ∈ [1, 4, 8] := by rcases hn with rfl | rfl | rfl <;> decide
  simp [Codec.Scratch.read, hmem, hv]

private theorem boolNat_or_c (a b : Bool) :
    (if (if a then 1 else 0) = 0 ∧ (if b then 1 else 0) = 0 then 0 else 1) =
    if (a || b) then 1 else 0 := by cases a <;> cases b <;> rfl

private theorem boolNat_neg_c (a : Bool) :
    (if (if a then 1 else 0) = 0 then 1 else 0) = if !a then 1 else 0 := by cases a <;> rfl

private theorem boolNat_beq1_c {x : Nat} (hx : x < 2) :
    (if (x == 1) then 1 else 0) = x := by
  cases hx' : (x == 1) <;> simp_all <;> omega

private theorem boolNat_eq0_c {x : Nat} :
    (if x = 0 then 1 else 0) = if (x == 0) then 1 else 0 := by
  by_cases h : x = 0 <;> simp [h]

private theorem boolNat_sless0_c (w x : Nat) :
    (if (BitVec.ofNat w x).toInt < (BitVec.ofNat w 0).toInt then 1 else 0) =
    if decide ((BitVec.ofNat w x).toInt < 0) then 1 else 0 := by
  simp

private theorem boolNat_lt_c (a b : Nat) :
    (if a < b then 1 else 0) = if decide (a < b) then 1 else 0 := by
  by_cases h : a < b <;> simp [h]

private theorem boolNat_sborrow_c (a b : Nat) :
    (if (BitVec.ofNat 64 a).ssubOverflow (BitVec.ofNat 64 b) then 1 else 0) =
    if (BitVec.ofNat 64 a).ssubOverflow (BitVec.ofNat 64 b) then 1 else 0 := rfl

private theorem ite_mask_eq_c (w vc vt vf : Nat) (hvc : vc < 2) (hvt : vt < 2 ^ w) (hvf : vf < 2 ^ w) :
    ((vt &&& ((0 + 2 ^ w - vc) % 2 ^ w)) |||
     (vf &&& (((2 ^ w - 1) + 2 ^ w - ((0 + 2 ^ w - vc) % 2 ^ w)) % 2 ^ w))) =
    if vc == 1 then vt else vf := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hvc01 : vc = 0 ∨ vc = 1 := by omega
  rcases hvc01 with rfl | rfl
  · have hm : (0 + 2 ^ w - 0) % 2 ^ w = 0 := by simp
    have hnm : (2 ^ w - 1 + 2 ^ w - 0) % 2 ^ w = 2 ^ w - 1 := by
      have : 2 ^ w - 1 + 2 ^ w - 0 = (2 ^ w - 1) + 2 ^ w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, hnm, Nat.and_zero, Nat.zero_or]
    have hbv : (BitVec.ofNat w vf &&& BitVec.ofNat w (2 ^ w - 1)).toNat = vf := by
      have hall : BitVec.ofNat w (2 ^ w - 1) = BitVec.allOnes w := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)]
      rw [hall, BitVec.and_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvf]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvf,
        Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)] at hbv
    exact hbv
  · have hm : (0 + 2 ^ w - 1) % 2 ^ w = 2 ^ w - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hnm : (2 ^ w - 1 + 2 ^ w - (2 ^ w - 1)) % 2 ^ w = 0 := by
      have : 2 ^ w - 1 + 2 ^ w - (2 ^ w - 1) = 2 ^ w := by omega
      rw [this, Nat.mod_self]
    rw [hm, hnm, Nat.and_zero, Nat.or_zero]
    have hbv : (BitVec.ofNat w vt &&& BitVec.ofNat w (2 ^ w - 1)).toNat = vt := by
      have hall : BitVec.ofNat w (2 ^ w - 1) = BitVec.allOnes w := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)]
      rw [hall, BitVec.and_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvt]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvt,
        Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)] at hbv
    exact hbv

/-! ## Scratch extension & `VexEmitCRel` invariant -/

/-- `sc'` extends `sc` by allocating only fresh unique temps at offsets `≥ b1` and `< b2`,
leaving `regs` completely unchanged. -/
structure ScratchExtC (b1 b2 : Nat) (sc sc' : Codec.Scratch) : Prop where
  le : b1 ≤ b2
  mod8 : b2 % 8 = 0
  regsEq : sc'.regs = sc.regs
  tempsBound : ∀ off n v, (off, n, v) ∈ sc'.temps → off < b2
  readOld : ∀ vn, (∀ off n, vn = .u off n → off < b1) → sc'.read vn = sc.read vn

theorem ScratchExtC.refl {b : Nat} (hb : b % 8 = 0) {sc : Codec.Scratch}
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < b) :
    ScratchExtC b b sc sc :=
  ⟨Nat.le_refl b, hb, rfl, htb, fun _ _ => rfl⟩

theorem ScratchExtC.trans {b1 b2 b3 : Nat} {s1 s2 s3 : Codec.Scratch}
    (h12 : ScratchExtC b1 b2 s1 s2) (h23 : ScratchExtC b2 b3 s2 s3) :
    ScratchExtC b1 b3 s1 s3 :=
  ⟨Nat.le_trans h12.le h23.le, h23.mod8, h23.regsEq.trans h12.regsEq, h23.tempsBound,
    fun vn hvn => (h23.readOld vn (fun off n heq => Nat.lt_of_lt_of_le (hvn off n heq) h12.le)).trans
      (h12.readOld vn hvn)⟩

theorem scratchExtC_alloc {b : Nat} (hb : b % 8 = 0) {sc : Codec.Scratch}
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < b) (n v : Nat) :
    ScratchExtC b (b + 8) sc { sc with temps := (b, n, v) :: sc.temps } := by
  refine ⟨by omega, by omega, rfl, ?_, ?_⟩
  · intro off n' v' hm
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; omega
    · have := htb off n' v' htl; omega
  · intro vn hvn
    cases vn with
    | u off sz =>
      have hlt : off < b := hvn off sz rfl
      exact scratchC_read_u_ne (by omega)
    | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL | RDI | RSI | ESI | SIL
    | R8 | R8D | R8B | R9 | R9D | RSP | RIP | CF | OF | SF | ZF | PF | k _ _ => rfl

/-- Simulation invariant coupling VEX `(g, env)` and Ghidra codec `(e, sc)` during `lowerStmtsC`. -/
structure VexEmitCRel (e : EmitC) (g : Vex.Guest) (env : Vex.TempEnv) (sc : Codec.Scratch) : Prop where
  nextU_mod : e.nextU % 8 = 0
  tempsBound : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU
  rdi_eq : sc.regs.rdi = g.rdi
  rsi_eq : sc.regs.rsi = g.rsi
  rsp_eq : sc.regs.rsp = g.rsp
  rax_eq : sc.regs.rax = g.rax
  rcx_eq : sc.regs.rcx = g.rcx
  rdx_eq : sc.regs.rdx = g.rdx
  r8_eq  : sc.regs.r8  = g.r8
  r9_eq  : sc.regs.r9  = g.r9
  rdi_lt : g.rdi < Vex.bitMod 64
  rsi_lt : g.rsi < Vex.bitMod 64
  rsp_lt : g.rsp < Vex.bitMod 64
  rax_lt : g.rax < Vex.bitMod 64
  rcx_lt : g.rcx < Vex.bitMod 64
  rdx_lt : g.rdx < Vex.bitMod 64
  r8_lt  : g.r8  < Vex.bitMod 64
  r9_lt  : g.r9  < Vex.bitMod 64
  cf_lt : sc.regs.cf < 2
  of_lt : sc.regs.of_ < 2
  sf_lt : sc.regs.sf < 2
  pf_lt : sc.regs.pf < 2
  zf_lt : sc.regs.zf < 2
  ccBounds : CCBounds g
  pendingRel :
    match e.pending.op, e.pending.dep1, e.pending.dep2 with
    | none, none, none =>
      Vex.evalFlags g.ccOp g.ccDep1 g.ccDep2 = .ok
        ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩
    | some opC, none, none =>
      g.ccOp = opC ∧ supportedCodecCCOp opC = true
    | some opC, some off1, none =>
      g.ccOp = opC ∧ supportedCodecCCOp opC = true ∧ opC ≠ Vex.ccOpCopy ∧
      off1 < e.nextU ∧ sc.read (.u off1 8) = .ok g.ccDep1 ∧ g.ccDep1 < Vex.bitMod 64
    | _, _, _ => False
  tmpsRel : ∀ id,
    match e.tmps.find? (·.1 == id) with
    | none => (env.find? (·.1 == id)).isSome = false
    | some (_, .val w off bound) =>
      ∃ v bytes, bitsToBytes w = .ok bytes ∧ Vex.lookupTemp env id = .ok (w, v) ∧
        v < Vex.bitMod w ∧ (∀ k, bound = some k → v < k) ∧ off < e.nextU ∧ sc.read (.u off bytes) = .ok v
    | some (_, .ccOpReg) => e.pending.isEmpty = true ∧ Vex.lookupTemp env id = .ok (64, g.ccOp)
    | some (_, .ccDep1Reg) => e.pending.isEmpty = true ∧ Vex.lookupTemp env id = .ok (64, g.ccDep1)
    | some (_, .ccDep2Reg) => e.pending.isEmpty = true ∧ Vex.lookupTemp env id = .ok (64, g.ccDep2)
    | some (_, .ccNdepReg) => ∃ v, Vex.lookupTemp env id = .ok (64, v)
    | some (_, .staleCCReg) => ∃ w v, Vex.lookupTemp env id = .ok (w, v)

theorem VexEmitCRel.extend {e e' : EmitC} {g : Vex.Guest} {env : Vex.TempEnv} {sc sc' : Codec.Scratch}
    (h : VexEmitCRel e g env sc)
    (hext : ScratchExtC e.nextU e'.nextU sc sc')
    (htmps : e'.tmps = e.tmps) (hpend : e'.pending = e.pending) :
    VexEmitCRel e' g env sc' := by
  refine ⟨hext.mod8, hext.tempsBound,
    hext.regsEq ▸ h.rdi_eq, hext.regsEq ▸ h.rsi_eq, hext.regsEq ▸ h.rsp_eq, hext.regsEq ▸ h.rax_eq,
    hext.regsEq ▸ h.rcx_eq, hext.regsEq ▸ h.rdx_eq, hext.regsEq ▸ h.r8_eq, hext.regsEq ▸ h.r9_eq,
    h.rdi_lt, h.rsi_lt, h.rsp_lt, h.rax_lt, h.rcx_lt, h.rdx_lt, h.r8_lt, h.r9_lt,
    hext.regsEq ▸ h.cf_lt, hext.regsEq ▸ h.of_lt, hext.regsEq ▸ h.sf_lt,
    hext.regsEq ▸ h.pf_lt, hext.regsEq ▸ h.zf_lt, h.ccBounds, ?_, ?_⟩
  · rw [hpend]
    have hp := h.pendingRel
    cases ho : e.pending.op with
    | none =>
      cases hd1 : e.pending.dep1 with
      | none =>
        cases hd2 : e.pending.dep2 with
        | none => simp only [ho, hd1, hd2] at hp ⊢; simpa [hext.regsEq] using hp
        | some _ => simp [ho, hd1, hd2] at hp
      | some _ => simp [ho, hd1] at hp
    | some opC =>
      cases hd1 : e.pending.dep1 with
      | none =>
        cases hd2 : e.pending.dep2 with
        | none => simp only [ho, hd1, hd2] at hp ⊢; exact hp
        | some _ => simp [ho, hd1, hd2] at hp
      | some off1 =>
        cases hd2 : e.pending.dep2 with
        | none =>
          simp only [ho, hd1, hd2] at hp ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
          exact ⟨h1, h2, h3, Nat.lt_of_lt_of_le h4 hext.le,
            (hext.readOld _ (fun _ _ heq => by cases heq; exact h4)).trans h5, h6⟩
        | some _ => simp [ho, hd1, hd2] at hp
  · intro id
    rw [htmps, hpend]
    have ht := h.tmpsRel id
    cases hf : e.tmps.find? (·.1 == id) with
    | none => simp only [hf] at ht ⊢; exact ht
    | some p =>
      rcases p with ⟨k, tb⟩
      simp only [hf] at ht ⊢
      cases tb with
      | val w off bound =>
        obtain ⟨v, bytes, hbb, hlu, hlt, hbd, hoff, hrd⟩ := ht
        exact ⟨v, bytes, hbb, hlu, hlt, hbd, Nat.lt_of_lt_of_le hoff hext.le,
          (hext.readOld _ (fun _ _ heq => by cases heq; exact hoff)).trans hrd⟩
      | ccOpReg | ccDep1Reg | ccDep2Reg | ccNdepReg | staleCCReg => exact ht

/-! ## Combinator simulation lemmas for `EmitC` -/

@[expose] def VnBoundC (bound : Nat) (vn : Codec.Varnode) : Prop :=
  ∀ off n, vn = .u off n → off < bound

theorem vnBoundC_mono {b1 b2 : Nat} {vn : Codec.Varnode} (hle : b1 ≤ b2) (h : VnBoundC b1 vn) :
    VnBoundC b2 vn := fun off n heq => Nat.lt_of_lt_of_le (h off n heq) hle

private theorem readC_preserve_of_regs_eq {s1 s2 : Codec.Scratch} {vn : Codec.Varnode} {bound : Nat}
    (hregs : s2.regs = s1.regs)
    (hu : ∀ off n, off < bound → s2.read (.u off n) = s1.read (.u off n))
    (hb : VnBoundC bound vn) : s2.read vn = s1.read vn := by
  cases vn with
  | u off n => exact hu off n (hb off n rfl)
  | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL | RDI | RSI | ESI | SIL
  | R8 | R8D | R8B | R9 | R9D | RSP | RIP | CF | OF | SF | ZF | PF | k _ _ =>
    simp [Codec.Scratch.read, hregs]

private theorem readC_preserve_of_flags {s1 s2 : Codec.Scratch} {vn : Codec.Varnode} {bound : Nat}
    (hgp : s2.regs.rdi = s1.regs.rdi ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.rsp = s1.regs.rsp ∧
           s2.regs.rax = s1.regs.rax ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rdx = s1.regs.rdx ∧
           s2.regs.r8 = s1.regs.r8 ∧ s2.regs.r9 = s1.regs.r9)
    (hsz8 : vn.size = 8)
    (hu : ∀ off n, off < bound → s2.read (.u off n) = s1.read (.u off n))
    (hb : VnBoundC bound vn) : s2.read vn = s1.read vn := by
  rcases hgp with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases vn with
  | u off n => exact hu off n (hb off n rfl)
  | RDI => simp [Codec.Scratch.read, h1]
  | RSI => simp [Codec.Scratch.read, h2]
  | RSP => simp [Codec.Scratch.read, h3]
  | RAX => simp [Codec.Scratch.read, h4]
  | RCX => simp [Codec.Scratch.read, h5]
  | RDX => simp [Codec.Scratch.read, h6]
  | R8  => simp [Codec.Scratch.read, h7]
  | R9  => simp [Codec.Scratch.read, h8]
  | k _ _ | RIP => rfl
  | EAX | AL | ECX | CL | EDX | DL | ESI | SIL | R8D | R8B | R9D | CF | OF | SF | ZF | PF => cases hsz8

theorem emitTrunc64to32C_sim {e : EmitC} {src : Codec.Varnode} {sc : Codec.Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hb : VnBoundC e.nextU src)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitTrunc64to32 src).2.ops = e.ops ++ ops ∧
      (e.emitTrunc64to32 src).2.tmps = e.tmps ∧
      (e.emitTrunc64to32 src).2.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU (e.emitTrunc64to32 src).2.nextU sc sc' ∧
      (e.emitTrunc64to32 src).1.size = 4 ∧
      VnBoundC (e.emitTrunc64to32 src).2.nextU (e.emitTrunc64to32 src).1 ∧
      sc'.read (e.emitTrunc64to32 src).1 = .ok (v % Vex.bitMod 32) := by
  unfold EmitC.emitTrunc64to32
  let sc1 : Codec.Scratch := { sc with temps := (e.nextU, 8, sc.regs.rax) :: sc.temps }
  let sc2 : Codec.Scratch := { sc1 with regs.rax := v }
  let sc3 : Codec.Scratch := { sc2 with temps := (e.nextU + 8, 4, v % Codec.modulus 4) :: sc2.temps }
  let sc4 : Codec.Scratch := { sc3 with regs.rax := sc.regs.rax }
  have he1 := scratchExtC_alloc hmod htb 8 sc.regs.rax
  have hsrc1 : sc1.read src = .ok v := (he1.readOld src hb).trans hr
  have hsave3 : sc3.read (.u e.nextU 8) = .ok sc.regs.rax := by
    change ({ sc2 with temps := (e.nextU + 8, 4, v % Codec.modulus 4) :: sc1.temps } : Codec.Scratch).read (.u e.nextU 8) = _
    rw [scratchC_read_u_ne (by omega)]
    exact scratchC_read_u_eq
  have hrun : runPureOpsC [
      .unary .COPY (.u e.nextU 8) .RAX,
      .unary .COPY .RAX src,
      .unary .COPY (.u (e.nextU + 8) 4) .EAX,
      .unary .COPY .RAX (.u e.nextU 8)] sc = .ok sc4 := by
    rw [runPureOpsC_unary .COPY sc.regs.rax (by rfl) (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rfl) rfl]
    rw [runPureOpsC_unary .COPY v (dst := .RAX) hsrc1 rfl (by rw [hsz]; rfl) rfl]
    rw [runPureOpsC_unary .COPY (v % Codec.modulus 4) (by rfl) (scratchC_write_u (by omega) (Or.inr (Or.inl rfl))) (by rfl) rfl]
    rw [runPureOpsC_unary .COPY sc.regs.rax (dst := .RAX) hsave3 rfl (by rfl) rfl]
    rfl
  have hext : ScratchExtC e.nextU (e.nextU + 8 + 8) sc sc4 := by
    have hregs4 : sc4.regs = sc.regs := by cases sc with | mk r t => cases r; rfl
    have he2 := scratchExtC_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 4 (v % Codec.modulus 4)
    refine ⟨by omega, by omega, hregs4, he2.tempsBound, ?_⟩
    intro vn hvn
    cases vn with
    | u off sz =>
      have hlt : off < e.nextU := hvn off sz rfl
      change ({ regs := sc.regs, temps := (e.nextU + 8, 4, v % Codec.modulus 4) :: sc1.temps } : Codec.Scratch).read (.u off sz) = _
      rw [scratchC_read_u_ne_regs sc.regs sc1.regs (by omega)]
      exact he1.readOld (.u off sz) hvn
    | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL | RDI | RSI | ESI | SIL
    | R8 | R8D | R8B | R9 | R9D | RSP | RIP | CF | OF | SF | ZF | PF | k _ _ =>
      simp [Codec.Scratch.read, hregs4]
  refine ⟨sc4, _, rfl, rfl, rfl, hrun, hext, rfl, fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega, ?_⟩
  exact scratchC_read_u_eq

theorem emitTrunc64to8C_sim {e : EmitC} {src : Codec.Varnode} {sc : Codec.Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hb : VnBoundC e.nextU src)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitTrunc64to8 src).2.ops = e.ops ++ ops ∧
      (e.emitTrunc64to8 src).2.tmps = e.tmps ∧
      (e.emitTrunc64to8 src).2.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU (e.emitTrunc64to8 src).2.nextU sc sc' ∧
      (e.emitTrunc64to8 src).1.size = 1 ∧
      VnBoundC (e.emitTrunc64to8 src).2.nextU (e.emitTrunc64to8 src).1 ∧
      sc'.read (e.emitTrunc64to8 src).1 = .ok (v % 256) := by
  unfold EmitC.emitTrunc64to8
  let sc1 : Codec.Scratch := { sc with temps := (e.nextU, 8, sc.regs.rax) :: sc.temps }
  let sc2 : Codec.Scratch := { sc1 with regs.rax := v }
  let sc3 : Codec.Scratch := { sc2 with temps := (e.nextU + 8, 1, v % 256) :: sc2.temps }
  let sc4 : Codec.Scratch := { sc3 with regs.rax := sc.regs.rax }
  have he1 := scratchExtC_alloc hmod htb 8 sc.regs.rax
  have hsrc1 : sc1.read src = .ok v := (he1.readOld src hb).trans hr
  have hsave3 : sc3.read (.u e.nextU 8) = .ok sc.regs.rax := by
    change ({ sc2 with temps := (e.nextU + 8, 1, v % 256) :: sc1.temps } : Codec.Scratch).read (.u e.nextU 8) = _
    rw [scratchC_read_u_ne (by omega)]
    exact scratchC_read_u_eq
  have hrun : runPureOpsC [
      .unary .COPY (.u e.nextU 8) .RAX,
      .unary .COPY .RAX src,
      .unary .COPY (.u (e.nextU + 8) 1) .AL,
      .unary .COPY .RAX (.u e.nextU 8)] sc = .ok sc4 := by
    rw [runPureOpsC_unary .COPY sc.regs.rax (by rfl) (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rfl) rfl]
    rw [runPureOpsC_unary .COPY v (dst := .RAX) hsrc1 rfl (by rw [hsz]; rfl) rfl]
    rw [runPureOpsC_unary .COPY (v % 256) (by rfl) (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_unary .COPY sc.regs.rax (dst := .RAX) hsave3 rfl (by rfl) rfl]
    rfl
  have hext : ScratchExtC e.nextU (e.nextU + 8 + 8) sc sc4 := by
    have hregs4 : sc4.regs = sc.regs := by cases sc with | mk r t => cases r; rfl
    have he2 := scratchExtC_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 1 (v % 256)
    refine ⟨by omega, by omega, hregs4, he2.tempsBound, ?_⟩
    intro vn hvn
    cases vn with
    | u off sz =>
      have hlt : off < e.nextU := hvn off sz rfl
      change ({ regs := sc.regs, temps := (e.nextU + 8, 1, v % 256) :: sc1.temps } : Codec.Scratch).read (.u off sz) = _
      rw [scratchC_read_u_ne_regs sc.regs sc1.regs (by omega)]
      exact he1.readOld (.u off sz) hvn
    | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL | RDI | RSI | ESI | SIL
    | R8 | R8D | R8B | R9 | R9D | RSP | RIP | CF | OF | SF | ZF | PF | k _ _ =>
      simp [Codec.Scratch.read, hregs4]
  refine ⟨sc4, _, rfl, rfl, rfl, hrun, hext, rfl, fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega, ?_⟩
  exact scratchC_read_u_eq

theorem emitIteC_sim {e : EmitC} {bytes : Nat} {cV tV fV : Codec.Varnode} {sc : Codec.Scratch} {vc vt vf : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n v, (off, n, v) ∈ sc.temps → off < e.nextU)
    (hby : bytes = 1 ∨ bytes = 4 ∨ bytes = 8)
    (hc_sz : cV.size = 1) (ht_sz : tV.size = bytes) (hf_sz : fV.size = bytes)
    (hc_b : VnBoundC e.nextU cV) (ht_b : VnBoundC e.nextU tV) (hf_b : VnBoundC e.nextU fV)
    (hc : sc.read cV = .ok vc) (ht : sc.read tV = .ok vt) (hf : sc.read fV = .ok vf)
    (hvc : vc < 2) (hvt : vt < Codec.modulus bytes) (hvf : vf < Codec.modulus bytes) :
    ∃ sc' ops,
      (e.emitIte bytes cV tV fV).2.ops = e.ops ++ ops ∧
      (e.emitIte bytes cV tV fV).2.tmps = e.tmps ∧
      (e.emitIte bytes cV tV fV).2.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU (e.emitIte bytes cV tV fV).2.nextU sc sc' ∧
      (e.emitIte bytes cV tV fV).1.size = bytes ∧
      VnBoundC (e.emitIte bytes cV tV fV).2.nextU (e.emitIte bytes cV tV fV).1 ∧
      sc'.read (e.emitIte bytes cV tV fV).1 = .ok (if vc == 1 then vt else vf) := by
  have hmask : ∀ (em : EmitC) (sA : Codec.Scratch) (cW : Codec.Varnode),
      em.nextU % 8 = 0 →
      (∀ off n w, (off, n, w) ∈ sA.temps → off < em.nextU) →
      cW.size = bytes →
      VnBoundC em.nextU cW → VnBoundC em.nextU tV → VnBoundC em.nextU fV →
      sA.read cW = .ok vc → sA.read tV = .ok vt → sA.read fV = .ok vf →
      ∃ sB,
        let maxVal := Codec.modulus bytes - 1
        let opsB : List Codec.Op := [
          .binary .INT_SUB (.u em.nextU bytes) (.k bytes 0) cW,
          .binary .INT_SUB (.u (em.nextU + 8) bytes) (.k bytes maxVal) (.u em.nextU bytes),
          .binary .INT_AND (.u (em.nextU + 16) bytes) tV (.u em.nextU bytes),
          .binary .INT_AND (.u (em.nextU + 24) bytes) fV (.u (em.nextU + 8) bytes),
          .binary .INT_OR (.u (em.nextU + 32) bytes) (.u (em.nextU + 16) bytes) (.u (em.nextU + 24) bytes)
        ]
        runPureOpsC opsB sA = .ok sB ∧
        ScratchExtC em.nextU (em.nextU + 8 + 8 + 8 + 8 + 8) sA sB ∧
        sB.read (.u (em.nextU + 32) bytes) = .ok (if vc == 1 then vt else vf) := by
    intro em sA cW hmA htbA hcwSz _ htB hfB hrCW hrT hrF
    let maxV := Codec.modulus bytes - 1
    let vMask := (0 + Codec.modulus bytes - vc) % Codec.modulus bytes
    let vNotMask := (maxV + Codec.modulus bytes - vMask) % Codec.modulus bytes
    let vT := vt &&& vMask
    let vF := vf &&& vNotMask
    let vRes := vT ||| vF
    let s1 : Codec.Scratch := { sA with temps := (em.nextU, bytes, vMask) :: sA.temps }
    let s2 : Codec.Scratch := { s1 with temps := (em.nextU + 8, bytes, vNotMask) :: s1.temps }
    let s3 : Codec.Scratch := { s2 with temps := (em.nextU + 16, bytes, vT) :: s2.temps }
    let s4 : Codec.Scratch := { s3 with temps := (em.nextU + 24, bytes, vF) :: s3.temps }
    let s5 : Codec.Scratch := { s4 with temps := (em.nextU + 32, bytes, vRes) :: s4.temps }
    have he1 := scratchExtC_alloc hmA htbA bytes vMask
    have he2 := scratchExtC_alloc (b := em.nextU + 8) (by omega) he1.tempsBound bytes vNotMask
    have he3 := scratchExtC_alloc (b := em.nextU + 16) (by omega) he2.tempsBound bytes vT
    have he4 := scratchExtC_alloc (b := em.nextU + 24) (by omega) he3.tempsBound bytes vF
    have he5 := scratchExtC_alloc (b := em.nextU + 32) (by omega) he4.tempsBound bytes vRes
    have h0Lt : 0 < Codec.modulus bytes := Nat.two_pow_pos (8 * bytes)
    have hmLt : maxV < Codec.modulus bytes := by dsimp only [maxV]; omega
    have hrun : runPureOpsC [
        .binary .INT_SUB (.u em.nextU bytes) (.k bytes 0) cW,
        .binary .INT_SUB (.u (em.nextU + 8) bytes) (.k bytes maxV) (.u em.nextU bytes),
        .binary .INT_AND (.u (em.nextU + 16) bytes) tV (.u em.nextU bytes),
        .binary .INT_AND (.u (em.nextU + 24) bytes) fV (.u (em.nextU + 8) bytes),
        .binary .INT_OR (.u (em.nextU + 32) bytes) (.u (em.nextU + 16) bytes) (.u (em.nextU + 24) bytes)] sA = .ok s5 := by
      rw [runPureOpsC_binary .INT_SUB vMask (scratchC_read_k hby h0Lt) hrCW (scratchC_write_u hmA hby)
        (by rw [hcwSz]; simp [Codec.Binary.widths, Codec.Varnode.size]) rfl]
      rw [runPureOpsC_binary .INT_SUB vNotMask (scratchC_read_k hby hmLt) scratchC_read_u_eq
        (scratchC_write_u (by omega) hby) (by simp [Codec.Binary.widths, Codec.Varnode.size]) rfl]
      rw [runPureOpsC_binary .INT_AND vT ((he1.trans he2).readOld tV htB |>.trans hrT)
        (by rw [scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq)
        (scratchC_write_u (by omega) hby) (by rw [ht_sz]; simp [Codec.Binary.widths, Codec.Varnode.size]) rfl]
      rw [runPureOpsC_binary .INT_AND vF ((he1.trans (he2.trans he3)).readOld fV hfB |>.trans hrF)
        (by rw [scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq)
        (scratchC_write_u (by omega) hby) (by rw [hf_sz]; simp [Codec.Binary.widths, Codec.Varnode.size]) rfl]
      rw [runPureOpsC_binary .INT_OR vRes (by rw [scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq)
        scratchC_read_u_eq (scratchC_write_u (by omega) hby) (by simp [Codec.Binary.widths, Codec.Varnode.size]) rfl]
      rfl
    have hite : vRes = if vc == 1 then vt else vf := by
      have heq := ite_mask_eq_c (8 * bytes) vc vt vf hvc hvt hvf
      dsimp only [vRes, vT, vF, vMask, vNotMask, maxV, Codec.modulus]
      exact heq
    refine ⟨s5, hrun, by simpa [Nat.add_assoc] using he1.trans (he2.trans (he3.trans (he4.trans he5))), ?_⟩
    rw [← hite]; exact scratchC_read_u_eq
  unfold EmitC.emitIte
  rcases hby with rfl | rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨sB, hrun, hext, hrd⟩ := hmask e sc cV hmod htb hc_sz hc_b ht_b hf_b hc ht hf
    exact ⟨sB, _, rfl, rfl, rfl, hrun, hext, rfl, fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega,
      by simpa [EmitC.freshU, EmitC.addOps, Nat.add_assoc] using hrd⟩
  · simp only [show (4 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    let sc0 : Codec.Scratch := { sc with temps := (e.nextU, 4, vc) :: sc.temps }
    have he0 := scratchExtC_alloc hmod htb 4 vc
    have hrun0 : runPureOpsC [.unary .INT_ZEXT (.u e.nextU 4) cV] sc = .ok sc0 := by
      rw [runPureOpsC_unary .INT_ZEXT vc hc (scratchC_write_u hmod (Or.inr (Or.inl rfl)))
        (by rw [hc_sz]; rfl) rfl]; rfl
    let e0 : EmitC := { e with nextU := e.nextU + 8, ops := e.ops ++ [.unary .INT_ZEXT (.u e.nextU 4) cV] }
    obtain ⟨sB, hrunB, hextB, hrdB⟩ := hmask e0 sc0 (.u e.nextU 4) (by dsimp [e0]; omega) he0.tempsBound rfl
      (fun off _ heq => by cases heq; dsimp [e0]; omega) (vnBoundC_mono he0.le ht_b) (vnBoundC_mono he0.le hf_b)
      scratchC_read_u_eq ((he0.readOld tV ht_b).trans ht) ((he0.readOld fV hf_b).trans hf)
    refine ⟨sB, [.unary .INT_ZEXT (.u e.nextU 4) cV] ++ [
        .binary .INT_SUB (.u e0.nextU 4) (.k 4 0) (.u e.nextU 4),
        .binary .INT_SUB (.u (e0.nextU + 8) 4) (.k 4 (Codec.modulus 4 - 1)) (.u e0.nextU 4),
        .binary .INT_AND (.u (e0.nextU + 16) 4) tV (.u e0.nextU 4),
        .binary .INT_AND (.u (e0.nextU + 24) 4) fV (.u (e0.nextU + 8) 4),
        .binary .INT_OR (.u (e0.nextU + 32) 4) (.u (e0.nextU + 16) 4) (.u (e0.nextU + 24) 4)],
      by simp [e0, EmitC.freshU, EmitC.addOp, EmitC.addOps, List.append_assoc, Nat.add_assoc], rfl, rfl,
      by rw [runPureOpsC_append hrun0]; exact hrunB, he0.trans hextB, rfl,
      fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOp, EmitC.addOps]; omega,
      by simpa [e0, EmitC.freshU, EmitC.addOp, EmitC.addOps, Nat.add_assoc] using hrdB⟩
  · simp only [show (8 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    let sc0 : Codec.Scratch := { sc with temps := (e.nextU, 8, vc) :: sc.temps }
    have he0 := scratchExtC_alloc hmod htb 8 vc
    have hrun0 : runPureOpsC [.unary .INT_ZEXT (.u e.nextU 8) cV] sc = .ok sc0 := by
      rw [runPureOpsC_unary .INT_ZEXT vc hc (scratchC_write_u hmod (Or.inr (Or.inr rfl)))
        (by rw [hc_sz]; rfl) rfl]; rfl
    let e0 : EmitC := { e with nextU := e.nextU + 8, ops := e.ops ++ [.unary .INT_ZEXT (.u e.nextU 8) cV] }
    obtain ⟨sB, hrunB, hextB, hrdB⟩ := hmask e0 sc0 (.u e.nextU 8) (by dsimp [e0]; omega) he0.tempsBound rfl
      (fun off _ heq => by cases heq; dsimp [e0]; omega) (vnBoundC_mono he0.le ht_b) (vnBoundC_mono he0.le hf_b)
      scratchC_read_u_eq ((he0.readOld tV ht_b).trans ht) ((he0.readOld fV hf_b).trans hf)
    refine ⟨sB, [.unary .INT_ZEXT (.u e.nextU 8) cV] ++ [
        .binary .INT_SUB (.u e0.nextU 8) (.k 8 0) (.u e.nextU 8),
        .binary .INT_SUB (.u (e0.nextU + 8) 8) (.k 8 (Codec.modulus 8 - 1)) (.u e0.nextU 8),
        .binary .INT_AND (.u (e0.nextU + 16) 8) tV (.u e0.nextU 8),
        .binary .INT_AND (.u (e0.nextU + 24) 8) fV (.u (e0.nextU + 8) 8),
        .binary .INT_OR (.u (e0.nextU + 32) 8) (.u (e0.nextU + 16) 8) (.u (e0.nextU + 24) 8)],
      by simp [e0, EmitC.freshU, EmitC.addOp, EmitC.addOps, List.append_assoc, Nat.add_assoc], rfl, rfl,
      by rw [runPureOpsC_append hrun0]; exact hrunB, he0.trans hextB, rfl,
      fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOp, EmitC.addOps]; omega,
      by simpa [e0, EmitC.freshU, EmitC.addOp, EmitC.addOps, Nat.add_assoc] using hrdB⟩

theorem emitBitTestC_u_sim {e : EmitC} {src : Codec.Varnode} {bit dstOff : Nat} {sc : Codec.Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hbit : bit < 64)
    (hdstMod : dstOff % 8 = 0) (hdstLt : dstOff < e.nextU)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitBitTest src bit (.u dstOff 1)).ops = e.ops ++ ops ∧
      (e.emitBitTest src bit (.u dstOff 1)).tmps = e.tmps ∧
      (e.emitBitTest src bit (.u dstOff 1)).pending = e.pending ∧
      (e.emitBitTest src bit (.u dstOff 1)).nextU = e.nextU + 8 ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = sc.regs ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 8) ∧
      (∀ off n, off < e.nextU → off ≠ dstOff → sc'.read (.u off n) = sc.read (.u off n)) ∧
      sc'.read (.u dstOff 1) = .ok (if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0) := by
  unfold EmitC.emitBitTest
  let vMask := v &&& 2 ^ bit
  let vBit := if vMask = 0 then 0 else 1
  let s1 : Codec.Scratch := { sc with temps := (e.nextU, 8, vMask) :: sc.temps }
  let s2 : Codec.Scratch := { s1 with temps := (dstOff, 1, vBit) :: s1.temps }
  have hp8 : 2 ^ bit < Codec.modulus 8 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hrun : runPureOpsC [
      .binary .INT_AND (.u e.nextU 8) src (.k 8 (2 ^ bit)),
      .binary .INT_NOTEQUAL (.u dstOff 1) (.u e.nextU 8) (.k 8 0)] sc = .ok s2 := by
    rw [runPureOpsC_binary .INT_AND vMask hr (scratchC_read_k (Or.inr (Or.inr rfl)) hp8)
      (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOpsC_binary .INT_NOTEQUAL vBit scratchC_read_u_eq
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratchC_write_u hdstMod (Or.inl rfl)) (by rfl) rfl]
    rfl
  have hval : vBit = if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0 := by
    dsimp only [vBit, vMask]; rw [bitTest_bne_iff]; rfl
  refine ⟨s2, _, rfl, rfl, rfl, rfl, hrun, rfl, ?_, ?_, ?_⟩
  · intro off n w hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; omega
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3; omega
      · have := htb off n w h4; omega
  · intro off n hoff hne
    change ({ s1 with temps := (dstOff, 1, vBit) :: s1.temps } : Codec.Scratch).read (.u off n) = _
    rw [scratchC_read_u_ne hne, scratchC_read_u_ne (by omega)]
  · rw [← hval]; exact scratchC_read_u_eq

theorem emitBitTestC_flag_sim {e : EmitC} {src dst : Codec.Varnode} {bit : Nat} {sc : Codec.Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8) (hbit : bit < 64)
    (hdst : dst = .CF ∨ dst = .PF ∨ dst = .ZF ∨ dst = .SF ∨ dst = .OF)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitBitTest src bit dst).ops = e.ops ++ ops ∧
      (e.emitBitTest src bit dst).tmps = e.tmps ∧
      (e.emitBitTest src bit dst).pending = e.pending ∧
      (e.emitBitTest src bit dst).nextU = e.nextU + 8 ∧
      runPureOpsC ops sc = .ok sc' ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 8) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) ∧
      sc' = match dst with
        | .CF => { sc with regs.cf := (if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0), temps := (e.nextU, 8, v &&& 2 ^ bit) :: sc.temps }
        | .PF => { sc with regs.pf := (if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0), temps := (e.nextU, 8, v &&& 2 ^ bit) :: sc.temps }
        | .ZF => { sc with regs.zf := (if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0), temps := (e.nextU, 8, v &&& 2 ^ bit) :: sc.temps }
        | .SF => { sc with regs.sf := (if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0), temps := (e.nextU, 8, v &&& 2 ^ bit) :: sc.temps }
        | _   => { sc with regs.of_ := (if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0), temps := (e.nextU, 8, v &&& 2 ^ bit) :: sc.temps } := by
  unfold EmitC.emitBitTest
  let vMask := v &&& 2 ^ bit
  let vBit := if vMask = 0 then 0 else 1
  have hp8 : 2 ^ bit < Codec.modulus 8 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hval : vBit = if ((v / 2 ^ bit) &&& 1) != 0 then 1 else 0 := by
    dsimp only [vBit, vMask]; rw [bitTest_bne_iff]; rfl
  let s1 : Codec.Scratch := { sc with temps := (e.nextU, 8, vMask) :: sc.temps }
  have hstep1 : ∀ (d : Codec.Varnode) (s2 : Codec.Scratch),
      s1.write d vBit = .ok s2 → d.size = 1 →
      runPureOpsC [
        .binary .INT_AND (.u e.nextU 8) src (.k 8 (2 ^ bit)),
        .binary .INT_NOTEQUAL d (.u e.nextU 8) (.k 8 0)] sc = .ok s2 := by
    intro d s2 hw hd
    rw [runPureOpsC_binary .INT_AND vMask hr (scratchC_read_k (Or.inr (Or.inr rfl)) hp8)
      (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOpsC_binary .INT_NOTEQUAL vBit (a := .u e.nextU 8) (scratchC_read_u_eq (v := vMask))
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) hw (by rw [hd]; rfl) rfl]
    rfl
  have htbS1 : ∀ off n w, (off, n, w) ∈ s1.temps → off < e.nextU + 8 := fun off n w hm => by
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; omega
    · have := htb off n w h2; omega
  rcases hdst with rfl | rfl | rfl | rfl | rfl
  · refine ⟨{ s1 with regs.cf := vBit }, _, rfl, rfl, rfl, rfl, hstep1 .CF _ rfl rfl,
      htbS1, fun off n hoff => scratchC_read_u_ne_regs _ sc.regs (by omega), by rw [hval]⟩
  · refine ⟨{ s1 with regs.pf := vBit }, _, rfl, rfl, rfl, rfl, hstep1 .PF _ rfl rfl,
      htbS1, fun off n hoff => scratchC_read_u_ne_regs _ sc.regs (by omega), by rw [hval]⟩
  · refine ⟨{ s1 with regs.zf := vBit }, _, rfl, rfl, rfl, rfl, hstep1 .ZF _ rfl rfl,
      htbS1, fun off n hoff => scratchC_read_u_ne_regs _ sc.regs (by omega), by rw [hval]⟩
  · refine ⟨{ s1 with regs.sf := vBit }, _, rfl, rfl, rfl, rfl, hstep1 .SF _ rfl rfl,
      htbS1, fun off n hoff => scratchC_read_u_ne_regs _ sc.regs (by omega), by rw [hval]⟩
  · refine ⟨{ s1 with regs.of_ := vBit }, _, rfl, rfl, rfl, rfl, hstep1 .OF _ rfl rfl,
      htbS1, fun off n hoff => scratchC_read_u_ne_regs _ sc.regs (by omega), by rw [hval]⟩

theorem emitParity8C_u_sim {e : EmitC} {src : Codec.Varnode} {dstOff : Nat} {sc : Codec.Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8)
    (hdstMod : dstOff % 8 = 0) (hdstLt : dstOff < e.nextU)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitParity8 src (.u dstOff 1)).ops = e.ops ++ ops ∧
      (e.emitParity8 src (.u dstOff 1)).tmps = e.tmps ∧
      (e.emitParity8 src (.u dstOff 1)).pending = e.pending ∧
      (e.emitParity8 src (.u dstOff 1)).nextU = e.nextU + 24 ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = sc.regs ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 24) ∧
      (∀ off n, off < e.nextU → off ≠ dstOff → sc'.read (.u off n) = sc.read (.u off n)) ∧
      sc'.read (.u dstOff 1) = .ok (if Vex.parity8 (v % 256) then 1 else 0) := by
  unfold EmitC.emitParity8
  let vLow := v &&& 255
  let vPop := (BitVec.ofNat 64 vLow).cpop.toNat
  let vBit := vPop &&& 1
  let vRes := if vBit = 0 then 1 else 0
  let s1 : Codec.Scratch := { sc with temps := (e.nextU, 8, vLow) :: sc.temps }
  let s2 : Codec.Scratch := { s1 with temps := (e.nextU + 8, 1, vPop) :: s1.temps }
  let s3 : Codec.Scratch := { s2 with temps := (e.nextU + 16, 1, vBit) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with temps := (dstOff, 1, vRes) :: s3.temps }
  have hrun : runPureOpsC [
      .binary .INT_AND (.u e.nextU 8) src (.k 8 255),
      .unary .POPCOUNT (.u (e.nextU + 8) 1) (.u e.nextU 8),
      .binary .INT_AND (.u (e.nextU + 16) 1) (.u (e.nextU + 8) 1) (.k 1 1),
      .binary .INT_EQUAL (.u dstOff 1) (.u (e.nextU + 16) 1) (.k 1 0)] sc = .ok s4 := by
    rw [runPureOpsC_binary .INT_AND vLow hr (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOpsC_unary .POPCOUNT vPop (a := .u e.nextU 8) (scratchC_read_u_eq (v := vLow))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_binary .INT_AND vBit (a := .u (e.nextU + 8) 1) (scratchC_read_u_eq (v := vPop))
      (scratchC_read_k (Or.inl rfl) (by decide))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_binary .INT_EQUAL vRes (a := .u (e.nextU + 16) 1) (scratchC_read_u_eq (v := vBit))
      (scratchC_read_k (Or.inl rfl) (by decide))
      (scratchC_write_u hdstMod (Or.inl rfl)) (by rfl) rfl]
    rfl
  have hpar : vRes = if Vex.parity8 (v % 256) then 1 else 0 := by
    dsimp only [vRes, vBit, vPop, vLow]
    exact parity8_cpop_eq v
  refine ⟨s4, _, rfl, rfl, rfl, rfl, hrun, rfl, ?_, ?_, ?_⟩
  · intro off n w hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; omega
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3; omega
      · rcases List.mem_cons.mp h4 with h5 | h6
        · cases h5; omega
        · rcases List.mem_cons.mp h6 with h7 | h8
          · cases h7; omega
          · have := htb off n w h8; omega
  · intro off n hoff hne
    change ({ s3 with temps := (dstOff, 1, vRes) :: s3.temps } : Codec.Scratch).read (.u off n) = _
    rw [scratchC_read_u_ne hne, scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]
  · rw [← hpar]; exact scratchC_read_u_eq

theorem emitParity8C_pf_sim {e : EmitC} {src : Codec.Varnode} {sc : Codec.Scratch} {v : Nat}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : src.size = 8)
    (hr : sc.read src = .ok v) :
    ∃ sc' ops,
      (e.emitParity8 src .PF).ops = e.ops ++ ops ∧
      (e.emitParity8 src .PF).tmps = e.tmps ∧
      (e.emitParity8 src .PF).pending = e.pending ∧
      (e.emitParity8 src .PF).nextU = e.nextU + 24 ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with pf := if Vex.parity8 (v % 256) then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e.nextU + 24) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitC.emitParity8
  let vLow := v &&& 255
  let vPop := (BitVec.ofNat 64 vLow).cpop.toNat
  let vBit := vPop &&& 1
  let vRes := if vBit = 0 then 1 else 0
  let s1 : Codec.Scratch := { sc with temps := (e.nextU, 8, vLow) :: sc.temps }
  let s2 : Codec.Scratch := { s1 with temps := (e.nextU + 8, 1, vPop) :: s1.temps }
  let s3 : Codec.Scratch := { s2 with temps := (e.nextU + 16, 1, vBit) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with regs.pf := vRes }
  have hrun : runPureOpsC [
      .binary .INT_AND (.u e.nextU 8) src (.k 8 255),
      .unary .POPCOUNT (.u (e.nextU + 8) 1) (.u e.nextU 8),
      .binary .INT_AND (.u (e.nextU + 16) 1) (.u (e.nextU + 8) 1) (.k 1 1),
      .binary .INT_EQUAL .PF (.u (e.nextU + 16) 1) (.k 1 0)] sc = .ok s4 := by
    rw [runPureOpsC_binary .INT_AND vLow hr (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz]; rfl) rfl]
    rw [runPureOpsC_unary .POPCOUNT vPop (a := .u e.nextU 8) (scratchC_read_u_eq (v := vLow))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_binary .INT_AND vBit (a := .u (e.nextU + 8) 1) (scratchC_read_u_eq (v := vPop))
      (scratchC_read_k (Or.inl rfl) (by decide))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_binary .INT_EQUAL vRes (a := .u (e.nextU + 16) 1) (scratchC_read_u_eq (v := vBit))
      (scratchC_read_k (Or.inl rfl) (by decide))
      rfl (by rfl) rfl]
    rfl
  have hpar : vRes = if Vex.parity8 (v % 256) then 1 else 0 := by
    dsimp only [vRes, vBit, vPop, vLow]
    exact parity8_cpop_eq v
  refine ⟨s4, _, rfl, rfl, rfl, rfl, hrun, ?_, ?_, ?_⟩
  · change { sc.regs with pf := vRes } = _; rw [hpar]
  · intro off n w hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; omega
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3; omega
      · rcases List.mem_cons.mp h4 with h5 | h6
        · cases h5; omega
        · have := htb off n w h6; omega
  · intro off n hoff
    change ({ regs := s4.regs, temps := (e.nextU + 16, 1, vBit) :: (e.nextU + 8, 1, vPop) :: (e.nextU, 8, vLow) :: sc.temps } : Codec.Scratch).read (.u off n) = _
    rw [scratchC_read_u_ne_regs s4.regs s2.regs (by omega),
        scratchC_read_u_ne_regs s2.regs s1.regs (by omega),
        scratchC_read_u_ne_regs s1.regs sc.regs (by omega)]


private def pickCondC (e : EmitC) (cond : Nat) (fCF fPF fZF fSF fOF : Codec.Varnode) :
    Except BridgeError (Codec.Varnode × EmitC) :=
  let pick (f : Codec.Varnode) (neg : Bool) : Codec.Varnode × EmitC :=
    let (u1, e1) :=
      if neg then
        let (u, e') := e.freshU 1
        (u, e'.addOp (.unary .BOOL_NEGATE u f))
      else (f, e)
    let (u8, e2) := e1.freshU 8
    (u8, e2.addOp (.unary .INT_ZEXT u8 u1))
  if cond == Vex.condO then .ok (pick fOF false)
  else if cond == Vex.condNO then .ok (pick fOF true)
  else if cond == Vex.condB then .ok (pick fCF false)
  else if cond == Vex.condNB then .ok (pick fCF true)
  else if cond == Vex.condZ then .ok (pick fZF false)
  else if cond == Vex.condNZ then .ok (pick fZF true)
  else if cond == Vex.condS then .ok (pick fSF false)
  else if cond == Vex.condNS then .ok (pick fSF true)
  else if cond == Vex.condP then .ok (pick fPF false)
  else if cond == Vex.condNP then .ok (pick fPF true)
  else if cond == Vex.condBE then
    let (uOr, e1) := e.freshU 1
    let (u8, e2) := e1.freshU 8
    .ok (u8, e2.addOps [.binary .BOOL_OR uOr fCF fZF, .unary .INT_ZEXT u8 uOr])
  else if cond == Vex.condNBE then
    let (uOr, e1) := e.freshU 1
    let (uNeg, e2) := e1.freshU 1
    let (u8, e3) := e2.freshU 8
    .ok (u8, e3.addOps [.binary .BOOL_OR uOr fCF fZF, .unary .BOOL_NEGATE uNeg uOr, .unary .INT_ZEXT u8 uNeg])
  else .error (.unsupportedCondCode cond)

private theorem emitPickCondC_sim {e e' : EmitC} {sc : Codec.Scratch}
    {fCF fPF fZF fSF fOF vn : Codec.Varnode} {fl : Vex.Flags} {cond : Nat} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz : fCF.size = 1 ∧ fPF.size = 1 ∧ fZF.size = 1 ∧ fSF.size = 1 ∧ fOF.size = 1)
    (hr : sc.read fCF = .ok (if fl.cf then 1 else 0) ∧
          sc.read fPF = .ok (if fl.pf then 1 else 0) ∧
          sc.read fZF = .ok (if fl.zf then 1 else 0) ∧
          sc.read fSF = .ok (if fl.sf then 1 else 0) ∧
          sc.read fOF = .ok (if fl.of_ then 1 else 0))
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hres : pickCondC e cond fCF fPF fZF fSF fOF = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  let pick (f : Codec.Varnode) (neg : Bool) : Codec.Varnode × EmitC :=
    let (u1, e1) :=
      if neg then
        let (u, e') := e.freshU 1
        (u, e'.addOp (.unary .BOOL_NEGATE u f))
      else (f, e)
    let (u8, e2) := e1.freshU 8
    (u8, e2.addOp (.unary .INT_ZEXT u8 u1))
  have hpick_pos : ∀ (f : Codec.Varnode) (bv : Bool), f.size = 1 → sc.read f = .ok (if bv then 1 else 0) →
      ∃ sc' ops,
        (pick f false).2.ops = e.ops ++ ops ∧ (pick f false).2.tmps = e.tmps ∧ (pick f false).2.pending = e.pending ∧
        runPureOpsC ops sc = .ok sc' ∧ ScratchExtC e.nextU (pick f false).2.nextU sc sc' ∧
        (pick f false).1.size = 8 ∧ VnBoundC (pick f false).2.nextU (pick f false).1 ∧
        sc'.read (pick f false).1 = .ok (if bv then 1 else 0) := by
    intro f bv hfs hfr
    let s1 : Codec.Scratch := { sc with temps := (e.nextU, 8, if bv then 1 else 0) :: sc.temps }
    refine ⟨s1, [.unary .INT_ZEXT (.u e.nextU 8) f], rfl, rfl, rfl, ?_, scratchExtC_alloc hmod htb 8 _, rfl,
      fun off _ heq => by cases heq; dsimp [pick, EmitC.freshU, EmitC.addOp]; omega, scratchC_read_u_eq⟩
    rw [runPureOpsC_unary .INT_ZEXT (if bv then 1 else 0) hfr (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hfs]; rfl) rfl]; rfl
  have hpick_neg : ∀ (f : Codec.Varnode) (bv : Bool), f.size = 1 → sc.read f = .ok (if bv then 1 else 0) →
      ∃ sc' ops,
        (pick f true).2.ops = e.ops ++ ops ∧ (pick f true).2.tmps = e.tmps ∧ (pick f true).2.pending = e.pending ∧
        runPureOpsC ops sc = .ok sc' ∧ ScratchExtC e.nextU (pick f true).2.nextU sc sc' ∧
        (pick f true).1.size = 8 ∧ VnBoundC (pick f true).2.nextU (pick f true).1 ∧
        sc'.read (pick f true).1 = .ok (if !bv then 1 else 0) := by
    intro f bv hfs hfr
    let s1 : Codec.Scratch := { sc with temps := (e.nextU, 1, if !bv then 1 else 0) :: sc.temps }
    let s2 : Codec.Scratch := { s1 with temps := (e.nextU + 8, 8, if !bv then 1 else 0) :: s1.temps }
    have he1 := scratchExtC_alloc hmod htb 1 (if !bv then 1 else 0)
    have he2 := scratchExtC_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 8 (if !bv then 1 else 0)
    refine ⟨s2, [.unary .BOOL_NEGATE (.u e.nextU 1) f, .unary .INT_ZEXT (.u (e.nextU + 8) 8) (.u e.nextU 1)],
      by simp [pick, EmitC.freshU, EmitC.addOp, List.append_assoc], rfl, rfl, ?_, he1.trans he2, rfl,
      fun off _ heq => by cases heq; dsimp [pick, EmitC.freshU, EmitC.addOp]; omega, scratchC_read_u_eq⟩
    rw [runPureOpsC_unary .BOOL_NEGATE (if !bv then 1 else 0) hfr (scratchC_write_u hmod (Or.inl rfl)) (by rw [hfs]; rfl) (boolNat_neg_c bv)]
    rw [runPureOpsC_unary .INT_ZEXT (if !bv then 1 else 0) (dst := .u (e.nextU + 8) 8) (a := .u e.nextU 1)
      (scratchC_read_u_eq (v := if !bv then 1 else 0)) (scratchC_write_u (by omega) (Or.inr (Or.inr rfl))) (by rfl) rfl]; rfl
  unfold Vex.evalCondCode at hcd
  unfold pickCondC at hres
  by_cases h1 : cond == Vex.condO
  · simp only [h1, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_pos fOF fl.of_ hsz.2.2.2.2 hr.2.2.2.2
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h2 : cond == Vex.condNO
  · simp only [h2, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_neg fOF fl.of_ hsz.2.2.2.2 hr.2.2.2.2
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h3 : cond == Vex.condB
  · simp only [h3, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_pos fCF fl.cf hsz.1 hr.1
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h4 : cond == Vex.condNB
  · simp only [h4, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_neg fCF fl.cf hsz.1 hr.1
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h5 : cond == Vex.condZ
  · simp only [h5, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_pos fZF fl.zf hsz.2.2.1 hr.2.2.1
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h6 : cond == Vex.condNZ
  · simp only [h6, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_neg fZF fl.zf hsz.2.2.1 hr.2.2.1
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h7 : cond == Vex.condS
  · have hcEq : cond = Vex.condS := by simpa using h7
    subst hcEq
    simp only [show (Vex.condS == Vex.condBE) = false by decide,
      show (Vex.condS == Vex.condNBE) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd hres
    subst hcd; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_pos fSF fl.sf hsz.2.2.2.1 hr.2.2.2.1
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h8 : cond == Vex.condNS
  · have hcEq : cond = Vex.condNS := by simpa using h8
    subst hcEq
    simp only [show (Vex.condNS == Vex.condBE) = false by decide,
      show (Vex.condNS == Vex.condNBE) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd hres
    subst hcd; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_neg fSF fl.sf hsz.2.2.2.1 hr.2.2.2.1
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h9 : cond == Vex.condP
  · have hcEq : cond = Vex.condP := by simpa using h9
    subst hcEq
    simp only [show (Vex.condP == Vex.condBE) = false by decide,
      show (Vex.condP == Vex.condNBE) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd hres
    subst hcd; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_pos fPF fl.pf hsz.2.1 hr.2.1
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h10 : cond == Vex.condNP
  · have hcEq : cond = Vex.condNP := by simpa using h10
    subst hcEq
    simp only [show (Vex.condNP == Vex.condBE) = false by decide,
      show (Vex.condNP == Vex.condNBE) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hcd hres
    subst hcd; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩; exact hpick_neg fPF fl.pf hsz.2.1 hr.2.1
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h11 : cond == Vex.condBE
  · simp only [h11, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
    let vOr := if (fl.cf || fl.zf) then 1 else 0
    let s1 : Codec.Scratch := { sc with temps := (e.nextU, 1, vOr) :: sc.temps }
    let s2 : Codec.Scratch := { s1 with temps := (e.nextU + 8, 8, vOr) :: s1.temps }
    have he1 := scratchExtC_alloc hmod htb 1 vOr
    have he2 := scratchExtC_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 8 vOr
    refine ⟨s2, [.binary .BOOL_OR (.u e.nextU 1) fCF fZF, .unary .INT_ZEXT (.u (e.nextU + 8) 8) (.u e.nextU 1)],
      rfl, rfl, rfl, ?_, he1.trans he2, rfl,
      fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega, scratchC_read_u_eq⟩
    rw [runPureOpsC_binary .BOOL_OR vOr hr.1 hr.2.2.1 (scratchC_write_u hmod (Or.inl rfl))
      (by rw [hsz.1, hsz.2.2.1]; rfl) (boolNat_or_c fl.cf fl.zf)]
    rw [runPureOpsC_unary .INT_ZEXT vOr (dst := .u (e.nextU + 8) 8) (a := .u e.nextU 1)
      (scratchC_read_u_eq (v := vOr)) (scratchC_write_u (by omega) (Or.inr (Or.inr rfl))) (by rfl) rfl]; rfl
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at hcd hres
  by_cases h12 : cond == Vex.condNBE
  · simp only [h12, ↓reduceIte, Except.ok.injEq] at hcd hres; subst hcd
    rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
    let vOr := if (fl.cf || fl.zf) then 1 else 0
    let vNeg := if !(fl.cf || fl.zf) then 1 else 0
    let s1 : Codec.Scratch := { sc with temps := (e.nextU, 1, vOr) :: sc.temps }
    let s2 : Codec.Scratch := { s1 with temps := (e.nextU + 8, 1, vNeg) :: s1.temps }
    let s3 : Codec.Scratch := { s2 with temps := (e.nextU + 16, 8, vNeg) :: s2.temps }
    have he1 := scratchExtC_alloc hmod htb 1 vOr
    have he2 := scratchExtC_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 1 vNeg
    have he3 := scratchExtC_alloc (b := e.nextU + 16) (by omega) he2.tempsBound 8 vNeg
    refine ⟨s3, [.binary .BOOL_OR (.u e.nextU 1) fCF fZF,
        .unary .BOOL_NEGATE (.u (e.nextU + 8) 1) (.u e.nextU 1),
        .unary .INT_ZEXT (.u (e.nextU + 16) 8) (.u (e.nextU + 8) 1)],
      rfl, rfl, rfl, ?_, he1.trans (he2.trans he3), rfl,
      fun off _ heq => by cases heq; dsimp [EmitC.freshU, EmitC.addOps]; omega, scratchC_read_u_eq⟩
    rw [runPureOpsC_binary .BOOL_OR vOr hr.1 hr.2.2.1 (scratchC_write_u hmod (Or.inl rfl))
      (by rw [hsz.1, hsz.2.2.1]; rfl) (boolNat_or_c fl.cf fl.zf)]
    rw [runPureOpsC_unary .BOOL_NEGATE vNeg (dst := .u (e.nextU + 8) 1) (a := .u e.nextU 1)
      (scratchC_read_u_eq (v := vOr)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) (boolNat_neg_c _)]
    rw [runPureOpsC_unary .INT_ZEXT vNeg (dst := .u (e.nextU + 16) 8) (a := .u (e.nextU + 8) 1)
      (scratchC_read_u_eq (v := vNeg)) (scratchC_write_u (by omega) (Or.inr (Or.inr rfl))) (by rfl) rfl]; rfl
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hres
  cases hres

theorem emitArchCondC_sim {e e' : EmitC} {sc : Codec.Scratch} {vn : Codec.Varnode} {cond : Nat} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hfl : sc.regs.cf < 2 ∧ sc.regs.pf < 2 ∧ sc.regs.zf < 2 ∧ sc.regs.sf < 2 ∧ sc.regs.of_ < 2)
    (hcd : Vex.evalCondCode cond ⟨sc.regs.cf == 1, sc.regs.pf == 1, sc.regs.zf == 1, sc.regs.sf == 1, sc.regs.of_ == 1⟩ = .ok b)
    (hemit : e.emitArchCond cond = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  have hhr : sc.read .CF = .ok (if (sc.regs.cf == 1) then 1 else 0) ∧
             sc.read .PF = .ok (if (sc.regs.pf == 1) then 1 else 0) ∧
             sc.read .ZF = .ok (if (sc.regs.zf == 1) then 1 else 0) ∧
             sc.read .SF = .ok (if (sc.regs.sf == 1) then 1 else 0) ∧
             sc.read .OF = .ok (if (sc.regs.of_ == 1) then 1 else 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Codec.Scratch.read, Except.ok.injEq]; exact (boolNat_beq1_c hfl.1).symm
    · simp only [Codec.Scratch.read, Except.ok.injEq]; exact (boolNat_beq1_c hfl.2.1).symm
    · simp only [Codec.Scratch.read, Except.ok.injEq]; exact (boolNat_beq1_c hfl.2.2.1).symm
    · simp only [Codec.Scratch.read, Except.ok.injEq]; exact (boolNat_beq1_c hfl.2.2.2.1).symm
    · simp only [Codec.Scratch.read, Except.ok.injEq]; exact (boolNat_beq1_c hfl.2.2.2.2).symm
  exact emitPickCondC_sim hmod htb ⟨rfl, rfl, rfl, rfl, rfl⟩ hhr hcd hemit

private theorem emitLazyCond_eq_pick {e : EmitC} {cond opCode : Nat} {u1 u2 : Codec.Varnode}
    {fCF fPF fZF fSF fOF : Codec.Varnode} {eM : EmitC}
    (hpre :
      (if opCode == Vex.ccOpCopy then
        let (cf, e) := e.freshU 1; let e := e.emitBitTest u1 0 cf
        let (pf, e) := e.freshU 1; let e := e.emitBitTest u1 2 pf
        let (zf, e) := e.freshU 1; let e := e.emitBitTest u1 6 zf
        let (sf, e) := e.freshU 1; let e := e.emitBitTest u1 7 sf
        let (of_, e) := e.freshU 1; let e := e.emitBitTest u1 11 of_
        pure (cf, pf, zf, sf, of_, e)
      else if opCode == Vex.ccOpSubQ then
        let (cf, e) := e.freshU 1
        let (of_, e) := e.freshU 1
        let (uRes, e) := e.freshU 8
        let (sf, e) := e.freshU 1
        let (zf, e) := e.freshU 1
        let (pf, e) := e.freshU 1
        let e := e.addOps [
          .binary .INT_LESS cf u1 u2,
          .binary .INT_SBORROW of_ u1 u2,
          .binary .INT_SUB uRes u1 u2,
          .binary .INT_SLESS sf uRes (.k 8 0),
          .binary .INT_EQUAL zf uRes (.k 8 0)
        ]
        let e := e.emitParity8 uRes pf
        pure (cf, pf, zf, sf, of_, e)
      else if opCode == Vex.ccOpLogicB then
        let (u1', e) := e.emitTrunc64to8 u1
        let (cf, e) := e.freshU 1
        let (of_, e) := e.freshU 1
        let (sf, e) := e.freshU 1
        let (zf, e) := e.freshU 1
        let (pf, e) := e.freshU 1
        let e := e.addOps [
          .unary .COPY cf (.k 1 0),
          .unary .COPY of_ (.k 1 0),
          .binary .INT_SLESS sf u1' (.k 1 0),
          .binary .INT_EQUAL zf u1' (.k 1 0)
        ]
        let e := e.emitParity8 u1 pf
        pure (cf, pf, zf, sf, of_, e)
      else if opCode == Vex.ccOpLogicL then
        let (u4, e) := e.emitTrunc64to32 u1
        let (cf, e) := e.freshU 1
        let (of_, e) := e.freshU 1
        let (sf, e) := e.freshU 1
        let (zf, e) := e.freshU 1
        let (pf, e) := e.freshU 1
        let e := e.addOps [
          .unary .COPY cf (.k 1 0),
          .unary .COPY of_ (.k 1 0),
          .binary .INT_SLESS sf u4 (.k 4 0),
          .binary .INT_EQUAL zf u4 (.k 4 0)
        ]
        let e := e.emitParity8 u1 pf
        pure (cf, pf, zf, sf, of_, e)
      else if opCode == Vex.ccOpShrQ then
        let (cf, e) := e.freshU 1; let e := e.emitBitTest u2 0 cf
        let (pf, e) := e.freshU 1; let e := e.emitParity8 u1 pf
        let (zf, e) := e.freshU 1; let e := e.addOp (.binary .INT_EQUAL zf u1 (.k 8 0))
        let (sf, e) := e.freshU 1; let e := e.addOp (.binary .INT_SLESS sf u1 (.k 8 0))
        let (s1, e) := e.freshU 1
        let (s2, e) := e.freshU 1
        let (of_, e) := e.freshU 1
        let e := e.addOps [
          .binary .INT_SLESS s1 u1 (.k 8 0),
          .binary .INT_SLESS s2 u2 (.k 8 0),
          .binary .INT_NOTEQUAL of_ s1 s2
        ]
        pure (cf, pf, zf, sf, of_, e)
      else
        throw (.unsupportedFlagOp opCode) : Except BridgeError _) = .ok (fCF, fPF, fZF, fSF, fOF, eM)) :
    e.emitLazyCond cond opCode u1 u2 = pickCondC eM cond fCF fPF fZF fSF fOF := by
  unfold EmitC.emitLazyCond pickCondC
  by_cases h1 : opCode = Vex.ccOpCopy
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpre ⊢
    rcases hpre with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  by_cases h2 : opCode = Vex.ccOpSubQ
  · subst h2; simp only [show (Vex.ccOpSubQ == Vex.ccOpCopy) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpre ⊢
    rcases hpre with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  by_cases h3 : opCode = Vex.ccOpLogicB
  · subst h3; simp only [show (Vex.ccOpLogicB == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpLogicB == Vex.ccOpSubQ) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpre ⊢
    rcases hpre with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  by_cases h4 : opCode = Vex.ccOpLogicL
  · subst h4; simp only [show (Vex.ccOpLogicL == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpLogicL == Vex.ccOpSubQ) = false by decide,
      show (Vex.ccOpLogicL == Vex.ccOpLogicB) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpre ⊢
    rcases hpre with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  by_cases h5 : opCode = Vex.ccOpShrQ
  · subst h5; simp only [show (Vex.ccOpShrQ == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpSubQ) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpLogicB) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpLogicL) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpre ⊢
    rcases hpre with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
    throw, throwThe, MonadExceptOf.throw] at hpre

private theorem emitLazyCondC_copy {e e' : EmitC} {sc : Codec.Scratch} {u1 u2 vn : Codec.Varnode}
    {cond d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hb1 : VnBoundC e.nextU u1) (hr1 : sc.read u1 = .ok d1)
    (hfl : Vex.evalFlags Vex.ccOpCopy d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond Vex.ccOpCopy u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  have hflEq : fl = ⟨(d1 &&& 1) != 0, ((d1 / 4) &&& 1) != 0, ((d1 / 64) &&& 1) != 0,
      ((d1 / 128) &&& 1) != 0, ((d1 / 2048) &&& 1) != 0⟩ := by
    unfold Vex.evalFlags at hfl; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hfl; exact hfl.symm
  subst hflEq
  let e0 := { e with nextU := e.nextU + 8 }
  have htb0 : ∀ off n w, (off, n, w) ∈ sc.temps → off < e0.nextU := fun o n w h => by have := htb o n w h; dsimp [e0]; omega
  obtain ⟨s1, ops1, hops1, htmps1, hpend1, hnext1, hrun1, hregs1, htb1, hold1, hcf1⟩ :=
    emitBitTestC_u_sim (e := e0) (bit := 0) (dstOff := e.nextU) (by dsimp [e0]; omega) htb0 hsz1 (by decide) hmod (by dsimp [e0]; omega) hr1
  let e1 := e0.emitBitTest u1 0 (.u e.nextU 1)
  have hn1 : e1.nextU = e.nextU + 16 := by change (e0.emitBitTest u1 0 (.u e.nextU 1)).nextU = _; rw [hnext1]
  let e1' := { e1 with nextU := e1.nextU + 8 }
  have htb1' : ∀ off n w, (off, n, w) ∈ s1.temps → off < e1'.nextU := fun o n w h => by have := htb1 o n w h; dsimp [e1', e0] at *; omega
  have hu1_1 : s1.read u1 = .ok d1 :=
    (readC_preserve_of_regs_eq hregs1 (fun o n ho => hold1 o n (by dsimp [e0]; omega) (by omega)) hb1).trans hr1
  obtain ⟨s2, ops2, hops2, htmps2, hpend2, hnext2, hrun2, hregs2, htb2, hold2, hpf2⟩ :=
    emitBitTestC_u_sim (e := e1') (bit := 2) (dstOff := e1.nextU) (by dsimp [e1']; omega) htb1' hsz1 (by decide) (by omega) (by dsimp [e1']; omega) hu1_1
  let e2 := e1'.emitBitTest u1 2 (.u e1.nextU 1)
  have hn2 : e2.nextU = e.nextU + 32 := by change (e1'.emitBitTest u1 2 (.u e1.nextU 1)).nextU = _; rw [hnext2]; dsimp [e1']; omega
  let e2' := { e2 with nextU := e2.nextU + 8 }
  have htb2' : ∀ off n w, (off, n, w) ∈ s2.temps → off < e2'.nextU := fun o n w h => by have := htb2 o n w h; dsimp [e2', e1'] at *; omega
  have hu1_2 : s2.read u1 = .ok d1 :=
    (readC_preserve_of_regs_eq hregs2 (fun o n ho => hold2 o n (by dsimp [e1']; omega) (by omega)) hb1).trans hu1_1
  obtain ⟨s3, ops3, hops3, htmps3, hpend3, hnext3, hrun3, hregs3, htb3, hold3, hzf3⟩ :=
    emitBitTestC_u_sim (e := e2') (bit := 6) (dstOff := e2.nextU) (by dsimp [e2']; omega) htb2' hsz1 (by decide) (by omega) (by dsimp [e2']; omega) hu1_2
  let e3 := e2'.emitBitTest u1 6 (.u e2.nextU 1)
  have hn3 : e3.nextU = e.nextU + 48 := by change (e2'.emitBitTest u1 6 (.u e2.nextU 1)).nextU = _; rw [hnext3]; dsimp [e2']; omega
  let e3' := { e3 with nextU := e3.nextU + 8 }
  have htb3' : ∀ off n w, (off, n, w) ∈ s3.temps → off < e3'.nextU := fun o n w h => by have := htb3 o n w h; dsimp [e3', e2'] at *; omega
  have hu1_3 : s3.read u1 = .ok d1 :=
    (readC_preserve_of_regs_eq hregs3 (fun o n ho => hold3 o n (by dsimp [e2']; omega) (by omega)) hb1).trans hu1_2
  obtain ⟨s4, ops4, hops4, htmps4, hpend4, hnext4, hrun4, hregs4, htb4, hold4, hsf4⟩ :=
    emitBitTestC_u_sim (e := e3') (bit := 7) (dstOff := e3.nextU) (by dsimp [e3']; omega) htb3' hsz1 (by decide) (by omega) (by dsimp [e3']; omega) hu1_3
  let e4 := e3'.emitBitTest u1 7 (.u e3.nextU 1)
  have hn4 : e4.nextU = e.nextU + 64 := by change (e3'.emitBitTest u1 7 (.u e3.nextU 1)).nextU = _; rw [hnext4]; dsimp [e3']; omega
  let e4' := { e4 with nextU := e4.nextU + 8 }
  have htb4' : ∀ off n w, (off, n, w) ∈ s4.temps → off < e4'.nextU := fun o n w h => by have := htb4 o n w h; dsimp [e4', e3'] at *; omega
  have hu1_4 : s4.read u1 = .ok d1 :=
    (readC_preserve_of_regs_eq hregs4 (fun o n ho => hold4 o n (by dsimp [e3']; omega) (by omega)) hb1).trans hu1_3
  obtain ⟨s5, ops5, hops5, htmps5, hpend5, hnext5, hrun5, hregs5, htb5, hold5, hof5⟩ :=
    emitBitTestC_u_sim (e := e4') (bit := 11) (dstOff := e4.nextU) (by dsimp [e4']; omega) htb4' hsz1 (by decide) (by omega) (by dsimp [e4']; omega) hu1_4
  let e5 := e4'.emitBitTest u1 11 (.u e4.nextU 1)
  have hn5 : e5.nextU = e.nextU + 80 := by change (e4'.emitBitTest u1 11 (.u e4.nextU 1)).nextU = _; rw [hnext5]; dsimp [e4']; omega
  have hcf5 : s5.read (.u e.nextU 1) = .ok (if ((d1 &&& 1) != 0) then 1 else 0) := by
    rw [hold5 _ _ (by dsimp [e4']; omega) (by omega), hold4 _ _ (by dsimp [e3']; omega) (by omega),
        hold3 _ _ (by dsimp [e2']; omega) (by omega), hold2 _ _ (by dsimp [e1']; omega) (by omega)]
    simpa using hcf1
  have hpf5 : s5.read (.u e1.nextU 1) = .ok (if (((d1 / 4) &&& 1) != 0) then 1 else 0) := by
    rw [hold5 _ _ (by dsimp [e4']; omega) (by omega), hold4 _ _ (by dsimp [e3']; omega) (by omega),
        hold3 _ _ (by dsimp [e2']; omega) (by omega)]; simpa using hpf2
  have hzf5 : s5.read (.u e2.nextU 1) = .ok (if (((d1 / 64) &&& 1) != 0) then 1 else 0) := by
    rw [hold5 _ _ (by dsimp [e4']; omega) (by omega), hold4 _ _ (by dsimp [e3']; omega) (by omega)]; simpa using hzf3
  have hsf5 : s5.read (.u e3.nextU 1) = .ok (if (((d1 / 128) &&& 1) != 0) then 1 else 0) := by
    rw [hold5 _ _ (by dsimp [e4']; omega) (by omega)]; simpa using hsf4
  have hof5' : s5.read (.u e4.nextU 1) = .ok (if (((d1 / 2048) &&& 1) != 0) then 1 else 0) := by simpa using hof5
  have htb5' : ∀ off n w, (off, n, w) ∈ s5.temps → off < e5.nextU := fun o n w h => by have := htb5 o n w h; dsimp [e4'] at this; omega
  have hpick : pickCondC e5 cond (.u e.nextU 1) (.u e1.nextU 1) (.u e2.nextU 1) (.u e3.nextU 1) (.u e4.nextU 1) = .ok (vn, e') := by
    rw [← emitLazyCond_eq_pick (e := e) (opCode := Vex.ccOpCopy) (u1 := u1) (u2 := u2)
      (by simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure]; rfl)]
    exact hemit
  obtain ⟨s6, ops6, hops6, htmps6, hpend6, hrun6, hext6, hsz6, hb6, hrd6⟩ :=
    emitPickCondC_sim (e := e5) (sc := s5) (by omega) htb5' ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨hcf5, hpf5, hzf5, hsf5, hof5'⟩ hcd hpick
  have hext5 : ScratchExtC e.nextU e5.nextU sc s5 := by
    refine ⟨by omega, by omega, hregs5.trans (hregs4.trans (hregs3.trans (hregs2.trans hregs1))), htb5', ?_⟩
    intro vn' hvn'
    exact readC_preserve_of_regs_eq (hregs5.trans (hregs4.trans (hregs3.trans (hregs2.trans hregs1))))
      (fun o n ho => by
        rw [hold5 o n (by dsimp [e4']; omega) (by omega), hold4 o n (by dsimp [e3']; omega) (by omega),
            hold3 o n (by dsimp [e2']; omega) (by omega), hold2 o n (by dsimp [e1']; omega) (by omega),
            hold1 o n (by dsimp [e0]; omega) (by omega)]) hvn'
  refine ⟨s6, ops1 ++ ops2 ++ ops3 ++ ops4 ++ ops5 ++ ops6, ?_, ?_, ?_, ?_, hext5.trans hext6, hsz6, hb6, hrd6⟩
  · rw [hops6]; change (e4'.emitBitTest u1 11 (.u e4.nextU 1)).ops ++ ops6 = _
    rw [hops5]; change (e3'.emitBitTest u1 7 (.u e3.nextU 1)).ops ++ ops5 ++ ops6 = _
    rw [hops4]; change (e2'.emitBitTest u1 6 (.u e2.nextU 1)).ops ++ ops4 ++ ops5 ++ ops6 = _
    rw [hops3]; change (e1'.emitBitTest u1 2 (.u e1.nextU 1)).ops ++ ops3 ++ ops4 ++ ops5 ++ ops6 = _
    rw [hops2]; change (e0.emitBitTest u1 0 (.u e.nextU 1)).ops ++ ops2 ++ ops3 ++ ops4 ++ ops5 ++ ops6 = _
    rw [hops1]; simp [e0, List.append_assoc]
  · rw [htmps6]; exact htmps5.trans (htmps4.trans (htmps3.trans (htmps2.trans htmps1)))
  · rw [hpend6]; exact hpend5.trans (hpend4.trans (hpend3.trans (hpend2.trans hpend1)))
  · rw [runPureOpsC_append (runPureOpsC_append (runPureOpsC_append (runPureOpsC_append (runPureOpsC_append hrun1 |>.trans hrun2) |>.trans hrun3) |>.trans hrun4) |>.trans hrun5), hrun6]

private theorem emitLazyCondC_subq {e e' : EmitC} {sc : Codec.Scratch} {u1 u2 vn : Codec.Varnode}
    {cond d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hsz2 : u2.size = 8)
    (hb1 : VnBoundC e.nextU u1) (hb2 : VnBoundC e.nextU u2)
    (hr1 : sc.read u1 = .ok d1) (hr2 : sc.read u2 = .ok d2)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hfl : Vex.evalFlags Vex.ccOpSubQ d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond Vex.ccOpSubQ u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  let resV := (d1 + Vex.bitMod 64 - d2) % Vex.bitMod 64
  have hflEq : fl = ⟨decide (d1 < d2), Vex.parity8 (resV % 256), resV == 0,
      decide ((BitVec.ofNat 64 resV).toInt < 0), (BitVec.ofNat 64 d1).ssubOverflow (BitVec.ofNat 64 d2)⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpSubQ == Vex.ccOpCopy) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
      Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hfl
    exact hfl.symm
  subst hflEq
  let vCF := if decide (d1 < d2) then 1 else 0
  let vOF := if (BitVec.ofNat 64 d1).ssubOverflow (BitVec.ofNat 64 d2) then 1 else 0
  let vSF := if decide ((BitVec.ofNat 64 resV).toInt < 0) then 1 else 0
  let vZF := if (resV == 0) then 1 else 0
  let s1 : Codec.Scratch := { sc with temps := (e.nextU, 1, vCF) :: sc.temps }
  let s2 : Codec.Scratch := { s1 with temps := (e.nextU + 8, 1, vOF) :: s1.temps }
  let s3 : Codec.Scratch := { s2 with temps := (e.nextU + 16, 8, resV) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with temps := (e.nextU + 24, 1, vSF) :: s3.temps }
  let s5 : Codec.Scratch := { s4 with temps := (e.nextU + 32, 1, vZF) :: s4.temps }
  have he1 := scratchExtC_alloc hmod htb 1 vCF
  have he2 := scratchExtC_alloc (b := e.nextU + 8) (by omega) he1.tempsBound 1 vOF
  have he3 := scratchExtC_alloc (b := e.nextU + 16) (by omega) he2.tempsBound 8 resV
  have he4 := scratchExtC_alloc (b := e.nextU + 24) (by omega) he3.tempsBound 1 vSF
  have he5 := scratchExtC_alloc (b := e.nextU + 32) (by omega) he4.tempsBound 1 vZF
  let opsA : List Codec.Op := [
    .binary .INT_LESS (.u e.nextU 1) u1 u2,
    .binary .INT_SBORROW (.u (e.nextU + 8) 1) u1 u2,
    .binary .INT_SUB (.u (e.nextU + 16) 8) u1 u2,
    .binary .INT_SLESS (.u (e.nextU + 24) 1) (.u (e.nextU + 16) 8) (.k 8 0),
    .binary .INT_EQUAL (.u (e.nextU + 32) 1) (.u (e.nextU + 16) 8) (.k 8 0)
  ]
  have hrunA : runPureOpsC opsA sc = .ok s5 := by
    rw [runPureOpsC_binary .INT_LESS vCF hr1 hr2 (scratchC_write_u hmod (Or.inl rfl)) (by rw [hsz1, hsz2]; rfl) (by rw [hsz1]; exact boolNat_lt_c d1 d2)]
    rw [runPureOpsC_binary .INT_SBORROW vOF ((he1.readOld u1 hb1).trans hr1) ((he1.readOld u2 hb2).trans hr2)
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz1, hsz2]; rfl) (by rw [hsz1]; rfl)]
    rw [runPureOpsC_binary .INT_SUB resV (((he1.trans he2).readOld u1 hb1).trans hr1)
      (((he1.trans he2).readOld u2 hb2).trans hr2) (scratchC_write_u (by omega) (Or.inr (Or.inr rfl)))
      (by rw [hsz1, hsz2]; rfl) (by rw [hsz1]; rfl)]
    rw [runPureOpsC_binary .INT_SLESS vSF (a := .u (e.nextU + 16) 8) (scratchC_read_u_eq (v := resV))
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) (boolNat_sless0_c 64 resV)]
    rw [runPureOpsC_binary .INT_EQUAL vZF (a := .u (e.nextU + 16) 8)
      (by rw [scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq (v := resV))
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) boolNat_eq0_c]
    rfl
  let eA : EmitC := { e with nextU := e.nextU + 48, ops := e.ops ++ opsA }
  have htb5' : ∀ off n w, (off, n, w) ∈ s5.temps → off < eA.nextU := fun o n w h => by have := he5.tempsBound o n w h; dsimp [eA]; omega
  have hres5 : s5.read (.u (e.nextU + 16) 8) = .ok resV := by
    rw [scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  obtain ⟨s6, ops6, hops6, htmps6, hpend6, hnext6, hrun6, hregs6, htb6, hold6, hpf6⟩ :=
    emitParity8C_u_sim (e := eA) (dstOff := e.nextU + 40) (by dsimp [eA]; omega) htb5' rfl (by omega) (by dsimp [eA]; omega) hres5
  let e6 := eA.emitParity8 (.u (e.nextU + 16) 8) (.u (e.nextU + 40) 1)
  have hn6 : e6.nextU = e.nextU + 72 := by change (eA.emitParity8 _ _).nextU = _; rw [hnext6]
  have hcf6 : s6.read (.u e.nextU 1) = .ok vCF := by
    rw [hold6 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hof6 : s6.read (.u (e.nextU + 8) 1) = .ok vOF := by
    rw [hold6 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega),
        scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hsf6 : s6.read (.u (e.nextU + 24) 1) = .ok vSF := by
    rw [hold6 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hzf6 : s6.read (.u (e.nextU + 32) 1) = .ok vZF := by
    rw [hold6 _ _ (by dsimp [eA]; omega) (by omega)]; exact scratchC_read_u_eq
  have htb6' : ∀ off n w, (off, n, w) ∈ s6.temps → off < e6.nextU := fun o n w h => by have := htb6 o n w h; dsimp [eA] at this; omega
  have hpick : pickCondC e6 cond (.u e.nextU 1) (.u (e.nextU + 40) 1) (.u (e.nextU + 32) 1)
      (.u (e.nextU + 24) 1) (.u (e.nextU + 8) 1) = .ok (vn, e') := by
    rw [← emitLazyCond_eq_pick (e := e) (opCode := Vex.ccOpSubQ) (u1 := u1) (u2 := u2) (by
      simp only [show (Vex.ccOpSubQ == Vex.ccOpCopy) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, EmitC.freshU, EmitC.addOps]
      have ha16 : e.nextU + 8 + 8 = e.nextU + 16 := by omega
      have ha24 : e.nextU + 16 + 8 = e.nextU + 24 := by omega
      have ha32 : e.nextU + 24 + 8 = e.nextU + 32 := by omega
      have ha40 : e.nextU + 32 + 8 = e.nextU + 40 := by omega
      have ha48 : e.nextU + 40 + 8 = e.nextU + 48 := by omega
      rw [ha16, ha24, ha32, ha40, ha48])]
    exact hemit
  have hsf6' : s6.read (.u (e.nextU + 24) 1) = .ok (if decide ((BitVec.ofNat 64 resV).toInt < 0) then 1 else 0) := hsf6
  have hmod6 : e6.nextU % 8 = 0 := by omega
  have hcall : ∀ (sfB : Bool) (hEq : sfB = decide ((BitVec.ofNat 64 resV).toInt < 0)),
      s6.read (.u (e.nextU + 24) 1) = .ok (if sfB then 1 else 0) →
      Vex.evalCondCode cond ⟨decide (d1 < d2), Vex.parity8 (resV % 256), resV == 0, sfB,
        (BitVec.ofNat 64 d1).ssubOverflow (BitVec.ofNat 64 d2)⟩ = .ok b →
      ∃ sc' ops,
        e'.ops = e6.ops ++ ops ∧ e'.tmps = e6.tmps ∧ e'.pending = e6.pending ∧
        runPureOpsC ops s6 = .ok sc' ∧ ScratchExtC e6.nextU e'.nextU s6 sc' ∧
        vn.size = 8 ∧ VnBoundC e'.nextU vn ∧ sc'.read vn = .ok (if b then 1 else 0) := by
    intro sfB _ hsfB hcdB
    exact emitPickCondC_sim (e := e6) (sc := s6) hmod6 htb6' ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨hcf6, hpf6, hzf6, hsfB, hof6⟩ hcdB hpick
  obtain ⟨s7, ops7, hops7, htmps7, hpend7, hrun7, hext7, hsz7, hb7, hrd7⟩ :=
    hcall (decide ((BitVec.ofNat 64 resV).toInt < 0)) rfl hsf6' hcd
  have hext6 : ScratchExtC e.nextU e6.nextU sc s6 := by
    have he5' := he1.trans (he2.trans (he3.trans (he4.trans he5)))
    refine ⟨by omega, by omega, hregs6.trans he5'.regsEq, htb6', ?_⟩
    intro vn' hvn'
    exact (readC_preserve_of_regs_eq hregs6 (fun o n ho => hold6 o n (by dsimp [eA]; omega) (by omega)) hvn').trans (he5'.readOld vn' hvn')
  refine ⟨s7, opsA ++ ops6 ++ ops7, ?_, ?_, ?_, ?_, hext6.trans hext7, hsz7, hb7, hrd7⟩
  · rw [hops7]; change (eA.emitParity8 _ _).ops ++ ops7 = _; rw [hops6]; simp [eA, List.append_assoc]
  · rw [htmps7]; exact htmps6
  · rw [hpend7]; exact hpend6
  · rw [runPureOpsC_append (runPureOpsC_append hrunA |>.trans hrun6), hrun7]

private theorem emitLazyCondC_logicb {e e' : EmitC} {sc : Codec.Scratch} {u1 u2 vn : Codec.Varnode}
    {cond d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hb1 : VnBoundC e.nextU u1) (hr1 : sc.read u1 = .ok d1)
    (hfl : Vex.evalFlags Vex.ccOpLogicB d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond Vex.ccOpLogicB u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  have hflEq : fl = ⟨false, Vex.parity8 (d1 % 256), (d1 % 256) == 0,
      (BitVec.ofNat 8 (d1 % 256)).toInt < 0, false⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpLogicB == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpLogicB == Vex.ccOpSubQ) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hfl
    exact hfl.symm
  subst hflEq
  obtain ⟨s0, ops0, hops0, htmps0, hpend0, hrun0, hext0, hsz0, hb0, hr0⟩ :=
    emitTrunc64to8C_sim hmod htb hsz1 hb1 hr1
  let tr := e.emitTrunc64to8 u1
  let u1_8 := tr.1; let eT := tr.2
  have hmodT : eT.nextU % 8 = 0 := hext0.mod8
  have hleT : e.nextU ≤ eT.nextU := hext0.le
  let vSF := if decide ((BitVec.ofNat 8 (d1 % 256)).toInt < 0) then 1 else 0
  let vZF := if ((d1 % 256) == 0) then 1 else 0
  let s1 : Codec.Scratch := { s0 with temps := (eT.nextU, 1, 0) :: s0.temps }
  let s2 : Codec.Scratch := { s1 with temps := (eT.nextU + 8, 1, 0) :: s1.temps }
  let s3 : Codec.Scratch := { s2 with temps := (eT.nextU + 16, 1, vSF) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with temps := (eT.nextU + 24, 1, vZF) :: s3.temps }
  have he1 := scratchExtC_alloc hmodT hext0.tempsBound 1 0
  have he2 := scratchExtC_alloc (b := eT.nextU + 8) (by omega) he1.tempsBound 1 0
  have he3 := scratchExtC_alloc (b := eT.nextU + 16) (by omega) he2.tempsBound 1 vSF
  have he4 := scratchExtC_alloc (b := eT.nextU + 24) (by omega) he3.tempsBound 1 vZF
  let opsA : List Codec.Op := [
    .unary .COPY (.u eT.nextU 1) (.k 1 0),
    .unary .COPY (.u (eT.nextU + 8) 1) (.k 1 0),
    .binary .INT_SLESS (.u (eT.nextU + 16) 1) u1_8 (.k 1 0),
    .binary .INT_EQUAL (.u (eT.nextU + 24) 1) u1_8 (.k 1 0)
  ]
  have hrunA : runPureOpsC opsA s0 = .ok s4 := by
    rw [runPureOpsC_unary .COPY 0 (scratchC_read_k (Or.inl rfl) (by decide)) (scratchC_write_u hmodT (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_unary .COPY 0 (scratchC_read_k (Or.inl rfl) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_binary .INT_SLESS vSF (((he1.trans he2).readOld u1_8 hb0).trans hr0)
      (scratchC_read_k (Or.inl rfl) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz0]; rfl) (by rw [hsz0]; exact boolNat_sless0_c 8 _)]
    rw [runPureOpsC_binary .INT_EQUAL vZF (((he1.trans (he2.trans he3)).readOld u1_8 hb0).trans hr0)
      (scratchC_read_k (Or.inl rfl) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz0]; rfl) (by rw [hsz0]; exact boolNat_eq0_c)]
    rfl
  let eA : EmitC := { eT with nextU := eT.nextU + 40, ops := eT.ops ++ opsA }
  have htb4' : ∀ off n w, (off, n, w) ∈ s4.temps → off < eA.nextU := fun o n w h => by have := he4.tempsBound o n w h; dsimp [eA]; omega
  have hu1_4 : s4.read u1 = .ok d1 :=
    ((hext0.trans (he1.trans (he2.trans (he3.trans he4)))).readOld u1 hb1).trans hr1
  obtain ⟨s5, ops5, hops5, htmps5, hpend5, hnext5, hrun5, hregs5, htb5, hold5, hpf5⟩ :=
    emitParity8C_u_sim (e := eA) (dstOff := eT.nextU + 32) (by dsimp [eA]; omega) htb4' hsz1 (by omega) (by dsimp [eA]; omega) hu1_4
  let e5 := eA.emitParity8 u1 (.u (eT.nextU + 32) 1)
  have hn5 : e5.nextU = eT.nextU + 64 := by change (eA.emitParity8 _ _).nextU = _; rw [hnext5]
  have hcf5 : s5.read (.u eT.nextU 1) = .ok 0 := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hof5 : s5.read (.u (eT.nextU + 8) 1) = .ok 0 := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hsf5 : s5.read (.u (eT.nextU + 16) 1) = .ok vSF := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hzf5 : s5.read (.u (eT.nextU + 24) 1) = .ok vZF := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega)]; exact scratchC_read_u_eq
  have htb5' : ∀ off n w, (off, n, w) ∈ s5.temps → off < e5.nextU := fun o n w h => by have := htb5 o n w h; dsimp [eA] at this; omega
  have hpick : pickCondC e5 cond (.u eT.nextU 1) (.u (eT.nextU + 32) 1) (.u (eT.nextU + 24) 1)
      (.u (eT.nextU + 16) 1) (.u (eT.nextU + 8) 1) = .ok (vn, e') := by
    rw [← emitLazyCond_eq_pick (e := e) (opCode := Vex.ccOpLogicB) (u1 := u1) (u2 := u2) (by
      simp only [show (Vex.ccOpLogicB == Vex.ccOpCopy) = false by decide,
        show (Vex.ccOpLogicB == Vex.ccOpSubQ) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, EmitC.freshU, EmitC.addOps]
      have ha16 : eT.nextU + 8 + 8 = eT.nextU + 16 := by omega
      have ha24 : eT.nextU + 16 + 8 = eT.nextU + 24 := by omega
      have ha32 : eT.nextU + 24 + 8 = eT.nextU + 32 := by omega
      have ha40 : eT.nextU + 32 + 8 = eT.nextU + 40 := by omega
      change Except.ok (_, _, _, _, _, _) = _
      dsimp only [e5, eA, opsA, eT, u1_8, tr] at ha16 ha24 ha32 ha40 ⊢)]
    exact hemit
  have hsf5' : s5.read (.u (eT.nextU + 16) 1) = .ok (if decide ((BitVec.ofNat 8 (d1 % 256)).toInt < 0) then 1 else 0) := hsf5
  have hmod5 : e5.nextU % 8 = 0 := by omega
  have hcall : ∀ (sfB : Bool),
      s5.read (.u (eT.nextU + 16) 1) = .ok (if sfB then 1 else 0) →
      Vex.evalCondCode cond ⟨false, Vex.parity8 (d1 % 256), (d1 % 256) == 0, sfB, false⟩ = .ok b →
      ∃ sc' ops,
        e'.ops = e5.ops ++ ops ∧ e'.tmps = e5.tmps ∧ e'.pending = e5.pending ∧
        runPureOpsC ops s5 = .ok sc' ∧ ScratchExtC e5.nextU e'.nextU s5 sc' ∧
        vn.size = 8 ∧ VnBoundC e'.nextU vn ∧ sc'.read vn = .ok (if b then 1 else 0) := by
    intro sfB hsfB hcdB
    exact emitPickCondC_sim (e := e5) (sc := s5) hmod5 htb5' ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨hcf5, hpf5, hzf5, hsfB, hof5⟩ hcdB hpick
  obtain ⟨s6, ops6, hops6, htmps6, hpend6, hrun6, hext6, hsz6, hb6, hrd6⟩ :=
    hcall (decide ((BitVec.ofNat 8 (d1 % 256)).toInt < 0)) hsf5' hcd
  have hext5 : ScratchExtC e.nextU e5.nextU sc s5 := by
    have he4' := hext0.trans (he1.trans (he2.trans (he3.trans he4)))
    refine ⟨by omega, by omega, hregs5.trans he4'.regsEq, htb5', ?_⟩
    intro vn' hvn'
    have hvnT : VnBoundC eT.nextU vn' := vnBoundC_mono hleT hvn'
    exact (readC_preserve_of_regs_eq hregs5 (fun o n ho => hold5 o n (by dsimp [eA]; omega) (by omega)) hvnT).trans (he4'.readOld vn' hvn')
  refine ⟨s6, ops0 ++ opsA ++ ops5 ++ ops6, ?_, ?_, ?_, ?_, hext5.trans hext6, hsz6, hb6, hrd6⟩
  · rw [hops6]; change (eA.emitParity8 _ _).ops ++ ops6 = _; rw [hops5]; simp [eA, eT, tr, hops0, List.append_assoc]
  · rw [htmps6]; exact htmps5.trans htmps0
  · rw [hpend6]; exact hpend5.trans hpend0
  · rw [runPureOpsC_append (runPureOpsC_append (runPureOpsC_append hrun0 |>.trans hrunA) |>.trans hrun5), hrun6]

private theorem emitLazyCondC_logicl {e e' : EmitC} {sc : Codec.Scratch} {u1 u2 vn : Codec.Varnode}
    {cond d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hb1 : VnBoundC e.nextU u1) (hr1 : sc.read u1 = .ok d1)
    (hfl : Vex.evalFlags Vex.ccOpLogicL d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond Vex.ccOpLogicL u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  have hflEq : fl = ⟨false, Vex.parity8 ((d1 % Vex.bitMod 32) % 256), (d1 % Vex.bitMod 32) == 0,
      (BitVec.ofNat 32 (d1 % Vex.bitMod 32)).toInt < 0, false⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpLogicL == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpLogicL == Vex.ccOpSubQ) = false by decide,
      show (Vex.ccOpLogicL == Vex.ccOpLogicB) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hfl
    exact hfl.symm
  subst hflEq
  have hmod256 : (d1 % Vex.bitMod 32) % 256 = d1 % 256 := Nat.mod_mod_of_dvd d1 (by decide)
  obtain ⟨s0, ops0, hops0, htmps0, hpend0, hrun0, hext0, hsz0, hb0, hr0⟩ :=
    emitTrunc64to32C_sim hmod htb hsz1 hb1 hr1
  let tr := e.emitTrunc64to32 u1
  let u4 := tr.1; let eT := tr.2
  have hmodT : eT.nextU % 8 = 0 := hext0.mod8
  have hleT : e.nextU ≤ eT.nextU := hext0.le
  let vSF := if decide ((BitVec.ofNat 32 (d1 % Vex.bitMod 32)).toInt < 0) then 1 else 0
  let vZF := if ((d1 % Vex.bitMod 32) == 0) then 1 else 0
  let s1 : Codec.Scratch := { s0 with temps := (eT.nextU, 1, 0) :: s0.temps }
  let s2 : Codec.Scratch := { s1 with temps := (eT.nextU + 8, 1, 0) :: s1.temps }
  let s3 : Codec.Scratch := { s2 with temps := (eT.nextU + 16, 1, vSF) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with temps := (eT.nextU + 24, 1, vZF) :: s3.temps }
  have he1 := scratchExtC_alloc hmodT hext0.tempsBound 1 0
  have he2 := scratchExtC_alloc (b := eT.nextU + 8) (by omega) he1.tempsBound 1 0
  have he3 := scratchExtC_alloc (b := eT.nextU + 16) (by omega) he2.tempsBound 1 vSF
  have he4 := scratchExtC_alloc (b := eT.nextU + 24) (by omega) he3.tempsBound 1 vZF
  let opsA : List Codec.Op := [
    .unary .COPY (.u eT.nextU 1) (.k 1 0),
    .unary .COPY (.u (eT.nextU + 8) 1) (.k 1 0),
    .binary .INT_SLESS (.u (eT.nextU + 16) 1) u4 (.k 4 0),
    .binary .INT_EQUAL (.u (eT.nextU + 24) 1) u4 (.k 4 0)
  ]
  have hrunA : runPureOpsC opsA s0 = .ok s4 := by
    rw [runPureOpsC_unary .COPY 0 (scratchC_read_k (Or.inl rfl) (by decide)) (scratchC_write_u hmodT (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_unary .COPY 0 (scratchC_read_k (Or.inl rfl) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rw [runPureOpsC_binary .INT_SLESS vSF (((he1.trans he2).readOld u4 hb0).trans hr0)
      (scratchC_read_k (Or.inr (Or.inl rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz0]; rfl) (by rw [hsz0]; exact boolNat_sless0_c 32 _)]
    rw [runPureOpsC_binary .INT_EQUAL vZF (((he1.trans (he2.trans he3)).readOld u4 hb0).trans hr0)
      (scratchC_read_k (Or.inr (Or.inl rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz0]; rfl) (by rw [hsz0]; exact boolNat_eq0_c)]
    rfl
  let eA : EmitC := { eT with nextU := eT.nextU + 40, ops := eT.ops ++ opsA }
  have htb4' : ∀ off n w, (off, n, w) ∈ s4.temps → off < eA.nextU := fun o n w h => by have := he4.tempsBound o n w h; dsimp [eA]; omega
  have hu1_4 : s4.read u1 = .ok d1 :=
    ((hext0.trans (he1.trans (he2.trans (he3.trans he4)))).readOld u1 hb1).trans hr1
  obtain ⟨s5, ops5, hops5, htmps5, hpend5, hnext5, hrun5, hregs5, htb5, hold5, hpf5⟩ :=
    emitParity8C_u_sim (e := eA) (dstOff := eT.nextU + 32) (by dsimp [eA]; omega) htb4' hsz1 (by omega) (by dsimp [eA]; omega) hu1_4
  let e5 := eA.emitParity8 u1 (.u (eT.nextU + 32) 1)
  have hn5 : e5.nextU = eT.nextU + 64 := by change (eA.emitParity8 _ _).nextU = _; rw [hnext5]
  have hcf5 : s5.read (.u eT.nextU 1) = .ok 0 := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hof5 : s5.read (.u (eT.nextU + 8) 1) = .ok 0 := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hsf5 : s5.read (.u (eT.nextU + 16) 1) = .ok vSF := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega), scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq
  have hzf5 : s5.read (.u (eT.nextU + 24) 1) = .ok vZF := by
    rw [hold5 _ _ (by dsimp [eA]; omega) (by omega)]; exact scratchC_read_u_eq
  have htb5' : ∀ off n w, (off, n, w) ∈ s5.temps → off < e5.nextU := fun o n w h => by have := htb5 o n w h; dsimp [eA] at this; omega
  have hpick : pickCondC e5 cond (.u eT.nextU 1) (.u (eT.nextU + 32) 1) (.u (eT.nextU + 24) 1)
      (.u (eT.nextU + 16) 1) (.u (eT.nextU + 8) 1) = .ok (vn, e') := by
    rw [← emitLazyCond_eq_pick (e := e) (opCode := Vex.ccOpLogicL) (u1 := u1) (u2 := u2) (by
      simp only [show (Vex.ccOpLogicL == Vex.ccOpCopy) = false by decide,
        show (Vex.ccOpLogicL == Vex.ccOpSubQ) = false by decide,
        show (Vex.ccOpLogicL == Vex.ccOpLogicB) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, EmitC.freshU, EmitC.addOps]
      have ha16 : eT.nextU + 8 + 8 = eT.nextU + 16 := by omega
      have ha24 : eT.nextU + 16 + 8 = eT.nextU + 24 := by omega
      have ha32 : eT.nextU + 24 + 8 = eT.nextU + 32 := by omega
      have ha40 : eT.nextU + 32 + 8 = eT.nextU + 40 := by omega
      change Except.ok (_, _, _, _, _, _) = _
      dsimp only [e5, eA, opsA, eT, u4, tr] at ha16 ha24 ha32 ha40 ⊢)]
    exact hemit
  have hsf5' : s5.read (.u (eT.nextU + 16) 1) = .ok (if decide ((BitVec.ofNat 32 (d1 % Vex.bitMod 32)).toInt < 0) then 1 else 0) := hsf5
  have hmod5 : e5.nextU % 8 = 0 := by omega
  have hpf5' : s5.read (.u (eT.nextU + 32) 1) = .ok (if Vex.parity8 ((d1 % Vex.bitMod 32) % 256) then 1 else 0) := by
    rw [hmod256]; exact hpf5
  have hcall : ∀ (sfB : Bool),
      s5.read (.u (eT.nextU + 16) 1) = .ok (if sfB then 1 else 0) →
      Vex.evalCondCode cond ⟨false, Vex.parity8 ((d1 % Vex.bitMod 32) % 256), (d1 % Vex.bitMod 32) == 0, sfB, false⟩ = .ok b →
      ∃ sc' ops,
        e'.ops = e5.ops ++ ops ∧ e'.tmps = e5.tmps ∧ e'.pending = e5.pending ∧
        runPureOpsC ops s5 = .ok sc' ∧ ScratchExtC e5.nextU e'.nextU s5 sc' ∧
        vn.size = 8 ∧ VnBoundC e'.nextU vn ∧ sc'.read vn = .ok (if b then 1 else 0) := by
    intro sfB hsfB hcdB
    exact emitPickCondC_sim (e := e5) (sc := s5) hmod5 htb5' ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨hcf5, hpf5', hzf5, hsfB, hof5⟩ hcdB hpick
  obtain ⟨s6, ops6, hops6, htmps6, hpend6, hrun6, hext6, hsz6, hb6, hrd6⟩ :=
    hcall (decide ((BitVec.ofNat 32 (d1 % Vex.bitMod 32)).toInt < 0)) hsf5' hcd
  have hext5 : ScratchExtC e.nextU e5.nextU sc s5 := by
    have he4' := hext0.trans (he1.trans (he2.trans (he3.trans he4)))
    refine ⟨by omega, by omega, hregs5.trans he4'.regsEq, htb5', ?_⟩
    intro vn' hvn'
    have hvnT : VnBoundC eT.nextU vn' := vnBoundC_mono hleT hvn'
    exact (readC_preserve_of_regs_eq hregs5 (fun o n ho => hold5 o n (by dsimp [eA]; omega) (by omega)) hvnT).trans (he4'.readOld vn' hvn')
  refine ⟨s6, ops0 ++ opsA ++ ops5 ++ ops6, ?_, ?_, ?_, ?_, hext5.trans hext6, hsz6, hb6, hrd6⟩
  · rw [hops6]; change (eA.emitParity8 _ _).ops ++ ops6 = _; rw [hops5]; simp [eA, eT, tr, hops0, List.append_assoc]
  · rw [htmps6]; exact htmps5.trans htmps0
  · rw [hpend6]; exact hpend5.trans hpend0
  · rw [runPureOpsC_append (runPureOpsC_append (runPureOpsC_append hrun0 |>.trans hrunA) |>.trans hrun5), hrun6]

private theorem emitLazyCondC_shrq {e e' : EmitC} {sc : Codec.Scratch} {u1 u2 vn : Codec.Varnode}
    {cond d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hsz2 : u2.size = 8)
    (hb1 : VnBoundC e.nextU u1) (hb2 : VnBoundC e.nextU u2)
    (hr1 : sc.read u1 = .ok d1) (hr2 : sc.read u2 = .ok d2)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hfl : Vex.evalFlags Vex.ccOpShrQ d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond Vex.ccOpShrQ u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  have hflEq : fl = ⟨(d2 &&& 1) != 0, Vex.parity8 (d1 % 256), d1 == 0,
      (BitVec.ofNat 64 d1).toInt < 0, (((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpShrQ == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpSubQ) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpLogicB) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpLogicL) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
      Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hfl
    exact hfl.symm
  subst hflEq
  let e0 := { e with nextU := e.nextU + 8 }
  have htb0 : ∀ off n w, (off, n, w) ∈ sc.temps → off < e0.nextU := fun o n w h => by have := htb o n w h; dsimp [e0]; omega
  obtain ⟨s1, ops1, hops1, htmps1, hpend1, hnext1, hrun1, hregs1, htb1, hold1, hcf1⟩ :=
    emitBitTestC_u_sim (e := e0) (bit := 0) (dstOff := e.nextU) (by dsimp [e0]; omega) htb0 hsz2 (by decide) hmod (by dsimp [e0]; omega) hr2
  let e1 := e0.emitBitTest u2 0 (.u e.nextU 1)
  have hn1 : e1.nextU = e.nextU + 16 := by change (e0.emitBitTest _ _ _).nextU = _; rw [hnext1]
  let e1' := { e1 with nextU := e1.nextU + 8 }
  have htb1' : ∀ off n w, (off, n, w) ∈ s1.temps → off < e1'.nextU := fun o n w h => by have := htb1 o n w h; dsimp [e1', e0] at *; omega
  have hu1_1 : s1.read u1 = .ok d1 :=
    (readC_preserve_of_regs_eq hregs1 (fun o n ho => hold1 o n (by dsimp [e0]; omega) (by omega)) hb1).trans hr1
  have hu2_1 : s1.read u2 = .ok d2 :=
    (readC_preserve_of_regs_eq hregs1 (fun o n ho => hold1 o n (by dsimp [e0]; omega) (by omega)) hb2).trans hr2
  obtain ⟨s2, ops2, hops2, htmps2, hpend2, hnext2, hrun2, hregs2, htb2, hold2, hpf2⟩ :=
    emitParity8C_u_sim (e := e1') (dstOff := e1.nextU) (by dsimp [e1']; omega) htb1' hsz1 (by omega) (by dsimp [e1']; omega) hu1_1
  let e2 := e1'.emitParity8 u1 (.u e1.nextU 1)
  have hn2 : e2.nextU = e.nextU + 48 := by change (e1'.emitParity8 _ _).nextU = _; rw [hnext2]; dsimp [e1']; omega
  have hu1_2 : s2.read u1 = .ok d1 :=
    (readC_preserve_of_regs_eq hregs2 (fun o n ho => hold2 o n (by dsimp [e1']; omega) (by omega)) hb1).trans hu1_1
  have hu2_2 : s2.read u2 = .ok d2 :=
    (readC_preserve_of_regs_eq hregs2 (fun o n ho => hold2 o n (by dsimp [e1']; omega) (by omega)) hb2).trans hu2_1
  have htb2' : ∀ off n w, (off, n, w) ∈ s2.temps → off < e2.nextU := fun o n w h => by have := htb2 o n w h; dsimp [e1'] at this; omega
  let vZF := if d1 = 0 then 1 else 0
  let vSF := if (BitVec.ofNat 64 d1).toInt < 0 then 1 else 0
  let vS2 := if (BitVec.ofNat 64 d2).toInt < 0 then 1 else 0
  let vOF := if vSF = vS2 then 0 else 1
  let s3 : Codec.Scratch := { s2 with temps := (e2.nextU, 1, vZF) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with temps := (e2.nextU + 8, 1, vSF) :: s3.temps }
  let s5 : Codec.Scratch := { s4 with temps := (e2.nextU + 16, 1, vSF) :: s4.temps }
  let s6 : Codec.Scratch := { s5 with temps := (e2.nextU + 24, 1, vS2) :: s5.temps }
  let s7 : Codec.Scratch := { s6 with temps := (e2.nextU + 32, 1, vOF) :: s6.temps }
  have he3 := scratchExtC_alloc (b := e2.nextU) (by omega) htb2' 1 vZF
  have he4 := scratchExtC_alloc (b := e2.nextU + 8) (by omega) he3.tempsBound 1 vSF
  have he5 := scratchExtC_alloc (b := e2.nextU + 16) (by omega) he4.tempsBound 1 vSF
  have he6 := scratchExtC_alloc (b := e2.nextU + 24) (by omega) he5.tempsBound 1 vS2
  have he7 := scratchExtC_alloc (b := e2.nextU + 32) (by omega) he6.tempsBound 1 vOF
  let opsMid : List Codec.Op := [
    .binary .INT_EQUAL (.u e2.nextU 1) u1 (.k 8 0),
    .binary .INT_SLESS (.u (e2.nextU + 8) 1) u1 (.k 8 0),
    .binary .INT_SLESS (.u (e2.nextU + 16) 1) u1 (.k 8 0),
    .binary .INT_SLESS (.u (e2.nextU + 24) 1) u2 (.k 8 0),
    .binary .INT_NOTEQUAL (.u (e2.nextU + 32) 1) (.u (e2.nextU + 16) 1) (.u (e2.nextU + 24) 1)
  ]
  have hrunMid : runPureOpsC opsMid s2 = .ok s7 := by
    rw [runPureOpsC_binary .INT_EQUAL vZF hu1_2 (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz1]; rfl) rfl]
    rw [runPureOpsC_binary .INT_SLESS vSF ((he3.readOld u1 (vnBoundC_mono (by omega) hb1)).trans hu1_2)
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl))
      (by rw [hsz1]; rfl) (by rw [hsz1]; simp [vSF, Codec.Binary.eval])]
    rw [runPureOpsC_binary .INT_SLESS vSF (((he3.trans he4).readOld u1 (vnBoundC_mono (by omega) hb1)).trans hu1_2)
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl))
      (by rw [hsz1]; rfl) (by rw [hsz1]; simp [vSF, Codec.Binary.eval])]
    rw [runPureOpsC_binary .INT_SLESS vS2 (((he3.trans (he4.trans he5)).readOld u2 (vnBoundC_mono (by omega) hb2)).trans hu2_2)
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl))
      (by rw [hsz2]; rfl) (by rw [hsz2]; simp [vS2, Codec.Binary.eval])]
    rw [runPureOpsC_binary .INT_NOTEQUAL vOF (by rw [scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq)
      scratchC_read_u_eq (scratchC_write_u (by omega) (Or.inl rfl)) (by rfl) rfl]
    rfl
  let e7 : EmitC := { e2 with nextU := e2.nextU + 40, ops := e2.ops ++ opsMid }
  have heMid := he3.trans (he4.trans (he5.trans (he6.trans he7)))
  have hcf7 : s7.read (.u e.nextU 1) = .ok (if ((d2 &&& 1) != 0) then 1 else 0) := by
    rw [heMid.readOld _ (fun _ _ h => by cases h; omega), hold2 _ _ (by dsimp [e1']; omega) (by omega)]; simpa using hcf1
  have hpf7 : s7.read (.u e1.nextU 1) = .ok (if Vex.parity8 (d1 % 256) then 1 else 0) := by
    rw [heMid.readOld _ (fun _ _ h => by cases h; omega)]; exact hpf2
  have hzf7 : s7.read (.u e2.nextU 1) = .ok (if (d1 == 0) then 1 else 0) := by
    rw [scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega), scratchC_read_u_eq]
    dsimp only [vZF]; rw [boolNat_eq0_c]
  have hsf7 : s7.read (.u (e2.nextU + 8) 1) = .ok (if decide ((BitVec.ofNat 64 d1).toInt < 0) then 1 else 0) := by
    rw [scratchC_read_u_ne (by omega), scratchC_read_u_ne (by omega),
        scratchC_read_u_ne (by omega), scratchC_read_u_eq]
    dsimp only [vSF]; by_cases h : (BitVec.ofNat 64 d1).toInt < 0 <;> simp [h]
  have hof7 : s7.read (.u (e2.nextU + 32) 1) = .ok (if ((((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0) then 1 else 0) := by
    rw [scratchC_read_u_eq]; congr 1
    exact shrq_of_sless d1 d2 hd1 hd2
  have hpick : pickCondC e7 cond (.u e.nextU 1) (.u e1.nextU 1) (.u e2.nextU 1)
      (.u (e2.nextU + 8) 1) (.u (e2.nextU + 32) 1) = .ok (vn, e') := by
    rw [← emitLazyCond_eq_pick (e := e) (opCode := Vex.ccOpShrQ) (u1 := u1) (u2 := u2) (by
      simp only [show (Vex.ccOpShrQ == Vex.ccOpCopy) = false by decide,
        show (Vex.ccOpShrQ == Vex.ccOpSubQ) = false by decide,
        show (Vex.ccOpShrQ == Vex.ccOpLogicB) = false by decide,
        show (Vex.ccOpShrQ == Vex.ccOpLogicL) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, EmitC.freshU, EmitC.addOp, EmitC.addOps]
      have ha16 : e2.nextU + 8 + 8 = e2.nextU + 16 := by omega
      have ha24 : e2.nextU + 16 + 8 = e2.nextU + 24 := by omega
      have ha32 : e2.nextU + 24 + 8 = e2.nextU + 32 := by omega
      have ha40 : e2.nextU + 32 + 8 = e2.nextU + 40 := by omega
      change Except.ok (_, _, _, _, _, _) = _
      rw [show e0.emitBitTest u2 0 (.u e.nextU 1) = e1 from rfl,
          show e1'.emitParity8 u1 (.u e1.nextU 1) = e2 from rfl,
          ha16, ha24, ha32, ha40]
      simp only [e7, opsMid, List.append_assoc, List.cons_append, List.nil_append])]
    exact hemit
  have hmod7 : e7.nextU % 8 = 0 := by dsimp [e7]; omega
  have htb7' : ∀ o n w, (o, n, w) ∈ s7.temps → o < e7.nextU :=
    fun o n w h => by have := he7.tempsBound o n w h; dsimp [e7]; omega
  have hcall : ∀ (sfB : Bool),
      s7.read (.u (e2.nextU + 8) 1) = .ok (if sfB then 1 else 0) →
      Vex.evalCondCode cond ⟨(d2 &&& 1) != 0, Vex.parity8 (d1 % 256), d1 == 0, sfB, (((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0⟩ = .ok b →
      ∃ sc' ops,
        e'.ops = e7.ops ++ ops ∧ e'.tmps = e7.tmps ∧ e'.pending = e7.pending ∧
        runPureOpsC ops s7 = .ok sc' ∧ ScratchExtC e7.nextU e'.nextU s7 sc' ∧
        vn.size = 8 ∧ VnBoundC e'.nextU vn ∧ sc'.read vn = .ok (if b then 1 else 0) := by
    intro sfB hsfB hcdB
    exact emitPickCondC_sim (e := e7) (sc := s7) hmod7 htb7' ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨hcf7, hpf7, hzf7, hsfB, hof7⟩ hcdB hpick
  obtain ⟨s8, ops8, hops8, htmps8, hpend8, hrun8, hext8, hsz8, hb8, hrd8⟩ :=
    hcall (decide ((BitVec.ofNat 64 d1).toInt < 0)) hsf7 hcd
  have hext7 : ScratchExtC e.nextU e7.nextU sc s7 := by
    refine ⟨by dsimp [e7]; omega, by dsimp [e7]; omega, heMid.regsEq.trans (hregs2.trans hregs1),
      fun o n w h => by have := he7.tempsBound o n w h; dsimp [e7]; omega, ?_⟩
    intro vn' hvn'
    rw [heMid.readOld vn' (vnBoundC_mono (by omega) hvn')]
    exact readC_preserve_of_regs_eq (hregs2.trans hregs1)
      (fun o n ho => by rw [hold2 o n (by dsimp [e1']; omega) (by omega), hold1 o n (by dsimp [e0]; omega) (by omega)]) hvn'
  refine ⟨s8, ops1 ++ ops2 ++ opsMid ++ ops8, ?_, ?_, ?_, ?_, hext7.trans hext8, hsz8, hb8, hrd8⟩
  · rw [hops8]; dsimp only [e7]; change (e1'.emitParity8 _ _).ops ++ opsMid ++ ops8 = _
    rw [hops2]; change (e0.emitBitTest _ _ _).ops ++ ops2 ++ opsMid ++ ops8 = _
    rw [hops1]; simp [e0, List.append_assoc]
  · rw [htmps8]; dsimp only [e7]; exact htmps2.trans htmps1
  · rw [hpend8]; dsimp only [e7]; exact hpend2.trans hpend1
  · rw [runPureOpsC_append (runPureOpsC_append (runPureOpsC_append hrun1 |>.trans hrun2) |>.trans hrunMid), hrun8]

theorem emitLazyCondC_sim {e e' : EmitC} {sc : Codec.Scratch} {u1 u2 vn : Codec.Varnode}
    {cond opCode d1 d2 : Nat} {fl : Vex.Flags} {b : Bool}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : u1.size = 8) (hsz2 : u2.size = 8)
    (hb1 : VnBoundC e.nextU u1) (hb2 : VnBoundC e.nextU u2)
    (hr1 : sc.read u1 = .ok d1) (hr2 : sc.read u2 = .ok d2)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hfl : Vex.evalFlags opCode d1 d2 = .ok fl)
    (hcd : Vex.evalCondCode cond fl = .ok b)
    (hemit : e.emitLazyCond cond opCode u1 u2 = .ok (vn, e')) :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = e.pending ∧
      runPureOpsC ops sc = .ok sc' ∧
      ScratchExtC e.nextU e'.nextU sc sc' ∧
      vn.size = 8 ∧ VnBoundC e'.nextU vn ∧
      sc'.read vn = .ok (if b then 1 else 0) := by
  by_cases h1 : opCode = Vex.ccOpCopy
  · subst h1; exact emitLazyCondC_copy hmod htb hsz1 hb1 hr1 hfl hcd hemit
  by_cases h2 : opCode = Vex.ccOpSubQ
  · subst h2; exact emitLazyCondC_subq hmod htb hsz1 hsz2 hb1 hb2 hr1 hr2 hd1 hd2 hfl hcd hemit
  by_cases h3 : opCode = Vex.ccOpLogicB
  · subst h3; exact emitLazyCondC_logicb hmod htb hsz1 hb1 hr1 hfl hcd hemit
  by_cases h4 : opCode = Vex.ccOpLogicL
  · subst h4; exact emitLazyCondC_logicl hmod htb hsz1 hb1 hr1 hfl hcd hemit
  by_cases h5 : opCode = Vex.ccOpShrQ
  · subst h5; exact emitLazyCondC_shrq hmod htb hsz1 hsz2 hb1 hb2 hr1 hr2 hd1 hd2 hfl hcd hemit
  unfold Vex.evalFlags at hfl
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5] at hfl

private theorem commitFlagsC_copy {e e' : EmitC} {sc : Codec.Scratch} {d1 d2 : Nat}
    {uDep1 : Codec.Varnode} {uDep2? : Option Codec.Varnode} {fl : Vex.Flags}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBoundC e.nextU uDep1) (hr1 : sc.read uDep1 = .ok d1)
    (hfl : Vex.evalFlags Vex.ccOpCopy d1 d2 = .ok fl)
    (hcom : e.commitFlags Vex.ccOpCopy uDep1 uDep2? = .ok e') :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e'.nextU % 8 = 0 ∧ e.nextU ≤ e'.nextU ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with
        cf := if fl.cf then 1 else 0, pf := if fl.pf then 1 else 0,
        zf := if fl.zf then 1 else 0, sf := if fl.sf then 1 else 0,
        of_ := if fl.of_ then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitC.commitFlags at hcom
  simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcom
  subst hcom
  have hflEq : fl = ⟨(d1 &&& 1) != 0, ((d1 / 4) &&& 1) != 0, ((d1 / 64) &&& 1) != 0,
      ((d1 / 128) &&& 1) != 0, ((d1 / 2048) &&& 1) != 0⟩ := by
    unfold Vex.evalFlags at hfl; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hfl; exact hfl.symm
  subst hflEq
  obtain ⟨s1, ops1, hops1, htmps1, _, hnext1, hrun1, htb1, hold1, hs1⟩ :=
    emitBitTestC_flag_sim (e := e) (bit := 0) (dst := .CF) hmod htb hsz1 (by decide) (Or.inl rfl) hr1
  let e1 := e.emitBitTest uDep1 0 .CF
  have hn1 : e1.nextU = e.nextU + 8 := hnext1
  have hgp1 : s1.regs.rdi = sc.regs.rdi ∧ s1.regs.rsi = sc.regs.rsi ∧ s1.regs.rsp = sc.regs.rsp ∧
              s1.regs.rax = sc.regs.rax ∧ s1.regs.rcx = sc.regs.rcx ∧ s1.regs.rdx = sc.regs.rdx ∧
              s1.regs.r8 = sc.regs.r8 ∧ s1.regs.r9 = sc.regs.r9 := by rw [hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_1 : s1.read uDep1 = .ok d1 := (readC_preserve_of_flags hgp1 hsz1 hold1 hb1).trans hr1
  obtain ⟨s2, ops2, hops2, htmps2, _, hnext2, hrun2, htb2, hold2, hs2⟩ :=
    emitBitTestC_flag_sim (e := e1) (bit := 2) (dst := .PF) (by omega)
      (fun o n w h => by rw [hn1]; exact htb1 o n w h) hsz1 (by decide) (Or.inr (Or.inl rfl)) hu1_1
  let e2 := e1.emitBitTest uDep1 2 .PF
  have hn2 : e2.nextU = e.nextU + 16 := by change (e1.emitBitTest _ _ _).nextU = _; rw [hnext2, hn1]
  have hgp2 : s2.regs.rdi = s1.regs.rdi ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.rsp = s1.regs.rsp ∧
              s2.regs.rax = s1.regs.rax ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rdx = s1.regs.rdx ∧
              s2.regs.r8 = s1.regs.r8 ∧ s2.regs.r9 = s1.regs.r9 := by rw [hs2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_2 : s2.read uDep1 = .ok d1 :=
    (readC_preserve_of_flags hgp2 hsz1 (fun o n ho => hold2 o n (by rw [hn1]; omega)) hb1).trans hu1_1
  obtain ⟨s3, ops3, hops3, htmps3, _, hnext3, hrun3, htb3, hold3, hs3⟩ :=
    emitBitTestC_flag_sim (e := e2) (bit := 6) (dst := .ZF) (by omega)
      (fun o n w h => by rw [hn2]; have := htb2 o n w h; rw [hn1] at this; omega) hsz1 (by decide) (Or.inr (Or.inr (Or.inl rfl))) hu1_2
  let e3 := e2.emitBitTest uDep1 6 .ZF
  have hn3 : e3.nextU = e.nextU + 24 := by change (e2.emitBitTest _ _ _).nextU = _; rw [hnext3, hn2]
  have hgp3 : s3.regs.rdi = s2.regs.rdi ∧ s3.regs.rsi = s2.regs.rsi ∧ s3.regs.rsp = s2.regs.rsp ∧
              s3.regs.rax = s2.regs.rax ∧ s3.regs.rcx = s2.regs.rcx ∧ s3.regs.rdx = s2.regs.rdx ∧
              s3.regs.r8 = s2.regs.r8 ∧ s3.regs.r9 = s2.regs.r9 := by rw [hs3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_3 : s3.read uDep1 = .ok d1 :=
    (readC_preserve_of_flags hgp3 hsz1 (fun o n ho => hold3 o n (by omega)) hb1).trans hu1_2
  obtain ⟨s4, ops4, hops4, htmps4, _, hnext4, hrun4, htb4, hold4, hs4⟩ :=
    emitBitTestC_flag_sim (e := e3) (bit := 7) (dst := .SF) (by omega)
      (fun o n w h => by rw [hn3]; have := htb3 o n w h; omega) hsz1 (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hu1_3
  let e4 := e3.emitBitTest uDep1 7 .SF
  have hn4 : e4.nextU = e.nextU + 32 := by change (e3.emitBitTest _ _ _).nextU = _; rw [hnext4, hn3]
  have hgp4 : s4.regs.rdi = s3.regs.rdi ∧ s4.regs.rsi = s3.regs.rsi ∧ s4.regs.rsp = s3.regs.rsp ∧
              s4.regs.rax = s3.regs.rax ∧ s4.regs.rcx = s3.regs.rcx ∧ s4.regs.rdx = s3.regs.rdx ∧
              s4.regs.r8 = s3.regs.r8 ∧ s4.regs.r9 = s3.regs.r9 := by rw [hs4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_4 : s4.read uDep1 = .ok d1 :=
    (readC_preserve_of_flags hgp4 hsz1 (fun o n ho => hold4 o n (by omega)) hb1).trans hu1_3
  obtain ⟨s5, ops5, hops5, htmps5, _, hnext5, hrun5, htb5, hold5, hs5⟩ :=
    emitBitTestC_flag_sim (e := e4) (bit := 11) (dst := .OF) (by omega)
      (fun o n w h => by rw [hn4]; have := htb4 o n w h; omega) hsz1 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hu1_4
  let e5 := e4.emitBitTest uDep1 11 .OF
  have hn5 : e5.nextU = e.nextU + 40 := by change (e4.emitBitTest _ _ _).nextU = _; rw [hnext5, hn4]
  refine ⟨s5, ops1 ++ ops2 ++ ops3 ++ ops4 ++ ops5, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (e4.emitBitTest uDep1 11 .OF).ops = _; rw [hops5]
    change (e3.emitBitTest uDep1 7 .SF).ops ++ ops5 = _; rw [hops4]
    change (e2.emitBitTest uDep1 6 .ZF).ops ++ ops4 ++ ops5 = _; rw [hops3]
    change (e1.emitBitTest uDep1 2 .PF).ops ++ ops3 ++ ops4 ++ ops5 = _; rw [hops2]
    change (e.emitBitTest uDep1 0 .CF).ops ++ ops2 ++ ops3 ++ ops4 ++ ops5 = _; rw [hops1]
    simp [List.append_assoc]
  · exact htmps5.trans (htmps4.trans (htmps3.trans (htmps2.trans htmps1)))
  · change e5.nextU % 8 = 0; omega
  · change e.nextU ≤ e5.nextU; omega
  · rw [runPureOpsC_append (runPureOpsC_append (runPureOpsC_append (runPureOpsC_append hrun1 |>.trans hrun2) |>.trans hrun3) |>.trans hrun4), hrun5]
  · rw [hs5, hs4, hs3, hs2, hs1]; simp
  · intro o n w h; change o < e5.nextU; have := htb5 o n w h; omega
  · intro o n ho
    rw [hold5 o n (by omega), hold4 o n (by omega), hold3 o n (by omega),
        hold2 o n (by rw [hn1]; omega), hold1 o n ho]

private theorem subq_opsA_sim {sc : Codec.Scratch} {uDep1 u2 : Codec.Varnode} {nextU d1 d2 cfV ofV resV sfV zfV : Nat}
    (hmod : nextU % 8 = 0)
    (hsz1 : uDep1.size = 8) (hsz2 : u2.size = 8)
    (hb1 : VnBoundC nextU uDep1) (hb2 : VnBoundC nextU u2)
    (hr1 : sc.read uDep1 = .ok d1) (hr2 : sc.read u2 = .ok d2)
    (hcf : Codec.Binary.INT_LESS.eval 8 d1 d2 = cfV)
    (hof : Codec.Binary.INT_SBORROW.eval 8 d1 d2 = ofV)
    (hsub : Codec.Binary.INT_SUB.eval 8 d1 d2 = resV)
    (hsf : Codec.Binary.INT_SLESS.eval 8 resV 0 = sfV)
    (hzf : Codec.Binary.INT_EQUAL.eval 8 resV 0 = zfV) :
    runPureOpsC [
      .binary .INT_LESS .CF uDep1 u2,
      .binary .INT_SBORROW .OF uDep1 u2,
      .binary .INT_SUB (.u nextU 8) uDep1 u2,
      .binary .INT_SLESS .SF (.u nextU 8) (.k 8 0),
      .binary .INT_EQUAL .ZF (.u nextU 8) (.k 8 0)
    ] sc = .ok { regs := { sc.regs with cf := cfV, of_ := ofV, sf := sfV, zf := zfV },
                 temps := (nextU, 8, resV) :: sc.temps } := by
  let s1 : Codec.Scratch := { sc with regs.cf := cfV }
  let s2 : Codec.Scratch := { s1 with regs.of_ := ofV }
  let s3 : Codec.Scratch := { s2 with temps := (nextU, 8, resV) :: s2.temps }
  let s4 : Codec.Scratch := { s3 with regs.sf := sfV }
  have hgp1 : s1.regs.rdi = sc.regs.rdi ∧ s1.regs.rsi = sc.regs.rsi ∧ s1.regs.rsp = sc.regs.rsp ∧
              s1.regs.rax = sc.regs.rax ∧ s1.regs.rcx = sc.regs.rcx ∧ s1.regs.rdx = sc.regs.rdx ∧
              s1.regs.r8 = sc.regs.r8 ∧ s1.regs.r9 = sc.regs.r9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hgp2 : s2.regs.rdi = sc.regs.rdi ∧ s2.regs.rsi = sc.regs.rsi ∧ s2.regs.rsp = sc.regs.rsp ∧
              s2.regs.rax = sc.regs.rax ∧ s2.regs.rcx = sc.regs.rcx ∧ s2.regs.rdx = sc.regs.rdx ∧
              s2.regs.r8 = sc.regs.r8 ∧ s2.regs.r9 = sc.regs.r9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_1 : s1.read uDep1 = .ok d1 := (readC_preserve_of_flags hgp1 hsz1 (fun _ _ _ => rfl) hb1).trans hr1
  have hu2_1 : s1.read u2 = .ok d2 := (readC_preserve_of_flags hgp1 hsz2 (fun _ _ _ => rfl) hb2).trans hr2
  have hu1_2 : s2.read uDep1 = .ok d1 := (readC_preserve_of_flags hgp2 hsz1 (fun _ _ _ => rfl) hb1).trans hr1
  have hu2_2 : s2.read u2 = .ok d2 := (readC_preserve_of_flags hgp2 hsz2 (fun _ _ _ => rfl) hb2).trans hr2
  have hres4 : s4.read (.u nextU 8) = .ok resV := by simp [s4, s3, Codec.Scratch.read, pure, Except.pure]
  rw [runPureOpsC_binary .INT_LESS cfV (s1 := s1) hr1 hr2 rfl (by rw [hsz1, hsz2]; rfl) (by rw [hsz1]; exact hcf)]
  rw [runPureOpsC_binary .INT_SBORROW ofV (s1 := s2) hu1_1 hu2_1 rfl (by rw [hsz1, hsz2]; rfl) (by rw [hsz1]; exact hof)]
  rw [runPureOpsC_binary .INT_SUB resV (s1 := s3) hu1_2 hu2_2 (scratchC_write_u hmod (Or.inr (Or.inr rfl))) (by rw [hsz1, hsz2]; rfl) (by rw [hsz1]; exact hsub)]
  rw [runPureOpsC_binary .INT_SLESS sfV (s1 := s4) (a := .u nextU 8) (scratchC_read_u_eq (s := s2) (v := resV))
    (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hsf]
  rw [runPureOpsC_binary .INT_EQUAL zfV (dst := .ZF) (a := .u nextU 8) hres4
    (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rfl) hzf]
  rfl

private theorem regs_set_flags_subq (r : Codec.Regs) (a b c d p : Nat) :
    ({ ({ r with cf := a, of_ := b, sf := c, zf := d } : Codec.Regs) with pf := p } : Codec.Regs) =
    { r with cf := a, pf := p, zf := d, sf := c, of_ := b } := rfl

private theorem commitFlagsC_subq {e e' : EmitC} {sc : Codec.Scratch} {d1 d2 : Nat}
    {uDep1 u2 : Codec.Varnode} {fl : Vex.Flags}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBoundC e.nextU uDep1) (hr1 : sc.read uDep1 = .ok d1)
    (hsz2 : u2.size = 8) (hb2 : VnBoundC e.nextU u2) (hr2 : sc.read u2 = .ok d2)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hfl : Vex.evalFlags Vex.ccOpSubQ d1 d2 = .ok fl)
    (hcom : e.commitFlags Vex.ccOpSubQ uDep1 (some u2) = .ok e') :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e'.nextU % 8 = 0 ∧ e.nextU ≤ e'.nextU ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with
        cf := if fl.cf then 1 else 0, pf := if fl.pf then 1 else 0,
        zf := if fl.zf then 1 else 0, sf := if fl.sf then 1 else 0,
        of_ := if fl.of_ then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitC.commitFlags at hcom
  simp only [show (Vex.ccOpSubQ == Vex.ccOpCopy) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcom
  subst hcom
  let resV := (d1 + Vex.bitMod 64 - d2) % Vex.bitMod 64
  rcases fl with ⟨fcf, fpf, fzf, fsf, fof⟩
  have hflEq : Vex.Flags.mk fcf fpf fzf fsf fof = ⟨decide (d1 < d2), Vex.parity8 (resV % 256), resV == 0,
      decide ((BitVec.ofNat 64 resV).toInt < 0), (BitVec.ofNat 64 d1).ssubOverflow (BitVec.ofNat 64 d2)⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpSubQ == Vex.ccOpCopy) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
      Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hfl
    exact hfl.symm
  injection hflEq with hcfEq hpfEq hzfEq hsfEq hofEq
  let s5 : Codec.Scratch := {
    regs := { sc.regs with
      cf := if fcf then 1 else 0,
      of_ := if fof then 1 else 0,
      sf := if fsf then 1 else 0,
      zf := if fzf then 1 else 0 },
    temps := (e.nextU, 8, resV) :: sc.temps }
  let opsA : List Codec.Op := [
    .binary .INT_LESS .CF uDep1 u2,
    .binary .INT_SBORROW .OF uDep1 u2,
    .binary .INT_SUB (.u e.nextU 8) uDep1 u2,
    .binary .INT_SLESS .SF (.u e.nextU 8) (.k 8 0),
    .binary .INT_EQUAL .ZF (.u e.nextU 8) (.k 8 0)
  ]
  have hrunA : runPureOpsC opsA sc = .ok s5 :=
    subq_opsA_sim hmod hsz1 hsz2 hb1 hb2 hr1 hr2
      ((boolNat_lt_c d1 d2).trans (congrArg (fun b : Bool => if b then 1 else 0) hcfEq.symm))
      (congrArg (fun b : Bool => if b then 1 else 0) hofEq.symm)
      rfl
      ((boolNat_sless0_c 64 resV).trans (congrArg (fun b : Bool => if b then 1 else 0) hsfEq.symm))
      (boolNat_eq0_c.trans (congrArg (fun b : Bool => if b then 1 else 0) hzfEq.symm))
  let eA : EmitC := { e with nextU := e.nextU + 8, ops := e.ops ++ opsA }
  have htb5 : ∀ o n w, (o, n, w) ∈ s5.temps → o < eA.nextU := fun o n w hm => by
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; dsimp [eA]; omega
    · have := htb o n w h2; dsimp [eA]; omega
  have hres5 : s5.read (.u e.nextU 8) = .ok resV := by
    simp [s5, Codec.Scratch.read, pure, Except.pure]
  obtain ⟨s6, ops6, hops6, htmps6, _, hnext6, hrun6, hregs6, htb6, hold6⟩ :=
    emitParity8C_pf_sim (e := eA) (sc := s5) (by dsimp [eA]; omega) htb5 rfl hres5
  refine ⟨s6, opsA ++ ops6, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (eA.emitParity8 (.u e.nextU 8) .PF).ops = _; rw [hops6]; simp [eA, List.append_assoc]
  · exact htmps6
  · change (eA.emitParity8 (.u e.nextU 8) .PF).nextU % 8 = 0; rw [hnext6]; dsimp [eA]; omega
  · change e.nextU ≤ (eA.emitParity8 (.u e.nextU 8) .PF).nextU; rw [hnext6]; dsimp [eA]; omega
  · rw [runPureOpsC_append hrunA, hrun6]
  · exact hregs6.trans ((congrArg (fun p : Bool => { s5.regs with pf := if p then 1 else 0 }) hpfEq.symm).trans
      (regs_set_flags_subq sc.regs _ _ _ _ _))
  · intro o n w h; change o < (eA.emitParity8 (.u e.nextU 8) .PF).nextU; rw [hnext6]; exact htb6 o n w h
  · intro o n ho
    rw [hold6 o n (by dsimp [eA]; omega)]
    exact scratchC_read_u_ne_regs s5.regs sc.regs (by omega)

private theorem commitFlagsC_logicb {e e' : EmitC} {sc : Codec.Scratch} {d1 d2 : Nat}
    {uDep1 u2 : Codec.Varnode} {fl : Vex.Flags}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBoundC e.nextU uDep1) (hr1 : sc.read uDep1 = .ok d1)
    (hfl : Vex.evalFlags Vex.ccOpLogicB d1 d2 = .ok fl)
    (hcom : e.commitFlags Vex.ccOpLogicB uDep1 (some u2) = .ok e') :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e'.nextU % 8 = 0 ∧ e.nextU ≤ e'.nextU ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with
        cf := if fl.cf then 1 else 0, pf := if fl.pf then 1 else 0,
        zf := if fl.zf then 1 else 0, sf := if fl.sf then 1 else 0,
        of_ := if fl.of_ then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitC.commitFlags at hcom
  simp only [show (Vex.ccOpLogicB == Vex.ccOpCopy) = false by decide,
    show (Vex.ccOpLogicB == Vex.ccOpSubQ) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcom
  subst hcom
  have hflEq : fl = ⟨false, Vex.parity8 (d1 % 256), (d1 % 256) == 0,
      (BitVec.ofNat 8 (d1 % 256)).toInt < 0, false⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpLogicB == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpLogicB == Vex.ccOpSubQ) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hfl
    exact hfl.symm
  subst hflEq
  obtain ⟨s0, ops0, hops0, htmps0, _, hrun0, hext0, hsz0, hb0, hr0⟩ :=
    emitTrunc64to8C_sim hmod htb hsz1 hb1 hr1
  let tr := e.emitTrunc64to8 uDep1
  let u1_8 := tr.1; let eT := tr.2
  have hmodT : eT.nextU % 8 = 0 := hext0.mod8
  have hleT : e.nextU ≤ eT.nextU := hext0.le
  generalize hsfB : decide ((BitVec.ofNat 8 (d1 % 256)).toInt < 0) = sfB
  let vSF := if sfB then 1 else 0
  let vZF := if ((d1 % 256) == 0) then 1 else 0
  let s1 : Codec.Scratch := { s0 with regs.cf := 0 }
  let s2 : Codec.Scratch := { s1 with regs.of_ := 0 }
  let s3 : Codec.Scratch := { s2 with regs.sf := vSF }
  let s4 : Codec.Scratch := { s3 with regs.zf := vZF }
  have hu_read : ∀ (r' : Codec.Regs), (Codec.Scratch.mk r' s0.temps).read u1_8 = .ok (d1 % 256) := by
    intro r'; cases hu : u1_8 with
    | u o sz =>
      have hr0' : s0.read (.u o sz) = .ok (d1 % 256) := by rw [← hu]; exact hr0
      exact hr0'
    | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL | RDI | RSI | ESI | SIL
    | R8 | R8D | R8B | R9 | R9D | RSP | RIP | CF | OF | SF | ZF | PF | k _ _ =>
      change (e.emitTrunc64to8 uDep1).1 = _ at hu; simp [EmitC.emitTrunc64to8, EmitC.freshU] at hu
  let opsA : List Codec.Op := [
    .unary .COPY .CF (.k 1 0),
    .unary .COPY .OF (.k 1 0),
    .binary .INT_SLESS .SF u1_8 (.k 1 0),
    .binary .INT_EQUAL .ZF u1_8 (.k 1 0)
  ]
  have hrunA : runPureOpsC opsA s0 = .ok s4 := by
    rw [runPureOpsC_unary .COPY 0 (s1 := s1) (scratchC_read_k (Or.inl rfl) (by decide)) rfl (by rfl) rfl]
    rw [runPureOpsC_unary .COPY 0 (s1 := s2) (scratchC_read_k (Or.inl rfl) (by decide)) rfl (by rfl) rfl]
    rw [runPureOpsC_binary .INT_SLESS vSF (s1 := s3) (hu_read s2.regs) (scratchC_read_k (Or.inl rfl) (by decide)) rfl (by rw [hsz0]; rfl) (by rw [hsz0]; exact (boolNat_sless0_c 8 _).trans (by rw [hsfB]))]
    rw [runPureOpsC_binary .INT_EQUAL vZF (s1 := s4) (hu_read s3.regs) (scratchC_read_k (Or.inl rfl) (by decide)) rfl (by rw [hsz0]; rfl) (by rw [hsz0]; exact boolNat_eq0_c)]
    rfl
  let eA : EmitC := { eT with ops := eT.ops ++ opsA }
  have hgp4 : s4.regs.rdi = s0.regs.rdi ∧ s4.regs.rsi = s0.regs.rsi ∧ s4.regs.rsp = s0.regs.rsp ∧
              s4.regs.rax = s0.regs.rax ∧ s4.regs.rcx = s0.regs.rcx ∧ s4.regs.rdx = s0.regs.rdx ∧
              s4.regs.r8 = s0.regs.r8 ∧ s4.regs.r9 = s0.regs.r9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_4 : s4.read uDep1 = .ok d1 :=
    (readC_preserve_of_flags hgp4 hsz1 (fun _ _ _ => rfl) hb1).trans ((hext0.readOld uDep1 hb1).trans hr1)
  obtain ⟨s5, ops5, hops5, htmps5, _, hnext5, hrun5, hregs5, htb5, hold5⟩ :=
    emitParity8C_pf_sim (e := eA) (sc := s4) hmodT hext0.tempsBound hsz1 hu1_4
  refine ⟨s5, ops0 ++ opsA ++ ops5, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (eA.emitParity8 uDep1 .PF).ops = _; rw [hops5]; simp [eA, eT, tr, hops0, List.append_assoc]
  · exact htmps5.trans htmps0
  · change (eA.emitParity8 uDep1 .PF).nextU % 8 = 0; rw [hnext5]; dsimp [eA]; omega
  · change e.nextU ≤ (eA.emitParity8 uDep1 .PF).nextU; rw [hnext5]; dsimp [eA]; omega
  · rw [runPureOpsC_append (runPureOpsC_append hrun0 |>.trans hrunA), hrun5]
  · rw [hregs5]; dsimp only [s4, s3, s2, s1, vSF, vZF]; rw [hext0.regsEq]; rfl
  · intro o n w h; change o < (eA.emitParity8 uDep1 .PF).nextU; rw [hnext5]; exact htb5 o n w h
  · intro o n ho
    rw [hold5 o n (Nat.lt_of_lt_of_le ho hleT)]
    exact (hext0.readOld (.u o n) (fun _ _ h => by cases h; exact ho))

private theorem commitFlagsC_logicl {e e' : EmitC} {sc : Codec.Scratch} {d1 d2 : Nat}
    {uDep1 u2 : Codec.Varnode} {fl : Vex.Flags}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBoundC e.nextU uDep1) (hr1 : sc.read uDep1 = .ok d1)
    (hfl : Vex.evalFlags Vex.ccOpLogicL d1 d2 = .ok fl)
    (hcom : e.commitFlags Vex.ccOpLogicL uDep1 (some u2) = .ok e') :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e'.nextU % 8 = 0 ∧ e.nextU ≤ e'.nextU ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with
        cf := if fl.cf then 1 else 0, pf := if fl.pf then 1 else 0,
        zf := if fl.zf then 1 else 0, sf := if fl.sf then 1 else 0,
        of_ := if fl.of_ then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitC.commitFlags at hcom
  simp only [show (Vex.ccOpLogicL == Vex.ccOpCopy) = false by decide,
    show (Vex.ccOpLogicL == Vex.ccOpSubQ) = false by decide,
    show (Vex.ccOpLogicL == Vex.ccOpLogicB) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcom
  subst hcom
  have hflEq : fl = ⟨false, Vex.parity8 ((d1 % Vex.bitMod 32) % 256), (d1 % Vex.bitMod 32) == 0,
      (BitVec.ofNat 32 (d1 % Vex.bitMod 32)).toInt < 0, false⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpLogicL == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpLogicL == Vex.ccOpSubQ) = false by decide,
      show (Vex.ccOpLogicL == Vex.ccOpLogicB) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hfl
    exact hfl.symm
  subst hflEq
  have hmod256 : (d1 % Vex.bitMod 32) % 256 = d1 % 256 := Nat.mod_mod_of_dvd d1 (by decide)
  obtain ⟨s0, ops0, hops0, htmps0, _, hrun0, hext0, hsz0, hb0, hr0⟩ :=
    emitTrunc64to32C_sim hmod htb hsz1 hb1 hr1
  let tr := e.emitTrunc64to32 uDep1
  let u4 := tr.1; let eT := tr.2
  have hmodT : eT.nextU % 8 = 0 := hext0.mod8
  have hleT : e.nextU ≤ eT.nextU := hext0.le
  generalize hsfB : decide ((BitVec.ofNat 32 (d1 % Vex.bitMod 32)).toInt < 0) = sfB
  let vSF := if sfB then 1 else 0
  let vZF := if ((d1 % Vex.bitMod 32) == 0) then 1 else 0
  let s1 : Codec.Scratch := { s0 with regs.cf := 0 }
  let s2 : Codec.Scratch := { s1 with regs.of_ := 0 }
  let s3 : Codec.Scratch := { s2 with regs.sf := vSF }
  let s4 : Codec.Scratch := { s3 with regs.zf := vZF }
  have hu_read : ∀ (r' : Codec.Regs), (Codec.Scratch.mk r' s0.temps).read u4 = .ok (d1 % Vex.bitMod 32) := by
    intro r'; cases hu : u4 with
    | u o sz =>
      have hr0' : s0.read (.u o sz) = .ok (d1 % Vex.bitMod 32) := by rw [← hu]; exact hr0
      exact hr0'
    | RAX | EAX | AL | RCX | ECX | CL | RDX | EDX | DL | RDI | RSI | ESI | SIL
    | R8 | R8D | R8B | R9 | R9D | RSP | RIP | CF | OF | SF | ZF | PF | k _ _ =>
      change (e.emitTrunc64to32 uDep1).1 = _ at hu; simp [EmitC.emitTrunc64to32, EmitC.freshU] at hu
  let opsA : List Codec.Op := [
    .unary .COPY .CF (.k 1 0),
    .unary .COPY .OF (.k 1 0),
    .binary .INT_SLESS .SF u4 (.k 4 0),
    .binary .INT_EQUAL .ZF u4 (.k 4 0)
  ]
  have hrunA : runPureOpsC opsA s0 = .ok s4 := by
    rw [runPureOpsC_unary .COPY 0 (s1 := s1) (scratchC_read_k (Or.inl rfl) (by decide)) rfl (by rfl) rfl]
    rw [runPureOpsC_unary .COPY 0 (s1 := s2) (scratchC_read_k (Or.inl rfl) (by decide)) rfl (by rfl) rfl]
    rw [runPureOpsC_binary .INT_SLESS vSF (s1 := s3) (hu_read s2.regs) (scratchC_read_k (Or.inr (Or.inl rfl)) (by decide)) rfl (by rw [hsz0]; rfl) (by rw [hsz0]; exact (boolNat_sless0_c 32 _).trans (by rw [hsfB]))]
    rw [runPureOpsC_binary .INT_EQUAL vZF (s1 := s4) (hu_read s3.regs) (scratchC_read_k (Or.inr (Or.inl rfl)) (by decide)) rfl (by rw [hsz0]; rfl) (by rw [hsz0]; exact boolNat_eq0_c)]
    rfl
  let eA : EmitC := { eT with ops := eT.ops ++ opsA }
  have hgp4 : s4.regs.rdi = s0.regs.rdi ∧ s4.regs.rsi = s0.regs.rsi ∧ s4.regs.rsp = s0.regs.rsp ∧
              s4.regs.rax = s0.regs.rax ∧ s4.regs.rcx = s0.regs.rcx ∧ s4.regs.rdx = s0.regs.rdx ∧
              s4.regs.r8 = s0.regs.r8 ∧ s4.regs.r9 = s0.regs.r9 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_4 : s4.read uDep1 = .ok d1 :=
    (readC_preserve_of_flags hgp4 hsz1 (fun _ _ _ => rfl) hb1).trans ((hext0.readOld uDep1 hb1).trans hr1)
  obtain ⟨s5, ops5, hops5, htmps5, _, hnext5, hrun5, hregs5, htb5, hold5⟩ :=
    emitParity8C_pf_sim (e := eA) (sc := s4) hmodT hext0.tempsBound hsz1 hu1_4
  refine ⟨s5, ops0 ++ opsA ++ ops5, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (eA.emitParity8 uDep1 .PF).ops = _; rw [hops5]; simp [eA, eT, tr, hops0, List.append_assoc]
  · exact htmps5.trans htmps0
  · change (eA.emitParity8 uDep1 .PF).nextU % 8 = 0; rw [hnext5]; dsimp [eA]; omega
  · change e.nextU ≤ (eA.emitParity8 uDep1 .PF).nextU; rw [hnext5]; dsimp [eA]; omega
  · rw [runPureOpsC_append (runPureOpsC_append hrun0 |>.trans hrunA), hrun5]
  · rw [hregs5, hmod256]; dsimp only [s4, s3, s2, s1, vSF, vZF]; rw [hext0.regsEq]; rfl
  · intro o n w h; change o < (eA.emitParity8 uDep1 .PF).nextU; rw [hnext5]; exact htb5 o n w h
  · intro o n ho
    rw [hold5 o n (Nat.lt_of_lt_of_le ho hleT)]
    exact (hext0.readOld (.u o n) (fun _ _ h => by cases h; exact ho))

private theorem commitFlagsC_shrq {e e' : EmitC} {sc : Codec.Scratch} {d1 d2 : Nat}
    {uDep1 u2 : Codec.Varnode} {fl : Vex.Flags}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBoundC e.nextU uDep1) (hr1 : sc.read uDep1 = .ok d1)
    (hsz2 : u2.size = 8) (hb2 : VnBoundC e.nextU u2) (hr2 : sc.read u2 = .ok d2)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hfl : Vex.evalFlags Vex.ccOpShrQ d1 d2 = .ok fl)
    (hcom : e.commitFlags Vex.ccOpShrQ uDep1 (some u2) = .ok e') :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e'.nextU % 8 = 0 ∧ e.nextU ≤ e'.nextU ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with
        cf := if fl.cf then 1 else 0, pf := if fl.pf then 1 else 0,
        zf := if fl.zf then 1 else 0, sf := if fl.sf then 1 else 0,
        of_ := if fl.of_ then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  unfold EmitC.commitFlags at hcom
  simp only [show (Vex.ccOpShrQ == Vex.ccOpCopy) = false by decide,
    show (Vex.ccOpShrQ == Vex.ccOpSubQ) = false by decide,
    show (Vex.ccOpShrQ == Vex.ccOpLogicB) = false by decide,
    show (Vex.ccOpShrQ == Vex.ccOpLogicL) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hcom
  subst hcom
  have hflEq : fl = ⟨(d2 &&& 1) != 0, Vex.parity8 (d1 % 256), d1 == 0,
      (BitVec.ofNat 64 d1).toInt < 0, (((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0⟩ := by
    unfold Vex.evalFlags at hfl
    simp only [show (Vex.ccOpShrQ == Vex.ccOpCopy) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpSubQ) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpLogicB) = false by decide,
      show (Vex.ccOpShrQ == Vex.ccOpLogicL) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
      Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hfl
    exact hfl.symm
  subst hflEq
  obtain ⟨s1, ops1, hops1, htmps1, _, hnext1, hrun1, htb1, hold1, hs1⟩ :=
    emitBitTestC_flag_sim (e := e) (bit := 0) (dst := .CF) hmod htb hsz2 (by decide) (Or.inl rfl) hr2
  let e1 := e.emitBitTest u2 0 .CF
  have hn1 : e1.nextU = e.nextU + 8 := hnext1
  have hgp1 : s1.regs.rdi = sc.regs.rdi ∧ s1.regs.rsi = sc.regs.rsi ∧ s1.regs.rsp = sc.regs.rsp ∧
              s1.regs.rax = sc.regs.rax ∧ s1.regs.rcx = sc.regs.rcx ∧ s1.regs.rdx = sc.regs.rdx ∧
              s1.regs.r8 = sc.regs.r8 ∧ s1.regs.r9 = sc.regs.r9 := by rw [hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_1 : s1.read uDep1 = .ok d1 := (readC_preserve_of_flags hgp1 hsz1 hold1 hb1).trans hr1
  have hu2_1 : s1.read u2 = .ok d2 := (readC_preserve_of_flags hgp1 hsz2 hold1 hb2).trans hr2
  obtain ⟨s2, ops2, hops2, htmps2, _, hnext2, hrun2, hregs2, htb2, hold2⟩ :=
    emitParity8C_pf_sim (e := e1) (by omega)
      (fun o n w h => by rw [hn1]; exact htb1 o n w h) hsz1 hu1_1
  let e2 := e1.emitParity8 uDep1 .PF
  have hn2 : e2.nextU = e.nextU + 32 := by change (e1.emitParity8 _ _).nextU = _; rw [hnext2, hn1]
  have hgp2 : s2.regs.rdi = s1.regs.rdi ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.rsp = s1.regs.rsp ∧
              s2.regs.rax = s1.regs.rax ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rdx = s1.regs.rdx ∧
              s2.regs.r8 = s1.regs.r8 ∧ s2.regs.r9 = s1.regs.r9 := by rw [hregs2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hu1_2 : s2.read uDep1 = .ok d1 :=
    (readC_preserve_of_flags hgp2 hsz1 (fun o n ho => hold2 o n (by rw [hn1]; omega)) hb1).trans hu1_1
  have hu2_2 : s2.read u2 = .ok d2 :=
    (readC_preserve_of_flags hgp2 hsz2 (fun o n ho => hold2 o n (by rw [hn1]; omega)) hb2).trans hu2_1
  let vZF := if d1 = 0 then 1 else 0
  let vSF := if (BitVec.ofNat 64 d1).toInt < 0 then 1 else 0
  let vS2 := if (BitVec.ofNat 64 d2).toInt < 0 then 1 else 0
  let vOF := if vSF = vS2 then 0 else 1
  let s3 : Codec.Scratch := { s2 with regs.zf := vZF }
  let s4 : Codec.Scratch := { s3 with regs.sf := vSF }
  let s5 : Codec.Scratch := { s4 with temps := (e2.nextU, 1, vSF) :: s4.temps }
  let s6 : Codec.Scratch := { s5 with temps := (e2.nextU + 8, 1, vS2) :: s5.temps }
  let s7 : Codec.Scratch := { s6 with regs.of_ := vOF }
  have hgp34 : ∀ (r' : Codec.Regs),
      r'.rdi = s2.regs.rdi ∧ r'.rsi = s2.regs.rsi ∧ r'.rsp = s2.regs.rsp ∧ r'.rax = s2.regs.rax ∧
      r'.rcx = s2.regs.rcx ∧ r'.rdx = s2.regs.rdx ∧ r'.r8 = s2.regs.r8 ∧ r'.r9 = s2.regs.r9 →
      (Codec.Scratch.mk r' s2.temps).read uDep1 = .ok d1 :=
    fun r' hgp => (readC_preserve_of_flags (s1 := s2) (s2 := Codec.Scratch.mk r' s2.temps) hgp hsz1 (fun _ _ _ => rfl) hb1).trans hu1_2
  have hu2_5 : s5.read u2 = .ok d2 :=
    (readC_preserve_of_flags (s1 := s2) (s2 := s5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsz2
      (fun o n ho => scratchC_read_u_ne_regs s5.regs s2.regs (by omega)) hb2).trans hu2_2
  let opsTail : List Codec.Op := [
    .binary .INT_EQUAL .ZF uDep1 (.k 8 0),
    .binary .INT_SLESS .SF uDep1 (.k 8 0),
    .binary .INT_SLESS (.u e2.nextU 1) uDep1 (.k 8 0),
    .binary .INT_SLESS (.u (e2.nextU + 8) 1) u2 (.k 8 0),
    .binary .INT_NOTEQUAL .OF (.u e2.nextU 1) (.u (e2.nextU + 8) 1)
  ]
  have hrunTail : runPureOpsC opsTail s2 = .ok s7 := by
    rw [runPureOpsC_binary .INT_EQUAL vZF (s1 := s3) hu1_2 (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rw [hsz1]; rfl) rfl]
    rw [runPureOpsC_binary .INT_SLESS vSF (s1 := s4) (hgp34 s3.regs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) rfl (by rw [hsz1]; rfl) (by rw [hsz1]; simp [vSF, Codec.Binary.eval])]
    rw [runPureOpsC_binary .INT_SLESS vSF (s1 := s5) (hgp34 s4.regs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide)) (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz1]; rfl) (by rw [hsz1]; simp [vSF, Codec.Binary.eval])]
    rw [runPureOpsC_binary .INT_SLESS vS2 (s1 := s6) hu2_5 (scratchC_read_k (Or.inr (Or.inr rfl)) (by decide))
      (scratchC_write_u (by omega) (Or.inl rfl)) (by rw [hsz2]; rfl) (by rw [hsz2]; simp [vS2, Codec.Binary.eval])]
    rw [runPureOpsC_binary .INT_NOTEQUAL vOF (s1 := s7) (by rw [scratchC_read_u_ne (by omega)]; exact scratchC_read_u_eq)
      scratchC_read_u_eq rfl (by rfl) rfl]
    rfl
  have hof_eq : vOF = if ((((d1 ^^^ d2) / Vex.bitMod 63) &&& 1) != 0) then 1 else 0 :=
    shrq_of_sless d1 d2 hd1 hd2
  refine ⟨s7, ops1 ++ ops2 ++ opsTail, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((e2.addOp _ |>.addOp _ |>.freshU 1 |>.2 |>.freshU 1 |>.2 |>.addOps _).ops) = _
    dsimp only [EmitC.addOp, EmitC.addOps, EmitC.freshU]
    have h2 : e2.ops = e.ops ++ ops1 ++ ops2 := by
      change (e1.emitParity8 uDep1 .PF).ops = _; rw [hops2]
      change (e.emitBitTest u2 0 .CF).ops ++ ops2 = _; rw [hops1]
    rw [h2]; simp only [opsTail, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · exact htmps2.trans htmps1
  · change (e2.nextU + 8 + 8) % 8 = 0; omega
  · change e.nextU ≤ e2.nextU + 8 + 8; omega
  · rw [runPureOpsC_append (runPureOpsC_append hrun1 |>.trans hrun2), hrunTail]
  · change { s2.regs with zf := vZF, sf := vSF, of_ := vOF } = _
    rw [hregs2, hs1]; simp only [hof_eq, vZF, vSF, boolNat_eq0_c, Nat.pow_zero, Nat.div_one, decide_eq_true_eq]
  · intro o n w hm
    change o < e2.nextU + 8 + 8
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; omega
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3; omega
      · have := htb2 o n w h4; rw [hn1] at this; omega
  · intro o n ho
    rw [scratchC_read_u_ne_regs s7.regs s5.regs (by omega),
        scratchC_read_u_ne_regs s5.regs s2.regs (by omega),
        hold2 o n (by rw [hn1]; omega),
        hold1 o n ho]

theorem commitFlagsC_sim {e e' : EmitC} {sc : Codec.Scratch} {opCode d1 d2 : Nat}
    {uDep1 : Codec.Varnode} {uDep2? : Option Codec.Varnode} {fl : Vex.Flags}
    (hmod : e.nextU % 8 = 0)
    (htb : ∀ off n w, (off, n, w) ∈ sc.temps → off < e.nextU)
    (hsz1 : uDep1.size = 8) (hb1 : VnBoundC e.nextU uDep1) (hr1 : sc.read uDep1 = .ok d1)
    (hd1 : d1 < Vex.bitMod 64) (hd2 : d2 < Vex.bitMod 64)
    (hdep2 : opCode ≠ Vex.ccOpCopy → ∃ u2, uDep2? = some u2 ∧ u2.size = 8 ∧ VnBoundC e.nextU u2 ∧ sc.read u2 = .ok d2)
    (hfl : Vex.evalFlags opCode d1 d2 = .ok fl)
    (hcom : e.commitFlags opCode uDep1 uDep2? = .ok e') :
    ∃ sc' ops,
      e'.ops = e.ops ++ ops ∧ e'.tmps = e.tmps ∧ e'.pending = {} ∧
      e'.nextU % 8 = 0 ∧ e.nextU ≤ e'.nextU ∧
      runPureOpsC ops sc = .ok sc' ∧
      sc'.regs = { sc.regs with
        cf := if fl.cf then 1 else 0, pf := if fl.pf then 1 else 0,
        zf := if fl.zf then 1 else 0, sf := if fl.sf then 1 else 0,
        of_ := if fl.of_ then 1 else 0 } ∧
      (∀ off n w, (off, n, w) ∈ sc'.temps → off < e'.nextU) ∧
      (∀ off n, off < e.nextU → sc'.read (.u off n) = sc.read (.u off n)) := by
  by_cases h1 : opCode = Vex.ccOpCopy
  · subst h1; exact commitFlagsC_copy hmod htb hsz1 hb1 hr1 hfl hcom
  obtain ⟨u2, hu2Eq, hsz2, hb2, hr2⟩ := hdep2 h1
  subst hu2Eq
  by_cases h2 : opCode = Vex.ccOpSubQ
  · subst h2; exact commitFlagsC_subq hmod htb hsz1 hb1 hr1 hsz2 hb2 hr2 hd1 hd2 hfl hcom
  by_cases h3 : opCode = Vex.ccOpLogicB
  · subst h3; exact commitFlagsC_logicb hmod htb hsz1 hb1 hr1 hfl hcom
  by_cases h4 : opCode = Vex.ccOpLogicL
  · subst h4; exact commitFlagsC_logicl hmod htb hsz1 hb1 hr1 hfl hcom
  by_cases h5 : opCode = Vex.ccOpShrQ
  · subst h5; exact commitFlagsC_shrq hmod htb hsz1 hb1 hr1 hsz2 hb2 hr2 hd1 hd2 hfl hcom
  unfold Vex.evalFlags at hfl
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5] at hfl

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
