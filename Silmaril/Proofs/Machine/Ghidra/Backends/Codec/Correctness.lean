module

public import Silmaril.Machine.Ghidra.Backends.Codec.Defs
import Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Thms
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Bounds
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.ScratchReads
import Silmaril.Machine.Ghidra.Varint.Codec.Thms

namespace Silmaril.Machine.Ghidra.Backends.Codec.Proofs

open Varint.Codec

private def Agrees (compiled raw : Except Fault Flow) : Prop :=
  compiled = raw ∧ ∀ f, raw = .ok f → fits (unpack f).2.1

private theorem failed (e : Fault) : Agrees (.error e) (.error e) :=
  ⟨rfl, by simp⟩

private theorem next (pc : Nat) {r : Regs} (h : fits r) (s : State) :
    Agrees (.ok (.next pc r s)) (.ok (.next pc r s)) :=
  ⟨rfl, by rintro _ ⟨⟩; exact h⟩

private theorem uncons {tail : Except Fault (List Action × Exit Varnode)}
    {body : List Action} {e : Exit Varnode} {a : Action}
    (h : tail.map (fun (acts, dst) => (a :: acts, dst)) = .ok (body, e)) :
    ∃ acts, body = a :: acts ∧ tail = .ok (acts, e) := by
  cases tail with
  | error err => contradiction
  | ok packet =>
    obtain ⟨acts, dst⟩ := packet
    cases h
    exact ⟨acts, rfl, rfl⟩

private theorem ops_agree (l : Layout) (dst : Nat) (ops : List Op)
    (body : List Action) (e : Exit Varnode) (h : splitOps dst ops = .ok (body, e))
    (s : Scratch) (hs : safe s) (caller : State) :
    Agrees (runBody l e body s caller) (executeOps l dst ops s caller) := by
  induction ops using splitOps.induct generalizing body e s caller with
  | case1 =>
    cases h
    exact next dst hs.1 caller
  | case2 op d a rest ih =>
    simp only [splitOps] at h
    obtain ⟨acts, rfl, he⟩ := uncons h
    simp only [runBody, executeOps]
    split
    · rename_i hw
      cases ha : s.read a with
      | error err => exact failed err
      | ok x =>
        obtain ⟨size, hx⟩ := read_safe hs ha
        obtain ⟨hv, bound⟩ := Scalar.unary_eq op _ _ x size hw hx
        simp only [bind, Except.bind, ← hv]
        cases ht : s.write d (Scalar.unary op d.size a.size x) with
        | error err => exact failed err
        | ok t => exact ih _ _ he t (write_safe hs bound ht) caller
    · exact failed .badWidth
  | case3 op d a b rest ih =>
    simp only [splitOps] at h
    obtain ⟨acts, rfl, he⟩ := uncons h
    simp only [runBody, executeOps]
    split
    · rename_i hw
      cases ha : s.read a with
      | error err => exact failed err
      | ok x =>
        cases hb : s.read b with
        | error err => exact failed err
        | ok y =>
          obtain ⟨hv, bound⟩ := Scalar.binary_eq op _ _ _ x y hw
            (read_safe hs ha).2 (read_safe hs hb).2
          simp only [bind, Except.bind, ← hv]
          cases ht : s.write d (Scalar.binary op a.size x y) with
          | error err => exact failed err
          | ok t => exact ih _ _ he t (write_safe hs bound ht) caller
    · exact failed .badWidth
  | case4 d a rest ih =>
    simp only [splitOps] at h
    obtain ⟨acts, rfl, he⟩ := uncons h
    simp only [runBody, executeOps]
    split
    · rename_i hw
      cases s.read a with
      | error err => exact failed err
      | ok addr =>
        simp only [bind, Except.bind]
        cases hm : load l caller addr with
        | error err => exact failed err
        | ok p =>
          obtain ⟨v, caller'⟩ := p
          have hd : d.size = 1 := (by simpa using hw : d.size = 1 ∧ a.size = 8).1
          have bound : v < modulus d.size := hd ▸ load_fits hm
          simp only []
          cases ht : s.write d v with
          | error err => exact failed err
          | ok t => exact ih _ _ he t (write_safe hs bound ht) caller'
    · exact failed .badWidth
  | case5 a v rest ih =>
    simp only [splitOps] at h
    obtain ⟨acts, rfl, he⟩ := uncons h
    simp only [runBody, executeOps]
    split
    · cases s.read a with
      | error err => exact failed err
      | ok addr =>
        cases s.read v with
        | error err => exact failed err
        | ok val =>
          simp only [bind, Except.bind]
          cases store l caller addr v.size val with
          | error err => exact failed err
          | ok caller' => exact ih _ _ he s hs caller'
    · exact failed .badWidth
  | case6 target cond =>
    cases h
    simp only [runBody, executeOps]
    split
    · cases s.read cond with
      | error err => exact failed err
      | ok x => exact next _ hs.1 caller
    · exact failed .badWidth
  | case7 target =>
    cases h
    exact next target hs.1 caller
  | case8 => simp [splitOps, *] at h

private theorem block_agrees {i : Instr} {b : Packet} (h : splitInstr i = .ok b)
    (l : Layout) (r : Regs) (hr : fits r) (s : State) :
    b.pc = i.pc ∧ Agrees (runBody l b.exit b.body ⟨r, []⟩ s) (i.step l r s) := by
  unfold splitInstr at h
  unfold Instr.step
  split at h
  · rename_i ret
    cases h
    simp only [ret, runBody]
    exact ⟨trivial, rfl, by rintro _ ⟨⟩; exact hr⟩
  · split
    · contradiction
    · cases eq : splitOps (i.pc + i.size) i.ops with
      | error err => simp [eq, Except.map] at h
      | ok packet =>
        obtain ⟨body, e⟩ := packet
        simp only [eq, Except.map, Except.ok.injEq] at h
        subst b
        exact ⟨rfl, ops_agree _ _ _ _ _ eq _ (start r hr) s⟩

private theorem lookup_agrees (p : List Instr) (g : Graph) (h : splitImage p = .ok g)
    (l : Layout) (pc : Nat) (s : Regs × State) (hr : fits s.1) :
    targetStep g l pc s = sourceStep p l pc s ∧
      ∀ t, sourceStep p l pc s = .ok t → fits t.2.1 := by
  induction p generalizing g with
  | nil =>
    cases h
    exact ⟨rfl, by simp [sourceStep]⟩
  | cons i rest ih =>
    simp only [splitImage] at h
    cases hb : splitInstr i <;> simp [hb, bind, Except.bind] at h
    rename_i b
    cases ht : splitImage rest <;> simp [ht] at h
    cases h
    obtain ⟨samePC, same, good⟩ := block_agrees hb l s.1 hr s.2
    simp only [targetStep, sourceStep, List.find?_cons, samePC]
    cases i.pc == pc with
    | false => exact ih _ ht
    | true =>
      simp only [same]
      refine ⟨trivial, ?_⟩
      cases eq : i.step l s.1 s.2 with
      | error _ => simp [Except.map]
      | ok f =>
        simp only [Except.map, Except.ok.injEq]
        rintro _ rfl
        exact good f eq

private theorem walk_eq (p : List Instr) (g : Graph) (h : splitImage p = .ok g)
    (l : Layout) (fuel pc : Nat) (t : Regs × State) (hr : fits t.1) :
    walk (targetStep g l) .exhausted fuel pc t = walk (sourceStep p l) .exhausted fuel pc t := by
  induction fuel generalizing pc t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨same, good⟩ := lookup_agrees _ _ h l pc t hr
    simp only [walk, same]
    cases eq : sourceStep p l pc t with
    | error _ => rfl
    | ok flow =>
      obtain ⟨dst, t'⟩ := flow
      cases dst with
      | none => rfl
      | some addr => simp only [ih addr t' (good _ eq)]

public theorem trace_eq (p : List Instr) (g : Graph) (h : splitImage p = .ok g)
    (entry : Entry) (l : Layout) (x : UInt64) (s : State) (fuel : Nat) :
    interpret g entry l x s fuel = source p entry l x s fuel := by
  unfold interpret source call
  split
  · rename_i valid
    exact walk_eq p g h l fuel _ _ (initial_fits entry l x valid)
  · rfl

private theorem walk_result (p : List Instr) (l : Layout) (fuel pc : Nat) (r : Regs) (s : State) :
    (walk (sourceStep p l) .exhausted fuel pc (r, s)).result = execute p l fuel pc r s := by
  induction fuel generalizing pc r s with
  | zero => rfl
  | succ n ih =>
    simp only [walk, sourceStep, execute]
    cases p.find? (·.pc == pc) with
    | none => rfl
    | some i =>
      cases h : i.step l r s with
      | error _ => simp [h, Except.map, bind, Except.bind]
      | ok f =>
        cases f <;> simp [h, Except.map, unpack, bind, Except.bind, pure, Except.pure, ih]

public theorem source_result (p : List Instr) (entry : Entry) (l : Layout)
    (x : UInt64) (s : State) (fuel : Nat) :
    observe entry (source p entry l x s fuel) = invoke p entry l x s fuel := by
  unfold observe source call invoke
  split
  · rw [walk_result]
    cases execute p l fuel entry.pc (initial entry l x) s <;> rfl
  · rfl

set_option maxRecDepth 8192 in
public theorem split_code : splitImage code = .ok codecCFG := rfl

public theorem lower_iff (p : List Instr) (g : Graph) :
    lower p = .ok g ↔ p = code ∧ g = codecCFG := by
  unfold lower
  cases eq : decode p with
  | error err =>
    have ne : p ≠ code := by rintro rfl; simp [decode_code] at eq
    simp [ne, bind, Except.bind]
  | ok raw =>
    obtain ⟨rfl, rfl⟩ := decode_iff.mp eq
    simp [bind, Except.bind, split_code, eq_comm]

public theorem edits_split {p : List Instr} {g : Graph} (h : lowerEdits p = .ok g) :
    splitImage p = .ok g := by
  unfold lowerEdits at h
  cases hv : validate p <;> simp [hv, bind, Except.bind] at h
  exact h

public theorem runChecked_eq (raw : List Instr) (entry : Entry) (l : Layout)
    (x : UInt64) (s : State) (fuel : Nat) :
    runChecked raw entry l x s fuel = invokeChecked raw entry l x s fuel := by
  unfold runChecked invokeChecked lower
  cases h : decode raw with
  | error err => rfl
  | ok p =>
    have hp := (decode_iff.mp h).2
    subst p
    simp only [bind, Except.bind, split_code]
    rw [trace_eq _ _ split_code, source_result]

public theorem pc59 {l : Layout} {r : Regs} {s : State} {out : Option Nat × (Regs × State)}
    (hr : fits r) (valid : l.valid = true) (stack : r.rsp = l.rsp)
    (h : targetStep codecCFG l 59 (r, s) = .ok out) :
    ∃ (byte : UInt8) (r' : Regs),
      s.bytes[l.scratch - s.base]?.join = some byte ∧
      let masked := byte.toNat &&& 127
      let reread := Event.mk .load .scratch l.scratch 1 masked
      out = (some 64, r', { s with
        bytes := s.bytes.setIfInBounds (l.scratch - s.base) (some masked.toUInt8)
        events := s.events ++ #[Event.mk .load .scratch l.scratch 1 byte.toNat,
          Event.mk .store .scratch l.scratch 1 masked, reread, reread, reread] }) := by
  rw [(lookup_agrees code codecCFG split_code l 59 (r, s) hr).1] at h
  change ((Instr.mk 59 5 ops59).step l r s).map unpack = .ok out at h
  cases hs : (Instr.mk 59 5 ops59).step l r s with
  | error err => simp [hs, Except.map] at h
  | ok f =>
    obtain ⟨b, r', hb, done⟩ := scratch_reads valid stack hs
    refine ⟨b, r', hb, ?_⟩
    simp only [hs, Except.map, Except.ok.injEq] at h
    rw [← h, done]
    rfl

end Silmaril.Machine.Ghidra.Backends.Codec.Proofs
