module

public import Silmaril.Machine.Ghidra.Backends.Defs
import Silmaril.Machine.Ghidra.Backends.Scalar.Thms
import Silmaril.Proofs.Machine.Ghidra.Backends.Bounds
import Silmaril.Machine.Ghidra.Varint.Thms

namespace Silmaril.Machine.Ghidra.Backends.Proofs

open Varint

private def Agrees (compiled raw : Except Fault Flow) : Prop :=
  compiled = raw ∧ ∀ f, raw = .ok f → fits (unpack f).2

private theorem failed (e : Fault) : Agrees (.error e) (.error e) :=
  ⟨rfl, by simp⟩

private theorem next (pc : Nat) {r : Regs} (h : fits r) :
    Agrees (.ok (.next pc r)) (.ok (.next pc r)) :=
  ⟨rfl, by rintro _ ⟨⟩; exact h⟩

private theorem splitOps_agrees (pc dst idx : Nat) (ops : List Op)
    (body : List Action) (e : Exit Varnode)
    (h : splitOps pc dst idx ops = .ok (body, e)) (s : Scratch) (hs : safe s) :
    Agrees (runBody e body s) (executeOps dst ops s) := by
  induction idx, ops using splitOps.induct generalizing body e s with
  | case1 =>
    cases h
    exact next dst hs.1
  | case2 k op d a rest ih =>
    simp only [splitOps] at h
    cases eq : splitOps pc dst (k + 1) rest with
    | error err => simp [eq, Except.map] at h
    | ok tail =>
      obtain ⟨acts, exit⟩ := tail
      simp only [eq, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [runBody, Action.step, executeOps, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hw
        cases ha : s.read a with
        | error err => exact failed err
        | ok x =>
          obtain ⟨size, hx⟩ := read_safe hs ha
          obtain ⟨hv, bound⟩ := Scalar.unary_eq op _ _ x size hw hx
          simp only [bind, Except.bind, ← hv]
          cases ht : s.write d (Scalar.unary op a.size x) with
          | error err => exact failed err
          | ok t => exact ih _ _ eq t (write_safe hs bound ht)
      · exact failed .badWidth
  | case3 k op d a b rest ih =>
    simp only [splitOps] at h
    cases eq : splitOps pc dst (k + 1) rest with
    | error err => simp [eq, Except.map] at h
    | ok tail =>
      obtain ⟨acts, exit⟩ := tail
      simp only [eq, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [runBody, Action.step, executeOps, Bool.false_eq_true, ↓reduceIte]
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
            | ok t => exact ih _ _ eq t (write_safe hs bound ht)
      · exact failed .badWidth
  | case4 _ target cond =>
    cases h
    simp only [runBody, executeOps]
    split
    · cases s.read cond with
      | error err => exact failed err
      | ok x => exact next _ hs.1
    · exact failed .badWidth
  | case5 => simp [splitOps, *] at h

private theorem block_agrees {i : Instr} {b : Block Action Varnode}
    (h : splitInstr i = .ok b) (r : Regs) (hr : fits r) :
    b.pc = i.pc ∧ Agrees (runBody b.exit b.body ⟨r, []⟩) (i.step r) := by
  unfold splitInstr at h
  unfold Instr.step
  split at h
  · rename_i ret
    cases h
    simp only [ret, runBody]
    exact ⟨trivial, rfl, by rintro _ ⟨⟩; exact hr⟩
  · split
    · contradiction
    · cases eq : splitOps i.pc (i.pc + i.size) 0 i.ops with
      | error err => simp [eq, Except.map] at h
      | ok packet =>
        obtain ⟨body, e⟩ := packet
        simp only [eq, Except.map, Except.ok.injEq] at h
        subst b
        exact ⟨rfl, splitOps_agrees _ _ _ _ _ _ eq _ (start r hr)⟩

private theorem lookup_agrees (labels : List Nat) (addr : Nat) (p : List Instr)
    (g : Graph) (h : lowerFrom labels addr p = .ok g) (pc : Nat) (r : Regs) (hr : fits r) :
    targetStep g pc r = sourceStep p pc r ∧
      ∀ t, sourceStep p pc r = .ok t → fits t.2 := by
  induction p generalizing addr g with
  | nil =>
    cases h
    exact ⟨rfl, by simp [sourceStep]⟩
  | cons i rest ih =>
    simp only [lowerFrom] at h
    split at h
    · cases hb : splitInstr i <;> simp [hb, bind, Except.bind] at h
      rename_i b
      cases hc : checkBlock labels i.size b <;> simp [hc] at h
      cases ht : lowerFrom labels (addr + i.size) rest <;> simp [ht] at h
      rename_i bs
      cases h
      obtain ⟨samePC, same, good⟩ := block_agrees hb r hr
      simp only [targetStep, sourceStep, List.find?_cons, samePC]
      cases i.pc == pc with
      | false => exact ih _ _ ht
      | true =>
        simp only [same]
        refine ⟨trivial, ?_⟩
        cases eq : i.step r with
        | error _ => simp [Except.map]
        | ok f =>
          simp only [Except.map, Except.ok.injEq]
          rintro _ rfl
          exact good f eq
    · contradiction

public theorem trace_eq (p : List Instr) (g : Graph) (checked : lower p = .ok g)
    (fuel pc : Nat) (r : Regs) (hr : fits r) :
    interpret g fuel pc r = source p fuel pc r := by
  unfold lower at checked
  split at checked
  · contradiction
  unfold interpret source
  induction fuel generalizing pc r with
  | zero => rfl
  | succ n ih =>
    obtain ⟨same, good⟩ := lookup_agrees _ _ p g checked pc r hr
    simp only [walk, same]
    cases eq : sourceStep p pc r with
    | error _ => rfl
    | ok t =>
      obtain ⟨dst, r'⟩ := t
      cases dst with
      | none => rfl
      | some addr => simp only [ih addr r' (good _ eq)]

public theorem source_result (p : List Instr) (fuel pc : Nat) (r : Regs) :
    (source p fuel pc r).result = execute p fuel pc r := by
  unfold source
  induction fuel generalizing pc r with
  | zero => rfl
  | succ n ih =>
    simp only [walk, sourceStep, execute]
    cases p.find? (·.pc == pc) with
    | none => rfl
    | some i =>
      cases h : i.step r with
      | error _ => simp [h, Except.map, bind, Except.bind]
      | ok f =>
        cases f <;> simp [h, Except.map, unpack, bind, Except.bind, pure, Except.pure, ih]

public theorem length_eq {σ : Type} (x : UInt64) (caller : σ) :
    length x caller = .ok (measured x, caller) := by
  unfold length
  rw [trace_eq code lengthCFG rfl _ _ _ (initial x), source_result]
  exact Varint.length_eq x caller

end Silmaril.Machine.Ghidra.Backends.Proofs
