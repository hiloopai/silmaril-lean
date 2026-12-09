module

public import Silmaril.Proofs.X86.MemEvent.Atomic9
public import Silmaril.X86.Str9FsX.Defs

/-!
# Locality of the forms after `Sse9` in `Str9FsXN`'s chain, and of the fetch

`Str9FsXN` runs, besides the families of the other files, `Str9`'s string forms (one element per
step), `Str9Fs`'s atomic and FS forms, `rep stosd` and the `Narrow9` forms. This file proves
their executors local for `strAccesses`, `str9FsNewAccesses`, `stosdAccesses` and
`narrowAccesses`, with the same relational closure lemmas (`mev_rel`), and that every fetch of
the chain reads memory only through the mapping list and the 15-byte window `fetchEv` covers
(`fetchWindow_agree`, `permitted_congr`, `readWith_agree`).
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemEvent

open Silmaril.X86 (State MState Word Reg Byte fetchWindow maxInstrLength)
open Silmaril.Process (Memory Access addressLimit)
open Silmaril.X86.Ext (Result retire loadN storeN RM Sz readNarrow writeNarrow)
open Silmaril.X86.MemEvent

/-! ## Stores whose outcome is a `Result` -/

/-- A store of `k` bytes at `a` whose success retires with core `c`. -/
theorem storeN_ok_rel {W : Nat → Prop} {m m' : Memory} {a : Word} {k : Nat} {v : Word}
    (hW : ∀ x, W x ↔ a.toNat ≤ x ∧ x < a.toNat + k) (h : m.regions = m'.regions) (c : State) :
    Rel W m m'
      (extView (match storeN m a k v with | none => .dataFault | some m₁ => .ok c m₁))
      (extView (match storeN m' a k v with | none => .dataFault | some m₁ => .ok c m₁)) := by
  rcases OptRel.cases (storeN_rel (t := c) (v := v) hW h) with ⟨h1, h2⟩ | ⟨t, m₁, m₁', h1, h2, hp⟩
  · rw [Option.map_eq_none_iff] at h1 h2
    rw [h1, h2]; rfl
  · obtain ⟨n1, e1, f1⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨n1', e1', f1'⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at f1 f1'
    obtain ⟨rfl, rfl⟩ := f1
    obtain ⟨-, rfl⟩ := f1'
    rw [e1, e1']
    exact ⟨rfl, hp⟩

/-! ## String forms and `rep stosd` -/

theorem repElem_rel {W : Nat → Prop} {m m' : Memory} {src : Bool} {v : Word} {s : State}
    {next : Word}
    (hW : ∀ x, W x ↔ (s.read .rdi).toNat ≤ x ∧ x < (s.read .rdi).toNat + 8)
    (h : m.regions = m'.regions) :
    Rel W m m' (extView (Silmaril.X86.Str9.repElem src v s m next))
      (extView (Silmaril.X86.Str9.repElem src v s m' next)) := by
  unfold Silmaril.X86.Str9.repElem
  exact storeN_ok_rel hW h _

/-- **`Str9.execStr` is local** for `strAccesses`. -/
theorem str_local (i : Silmaril.X86.Str9.Str) (s : State) (next : Word) :
    Local extView (fun m => Silmaril.X86.Str9.execStr i s m next) (strAccesses i s) := by
  constructor
  intro m m' hA
  cases i with
  | movsb =>
    simp only [Silmaril.X86.Str9.execStr, strAccesses] at hA ⊢
    rw [loadN_agree hA (by intro x hx; simp [readSet, Event.Covers]; omega)]
    cases loadN m (s.read .rsi) 1 with
    | none => rfl
    | some v => exact storeN_ok_rel (by intro x; simp [writeSet, Event.Covers]) hA.1 _
  | repMovsq =>
    by_cases h0 : s.read .rcx = 0
    · simp only [Silmaril.X86.Str9.execStr, strAccesses, h0, ite_true] at hA ⊢
      exact extView_ok_pure (by simp) _
    · simp only [Silmaril.X86.Str9.execStr, strAccesses, h0, ite_false] at hA ⊢
      rw [loadN_agree hA (by intro x hx; simp [readSet, Event.Covers]; omega)]
      cases loadN m (s.read .rsi) 8 with
      | none => rfl
      | some v => exact repElem_rel (by intro x; simp [writeSet, Event.Covers]) hA.1
  | repStosq =>
    by_cases h0 : s.read .rcx = 0
    · simp only [Silmaril.X86.Str9.execStr, strAccesses, h0, ite_true] at hA ⊢
      exact extView_ok_pure (by simp) _
    · simp only [Silmaril.X86.Str9.execStr, strAccesses, h0, ite_false] at hA ⊢
      exact repElem_rel (by intro x; simp [writeSet, Event.Covers]) hA.1

/-- **One element of `rep stosd` is local** for `stosdAccesses`. -/
theorem stosd_local (s : State) (next : Word) :
    Local extView (fun m => Silmaril.X86.Str9FsX.execStosd s m next) (stosdAccesses s) := by
  constructor
  intro m m' hA
  by_cases h0 : s.read .rcx = 0
  · simp only [Silmaril.X86.Str9FsX.execStosd, stosdAccesses, h0, ite_true] at hA ⊢
    exact extView_ok_pure (by simp) _
  · simp only [Silmaril.X86.Str9FsX.execStosd, stosdAccesses, h0, ite_false] at hA ⊢
    exact storeN_ok_rel (by intro x; simp [writeSet, Event.Covers]) hA.1 _

/-! ## `Str9Fs` new forms -/

/-- **`Str9Fs.execNew` is local** for `str9FsNewAccesses`: an atomic form is `Atomic9`'s, and an
FS form is an `Ext9` instruction on the relocated core whose result core gets `fsBase` back. -/
theorem str9FsNew_local (i : Silmaril.X86.Str9Fs.New) (s : State) (len : Nat) :
    Local extView (fun m => Silmaril.X86.Str9Fs.execNew i s m len) (str9FsNewAccesses i s len) := by
  cases i with
  | atomic i => exact atomic9_execNew_local i s _
  | fs i mm =>
    constructor
    intro m m' hA
    have h := (ext9_local i { s with fsBase := s.fsBase + mm.addr s (s.rip + BitVec.ofNat 64 len) }
      len).congr m m' hA
    simp only [Silmaril.X86.Str9Fs.execNew, Silmaril.X86.Str9Fs.execFs]
    revert h
    generalize Silmaril.X86.Ext9.exec i _ m len = r
    generalize Silmaril.X86.Ext9.exec i _ m' len = r'
    intro h
    cases r <;> cases r' <;> first | exact h | (cases h; done) |
      (obtain ⟨e, hp⟩ := h; simp only at e; subst e; exact ⟨rfl, hp⟩)

/-! ## `Narrow9` -/

macro_rules
  | `(tactic| mev_leaf $hA) =>
    `(tactic| (rw [readNarrow_agree (n := .w) $hA]; rotate_left; mev_span))

section
open Silmaril.X86.Narrow9 (New execNew shift16Step rot8Step carry8Step carry16Step maskedCount)
attribute [local irreducible] Silmaril.X86.pushWord Silmaril.X86.popWord
  Silmaril.X86.Ext.writeRM Silmaril.X86.Ext.writeNarrow Silmaril.X86.Ext.writeRM8 storeN loadN
  Silmaril.X86.Ext.aluStep Silmaril.X86.Ext.aluStepR Silmaril.X86.Ext.readRM
  Silmaril.X86.Ext.readNarrow Silmaril.X86.Ext8.RM8.read Silmaril.X86.Ext8.RM8.write

/-- **`Narrow9.execNew` is local** for `narrowAccesses`. -/
theorem narrow_local (i : New) (s : State) (next : Word) :
    Local extView (fun m => execNew i s m next) (narrowAccesses i s next) := by
  constructor
  intro m m' hA
  cases i
  case shift16 op dst count =>
    by_cases hc : maskedCount count s = 0
    · simp only [execNew, narrowAccesses, shift16Step, hc, ite_true] at hA ⊢; mev_rel hA
    · simp only [execNew, narrowAccesses, shift16Step, hc, ite_false] at hA ⊢; mev_rel hA
  case rot8 op dst count =>
    by_cases hc : maskedCount count s = 0
    · simp only [execNew, narrowAccesses, rot8Step, hc, ite_true] at hA ⊢; mev_rel hA
    · simp only [execNew, narrowAccesses, rot8Step, hc, ite_false] at hA ⊢; mev_rel hA
  all_goals (simp only [execNew, narrowAccesses, carry8Step, carry16Step] at hA ⊢; mev_rel hA)

end

/-! ## The fetch -/

/-- A permission check depends only on the mapping list. -/
theorem permitted_congr {m m' : Memory} (h : m.regions = m'.regions) (acc : Access)
    (a k : Nat) : m.Permitted acc a k = m'.Permitted acc a k := by
  simp only [Memory.Permitted, Memory.checkSpan, Memory.permits, h]

/-- A checked access depends only on the mapping list and the bytes of its span. -/
theorem readWith_agree {R : Nat → Prop} {m m' : Memory} (h : Agree R m m') (acc : Access)
    {a k : Nat} (hs : ∀ o < k, R (a + o)) : m'.readWith acc a k = m.readWith acc a k := by
  unfold Memory.readWith
  have hc : m'.checkSpan acc a k = m.checkSpan acc a k := by
    unfold Memory.checkSpan Memory.permits; rw [h.1]
  rw [hc, Memory.readBacking_congr (fun o ho => by
    have := h.2 _ (hs o ho)
    simpa using this.symm)]

/-- The fetch window of `l` bytes depends only on the mapping list and those bytes. -/
theorem fetchWindow_agree_of {R : Nat → Prop} {m m' : Memory} (h : Agree R m m') :
    ∀ (l a : Nat), (∀ o < l, R (a + o)) → fetchWindow m' l a = fetchWindow m l a := by
  intro l
  induction l with
  | zero => intro a _; rfl
  | succ l ih =>
    intro a hs
    have h1 : m'.fetchBytes a 1 = m.fetchBytes a 1 :=
      readWith_agree h .execute (fun o ho => hs o (by omega))
    have h2 := ih (a + 1) (fun o ho => by rw [Nat.add_assoc, Nat.add_comm 1 o]; exact hs _ (by omega))
    simp only [fetchWindow, h1, h2]

/-- **The fetch window is the read set of `fetchEv`.** -/
theorem fetchWindow_agree {R : Nat → Prop} {m m' : Memory} {a : Nat} (h : Agree R m m')
    (hs : ∀ x, readSet [fetchEv a] x → R x) :
    fetchWindow m' maxInstrLength a = fetchWindow m maxInstrLength a :=
  fetchWindow_agree_of h _ a fun o ho => hs _ (by simp [fetchEv]; omega)

end Silmaril.Proofs.X86.MemEvent
