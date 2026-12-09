module

public import Silmaril.Proofs.Process.Mt.X86.Acc
public import Silmaril.Process.Mt.Drf.Proc.Defs
import Silmaril.X86.MemEvent.Thms

/-!
# Proofs: the fetch-aware x86 access lists are exact (`EvLocal`)

The header is `Silmaril/Process/Mt/X86/Acc/Thms.lean`.

Replaying one `Str9FsXN` step on a memory `n` that agrees with `m` on the mapping list, on the
fetch window at `rip` and on the data read set of the extracted access list: every fetch of the
chain sees the same window and the same permissions (`MemEvent.fetchWindow_agree`,
`MemEvent.permitted_congr`), so the same branch decodes the same instruction with the same
length and the extractor gives the same list; then the branch's executor is local for that list
(`MemEvent`'s per-family theorems), so the outcomes are both failures or the same core and XMM
file with memories patched on exactly the write set (`step_rel`). In `mtX`, the dispatcher's
`syscall` test reads two bytes of the window, so it decides the same way (`evLocal_accOfF`).
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.X86.Acc

open Silmaril.X86 (Word State Byte fetchWindow maxInstrLength)
open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.X86
open Silmaril.X86.MemEvent (Event Agree Patched Rel Local extView sse9View writeSet readSet
  fetchEv openFetch strAccesses stosdAccesses str9FsNewAccesses narrowAccesses)
open Silmaril.X86.Sse9 (XState)

theorem keep_rel {W : Nat → Prop} {m n : Memory} {x x' : XState} (hx : x.xmm = x'.xmm)
    {r r' : Silmaril.X86.Ext.Result} (h : Rel W m n (extView r) (extView r')) :
    StepRel W m n (Silmaril.X86.Str9FsX.keep x r) (Silmaril.X86.Str9FsX.keep x' r') := by
  unfold Silmaril.X86.Str9FsX.keep
  cases r with
  | ok c1 m1 =>
    cases r' with
    | ok c2 m2 =>
      obtain ⟨e, hp⟩ := h
      simp only at e
      subst e
      exact ⟨rfl, hx, hp⟩
    | _ => cases h
  | _ =>
    cases r' with
    | ok c2 m2 => cases h
    | _ => trivial

theorem sse_rel {W : Nat → Prop} {m n : Memory} {r r' : Silmaril.X86.Sse9.XResult}
    (h : Rel W m n (sse9View r) (sse9View r')) : StepRel W m n r.toOption r'.toOption := by
  cases r with
  | ok c1 x1 m1 =>
    cases r' with
    | ok c2 x2 m2 =>
      obtain ⟨e, hp⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, rfl, hp⟩
    | _ => cases h
  | _ =>
    cases r' with
    | ok c2 x2 m2 => cases h
    | _ => trivial

theorem readSet_fetch_cons {a x : Nat} {es : List Event} :
    readSet (fetchEv a :: es) x ↔ (a ≤ x ∧ x < a + maxInstrLength) ∨ readSet es x := by
  simp only [readSet, List.mem_cons, Silmaril.X86.MemEvent.Event.Covers]
  constructor
  · rintro ⟨e, rfl | he, hr, hc⟩
    · exact Or.inl hc
    · exact Or.inr ⟨e, he, hr, hc⟩
  · rintro (hc | ⟨e, he, hr, hc⟩)
    · exact ⟨_, Or.inl rfl, rfl, hc⟩
    · exact ⟨e, Or.inr he, hr, hc⟩

theorem writeSet_fetch_cons (a x : Nat) (es : List Event) :
    writeSet (fetchEv a :: es) x ↔ writeSet es x := by
  simp only [writeSet, List.mem_cons]
  constructor
  · rintro ⟨e, rfl | he, hw, hc⟩
    · cases hw
    · exact ⟨e, he, hw, hc⟩
  · rintro ⟨e, he, hw, hc⟩
    exact ⟨e, Or.inr he, hw, hc⟩

section Fetch

variable {m n : Memory} {a : Nat}
  (hw : fetchWindow n maxInstrLength a = fetchWindow m maxInstrLength a)
  (hp : ∀ acc b k, n.Permitted acc b k = m.Permitted acc b k)
include hw hp

theorem ext8Fetch_eq : Silmaril.X86.Ext8.fetch n a = Silmaril.X86.Ext8.fetch m a := by
  simp only [Silmaril.X86.Ext8.fetch, Silmaril.X86.Ext.fetch, hw, hp]

theorem openFetch_eq : openFetch n a = openFetch m a := by
  simp only [openFetch, ext8Fetch_eq hw hp]

theorem ext9Fetch_eq : Silmaril.X86.Ext9.fetchNew n a = Silmaril.X86.Ext9.fetchNew m a := by
  simp only [Silmaril.X86.Ext9.fetchNew, hw, hp]

theorem strFetch_eq : Silmaril.X86.Str9.fetchStr n a = Silmaril.X86.Str9.fetchStr m a := by
  simp only [Silmaril.X86.Str9.fetchStr, hw, hp]

theorem str9FsFetch_eq : Silmaril.X86.Str9Fs.fetchNew n a = Silmaril.X86.Str9Fs.fetchNew m a := by
  simp only [Silmaril.X86.Str9Fs.fetchNew, hw, hp]

theorem sseFetch_eq : Silmaril.X86.Sse9.fetchSse n a = Silmaril.X86.Sse9.fetchSse m a := by
  simp only [Silmaril.X86.Sse9.fetchSse, hw, hp]

theorem stosdFetch_eq :
    Silmaril.X86.Str9FsX.fetchStosd n a = Silmaril.X86.Str9FsX.fetchStosd m a := by
  simp only [Silmaril.X86.Str9FsX.fetchStosd, hw, hp]

theorem narrowFetch_eq : Silmaril.X86.Narrow9.fetchNew n a = Silmaril.X86.Narrow9.fetchNew m a := by
  simp only [Silmaril.X86.Narrow9.fetchNew, hw, hp]

end Fetch

/-- **Replay of one `Str9FsXN` step.** If the extractor gives `es` at core `c` on `m`, and `n`
agrees with `m` on the mapping list and on the read set of `fetchEv rip :: es`, then it gives
`es` on `n` too, and the two steps both fail or end in the same core and XMM file with memories
patched on exactly the write set of `es`. -/
theorem step_rel {c : Core} {m n : Memory} {es : List Event} (he : accOf c m = some es)
    (hA : Agree (readSet (fetchEv c.core.rip.toNat :: es)) m n) :
    accOf c n = some es ∧
      StepRel (writeSet es) m n (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩)
        (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, n⟩, c.xmm⟩) := by
  have hD : Agree (readSet es) m n :=
    Silmaril.X86.MemEvent.Agree.mono hA fun x hx => readSet_fetch_cons.2 (Or.inr hx)
  have hw := Silmaril.X86.MemEvent.fetchWindow_agree (a := c.core.rip.toNat) hA
    fun _ ⟨e, he, hr⟩ => ⟨e, List.mem_cons.2 (Or.inl (List.mem_singleton.1 he)), hr⟩
  have hp : ∀ acc b k, n.Permitted acc b k = m.Permitted acc b k := fun acc b k =>
    (Silmaril.X86.MemEvent.permitted_congr hA.1 acc b k).symm
  have hloc : ∀ {ex : Memory → Silmaril.X86.Ext.Result} {es' : List Event},
      Local extView ex es' → es' = es → Rel (writeSet es) m n (extView (ex m)) (extView (ex n)) :=
    fun hl e => by subst e; exact hl.congr m n hD
  unfold Silmaril.X86.Str9FsXN.step
  unfold accOf at he ⊢
  simp only at he ⊢
  rw [ext8Fetch_eq hw hp, ext9Fetch_eq hw hp, strFetch_eq hw hp, str9FsFetch_eq hw hp,
    sseFetch_eq hw hp, stosdFetch_eq hw hp, narrowFetch_eq hw hp, openFetch_eq hw hp]
  refine ⟨he, ?_⟩
  by_cases hu : Silmaril.X86.Ext8.fetch m c.core.rip.toNat = .inl .undecodable
  · simp only [hu] at he ⊢
    rcases h9 : Silmaril.X86.Ext9.fetchNew m c.core.rip.toNat with _ | _ | ⟨i, len⟩
    · simp only [h9] at he ⊢
      rcases hs : Silmaril.X86.Str9.fetchStr m c.core.rip.toNat with _ | _ | ⟨i, len⟩
      · simp only [hs] at he ⊢
        rcases hn : Silmaril.X86.Str9Fs.fetchNew m c.core.rip.toNat with _ | _ | ⟨i, len⟩
        · simp only [hn] at he ⊢
          rcases hx : Silmaril.X86.Sse9.fetchSse m c.core.rip.toNat with _ | _ | ⟨i, len⟩
          · simp only [hx] at he ⊢
            rcases hd : Silmaril.X86.Str9FsX.fetchStosd m c.core.rip.toNat with _ | _ | len
            · simp only [hd] at he ⊢
              rcases hr : Silmaril.X86.Narrow9.fetchNew m c.core.rip.toNat with _ | _ | ⟨i, len⟩
              · simp [hr] at he
              · simp [hr] at he
              · simp only [hr, Option.some.injEq] at he ⊢
                exact keep_rel rfl (hloc (Silmaril.X86.MemEvent.narrow_local i c.core _) he)
            · simp [hd] at he
            · simp only [hd, Option.some.injEq] at he ⊢
              exact keep_rel rfl (hloc (Silmaril.X86.MemEvent.stosd_local c.core _) he)
          · simp [hx] at he
          · simp only [hx, Option.some.injEq] at he ⊢
            subst he
            exact sse_rel ((Silmaril.X86.MemEvent.sse9_local i c.core c.xmm _).congr m n hD)
        · simp [hn] at he
        · simp only [hn, Option.some.injEq] at he ⊢
          exact keep_rel rfl (hloc (Silmaril.X86.MemEvent.str9FsNew_local i c.core len) he)
      · simp [hs] at he
      · simp only [hs, Option.some.injEq] at he ⊢
        exact keep_rel rfl (hloc (Silmaril.X86.MemEvent.str_local i c.core _) he)
    · simp [h9] at he
    · simp only [h9, Option.some.injEq] at he ⊢
      exact keep_rel rfl (hloc (Silmaril.X86.MemEvent.ext9_execNew_local i c.core _) he)
  · split
    · rename_i heq; exact absurd heq hu
    split at he
    · rename_i heq; exact absurd heq hu
    rw [Silmaril.X86.MemEvent.open_step_eq, Silmaril.X86.MemEvent.open_step_eq]
    simp only
    rw [openFetch_eq hw hp]
    rcases hf : openFetch m c.core.rip.toNat with _ | ⟨i, len⟩
    · simp [hf] at he
    · simp only [hf, Option.map_some, Option.some.injEq, Option.bind_some] at he ⊢
      have := keep_rel (x := ⟨⟨c.core, m⟩, c.xmm⟩) (x' := ⟨⟨c.core, n⟩, c.xmm⟩) rfl
        (hloc (Silmaril.X86.MemEvent.ext8_local i c.core len) he)
      simpa only [Silmaril.X86.Str9FsX.keep] using this

/-- **`EvLocal` for the fetch-aware extractor.** -/
theorem evLocal_accOfF {γ : Type} (X : Env γ) : EvLocal (mtX { X with acc := accOfF }) := by
  intro t c m g s' es m' h n hA
  simp only [mtX] at h ⊢
  unfold Silmaril.Process.Mt.X86.step at h ⊢
  rcases hp : X.prims.find? (·.1 == c.core.rip) with _ | ⟨_, p⟩
  · rcases hl : X.libs.find? (·.1 == c.core.rip) with _ | ⟨_, f⟩
    · simp only [hp, hl] at h ⊢
      split at h
      · obtain ⟨fl, h⟩ := h
        split at h <;> cases h
      · rename_i hsys
        rcases hy : Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ with _ | y
        · simp only [hy] at h; cases h
        · simp only [hy] at h
          injection h with h1 hes h3
          subst h1 h3
          obtain ⟨es0, he0, rfl⟩ := Option.map_eq_some_iff.1 hes.symm
          have hfb : n.fetchBytes c.core.rip.toNat 2 = m.fetchBytes c.core.rip.toNat 2 :=
            Silmaril.X86.MemEvent.readWith_agree hA .execute fun o ho =>
              readSet_fetch_cons.2 (Or.inl (by simp [maxInstrLength]; omega))
          simp only [hfb, hsys, ↓reduceIte]
          obtain ⟨hn, hrel⟩ := step_rel he0 hA
          rw [hy] at hrel
          revert hrel
          cases Silmaril.X86.Str9FsXN.step ⟨⟨c.core, n⟩, c.xmm⟩ with
          | none => exact False.elim
          | some y' =>
            rintro ⟨hc, hx, hpat⟩
            refine ⟨y'.m.memory, ?_, ?_⟩
            · simp only [accOfF, hn, hc, hx, Option.map_some]
            · exact Silmaril.X86.MemEvent.Patched.congrW hpat fun b => writeSet_fetch_cons _ b _
    · simp only [hp, hl] at h
      obtain ⟨r, -, h⟩ := h
      cases r with
      | none => cases h
      | some q => obtain ⟨_, _, _⟩ := q; cases h
  · simp only [hp] at h
    split at h
    · obtain ⟨k, -, h⟩ := h; cases h
    · cases h

theorem accOfF_isSome {c : Core} {m : Memory}
    (h : (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩).isSome) : (accOfF c m).isSome := by
  simpa [accOfF] using acc_isSome h

/-- **`Task.x86Acc` holds**, with the fetch-aware extractor. -/
theorem x86Acc {γ : Type} : Task.x86Acc (γ := γ) := fun X => ⟨accOfF, evLocal_accOfF X, fun _ _ h => accOfF_isSome h⟩

/-- The fetch-aware lists meet `ScOk`: the fetch is a load, so the replayed writes are
`accOf`'s. -/
theorem plainOk_scOk_fetch {γ : Type} (X : Env γ) : UIsa.PlainOk ScOk (mtX X.withAccF) :=
  plainOk_of_instr _ (fun _ _ => ⟨rfl, fun _ h => by cases h⟩) fun _ _ _ _ hy => by
    obtain ⟨_, he, hr⟩ := step_acc hy
    show ScOk _ (accOfF _ _) _ _
    simp only [accOfF, he, Option.map_some]
    exact ⟨hr.regions, fun _ h _ => by cases h; exact replay_eq (hr.congr fun b => writeSet_fetch_cons _ b _)⟩

/-- The fetch event is neither locked nor a fence. -/
theorem barrier_fetch_cons (a : Nat) (es : List Event) :
    barrier (fetchEv a :: es) = barrier es := rfl

end Silmaril.Proofs.Process.Mt.X86.Acc
