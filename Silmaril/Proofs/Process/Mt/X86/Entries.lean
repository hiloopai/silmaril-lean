module

public import Silmaril.Process.Mt.X86.Entries.Defs
public import Silmaril.Process.Mt.X86.Acc.Thms
public import Silmaril.Process.Mt.Drf.Reorder.Single.Thms

/-!
# Store-buffer entries of x86 steps (proofs)

The header is `Silmaril/Process/Mt/X86/Entries/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.X86.Entries

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.X86
open Silmaril.Process.Mt.Reorder
open Silmaril.X86.MemEvent

variable {γ : Type}

/-! ## Event builders -/

theorem count_rmEv (k lk sz op s nx) : storeCount (rmEv k lk sz op s nx) ≤ 1 := by
  cases op
  · simp [storeCount, rmEv]
  · simp only [storeCount, rmEv, memEv, List.countP_cons, List.countP_nil]; split <;> simp

theorem count_rmEv_load (lk sz op s nx) : storeCount (rmEv .load lk sz op s nx) = 0 := by
  cases op <;> simp [storeCount, rmEv, memEv, Kind.writes]

theorem count_rm8Ev (k lk op s nx) : storeCount (rm8Ev k lk op s nx) ≤ 1 := by
  cases op
  · simp [storeCount, rm8Ev]
  · simp only [storeCount, rm8Ev, memEv, List.countP_cons, List.countP_nil]; split <;> simp

theorem count_memEv (k lk sz a s nx) : storeCount (memEv k lk sz a s nx) ≤ 1 := by
  simp only [storeCount, memEv, List.countP_cons, List.countP_nil]; split <;> simp

theorem count_xrmEv (k sz op s nx) : storeCount (xrmEv k sz op s nx) ≤ 1 := by
  cases op
  · simp [storeCount, xrmEv]
  · simp only [storeCount, xrmEv, memEv, List.countP_cons, List.countP_nil]; split <;> simp

theorem count_push (s) : storeCount (pushEv s) = 1 := by simp [storeCount, pushEv, Kind.writes]

theorem count_pop (s) : storeCount (popEv s) = 0 := by simp [storeCount, popEv, Kind.writes]

theorem count_append (a b : List Event) : storeCount (a ++ b) = storeCount a + storeCount b :=
  List.countP_append ..

/-! ## Every access-list family -/

theorem count_ext (i s len) : storeCount (extAccesses i s len) ≤ 1 := by
  cases i <;> simp only [extAccesses, count_append, count_rmEv_load, count_push, count_pop] <;>
    first | exact count_rmEv .. | exact count_memEv .. | simp [storeCount, Kind.writes]

theorem count_ext8New (i s nx) : storeCount (ext8NewAccesses i s nx) ≤ 1 := by
  cases i <;> simp only [ext8NewAccesses] <;> (try split) <;>
    first | exact count_rm8Ev .. | simp [storeCount]

theorem count_ext8 (i s len) : storeCount (ext8Accesses i s len) ≤ 1 := by
  cases i
  · exact count_ext ..
  · exact count_ext8New ..

theorem count_ext9New (i s nx) : storeCount (ext9NewAccesses i s nx) ≤ 1 := by
  cases i <;> simp only [ext9NewAccesses, count_append, count_rmEv_load, count_push] <;>
    first | exact count_rmEv .. | exact count_rm8Ev .. | exact count_ext .. | simp [storeCount]

theorem count_ext9 (i s len) : storeCount (ext9Accesses i s len) ≤ 1 := by
  cases i
  · exact count_ext8 ..
  · exact count_ext9New ..

theorem count_atomic9New (i s nx) : storeCount (atomic9NewAccesses i s nx) ≤ 1 := by
  cases i <;> simp only [atomic9NewAccesses] <;>
    first
    | exact count_rmEv ..
    | exact count_rm8Ev ..
    | exact count_memEv ..
    | simp [storeCount, Kind.writes]

theorem count_sse9 (i s nx) : storeCount (sse9Accesses i s nx) ≤ 1 := by
  cases i <;> simp only [sse9Accesses] <;> first | exact count_rmEv .. | exact count_xrmEv ..

theorem count_str (i s) : storeCount (strAccesses i s) ≤ 1 := by
  cases i <;> simp only [strAccesses] <;> (try split) <;> simp [storeCount, Kind.writes]

theorem count_stosd (s) : storeCount (stosdAccesses s) ≤ 1 := by
  simp only [stosdAccesses]; split <;> simp [storeCount, Kind.writes]

theorem count_str9FsNew (i s len) : storeCount (str9FsNewAccesses i s len) ≤ 1 := by
  cases i
  · exact count_atomic9New ..
  · exact count_ext9 ..

theorem count_narrow (i s nx) : storeCount (narrowAccesses i s nx) ≤ 1 := by
  cases i <;> simp only [narrowAccesses] <;> (try split) <;>
    first | exact count_rmEv .. | exact count_rm8Ev .. | simp [storeCount]

/-! ## The extractors -/

theorem count_accOf {c : Core} {m : Memory} {es : List Event} (h : accOf c m = some es) :
    storeCount es ≤ 1 := by
  unfold accOf at h
  dsimp only at h
  split at h
  · split at h
    · cases h; exact count_ext9New ..
    · cases h
    · split at h
      · cases h; exact count_str ..
      · cases h
      · split at h
        · cases h; exact count_str9FsNew ..
        · cases h
        · split at h
          · cases h; exact count_sse9 ..
          · cases h
          · split at h
            · cases h; exact count_stosd ..
            · cases h
            · split at h
              · cases h; exact count_narrow ..
              · cases h
  · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact count_ext8 ..

theorem count_accOfF {c : Core} {m : Memory} {es : List Event} (h : accOfF c m = some es) :
    storeCount es ≤ 1 ∧ readSet es c.core.rip.toNat := by
  obtain ⟨es', h', rfl⟩ := Option.map_eq_some_iff.1 h
  have := count_accOf h'
  refine ⟨?_, ⟨fetchEv c.core.rip.toNat, List.mem_cons_self .., rfl, le_refl _, ?_⟩⟩
  · simp only [storeCount, List.countP_cons, fetchEv, Kind.writes] at this ⊢
    simpa using this
  · simp [fetchEv, Silmaril.X86.maxInstrLength]

theorem writesOf_length (es : List Event) (m : Memory) :
    (writesOf es m).length = storeCount es := by
  induction es with
  | nil => rfl
  | cons ev es ih =>
    simp only [writesOf, List.filterMap_cons, storeCount, List.countP_cons] at ih ⊢
    split <;> simp_all

/-! ## The dispatcher -/

/-- Every plain step of `mtX X.withAccF` with an access list has at most one store event and
reads some byte (the fetch window). -/
theorem step_entries (X : Env γ) {t : Nat} {c : Core} {m : Memory} {g : γ} {s' : Core}
    {es : List Event} {m' : Memory}
    (h : (mtX X.withAccF).step t c m g (.step s' (some es) m')) :
    storeCount es ≤ 1 ∧ ∃ a, readSet es a := by
  have hok := plainOk_of_instr (Ok := fun _ es _ _ => ∀ es', es = some es' →
      storeCount es' ≤ 1 ∧ ∃ a, readSet es' a) X.withAccF (fun _ _ _ h => by cases h)
    (fun _ c m _ _ es' h => (fun p => ⟨p.1, _, p.2⟩) (count_accOfF h))
  exact hok t c m g s' (some es) m' h es rfl

theorem writes_le_one (X : Env γ) {t : Nat} {c : Core} {m : Memory} {g : γ} {s' : Core}
    {es : List Event} {m' : Memory}
    (h : (mtX X.withAccF).step t c m g (.step s' (some es) m')) :
    (writesOf es m').length ≤ 1 := by
  rw [writesOf_length]; exact (step_entries X h).1

theorem writes_single {es : List Event} {m : Memory} {e : BufEntry} (hl : (writesOf es m).length ≤ 1)
    (he : e ∈ writesOf es m) : writesOf es m = [e] := by
  match hw : writesOf es m, hl, he with
  | [x], _, he' => rw [List.mem_singleton.1 he']
  | [], _, he' => cases he'
  | _ :: _ :: _, hl', _ => simp at hl'

/-- **The x86 instantiation of `one_sc`.** -/
theorem x86_one_sc (X : Env γ) {P : PrimTable γ} {base : Base γ}
    {C0 A : MtCfg Core γ sc.S} {u : Nat} {r : TRec Core} {s s' : Core} {es : List Event}
    {m : Memory} {e : BufEntry} (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree (mtX X.withAccF) P base C0) (hA : MtReach (mtX X.withAccF) sc P base C0 A)
    (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : (mtX X.withAccF).step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (he : e ∈ writesOf es m) {c : MtCfg Core γ tso.S}
    (h : Relation.ReflTransGen (OneStep (mtX X.withAccF) P base u e)
      (freshCfg A u r s' (writesOf es m)) c)
    (hl : c.Live (mtX X.withAccF)) :
    writesOf es m = [e] ∧ MtStep (mtX X.withAccF) tso P base c (flushCfg c u e []) ∧
      (flushCfg c u e []).Drained ∧
        MtReach (mtX X.withAccF) sc P base C0 (flushCfg c u e []).ofTso := by
  have h1 := writes_single (writes_le_one X hs) he
  obtain ⟨-, a, ha⟩ := step_entries X hs
  rw [h1] at h
  exact ⟨h1, one_sc (evLocal_accOfF X) hF hG hRF hA ht hr hs hbar h1 ⟨a, .inl ha⟩ h hl⟩

end Silmaril.Proofs.Process.Mt.X86.Entries
