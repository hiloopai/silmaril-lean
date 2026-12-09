module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Thms
import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Tests
open Silmaril.Wasm.Execution.Core
open ImportFamily

-- Actual nil/one/two-import admission, not false old metadata equalities.
example : Entry.Finishes .spec (absentHost 0) (entry (by decide : Bound 0) [])
    (done (store (by decide : Bound 0) []) (.values [])) (.values []) :=
  (absent_finishes_iff _ _ (exists_entry _ _ _) _ _).mpr ⟨rfl, rfl, rfl⟩
example (hk : Bound 1) (d : Config (Fin 1)) (res : Result) :
    Entry.Finishes .spec (updatingHost emptyReply) (entry hk [⟨0, by decide⟩]) d res ↔
      d = done (bump ⟨0, by decide⟩ (store hk [⟨0, by decide⟩])) (.values []) ∧ res = .values [] :=
  empty_finishes_iff hk _ (exists_entry hk _ _) d res
example (hk : Bound 2) (d : Config (Fin 2)) (res : Result) :
    Entry.Finishes .spec (updatingHost emptyReply) (entry hk [⟨1, by decide⟩, ⟨0, by decide⟩]) d res ↔
      d = done (bump ⟨0, by decide⟩ (bump ⟨1, by decide⟩ (store hk [⟨1, by decide⟩, ⟨0, by decide⟩]))) (.values []) ∧ res = .values [] :=
  empty_finishes_iff hk _ (exists_entry hk _ _) d res

-- Actual k3 empty success now has necessity with the ENTIRE actual Core post-store.
example {c : Config (Fin 3)} (hi : Instantiate .spec (updatingHost emptyReply)
    ((input 3).mapCode V1.Func.toLime).toCore (source threeBound mixed) (coreSupplied 3) c) (d : Config (Fin 3)) (res : Result) :
    Entry.Finishes .spec (updatingHost emptyReply) c d res ↔
      d = done (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) (.values []) ∧ res = .values [] :=
  empty_finishes_iff threeBound mixed hi d res

-- This excludes every finite finish from actual admission, independently of the raw-frame witness.
example (d : Config (Fin 3)) (res : Result) : ¬ Entry.Finishes .spec (updatingHost wordReply) (entry threeBound mixed) d res :=
  mixed_word_no_finish (exists_entry threeBound mixed _) d res
example (hk : Bound 1) (d : Config (Fin 1)) (res : Result) :
    ¬ Entry.Finishes .spec (updatingHost wordReply) (entry hk [⟨0, by decide⟩]) d res :=
  word_no_finish hk _ (by simp) (exists_entry hk _ _) d res
example (s : Store (Fin 3)) : ∀ d, ¬ Step .spec (updatingHost wordReply)
    (resultFrame s (.values [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3])) d :=
  nonvoid_frame_terminal s _ (by simp)

-- Real trap prefix, non-atomic prefix cleanup, then tail disposal and final trap.
example : Entry.Finishes .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap :=
  mixed_partial_trap_finish
example (w : List Val) (tail : List Admin) (s : Store (Fin 3)) {d : Config (Fin 3)}
    (h : Step .spec (updatingHost thirdTrapReply) (trapped w tail s) d) :
    (∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = trapped u rest s) ∨ d = resultFrame s .trap :=
  trapped_descent w tail s h

-- No response: genuine preparation/admission/reached invoke, no local Step, no finite finish.
example (hk : Bound 2) (i : Fin 2) : Instantiate .spec (absentHost 2) ((input 2).mapCode V1.Func.toLime).toCore
    (source hk [i]) (coreSupplied 2) (entry hk [i]) := exists_entry hk [i] _
example (hk : Bound 2) (i : Fin 2) : Steps .spec (absentHost 2) (entry hk [i]) (parked hk i [] [] (store hk [i])) :=
  absent_singleton_pending hk i
example (hk : Bound 2) (i : Fin 2) : ∀ d, ¬ Step .spec (absentHost 2) (parked hk i [] [] (store hk [i])) d :=
  absent_parked_terminal hk [i] i [] [] _ .initial
example (hk : Bound 2) (i : Fin 2) (d : Config (Fin 2)) (res : Result) :
    ¬ Entry.Finishes .spec (absentHost 2) (entry hk [i]) d res := by
  intro hf
  have he := ((absent_finishes_iff hk [i] (exists_entry hk [i] _) d res).mp hf).1
  cases he
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Tests
