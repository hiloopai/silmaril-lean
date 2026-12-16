module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fault
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Program

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

open Semantics.Operational (Labelled Outcome)
open RaceLadder (Model)
open Control (Program)

variable {Q : Type} {P : Program V2.X86.x86Interface Nat Q} {q q' : Q}
  {w : World} {es : List Cell} {u : Mem} {b : Model} {p : RaceUB.Policy}
  {prefixes : List (MemoryDialects.Event Byte) → Prop}

theorem bad_allows (h : bad P q b p w) (incl : ∀ xs, legal P q xs → prefixes xs)
    (xs : List (MemoryDialects.Event Byte)) (o : Outcome Mem) : allows b p w prefixes xs o := by
  obtain ⟨ys, law, path, race⟩ := h
  cases b <;> exact .inl ⟨ys, incl _ law, MemoryDialects.checked_ub_iff.mpr ⟨path, race⟩⟩

private theorem append {S E O : Type} {sem : Labelled S E O} {a b c : S} {xs ys : List E}
    (h : sem.Path a xs b) (g : sem.Path b ys c) : sem.Path a (xs ++ ys) c := by
  induction h with
  | nil => exact g
  | silent st _ ih => exact .silent st (ih g)
  | visible st _ ih => exact .visible st (ih g)

private theorem sync_ra {r : MemoryDialects.History.State Byte} {w w' : World} {xs : List (MemoryDialects.Event Byte)}
    (path : (sc Byte).Path w xs w') (sync : ∀ e ∈ xs, ∃ t op, e = .sync t op)
    (endpt : MemoryDialects.History.Endpoint r w) :
    ∃ r', (ra Byte).Path r xs r' ∧ MemoryDialects.History.Endpoint r' w' := by
  induction path generalizing r with
  | nil => exact ⟨r, .nil _, endpt⟩
  | silent h _ _ => exact False.elim h
  | visible st _ ih =>
    obtain ⟨t, op, rfl⟩ := sync _ (.head _)
    cases st with
    | @sync _ _ c ctrl =>
      have hs : MemoryDialects.History.Step r (.sync t op) (r.sync t op c) := .sync (by rw [endpt.1]; exact ctrl)
      obtain ⟨z, hz, eq⟩ := ih (r := r.sync t op c) (fun e he => sync e (.tail _ he)) ⟨rfl, endpt.2⟩
      exact ⟨z, .visible hs hz, eq⟩

/-- An explicit control suffix discharges the extra SSA termination condition. -/
theorem checked_allows (h : RaceLadder.Checked b p P q q' w.heap (es.map sail) u)
    (cov : covered P q w) (adm : p = .conflict → receptive P q)
    (incl : ∀ xs, legal P q xs → prefixes xs) (xs : List (MemoryDialects.Event Byte))
    (close : Visible.Runs P.schedule q (es.map sail) q' →
      prefixes (es.map ssa ++ xs) ∧ (∀ e ∈ xs, ∃ t op, e = .sync t op) ∧
        (sc Byte).Finishes { w with heap := u } xs (.returned u)) :
    allows b p w prefixes (es.map ssa ++ xs) (.returned u) := by
  rcases h with hit | ⟨_, run⟩
  · exact bad_allows (fault_bad cov adm hit) incl _ _
  have ctrl := ((RA.runs_iff ..).mp (RaceLadder.base_to_ra run)).1
  obtain ⟨ys, he, ok⟩ := cov _ _ ctrl
  have : ys = es := sail_injective.list_map he
  subst ys
  obtain ⟨law, sync, z, path, done, eq⟩ := close ctrl
  have mem := (runs run ok).2
  cases b with
  | sc => exact .inr ⟨law, z, append mem path, done, eq⟩
  | tso =>
    obtain ⟨v, hv, empty, he⟩ := mem
    have same : v = v.shared.embed := by
      cases v
      unfold MemoryDialects.World.embed; congr 1; exact funext empty
    rw [same, he] at hv
    exact .inr ⟨law, z.embed, append hv (MemoryDialects.embed_path path), fun _ => rfl, done, eq⟩
  | ra =>
    obtain ⟨v, hv, endpt⟩ := mem
    obtain ⟨r, hr, hrz⟩ := sync_ra path sync endpt
    exact .inr ⟨law, r, append hv hr, hrz.1.symm ▸ done, z.heap, hrz.2, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
