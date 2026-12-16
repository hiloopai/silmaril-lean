module

public import Silmaril.SSA.SeparationInstitution.Dialects.Examples.Defs
public import Silmaril.SSA.SeparationInstitution.Dialects.Programs
public import Silmaril.SSA.MemoryDialects.Typed.Examples.Thms
import Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Examples
import Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Detached

/-! # Finite observations in each base and each UB policy -/

public section
namespace Silmaril.SSA.SeparationInstitution.Dialects.Examples

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg
open MemoryDialects MemoryDialects.Typed ReleaseAcquire.Examples
open scoped ProdAlg

variable (b : Base) (p : Option RacePolicy)

theorem choose_contract :
    Contract b p lower choose (fun γ => entry ((obsA T inputs ⊤ ∅).sat γ)) (post (returns Nat inputs)) :=
  Proofs.SSA.SeparationInstitution.Dialects.Examples.choose_contract b p

/-- For either input and every outside heap, exhibit a scheduled finish,
the correct exit tag, a dialect endpoint and the framed guarantee. -/
theorem finish (γ : I.env inputs) (g : Store) :
    let σ := lower choose γ
    let es := [Event.sync 0 Sync.finish]
    ∃ s', σ.Done (exitTag γ) ∧ Schedule (fun _ => false) σ g es σ g ∧
      b.observe p (start g) es s' ∧ Guarantee σ g g (post (returns Nat inputs) γ) (fun _ => false) es σ g s' :=
  Proofs.SSA.SeparationInstitution.Dialects.Examples.finish b p γ g

/-- Neel Krishnaswami's program with a cell, a fractional lock and a join. -/
theorem protected_contract :
    Contract b p regionPool Std.prog2 (fun γ => entry ((obsA T [] ⊤ ∅).sat γ))
      (fun _ => Machine.plus (exitPostT Std.post2)) :=
  (total (Dynamic.protected_valid Nat .tot).1).1

theorem joined_contract :
    Contract b p regionPool Std.prog1 (fun _ => {emp}) (fun _ => Machine.plus (exitPostT Std.post1)) :=
  transfer fun _ => (Native.runs_iff ..).mpr Std.prog1_total.1

/-- The direct tree checks discharge SC prefix race freedom for every
initial whole heap. Neither program needs supplied log certificates. -/
theorem joined_program :
    Program b p regionPool Std.prog1 (fun _ => {emp}) (fun _ => Machine.plus (exitPostT Std.post1)) :=
  (joined_contract b p).all_words (fun _ _ _ _ w _ => Typed.Examples.passing_drf w)

theorem protected_program :
    Program b p regionPool Std.prog2 (fun γ => entry ((obsA T [] ⊤ ∅).sat γ))
      (fun _ => Machine.plus (exitPostT Std.post2)) :=
  (protected_contract b p).all_words (fun _ _ _ _ w _ => Typed.Examples.locking_drf w)

/-- A detached child creates two simultaneously live locks with empty
invariants. No transfer of ordinary cells is required. -/
theorem detached_program :
    Program b p regionPool (Dynamic.program Nat) (fun γ => entry ((obsA T [] ⊤ ∅).sat γ))
      (fun _ => Machine.plus (exitPostT (Assn.emp : CAssn T [.unit]))) :=
  Proofs.SSA.SeparationInstitution.Dialects.Examples.detached_program b p

/-- With any outside heap, main finishes before the detached child
begins to create locks. All dialects have a common completed endpoint. -/
theorem detached_runs (w : Store) :
    let σ := regionPool (Dynamic.program Nat) PUnit.unit
    ∃ j a b τ z, let es := detachedLog j a b
      a ≠ b ∧ Schedule (fun _ => false) σ w es τ w ∧ τ.Done PUnit.unit ∧ z.control.done ∧
        (∀ (m : Base) (p : Option RacePolicy), m.observe p (start w) es z) ∧
        Guarantee σ w w (Machine.plus (exitPostT (Assn.emp : CAssn T [.unit]))) (fun _ => false) es τ w z :=
  Proofs.SSA.SeparationInstitution.Dialects.Examples.detached_runs w

/-- Every observed, completed, ownership-certified execution of
Krishnaswami's allocate/fork/write/join/read/free program returns one. -/
theorem joined_value (g : Store) {aux : Nat → Bool} {s s' : World Slot} {es : List (Event Slot)}
    {o o' : Owners} {σ' : State Value} {h' : Store} {v : Value}
    (eq : g.val = decode aux s) (cert : Owns o es o')
    (hs : Schedule aux (regionPool Std.prog1 PUnit.unit) g es σ' h')
    (obs : b.observe p s es s') (done : σ'.Done v) : v = Val.num 1 := by
  have h := (joined_contract b p).owned (i := PUnit.unit) rfl (join_comm (join_emp g)) eq cert hs obs
  exact (Std.prog1_returns g).2.2.2 _ _ _ (h.exits v done)

end Silmaril.SSA.SeparationInstitution.Dialects.Examples
