module

public import Silmaril.Machine.MemInterface.Logged.Regions.Defs

/-! # Equality before scheduling, by induction through all reply branches -/

public section

namespace Silmaril.Machine.MemInterface.Logged.Regions.Proofs

open V2.Free Block

variable {I : Interface} {S A L Op T B : Type}

theorem resume_congr (p : Tree I S T) {f g : S → Tree I S T}
    (h : ∀ es t, Branch p es (.ok t) → f t = g t) : resume p f = resume p g := by
  induction p with
  | ret y =>
    cases y with
    | ok t => exact h [] t (.ret _)
    | error _ => rfl
  | request c k ih =>
    apply congrArg (FreeI.request c)
    funext r
    exact ih r (fun _ _ hr => h _ _ (.reply hr))

variable {P : Program I S A L Op T} {src : B → Paths.Source L Op}
  {g : Paths.Region S L B} [DecidablePred g.support] {s : S}
  {a b : S → Paths.Terminal T}

/-- Reserve enough instruction fuel for the tail after this block. -/
private theorem expand {post : S → Prop} {code : List (Paths.Occurrence L Op)}
    {next : S → Tree I S T} {reserve m : Nat}
    (sub : ∀ o ∈ code, g.support o.label) (valid : P.isa.Valid post code s)
    (size : reserve + code.length ≤ m)
    (tail : ∀ t, post t → ∀ j, reserve ≤ j → next t = P.dispatch g b j t) :
    P.code next code s = P.dispatch g b m s := by
  induction code generalizing s m with
  | nil => exact tail s valid m size
  | cons o rest ih =>
    have inside : g.support (P.isa.here s) := valid.1.symm ▸ sub o (.head _)
    have image : P.image (P.pc s) = some (o.inst, o.bytes) := valid.2.1
    simp only [List.length_cons] at size
    cases m with
    | zero => omega
    | succ m =>
      rw [Program.code, Program.dispatch.eq_def, ite_eq_left inside, image]
      apply resume_congr
      intro es t branch
      exact ih (fun u hu => sub u (.tail _ hu)) (valid.2.2.2 es t branch).2 (by omega)

theorem routed_eq {n m width : Nat} (wire : P.isa.Wired src g)
    (bound : P.Bounded src g width) (admit : g.admit s)
    (rank : g.rank (P.isa.here s) < n) (size : n * width ≤ m) :
    P.routed src g a n s = P.dispatch g b m s := by
  induction n generalizing s m with
  | zero => omega
  | succ n ih =>
    obtain ⟨sub, valid⟩ := wire s admit
    have inside : g.support (P.isa.here s) := valid.1.symm ▸ sub _ (.head _)
    have len := bound s admit
    rw [Nat.succ_mul] at size
    rw [Program.routed, ite_eq_left inside]
    apply expand (reserve := n * width) sub valid (by omega)
    intro t post j hj
    by_cases ht : g.support (P.isa.here t)
    · obtain ⟨entry, lt⟩ := post ht
      exact ih entry (by omega) hj
    · rw [Program.routed.eq_def, Program.dispatch.eq_def, ite_eq_right ht, ite_eq_right ht]

end Silmaril.Machine.MemInterface.Logged.Regions.Proofs
