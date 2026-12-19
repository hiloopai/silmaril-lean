module

public import Silmaril.Proofs.SSA.SchedulerRecords.Queries
import Silmaril.Proofs.SSA.SchedulerRecords.Route
import Silmaril.SSA.Conservativity.Thms

/-! Independent results for Neel Krishnaswami's *ssa-v2* base equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Exchange.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom SepAlg
open Silmaril.SSA.AssertionCompleteness (realize)
open TypedCompleteness.Existing BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
local notation "I" => model N
variable {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r s : Reg sig (Bit :: Bit :: Γ) l}

/-- A bipartite graph on the two mixed replies has a perfect matching
if each row and column contains an edge. The diagonal pairs are fixed. -/
private theorem square {R : Reply → Reply → Reply → Reply → Prop}
    (row : ∀ a b, R a b a b ∨ R a b b a) (col : ∀ c d, R c d c d ∨ R d c c d) :
    (∀ a b, R a b a b) ∨ (∀ a b, R a b b a) := by
  let f : Reply := .inl ()
  let t : Reply := .inr ()
  have ff := (row f f).elim id id
  have tt := (row t t).elim id id
  by_cases h : R f t f t ∧ R t f t f
  · left
    rintro (_ | _) (_ | _)
    · exact ff
    · exact h.1
    · exact h.2
    · exact tt
  have both : R f t t f ∧ R t f f t := by
    by_cases u : R f t f t
    · have v : ¬ R t f t f := fun e => h ⟨u, e⟩
      exact ⟨(col t f).resolve_left v, (row t f).resolve_left v⟩
    · exact ⟨(row f t).resolve_left u, (col f t).resolve_left u⟩
  right
  rintro (_ | _) (_ | _)
  · exact ff
  · exact both.1
  · exact both.2
  · exact tt

theorem exchange (s : Reg sig (Bit :: Bit :: Γ) l) :
    realize I (s.ren Ren.swap) = (realize I s).ren Ren.swap := by
  rw [SchedulerRecords.Proofs.embedding, SchedulerRecords.Proofs.embedding, Conservativity.Sequential.embed_ren]

theorem exchanged (s : Reg sig (Bit :: Bit :: Γ) l) (γ : (model N).env Γ) (a b : Reply) :
    (realize I (s.ren Ren.swap)).den ((γ, a), b) = (realize I s).den ((γ, b), a) := by
  rw [exchange, RTm.den_ren, Model.renEnv_swap]

theorem matching (hr : existing r) (hs : existing s) (h : Counts P r s)
    (e : EqReg L (queries r) (queries s) P) (γ : (model N).env Γ) (w : Heap N) (hw : w ∈ P.sat γ) :
    Aligned r s γ w ∨ Aligned r (s.ren Ren.swap) γ w := by
  have r1 (a b : Reply) := single hr (tail_typ e.1.typ) (γ := ((γ, a), b)) hw
  have s1 (a b : Reply) := single hs (tail_typ e.2.1.typ) (γ := ((γ, a), b)) hw
  have safe := (e.1.typ γ w hw _ w (join_emp w)).1
  have eq := ((Machine.out_eq_iff.mp (e.2.2 γ w hw _ w (join_emp w))).2 safe).1
  let R (a b c d : Reply) := (model N).M.out ((realize I r).den ((γ, a), b)) w =
    (model N).M.out ((realize I s).den ((γ, c), d)) w
  have edge {a b c d : Reply} {o}
      (x : (model N).M.ExitsTo ((realize I r).den ((γ, a), b)) w o)
      (y : (model N).M.ExitsTo ((realize I s).den ((γ, c), d)) w o) : R a b c d := by
    obtain ⟨_, _, tx⟩ := r1 a b
    obtain ⟨_, _, ty⟩ := s1 c d
    have hy := Set.mem_singleton_iff.mp ((ty.2.2 o).mp y)
    have hx := Set.mem_singleton_iff.mp ((tx.2.2 o).mp x)
    exact ((hx.symm.trans hy) ▸ tx).out_eq ty
  have row (a b : Reply) : R a b a b ∨ R a b b a := by
    obtain ⟨o, x, _⟩ := r1 a b
    obtain ⟨c, d, y⟩ := (results s γ w o).mp ((eq o).mp ((results r γ w o).mpr ⟨a, b, x⟩))
    rcases h γ w hw a b c d o x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (edge x y)
    · exact .inr (edge x y)
  have col (c d : Reply) : R c d c d ∨ R d c c d := by
    obtain ⟨o, y, _⟩ := s1 c d
    obtain ⟨a, b, x⟩ := (results r γ w o).mp ((eq o).mpr ((results s γ w o).mpr ⟨c, d, y⟩))
    rcases h γ w hw a b c d o x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (edge x y)
    · exact .inr (edge x y)
  rcases square row col with same | flip
  · exact .inl same
  · exact .inr fun a b => (flip a b).trans (congrArg (fun v => (model N).M.out v w) (exchanged s γ a b).symm)

end SSA.SchedulerRecords.Exchange.Proofs
