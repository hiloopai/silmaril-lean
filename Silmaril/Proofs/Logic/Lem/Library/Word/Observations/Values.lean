module

public import Silmaril.Logic.Lem.Library.Word.Observations.Defs

/-! # Value preservation through word specialization and typed expansion -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Observations
open Core CrossTarget Elaboration
open Numbers.Emitted (Closed)

variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

namespace Proofs

open Standard.VerifiedTargets

theorem quote_eq {a} (x : val d a) :
    @Term.value _ (D d) _ _ (realize (D d)) (quote d x) Fin.elim0 = x := by
  let _ := D d
  unfold quote Term.value
  apply eq_of_heq
  apply HEq.trans (Ref.eval_term _ _ _ _ _)
  dsimp only [realize]
  exact cast_heq _ _

theorem full_eq {a} (u : Closed (world d).frag a) : eval d (full d u) = eval d u := by
  have transport {E} (e : (world d).types = E) :
      @Term.value _ E _ _ ((world d).runtimeAt e) (full d u) Fin.elim0 =
        @Term.value _ E _ _ ((world d).runtimeAt e) u Fin.elim0 := by
    cases e; exact unfold_eval _ (Development.adaptedModel d.development).property _ u _ _
  exact transport (carriers d)

theorem uniform (s : Symbol) (p : Profile) (b : Backend) (D : TypeModel)
    (δ : TyEnv s.scheme.arity) (e : s.scheme.arity = 1) (n : Nat) (pos : 0 < n)
    (h : p.width (δ (Fin.cast e.symm 0)) = n) :
    HEq (s.meaning b (fixed n pos) D δ) (s.meaning b p D δ) := by
  subst n
  cases s <;> try rfl
  case sized o => cases o <;> first | rfl | cases e
  case bits o => cases o <;> rfl
  case compat32 o => cases o <;> cases e
  all_goals cases e

theorem run_eq (c : Claim (world d)) : eval d c.term = c.run := by
  have tr {X} (e : (world d).types = X) : @Term.value _ X _ _ ((world d).runtimeAt e) c.term Fin.elim0 = c.run := by
    cases e; rfl
  exact tr (carriers d)

theorem holds {q : Obligation (world d)} (h : Checked d q) :
    q.sentence.holds (Development.runtime (world d)) := by
  obtain ⟨k,s,e,ns,w,(u|v),f⟩ := q
  · obtain ⟨_,z,r⟩ := h
    cases Option.some.inj z
    exact (Development.concrete_iff _).mpr r
  · obtain ⟨_,z,_⟩ := h; cases z

theorem concrete {w : World} {q : Obligation w} {c : Claim w}
    (h : q.concrete? = some c) : q.sentence = c.term.close := by
  obtain ⟨_,_,_,_,_,(_|_),_⟩ := q
  · cases Option.some.inj h; rfl
  · cases h

theorem align {l r : World} (eq : l.types = r.types) {p : Claim l} {q : Claim r}
    (h : p.run = q.run) : Compound.Aligned eq p.term.close q.term.close := by
  have tr {X} (e : r.types = X) :
      @Term.value _ X _ _ (r.runtimeAt e) q.term Fin.elim0 = q.run := by cases e; rfl
  refine .intro ?_
  let _ := l.types
  intro δ ρ
  cases Subsingleton.elim δ Fin.elim0
  cases (show ρ = (fun i => i.elim0) from funext fun i => i.elim0)
  exact h.trans (tr eq.symm).symm

theorem aligned {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    (types : (world h).types = (world i).types) {a b} (x : Checked h a) (y : Checked i b) :
    Compound.Aligned types a.sentence b.sentence := by
  obtain ⟨_, c, eq⟩ := x
  obtain ⟨_, z, ev⟩ := y
  rw [concrete c, concrete z]
  exact align types (eq.trans ev.symm)

private theorem transfer {w : World} {A B} (e : w.types = A) (f : w.types = B)
    {a} (x y : Closed w.frag a) :
    @Term.value _ A _ _ (w.runtimeAt e) x Fin.elim0 = @Term.value _ A _ _ (w.runtimeAt e) y Fin.elim0 →
    @Term.value _ B _ _ (w.runtimeAt f) x Fin.elim0 = @Term.value _ B _ _ (w.runtimeAt f) y Fin.elim0 := by
  cases e; cases f; exact id

theorem field_run {c z} (p : Field d c z) : c.run = true := by
  let _ := (world d).types
  have h := (cast_inj p.width).mp (p.lhs.trans p.rhs.symm)
  have t := transfer (carriers d) (Numbers.Emitted.Source.types d) _ _ h
  exact (Directives.Linker.eval_beta _ _ _ _).symm.trans (p.equality.iff.mpr t)

theorem reassemble_eq (b : Backend) (x : BitVec 16) : reassemble b x = x := by
  have same (n lo hi : Nat) (ok : min n (16-lo) ≤ hi+1-lo) :
      b.extract n lo hi x = Backend.isabelle.extract n lo hi x := by
    cases b with
    | isabelle => rfl
    | hol c => exact (extract_uniform_iff c n lo hi).2 ok x
  rw [reassemble, same 5 11 15 (by decide), same 7 4 10 (by decide), same 4 0 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [concat_bit, isabelle_extract_bit]
  split <;> grind

theorem update_eq (b : Backend) : b.update 1234#16 1 8 41#8 = 1106#16 := by
  cases b with
  | hol c =>
    rw [(update_uniform_iff c 1 8 (v := 8) (w := 16) (by decide)).2 (by decide)]
    decide +kernel
  | isabelle => decide +kernel

end Proofs
end Silmaril.Logic.Lem.Library.Word.Observations
