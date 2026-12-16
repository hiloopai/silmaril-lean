module

public import Silmaril.SSA.AssertionCompleteness.Defs
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs
public import Silmaril.SSA.AssertionCompleteness.Schema.Thms
import Silmaril.Proofs.SSA.AssertionCompleteness.Observation
import Silmaril.Proofs.SSA.AssertionCompleteness.Search
import Silmaril.Proofs.SSA.AssertionCompleteness.Structural
import Silmaril.Proofs.SSA.AssertionCompleteness.Standard
import Silmaril.Proofs.SSA.AssertionCompleteness.Targets

/-!
# Limits and positive fragments of Neel Krishnaswami's assertion calculus

C0 uses computable indexing of fixed equations. C1–C3 are questions in
the source. See the [source guide](README.md) for the precise instances.
-/

public section

namespace Silmaril.SSA.AssertionCompleteness

open _root_.SSA
open Nat.Partrec (Code)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Ref.Model N S W} {Γ : Ctx S}

/-- Least iteration distinguishes divergence from a successful jump. -/
theorem spin_den (γ : I.env Γ) : (spin (I := I)).den γ = ⊥ :=
  Proofs.spin_den γ

/-- Test semantic equality of pure, possibly divergent, unit-exit regions. -/
theorem equivalent_iff {r s : Ref.RTm I Γ (.arr .unit) .reg} (P : Ref.Assn I Γ)
    (hr : ∀ γ, r.den γ = Tree.ret .unit ∨ r.den γ = ⊥)
    (hs : ∀ γ, s.den γ = Tree.ret .unit ∨ s.den γ = ⊥) :
    Equivalent r s P ↔ ∀ γ, (P.sat γ).Nonempty → r.den γ = s.den γ :=
  Proofs.equivalent_iff P hr hs

theorem test_primrec : Primrec (fun a : (ℕ × Code) × ℕ => (a.1.2.evaln a.1.1 a.2).isSome) :=
  Primrec.option_isSome.comp Code.primrec_evaln

theorem bounded_iff (c : Code) (n : ℕ) : (c.eval n).Dom ↔ ∃ k, (c.evaln k n).isSome :=
  Proofs.bounded_iff c n

theorem search_halts (c : Code) (γ : model.env [V]) (h : (c.eval (number γ.2)).Dom) :
    (search c).den γ = Tree.ret .unit :=
  Proofs.search_halts c γ h

theorem search_diverges (c : Code) (γ : model.env [V]) (h : ¬ (c.eval (number γ.2)).Dom) :
    (search c).den γ = ⊥ :=
  Proofs.search_diverges c γ h

theorem never_iff (c : Code) : Never c ↔ ¬ (c.eval 0).Dom :=
  Proofs.never_iff c

theorem always_iff (c : Code) : Always c ↔ ∀ n, (c.eval n).Dom :=
  Proofs.always_iff c

/-- A computable inclusion of a hard equation family suffices.
No countability assumption on the port's semantic assertions is implicit. -/
theorem not_re_of_reduction {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hp : ¬ REPred p) (red : p ≤₀ q) : ¬ REPred q :=
  fun h => hp (Proofs.re_down red h)

theorem never_not_re : ¬ REPred Never :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq never_iff)

/-- Every predicate in Π⁰₂ normal form reduces computably to equation validity. -/
theorem always_pi2_hard (r : ℕ × ℕ → ℕ → Bool) (hr : Computable₂ r) :
    (fun x => ∀ n, ∃ k, r (x, n) k = true) ≤₀ Always :=
  (Proofs.hard r hr).trans ⟨id, Computable.id, fun c => (always_iff c).symm⟩

/-- Weakening the loop and action restrictions preserves membership. -/
theorem fragment_mono {f g : S.EOp → Prop} {a b : Prop} {l : S.LTy} {p : S.CTy}
    (hab : a → b) (hfg : ∀ op, f op → g op) (t : LTm S Γ l p) :
    fragment a f t → fragment b g t :=
  Proofs.fragment_mono hab hfg t

/-- An action-arity restriction alone still allows computations on unbounded data. -/
theorem Schema.Pure.unitActions {Δ : Ctx Schema.S} {l : Schema.S.LTy} {t : Reg Schema.S Δ l}
    (ht : Schema.Pure t) : unitActions t :=
  fragment_mono id (fun _ h => False.elim h) t ht

/-- Finite case splitting is admissible in both directions, in particular
for lists of location equalities `Ref.Assn.eq x y`. -/
theorem split_eq {l : S.LTy} {sg : Ref.Specs I} {e : Ref.EffAlg I}
    {L : Ref.LTyR I Γ l} {r s : Ref.RTm I Γ l .reg}
    (P : Ref.Assn I Γ) (tests : List (Ref.Assn I Γ)) :
    Ref.Der sg e (.eqReg L r s P) ↔
      ∀ q ∈ splits P tests, Ref.Der sg e (.eqReg L r s q) :=
  Proofs.split_eq P tests

section Jumps

variable {A : S.Ty} {P : Ref.Assn I Γ} {Q : Ref.Assn I (A :: Γ)} {φ : Fx}
    {v u : Tm S .pure Γ A}

/-- The frame with empty resource recovers the returned value and post. -/
theorem jumps_iff :
    Ref.EqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P ↔
      P.Entails (Q.subst v) ∧ ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val u γ :=
  Proofs.jumps_iff

/-- Relative completeness for direct jumps with arbitrary pure arguments.
This uses the port's value equality and entailment premises, no instance axioms. -/
theorem jumps_complete {sg : Ref.Specs I} {e : Ref.EffAlg I}
    (h : Ref.EqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P) :
    Ref.Der sg e (.eqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P) :=
  Proofs.jumps_complete h

end Jumps

namespace Standard

theorem jump_der_iff (e : Ref.EffAlg (Std.model N)) {Δ : Ctx Std.sig} {A : Std.sig.Ty}
    {P : Ref.Assn (Std.model N) Δ} {Q : Ref.Assn (Std.model N) (A :: Δ)}
    {φ : Fx} {v u : Tm Std.sig .pure Δ A} :
    Ref.Der (Std.specs N) e (.eqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P) ↔
      Ref.EqReg (.arr A Q φ) (.app .stoup v) (.app .stoup u) P :=
  Proofs.std_jump_der_iff e

theorem allowed_left (c : Code) (n : ℕ) (w : Heap ℕ) :
    w ∈ (allowed c).sat ((.unit, .num n), .inl .unit) :=
  Or.inl rfl

theorem leftOnly_iff (c : Code) : LeftOnly c ↔ ¬ (c.eval 0).Dom :=
  Proofs.leftOnly_iff c

theorem leftOnly_not_re : ¬ REPred LeftOnly :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq leftOnly_iff)

/-- A semantic entailment oracle is not an effective proof search. -/
theorem derivable_not_re (e : Ref.EffAlg (Std.model ℕ)) :
    ¬ REPred (fun c => Ref.Der (Std.specs ℕ) e
      (.eqReg (.arr Bit .top .none) (.app .stoup (.var .z)) (.app .stoup (.inl .unit)) (allowed c))) :=
  fun h => leftOnly_not_re (h.of_eq (fun _ => jump_der_iff e))

end Standard

/-- C1 depends on the data equations imposed on the class. Even fixing the
heap machine and its infinite value space does not force pointer injectivity. -/
theorem Pointers.not_typical : ¬ Pointers.language.Typical false :=
  Proofs.pointers_not_typical

/-- C3 on the three basic one-label flowcharts, for every precondition. -/
theorem flow_complete {sg : Ref.Specs I} {e : Ref.EffAlg I} (a b : Flow) (P : Ref.Assn I Γ)
    (h : Equivalent (realize I a.term) (realize I b.term) P) :
    ∃ d : Ref.Der sg e (.eqReg (.arr .unit .top .none) (realize I a.term) (realize I b.term) P),
      ControlEq d :=
  Proofs.flow_complete a b P h

/-- The back edge alone satisfies the unfolding equation at *every*
label. In particular immediate exit and least iteration solve it, yet
their applications differ even with no actions or data. -/
theorem unguarded_nonunique (I : Ref.Model N S W) :
    let t : Ref.RTm I [] (.prod (.arr .unit) (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
    (∀ u : Ref.RTm I [] (.arr .unit) (.lab (.arr .unit)),
      (t.ssubst (.pair .stoup u)).den .unit = u.den .unit) ∧
    ¬ Equivalent (stop (I := I) (Γ := [])) spin :=
  Proofs.unguarded_nonunique I

end Silmaril.SSA.AssertionCompleteness
