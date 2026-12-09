module

public import Silmaril.Machine.BPF.Verifier.Defs
import Silmaril.Proofs.Machine.BPF.Verifier.Safety
import Silmaril.Proofs.Machine.BPF.Verifier.Fragment

public section

namespace Silmaril.Machine.BPF.Verifier

universe u v w
variable {P : Type u} {Q : Type v} {V : Type w}

open Lean.Order
open scoped Std.Internal.Order

/-- Use the pointwise complete lattice of propositions ordered by implication. -/
example : CompleteLattice (Pred P) := inferInstance

theorem included_iff (a b : Pred P) : Included a b ↔ a ⊑ b := Iff.rfl

theorem union_le_iff (family : Pred (Pred P)) (b : Pred P) :
    Included (union family) b ↔ ∀ a, family a → Included a b :=
  ⟨fun h a ha p hp => h p ⟨a, ha, hp⟩,
   fun h p ⟨a, ha, hp⟩ => h a ha p hp⟩

theorem le_intersection_iff (a : Pred P) (family : Pred (Pred P)) :
    Included a (intersection family) ↔ ∀ b, family b → Included a b :=
  ⟨fun h b hb p hp => h p hp b hb, fun h p hp b hb => h b hb p hp⟩

theorem union_eq_sup (family : Pred (Pred P)) : union family = CompleteLattice.sup family :=
  is_sup_unique (union_le_iff family) (CompleteLattice.sup_spec family)

theorem intersection_eq_inf (family : Pred (Pred P)) : intersection family = inf family :=
  PartialOrder.rel_antisymm (le_inf (fun b hb _ hp => hp b hb))
    ((le_intersection_iff _ family).mpr (fun _ h => inf_le h))

theorem exact_iff (check : Checker P) (spec : Pred P) :
    Sound check spec ∧ Complete check spec ↔ accepts check = spec :=
  ⟨fun h => funext fun p => propext ⟨h.1 p, h.2 p⟩,
   fun h => h ▸ ⟨fun _ hp => hp, fun _ hp => hp⟩⟩

theorem below_refl (run : V → Checker P) (v : V) : Below run v v := fun _ h => h

theorem below_trans {run : V → Checker P} {a b c : V}
    (ab : Below run a b) (bc : Below run b c) : Below run a c :=
  fun p h => bc p (ab p h)

theorem below_both_iff (run : V → Checker P) (v w : V) :
    Below run v w ∧ Below run w v ↔ accepts (run v) = accepts (run w) :=
  exact_iff (run v) (accepts (run w))

theorem consensus_accepts (cs : List (Checker P)) (p : P) :
    accepts (consensus cs) p ↔ ∀ c ∈ cs, accepts c p := List.all_eq_true

theorem alternatives_accepts (cs : List (Checker P)) (p : P) :
    accepts (alternatives cs) p ↔ ∃ c ∈ cs, accepts c p := List.any_eq_true

variable {cs : List (Checker P)} {c : Checker P} {spec : Pred P}

theorem consensus_sound (hc : c ∈ cs) (h : Sound c spec) : Sound (consensus cs) spec :=
  fun p hp => h p ((consensus_accepts cs p).mp hp c hc)

theorem consensus_complete_iff :
    Complete (consensus cs) spec ↔ ∀ c ∈ cs, Complete c spec :=
  ⟨fun h c hc p hp => (consensus_accepts cs p).mp (h p hp) c hc,
   fun h p hp => (consensus_accepts cs p).mpr fun c hc => h c hc p hp⟩

theorem alternatives_sound_iff :
    Sound (alternatives cs) spec ↔ ∀ c ∈ cs, Sound c spec :=
  ⟨fun h c hc p hp => h p ((alternatives_accepts cs p).mpr ⟨c, hc, hp⟩),
   fun h p hp => let ⟨c, hc, yes⟩ := (alternatives_accepts cs p).mp hp; h c hc p yes⟩

theorem alternatives_complete (hc : c ∈ cs) (h : Complete c spec) :
    Complete (alternatives cs) spec :=
  fun p hp => (alternatives_accepts cs p).mpr ⟨c, hc, h p hp⟩

theorem translated_accepts (decode : P → Option Q) (check : Checker Q) (p : P) :
    accepts (translated decode check) p ↔ ∃ q, decode p = some q ∧ accepts check q := by
  cases h : decode p <;> simp [accepts, translated, h]

theorem translated_sound {decode : P → Option Q} {check : Checker Q} {target : Pred Q}
    (h : Sound check target) (back : ∀ p q, decode p = some q → target q → spec p) :
    Sound (translated decode check) spec := by
  intro p hp
  obtain ⟨q, hq, yes⟩ := (translated_accepts decode check p).mp hp
  exact back p q hq (h q yes)

theorem translated_complete {decode : P → Option Q} {check : Checker Q} {target : Pred Q}
    (h : Complete check target) (forward : ∀ p, spec p → ∃ q, decode p = some q ∧ target q) :
    Complete (translated decode check) spec := by
  intro p hp
  obtain ⟨q, hq, valid⟩ := forward p hp
  exact (translated_accepts decode check p).mpr ⟨q, hq, h q valid⟩

/-- Safety at every finite depth for every initial state and every choice of transitions. -/
theorem checkCert_sound {S : Type u} {A : Type v} [DecidableEq A] {sys : System S}
    {covers : A → S → Prop} {entry : A} {transfer : Transfer A} {cert : List A}
    (model : Models sys covers entry transfer) (accepted : checkCert entry transfer cert = true) :
    Safe sys := Proofs.Machine.BPF.Verifier.checkCert_sound model accepted

theorem verify_sound {S : Type u} {A : Type v} [DecidableEq A] {sys : System S}
    {covers : A → S → Prop} {entry : A} {transfer : Transfer A} {fuel : Nat}
    (model : Models sys covers entry transfer) (accepted : verify entry transfer fuel = true) :
    Safe sys := checkCert_sound model accepted

/-- A strict rank on every abstract edge also rules out infinite concrete executions. -/
theorem ranked_sound {S : Type u} {A : Type v} [DecidableEq A] {sys : System S}
    {covers : A → S → Prop} {entry : A} {transfer : Transfer A} {cert : List A}
    (model : Models sys covers entry transfer) {rank : A → Nat}
    (accepted : checkCert entry (ranked rank transfer) cert = true) :
    Safe sys ∧ Terminates sys := Proofs.Machine.BPF.Verifier.ranked_sound model accepted

namespace Fragment

theorem models (p : Program) : Models (system p) Covers entry (transfer p) :=
  Proofs.Machine.BPF.Verifier.Fragment.models p

theorem certificate_sound {p : Program} {cert : List Shape}
    (accepted : checkCert entry (transfer p) cert = true) : Safe (system p) :=
  checkCert_sound (models p) accepted

/-- For every input word, execution at each reachable state continues or halts without fault. -/
theorem check_sound (fuel : Nat) : Sound (check fuel) (fun p => Safe (system p)) :=
  fun p h => verify_sound (models p) h

theorem checkRanked_sound (fuel : Nat) (rank : Shape → Nat) :
    Sound (checkRanked fuel rank) (fun p => Safe (system p) ∧ Terminates (system p)) :=
  fun p h => ranked_sound (models p) h

end Fragment
end Silmaril.Machine.BPF.Verifier
