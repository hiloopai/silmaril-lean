module

public import Silmaril.Logic.Lem.ToHOL.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Compiler

/-! # Lem to the induced family of standard HOL sequent rooms -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {F G : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n} {l : Layout n}

/-- Validate a custom allocator using syntax alone. -/
theorem represents_emit (b : Binding F l) (slot : Nat → Ref F n → Nat) (k start : Nat)
    (t : Term F Γ a) (hc : ∀ a ∈ domains t, Covers l.types a)
    (hr : ∀ i r, (refs t)[i]? = some r → b.refs[slot (start + i) r]? = some r) :
    Represents b k t (emit l.types slot k start t) :=
  Proofs.represents_emit b slot k start t hc hr

/-- In a common table with decidable instance equality, use the first matching slot. -/
theorem represents_shared [DecidableEq (Ref F n)] (b : Binding F l) (t : Term F Γ a)
    (hc : ∀ a ∈ domains t, Covers l.types a) (hr : refs t ⊆ b.refs) :
    Represents b 0 t (emit l.types (fun _ r => b.refs.idxOf r) 0 0 t) :=
  represents_emit b _ _ _ t hc (fun _ _ hi => List.getElem?_idxOf (hr (List.mem_of_getElem? hi)))

theorem represents_term (t : Term F Γ a) : Represents (binding t) 0 t (term t) :=
  represents_emit _ _ _ _ t (fun _ h => makeLayout_covers (List.mem_append_right _ h))
    (fun i _ hi => by simpa only [binding, Nat.zero_add] using hi)

def checked (t : Term F Γ a) : HOLLight.Checked (layout t).sig [] (ty (layout t).types a) :=
  Represents.checked (Δ := []) (represents_term t) (fits t)

/-- Read the automatically compiled syntax in the existing shallow embedding. -/
theorem checked_denote {tm : TypeModel} (t : Term F Γ a) (M : Model F)
    (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (ν : HOLLight.FreeEnv ((binding t).model M δ) ρ) :
    (checked t).denote ((binding t).model M δ) ρ ν .empty =
      encode tm δ ρ ((represents_term t).covers (fits t).covers)
        (t.eval M δ (pull (binding t) M δ ρ (fits t) ν .empty)) :=
  Represents.denote (Δ := []) M δ ρ (represents_term t) (fits t) ν .empty

def sequent (p : Sentence F) : Institution.Metatheory.HOL.Seq (layout p.body).sign :=
  (represents_term p.body).sequent (fits p.body)

def sentence (p : Sentence F) : family.Assertion F :=
  family.atBinding (binding p.body) (sequent p)

theorem sentence_map (f : Hom F G) (p : Sentence F) :
    sentence (p.map f) = family.map f (sentence p) :=
  Proofs.assertion_ext (Proofs.layout_map f p.body) (Proofs.refs_map f p.body)
    rfl (Proofs.term_map f p.body)

theorem sat_iff (M : Interpretation F) (p : Sentence F) :
    family.holds M (sentence p) ↔ p.holds M :=
  forall_congr' fun δ => (represents_term p.body).sat_iff (fits p.body) M.terms δ

/-- The actual target institution includes arbitrary HOL sequents at each
binding. Its models are coherent families indexed by source interpretations. -/
def lower : Silmaril.Inst.Comorphism Core.institution institution :=
  family.lower sentence sentence_map sat_iff

theorem lower_modelExpansive : lower.ModelExpansive :=
  family.lower_modelExpansive sentence sentence_map sat_iff

/-- Consequence between arbitrary sets of assertions, even with unrelated
contexts, layouts and parameter counts. Both sides share a model across premises. -/
theorem entails_iff (ps : Set (Sentence F)) (q : Sentence F) :
    (Core.plain.room F).Entails ps q ↔ (family.plain.room F).Entails (sentence '' ps) (sentence q) :=
  Silmaril.Inst.Comorphism.entails_iff lower lower_modelExpansive F ps q

/-- A sorted certificate gives semantic consequence in the induced rooms.
The source hypotheses are universally closed. -/
theorem entails_of_proves {ps : List (Term F Γ .bool)} {q : Term F Γ .bool}
    (proof : HOL.Proves (Core.ToHOL.ctx F Γ) (ps.map fun p => Core.ToHOL.term p.erase)
      (Core.ToHOL.term q.erase)) :
    (family.plain.room F).Entails (sentence '' {p | p ∈ ps.map Term.close}) (sentence q.close) :=
  (entails_iff _ _).mp (Core.ToHOL.entails_of_proves proof)

end Silmaril.Logic.Lem.ToHOL
