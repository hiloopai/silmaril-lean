module

public import Silmaril.SSA.NativeEquations.Regions.Defs
public import Silmaril.SSA.LexEquations.Region.Thms
import Silmaril.Proofs.SSA.NativeEquations.Lexical
import Silmaril.Proofs.SSA.NativeEquations.SelfLoop
import Silmaril.Proofs.SSA.NativeEquations.RegionWords

/-! # Native and inherited equations on the same cyclic unit regions -/

public section

namespace SSA.NativeEquations

/-- For any initializer and any chosen outward exit, lexical self-transfer
represents the λ_iter computation that repeats the state forever. -/
theorem selfLoop_eqv {S : Sig} {Γ L : Ctx S} {A B : S.Ty} (a : Tm S .imp Γ A) (x : Var L B) :
    Rgn.Eqv (selfLoop a) (send x (.iter a (.inr (.var .z)))) :=
  Proofs.selfLoop_eqv a x

namespace Words

open Silmaril.Isotope.LambdaSSA

attribute [local instance] types

variable {P E : Type} {fs gs : List (P ⊕ E)} {s t : Bool}

/-- The lexical spelling eliminates the expression-level loop. -/
theorem lexical_send (fs : List (P ⊕ E)) (s : Bool) :
    Rgn.Eqv (lexical fs s) (send .z (source fs s)) := by
  cases s
  · exact .refl _
  · exact selfLoop_eqv _ _

theorem lexical_iff :
    Rgn.Eqv (lexical fs s) (lexical gs t) ↔ visible fs = visible gs ∧ s = t :=
  ⟨fun h => (inherited_iff .z).mp ((lexical_send fs s).symm.trans (h.trans (lexical_send gs t))),
   fun h => (lexical_send fs s).trans (((inherited_iff .z).mpr h).trans (lexical_send gs t).symm)⟩

/-- The converse of (E3) for these iteration-free expressions and possibly
cyclic regions. The independent derivation uses only the paper rules. -/
theorem lexical_reflection :
    Rgn.Eqv (lexical fs s) (lexical gs t) ↔
      LexEquations.RegionEq (lexical fs s) (lexical gs t) :=
  ⟨fun h => Proofs.lexical_sufficient (lexical_iff.mp h), LexEquations.RegionEq.sound⟩

theorem region_typed (fs : List (P ⊕ E)) (s : Bool) : Region.HasType [] (region fs s) [U] :=
  Proofs.region_typed fs s

/-- Complete validity quantifies over interpretations of *all* opcodes as
computations. It detects the literal word, including the left summand. -/
theorem complete_iff :
    Complete.Eqv [] (region fs s) (region gs t) [U] ↔ fs = gs ∧ s = t :=
  ⟨Proofs.complete_necessary, fun ⟨h, k⟩ =>
    h ▸ k ▸ Complete.eqv_of_paper (.refl (region_typed fs s))⟩

theorem paper_iff :
    Region.Paper.Eqv [] (region fs s) (region gs t) [U] ↔ fs = gs ∧ s = t :=
  ⟨fun h => complete_iff.mp (Complete.eqv_of_paper h),
   fun ⟨h, k⟩ => h ▸ k ▸ .refl (region_typed fs s)⟩

/-- Removing the pure unit calls before emission gives a two-way comparison
without changing the opcode carrier. -/
theorem lexical_iff_complete_visible :
    Rgn.Eqv (lexical fs s) (lexical gs t) ↔
      Complete.Eqv [] (region (visible fs) s) (region (visible gs) t) [U] :=
  lexical_iff.trans complete_iff.symm

theorem lexical_iff_paper_visible :
    Rgn.Eqv (lexical fs s) (lexical gs t) ↔
      Region.Paper.Eqv [] (region (visible fs) s) (region (visible gs) t) [U] :=
  lexical_iff.trans paper_iff.symm

/-- No preprocessing is necessary when the signature declares no pure instructions. -/
theorem visible_all [IsEmpty P] (fs : List (P ⊕ E)) : visible fs = fs := by
  apply List.filter_eq_self.mpr
  rintro (p | e) _
  · exact isEmptyElim p
  · rfl

theorem lexical_iff_complete [IsEmpty P] :
    Rgn.Eqv (lexical fs s) (lexical gs t) ↔ Complete.Eqv [] (region fs s) (region gs t) [U] := by
  rw [lexical_iff, complete_iff, visible_all, visible_all]

theorem lexical_iff_paper [IsEmpty P] :
    Rgn.Eqv (lexical fs s) (lexical gs t) ↔ Region.Paper.Eqv [] (region fs s) (region gs t) [U] := by
  rw [lexical_iff, paper_iff, visible_all, visible_all]

/-- One pure opcode suffices to separate the literal native translation,
for both the returning and divergent tail. -/
theorem pure_separation (p : P) (s : Bool) :
    Rgn.Eqv (lexical [(Sum.inl p : P ⊕ E)] s) (lexical [] s) ∧
    ¬ Complete.Eqv [] (region [(Sum.inl p : P ⊕ E)] s) (region [] s) [U] :=
  ⟨lexical_iff.mpr ⟨rfl, rfl⟩, fun h => List.cons_ne_nil _ _ (complete_iff.mp h).1⟩

/-- The all-effectful restriction on unprocessed emission is necessary and
sufficient for agreement on every word of the given signature. -/
theorem raw_agreement_iff :
    (∀ (fs gs : List (P ⊕ E)) (s t : Bool),
      Rgn.Eqv (lexical fs s) (lexical gs t) ↔ Complete.Eqv [] (region fs s) (region gs t) [U]) ↔
    IsEmpty P :=
  ⟨fun h => ⟨fun p => (pure_separation (E := E) p false).2
    ((h _ _ _ _).mp (pure_separation p false).1)⟩,
   fun h _ _ _ _ => @lexical_iff_complete P E _ _ _ _ h⟩

end Words
end SSA.NativeEquations
