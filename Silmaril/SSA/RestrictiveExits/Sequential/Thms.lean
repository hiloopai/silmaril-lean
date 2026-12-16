module

public import Silmaril.SSA.RestrictiveExits.Sequential.Contract
import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Bridge

/-!
# Sequential S8 in Neel Krishnaswami's pinned assertion calculus

The unrefined equation is full `LEqv`, including pure uniformity.
See `docs/projects/compilers/ssa-sequential-exits.md`.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed Grades)
open _root_.SSA.BaseStructure (EffectSubst OrderLaws On Rule toDer heapSubst heap_order)
open _root_.SSA.HeapTypicality (effects)
open ConcurrentSyntax (LabOn Within)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {μ ν : Mode}

section General

variable {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} {Sg : Specs I}
  {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {B : S.Ty}
  {u v : LTm S Γ l p} {L : LTyR I Γ l} {N : Entry I Γ p}

theorem wp_equal (eq : LEqv u v) (γ : I.env Γ) (Q : Family W (I.lab l)) :
    wp Sg B (embed I u) γ Q = wp Sg B (embed I v) γ Q :=
  Proofs.wp_equal eq γ Q

theorem admits_iff (eq : LEqv u v) :
    Admits Sg B L (embed I u) N ↔ Admits Sg B L (embed I v) N :=
  ⟨Proofs.move eq, Proofs.move (.symm eq)⟩

/-- The action may still use its specification parameter. Only the additional
ghost for freshness exclusions is unit. No endpoint typing is assumed. -/
theorem lift_unit (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    (eq : LEqv u v) (h : Admits Sg .unit L (embed I u) N) :
    Der Sg E (equation E L u v N) :=
  Proofs.derive g o a (Proofs.as_on eq) (fun _ => .inl rfl) h

/-- At any ghost sort, a calculation can use every rule except action
congruence. Actions themselves can occur anywhere. -/
theorem lift_outside (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    (eq : LabOn (fun c => c ≠ .op_congr) u v) (h : Admits Sg B L (embed I u) N) :
    Der Sg E (equation E L u v N) :=
  Proofs.derive g o a eq (fun bad => (bad rfl).elim) h

/-- Given a target typing in either mode, recover the source grade in
that mode. There is no termination inference from the equation. -/
theorem regrade {r s : RTm I Γ l .reg} {P : Assn I Γ} {ε δ : E.E Γ}
    (eq : Der Sg E (.eqReg L r s P))
    (src : Der Sg E (.reg μ L r P ε)) (dst : Der Sg E (.reg ν L s P δ)) :
    Der Sg E (.reg ν L s P ε) :=
  .eqEffectReg dst eq.symmReg (by cases μ <;> first | exact src | exact src.forgetReg)

theorem relabel {s t : RTm I Γ l (.lab k)} {M M' : LTyR I Γ k}
    (eq : Der Sg E (.eqLab L s t M)) (same : M'.set .none = M.set .none)
    (src : Der Sg E (.lab μ L s M)) (dst : Der Sg E (.lab ν L t M')) :
    Der Sg E (.lab ν L t M) :=
  .eqEffectLab dst same eq.symmLab (by cases μ <;> first | exact src | exact src.forgetLab)

end General

open _root_.SSA.Std

variable {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {u v : LTm sig Γ l p}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ l} {N : Entry (model 𝔸) Γ p}
  {r s : Reg sig Γ l} {P : Assn (model 𝔸) Γ} {M : LTyR (model 𝔸) Γ k} {R : Rule → Prop}

theorem heap_grades : Grades (effects 𝔸) := Proofs.grades

/-- Extraction is independent of substitution, order and bound laws for effects. -/
theorem admits (d : Typed (specs 𝔸) E μ L u N) :
    ∃ B, Admits (specs 𝔸) B L (embed (model 𝔸) u) N :=
  Proofs.admits d

theorem unit_reg {ε : E.E Γ} (no : ¬ R .opFresh)
    (d : On (specs 𝔸) E R (.reg μ L (embed (model 𝔸) r) P ε)) :
    Admits (specs 𝔸) .unit L (embed (model 𝔸) r) P :=
  Proofs.unit_reg no d

theorem unit_lab {t : Lbl sig Γ l k} (no : ¬ R .opFresh)
    (d : On (specs 𝔸) E R (.lab μ L (embed (model 𝔸) t) M)) :
    Admits (specs 𝔸) .unit L (embed (model 𝔸) t) M :=
  Proofs.unit_lab no d

theorem unit_of_no_alloc (ok : Within (fun f => f ≠ SEOp.alloc) u)
    (d : Typed (specs 𝔸) E μ L u N) :
    Admits (specs 𝔸) .unit L (embed (model 𝔸) u) N :=
  fun γ => ((admits d).choose_spec γ).trans (Proofs.small u ok γ _)

/-- Exact characterization of partial region typability at some grade,
including programs with freshness-sensitive allocations. -/
theorem reg_iff :
    Typed (specs 𝔸) (effects 𝔸) .part L r P ↔ ∃ B, Admits (specs 𝔸) B L (embed (model 𝔸) r) P :=
  ⟨admits, fun h => ⟨_, toDer (Proofs.typed_reg (heapSubst _) (heap_order _) heap_grades h.choose_spec)⟩⟩

/-- Even at a freshness-sensitive exit, every unrefined rewrite transfers
partial region typability. This conclusion need not carry the original grade. -/
theorem transfer_reg (eq : LEqv r s) (d : Typed (specs 𝔸) E μ L r P) :
    Typed (specs 𝔸) (effects 𝔸) .part L s P :=
  reg_iff.mpr ⟨_, Proofs.move eq (admits d).choose_spec⟩

theorem transfer_lab {t t' : Lbl sig Γ l k} (eq : LEqv t t') (d : Typed (specs 𝔸) E μ L t M) :
    Typed (specs 𝔸) (effects 𝔸) .part L t' (M.set .none) :=
  toDer (Proofs.typed_lab (heapSubst _) (heap_order _) heap_grades (Proofs.move eq (admits d).choose_spec))

theorem heap_unit (eq : LEqv u v) (h : Admits (specs 𝔸) .unit L (embed (model 𝔸) u) N) :
    Der (specs 𝔸) (effects 𝔸) (equation (effects 𝔸) L u v N) :=
  lift_unit (heapSubst _) (heap_order _) heap_grades eq h

theorem heap_outside (eq : LabOn (fun c => c ≠ .op_congr) u v) (d : Typed (specs 𝔸) E μ L u N) :
    Der (specs 𝔸) (effects 𝔸) (equation (effects 𝔸) L u v N) :=
  lift_outside (heapSubst _) (heap_order _) heap_grades eq (admits d).choose_spec

theorem heap_no_alloc (eq : LEqv u v) (ok : Within (fun f => f ≠ SEOp.alloc) u)
    (d : Typed (specs 𝔸) E μ L u N) :
    Der (specs 𝔸) (effects 𝔸) (equation (effects 𝔸) L u v N) :=
  heap_unit eq (unit_of_no_alloc ok d)

/-- A unit test on either side suffices. The target keeps its own mode,
even when both derivations are total and their grades differ. -/
theorem rewrite_reg {ε δ : Fx} (eq : LEqv r s)
    (src : Der (specs 𝔸) (effects 𝔸) (.reg μ L (embed (model 𝔸) r) P ε))
    (dst : Der (specs 𝔸) (effects 𝔸) (.reg ν L (embed (model 𝔸) s) P δ))
    (h : Admits (specs 𝔸) .unit L (embed (model 𝔸) r) P ∨
      Admits (specs 𝔸) .unit L (embed (model 𝔸) s) P) :
    Der (specs 𝔸) (effects 𝔸) (.eqReg L (embed (model 𝔸) r) (embed (model 𝔸) s) P) ∧
    Der (specs 𝔸) (effects 𝔸) (.reg ν L (embed (model 𝔸) s) P ε) := by
  have e := heap_unit eq (h.elim id (admits_iff eq).mpr)
  exact ⟨e, regrade e src dst⟩

/-- All-partial S8 is equivalent to a single syntactic β-law under allocation. -/
theorem partial_iff_fresh_beta (g : EffectSubst E) (o : OrderLaws E) (a : Grades E) :
    Lifts (specs 𝔸) E .part .part ↔ FreshBeta (specs 𝔸) E :=
  Proofs.sharp g o a

theorem heap_iff_fresh_beta :
    Lifts (specs 𝔸) (effects 𝔸) .part .part ↔ FreshBeta (specs 𝔸) (effects 𝔸) :=
  partial_iff_fresh_beta (heapSubst _) (heap_order _) heap_grades

/-- Forgetting totality is sufficient for equations, which have no mode. -/
theorem all_modes (h : Lifts (specs 𝔸) E .part .part) : Lifts (specs 𝔸) E μ ν :=
  fun eq d d' => h eq (Proofs.as_partial d) (Proofs.as_partial d')

end Silmaril.SSA.RestrictiveExits.Sequential
