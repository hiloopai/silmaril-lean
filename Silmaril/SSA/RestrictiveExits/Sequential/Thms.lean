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
  Proofs.derive g o a (Proofs.as_on eq) (fun _ => rfl) h

/-- At any ghost sort, a calculation can use every rule except action
congruence. Actions themselves can occur anywhere. -/
theorem lift_outside (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    (eq : LabOn (fun c => c ≠ .op_congr) u v) (h : Admits Sg B L (embed I u) N) :
    Der Sg E (equation E L u v N) :=
  Proofs.derive g o a eq (fun bad => (bad rfl).elim) h

/-- A second backwards calculation can use different exits and no additional
freshness exclusions. The final equation keeps the original exits. -/
theorem lift_auxiliary (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    {K : LTyR I Γ l} (eq : LEqv u v) (h : Admits Sg B L (embed I u) N)
    (aux : Admits Sg .unit K (embed I u) N) :
    Der Sg E (equation E L u v N) :=
  Proofs.tighten g o a eq h aux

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
partial region typability across effect algebras. -/
theorem transfer_reg (eq : LEqv r s) (d : Typed (specs 𝔸) E μ L r P) :
    Typed (specs 𝔸) (effects 𝔸) .part L s P :=
  reg_iff.mpr ⟨_, Proofs.move eq (admits d).choose_spec⟩

theorem transfer_lab {t t' : Lbl sig Γ l k} (eq : LEqv t t') (d : Typed (specs 𝔸) E μ L t M) :
    Typed (specs 𝔸) (effects 𝔸) .part L t' (M.set .none) :=
  toDer (Proofs.typed_lab (heapSubst _) (heap_order _) heap_grades (Proofs.move eq (admits d).choose_spec))

/-- A backwards inclusion at any single ghost sort suffices without either typing. -/
theorem equation_of_admits {B : sig.Ty} (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    (eq : LEqv u v) (h : Admits (specs 𝔸) B L (embed (model 𝔸) u) N) :
    Der (specs 𝔸) E (equation E L u v N) :=
  Proofs.standard g o a eq h

/-- Full sequential S8 on the pinned standard specifications, at arbitrary
exit assertions. Only the output effect algebra needs the three laws. -/
theorem lift_standard {D : EffAlg (model 𝔸)} (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    (eq : LEqv u v) (d : Typed (specs 𝔸) D μ L u N) :
    Der (specs 𝔸) E (equation E L u v N) :=
  equation_of_admits g o a eq (admits d).choose_spec

/-- No second typing, assumption on exit promises, or restriction on allocation. -/
theorem lift_heap (eq : LEqv u v) (d : Typed (specs 𝔸) E μ L u N) :
    Der (specs 𝔸) (effects 𝔸) (equation (effects 𝔸) L u v N) :=
  lift_standard (heapSubst _) (heap_order _) heap_grades eq d

/-- Includes two partial typings, two total typings and both mixed cases. -/
theorem heap_two_sided : Lifts (specs 𝔸) (effects 𝔸) μ ν :=
  fun eq d _ => lift_heap eq d

/-- Keep the target's independently established mode and the source grade. -/
theorem rewrite_reg {ε δ : Fx} (eq : LEqv r s)
    (src : Der (specs 𝔸) (effects 𝔸) (.reg μ L (embed (model 𝔸) r) P ε))
    (dst : Der (specs 𝔸) (effects 𝔸) (.reg ν L (embed (model 𝔸) s) P δ)) :
    Der (specs 𝔸) (effects 𝔸) (.eqReg L (embed (model 𝔸) r) (embed (model 𝔸) s) P) ∧
    Der (specs 𝔸) (effects 𝔸) (.reg ν L (embed (model 𝔸) s) P ε) := by
  have e := lift_heap eq (show Typed (specs 𝔸) (effects 𝔸) μ L r P from ⟨_, src⟩)
  exact ⟨e, regrade e src dst⟩

/-- A partial target at the original region grade needs no second typing. -/
theorem rewrite_partial {ε : Fx} (eq : LEqv r s)
    (src : Der (specs 𝔸) (effects 𝔸) (.reg μ L (embed (model 𝔸) r) P ε)) :
    Der (specs 𝔸) (effects 𝔸) (.reg .part L (embed (model 𝔸) s) P ε) := by
  have t := transfer_reg eq (show Typed (specs 𝔸) (effects 𝔸) μ L r P from ⟨_, src⟩)
  exact (rewrite_reg eq src t.choose_spec).2

/-- Restore every input label promise on a partial target. -/
theorem rewrite_lab {t t' : Lbl sig Γ l k} (eq : LEqv t t')
    (src : Typed (specs 𝔸) (effects 𝔸) μ L t M) :
    Typed (specs 𝔸) (effects 𝔸) .part L t' M :=
  relabel (lift_heap eq src) (LTyR.set_set _ _ _) src (transfer_lab eq src)

/-- Inline the result block after any instruction, including allocation.
The body may use both the result and the ambient values. -/
theorem inline_after {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) (t : Reg sig (sig.etrg f :: Γ) l)
    (d : Typed (specs 𝔸) (effects 𝔸) μ L (.op f v (call t)) P) :
    Der (specs 𝔸) (effects 𝔸) (.eqReg L (embed (model 𝔸) (.op f v (call t)))
      (embed (model 𝔸) (.op f v t)) P) :=
  lift_heap (Proofs.op_beta v t) d

end Silmaril.SSA.RestrictiveExits.Sequential
