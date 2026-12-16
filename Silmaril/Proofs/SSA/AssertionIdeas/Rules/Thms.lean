module

public import Silmaril.SSA.AssertionIdeas.Direct.Thms

/-! # Krishnaswami's §4.2 on the full intrinsically typed source syntax -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset _root_.SSA
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {Γ Δ : Ctx S}
  {L M N : S.LTy} {A : S.Ty} {K : S.CTy}
  {t s : LTm S Γ L K} {U : C.Refine Γ K} {Q : C.Refine Γ (.lab L)}

/-- Krishnaswami's simple equations on the original precondition.
Checking either side's typing suffices. -/
theorem Relative.simple (eq : LEqv t s) (typed : ∀ γ x, U γ x ⊆ raw (C.run t γ x) (Q γ)) :
    Relative C t s U Q := by
  intro γ x
  refine Equation.of_left (typed γ x) fun h _ => ?_
  simp only [Spec.run, Spec.eval_eq eq]

/-- Covers false, disjunction and ghost elimination at a fixed erasure. -/
theorem Relative.iUnion {ι : Type*} (U : ι → C.Refine Γ K) :
    Relative C t s (fun γ x => ⋃ i, U i γ x) Q ↔ ∀ i, Relative C t s (U i) Q := by
  exact ⟨fun h i γ x => (Equation.iUnion _).mp (h γ x) i,
    fun h γ x => (Equation.iUnion _).mpr fun i => h i γ x⟩

/-- Distinct substitutions need agree only at reachable inputs. -/
theorem Relative.subst (eq : Relative C t s U Q) (σ τ : Subst Γ Δ) {P : C.Refine Δ K}
    (sub : ∀ δ x, P δ x ⊆ U (C.interp.subst σ δ) x)
    (same : ∀ δ x, (P δ x).Nonempty → C.interp.subst σ δ = C.interp.subst τ δ) :
    Relative C (t.subst σ) (s.subst τ) P (fun δ => Q (C.interp.subst σ δ)) := by
  intro δ x
  simp only [Spec.run, Spec.eval_subst]
  have e := (eq (C.interp.subst σ δ) x).mono (sub δ x) le_rfl
  refine Equation.of_left e.left fun h m => ?_
  rw [← same δ x ⟨h, m⟩]
  exact e.agrees m

/-- Apply pure control, projection, abstraction or value binding on
either side at the given immutable input. -/
theorem step_congr {p p' q q' : C.Point L} (l : Spec.Step p p') (r : Spec.Step q q')
    {P : Set H} {R : Post H (C.Exit L)} :
    Equation P p.eval.1 q.eval.1 R ↔ Equation P p'.eval.1 q'.eval.1 R := by
  rw [Spec.step_eval l, Spec.step_eval r]

theorem Relative.record (t s : Lbl S Γ L (.prod M N)) {P : C.Refine Γ (.lab (.prod M N))} :
    Relative C t s P Q ↔
      Relative C (.fst t) (.fst s) (fun γ x => P γ (.inl x)) Q ∧
      Relative C (.snd t) (.snd s) (fun γ x => P γ (.inr x)) Q := by
  refine ⟨fun e => ⟨fun γ x => e γ (.inl x), fun γ x => e γ (.inr x)⟩, ?_⟩
  rintro ⟨l, r⟩ γ (x | x)
  · exact l γ x
  · exact r γ x

theorem Relative.abstraction (r s : Reg S (A :: Γ) L) {P : C.Refine Γ (.lab (.arr A))} :
    Relative C (.lam r) (.lam s) P Q ↔
      Relative C r s (fun γ _ => P γ.1 γ.2) (fun γ => Q γ.1) := by
  exact ⟨fun e γ _ => e γ.1 γ.2, fun e γ x => e (γ, x) .unit⟩

theorem Relative.arrow (t s : Lbl S Γ L (.arr A)) {P : C.Refine Γ (.lab (.arr A))} :
    Relative C t s P Q ↔
      Relative C (.app t.wk (.var .z)) (.app s.wk (.var .z))
        (fun γ _ => P γ.1 γ.2) (fun γ => Q γ.1) := by
  rw [← Relative.abstraction]
  simp only [Relative, Spec.run, Spec.eval_eq (LEqv.arr_eta t), Spec.eval_eq (LEqv.arr_eta s)]

/-- Specialize a continuation on the postcondition of an instruction.
For a local instruction its framed contract is one possible premise. -/
theorem Relative.op (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    {r s : Reg S (S.etrg f :: Γ) L} {P : C.Refine Γ .reg} {R : C.Refine (S.etrg f :: Γ) .reg}
    (ok : ∀ γ, P γ .unit ⊆ raw (C.impl.eop f (C.interp.interpP v γ)) (fun y => R (γ, y) .unit))
    (next : Relative C r s R (fun γ => Q γ.1)) :
    Relative C (.op f v r) (.op f v s) P Q := by
  intro γ _
  exact (Equation.of_left (ok γ) (fun _ _ => rfl)).seq (k := fun y => C.run r (γ, y) .unit)
    (l := fun y => C.run s (γ, y) .unit) (R := Q γ) fun y => next (γ, y) .unit

theorem Relative.slet {r r' : LTm S Γ M K} {k k' : Lbl S Γ L M} {R : C.Refine Γ (.lab M)}
    (call : Relative C r r' U R) (block : Relative C k k' R Q) :
    Relative C (.slet k r) (.slet k' r') U Q := by
  intro γ x
  simp only [Spec.run, Spec.eval_slet]
  exact (call γ x).seq (block γ)

theorem Relative.ssubst {r r' : LTm S Γ M K} {k k' : Lbl S Γ L M} {R : C.Refine Γ (.lab M)}
    (call : Relative C r r' U R) (block : Relative C k k' R Q) :
    Relative C (r.ssubst k) (r'.ssubst k') U Q := by
  intro γ x
  simp only [Spec.run, Spec.eval_ssubst]
  exact (call γ x).seq (block γ)

theorem Relative.fix {b b' : Lbl S Γ (.prod M N) N} {k k' : Lbl S Γ L M}
    {I : C.Refine Γ (.lab N)} {R : C.Refine Γ (.lab M)}
    (body : Relative C b b' I (fun γ => Sum.elim (R γ) (I γ)))
    (exit : Relative C k k' R Q) : Relative C (.fix k b) (.fix k' b') I Q := by
  intro γ x
  simp only [Spec.run, Spec.eval_fix]
  exact fix_inv (body γ) (exit γ) x

end Silmaril.Proofs.SSA.AssertionIdeas
