module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LetCaseModels.Thms

/-! # Proofs: syntactic naturality of the packed LetCase sentence -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory
open Silmaril.Logic.Metatheory.TheoryModel
open LambdaSSA.Acyclic (Code FiniteExit Operand)
open LetCase.LocallyNameless (Derivation Tm)

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Functors out of a discrete category are determined by their objects. -/
theorem packed_discrete_functor_ext {M D : Type*} [Category* M] [IsDiscrete M]
    [Category* D] {F G : M ⥤ D} (h : ∀ K, F.obj K = G.obj K) : F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun K => eqToIso (h K)) ?_) h (fun _ => rfl)
  intro K L f
  obtain rfl := obj_ext_of_isDiscrete f
  have hf : f = 𝟙 K := Subsingleton.elim _ _
  subst f
  simp

/-- **Operation-symbol cast agreement**: the target syntax operation at the
relabelled instruction, cast to the source result type, builds the
relabelled application with `caseCast` at its source and target. -/
theorem syntaxOp_castOp_op {n : Nat} {β : BoundCtx τ n} {A S : τ}
    (q : Q.Instr) (hA : instrTrg q = A) (hS : instrSrc q = S)
    (args : (j : Fin ((LetCase.LocallyNameless.Models.signature Q.Instr Γ₀).arity
        (castOp (LetCase.LocallyNameless.Models.signature Q.Instr Γ₀)
          (congrArg (fun A => (⟨n, β, A⟩ : Theory.TypingIndex τ)) hA)
          (LetCase.LocallyNameless.Models.Operation.op (β := β) q)))) →
      LetCase.LocallyNameless.Models.Carrier Q.Instr Γ₀ ((LetCase.LocallyNameless.Models.signature Q.Instr Γ₀).argSort
        (castOp (LetCase.LocallyNameless.Models.signature Q.Instr Γ₀)
          (congrArg (fun A => (⟨n, β, A⟩ : Theory.TypingIndex τ)) hA)
          (LetCase.LocallyNameless.Models.Operation.op (β := β) q)) j))
    (x : LetCase.LocallyNameless.Models.Carrier Q.Instr Γ₀ ⟨n, β, S⟩) (hx : ∀ j, HEq (args j) x) :
    LetCase.LocallyNameless.Models.syntaxOp (castOp (LetCase.LocallyNameless.Models.signature Q.Instr Γ₀)
        (congrArg (fun A => (⟨n, β, A⟩ : Theory.TypingIndex τ)) hA)
        (LetCase.LocallyNameless.Models.Operation.op (β := β) q)) args =
      ⟨Tm.op q x.1, caseCast hA (.op (caseCast hS.symm x.2))⟩ := by
  subst hA
  subst hS
  have h : args = fun _ => x := funext fun j => eq_of_heq (hx j)
  subst h
  rfl

/-- **The LetCase syntax translation is `caseRelabel`**: folding a derivation
into the relabelled target syntax gives the relabelled term and derivation
(binders are relabelled structurally; only applications carry casts). -/
theorem denote_reduct_relabel (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n}
    {t : Tm Empty P.Instr n} {A : τ} (d : Derivation P.Instr Γ₀ β t A) :
    (LetCase.LocallyNameless.Models.denote (Algebra.reductObj (LetCase.sigHom Γ₀ g)
        (LetCase.LocallyNameless.Models.syntaxAlgebra Q.Instr Γ₀)) d :
      LetCase.LocallyNameless.Models.Carrier Q.Instr Γ₀ ⟨n, β, A⟩) =
      ⟨Tm.mapInstr g.instr t, caseRelabel g d⟩ := by
  induction d with
  | fv h => exact nomatch ‹Empty›
  | bv => rfl
  | unit => rfl
  | @op n β f a ha ih =>
    refine (syntaxOp_castOp_op (g.instr f) (g.target f) (g.source f) _ _
      (fun _ => eqRec_heq _ _)).trans ?_
    rw [ih]
    rfl
  | let₁ ha hb iha ihb => rw [LetCase.LocallyNameless.Models.denote, iha, ihb]; rfl
  | pair ha hb iha ihb => rw [LetCase.LocallyNameless.Models.denote, iha, ihb]; rfl
  | let₂ ha hb iha ihb => rw [LetCase.LocallyNameless.Models.denote, iha, ihb]; rfl
  | inl ha ih => rw [LetCase.LocallyNameless.Models.denote, ih]; rfl
  | inr hb ih => rw [LetCase.LocallyNameless.Models.denote, ih]; rfl
  | case he hl hr ihe ihl ihr => rw [LetCase.LocallyNameless.Models.denote, ihe, ihl, ihr]; rfl
  | abort ha ih => rw [LetCase.LocallyNameless.Models.denote, ih]; rfl
/-- The institution's syntax translation along `casePres.map g` is `relabelOperand g`. -/
theorem translate_relabel (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ}
    (x : LetCase.LocallyNameless.Models.Carrier P.Instr Γ₀ ⟨n, β, A⟩) :
    ((Refinement.PSig.translate (casePres.map g)).map (i := ⟨n, β, A⟩) x : Operand Q.Instr β A) =
      relabelOperand g x := by
  have h := LetCase.LocallyNameless.Models.syntaxIsInitial_to (Φ := P.Instr) (Γ := Γ₀)
    (Algebra.reductObj (LetCase.sigHom Γ₀ g) (LetCase.LocallyNameless.Models.syntaxAlgebra Q.Instr Γ₀))
  exact (congrArg (fun F => F.map (i := ⟨n, β, A⟩) x) h).trans (denote_reduct_relabel g x.2)

/-- Tagging commutes with relabelling, exactly. -/
theorem tag_relabelOperand (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} :
    ∀ (L : LambdaSSA.LCtx τ) (i : Nat) {A : τ} (hi : LambdaSSA.At L i A) (a : Operand P.Instr β A),
      FiniteExit.tag (Φ := Q.Instr) L i hi (relabelOperand g a) =
        relabelOperand g (FiniteExit.tag (Φ := P.Instr) L i hi a)
  | [], _, _, hi, _ => nomatch hi
  | B :: L, 0, A, hi, a => by
    have h : B = A := Option.some.inj hi
    subst h
    rfl
  | B :: L, i + 1, A, hi, a => by
    have ih := tag_relabelOperand g L i hi a
    simp only [FiniteExit.tag]
    rw [ih]
    rfl

/-- **Pack-encode naturality**: packing commutes with relabelling, exactly. -/
theorem encode_relabelExit (g : P ⟶ Q) {L : LambdaSSA.LCtx τ} {n : Nat} {β : BoundCtx τ n}
    (c : FiniteExit P.Instr L β) : (relabelExit g c).encode = relabelCode g c.encode := by
  induction c with
  | br hi a => exact congrArg Code.br (tag_relabelOperand g _ _ hi a)
  | case e l r ihl ihr =>
    simp only [relabelExit, FiniteExit.encode, relabelCode, ihl, ihr]
  | join a b ih =>
    simp only [relabelExit, FiniteExit.encode, relabelCode, ih]
  | let₂ a b ih =>
    simp only [relabelExit, FiniteExit.encode, relabelCode, ih]

/-- Compilation commutes with relabelling on terms and derivations, exactly. -/
theorem toLetCase_relabelCode (g : P ⟶ Q) {n : Nat} {β : BoundCtx τ n} {A : τ} (c : Code P.Instr β A) :
    (relabelCode g c).toLetCase = relabelOperand g c.toLetCase := by
  induction c with
  | br a => rfl
  | let₁ a b ih => simp only [relabelCode, Code.toLetCase]; rw [ih]; rfl
  | let₂ a b ih => simp only [relabelCode, Code.toLetCase]; rw [ih]; rfl
  | case e l r ihl ihr => simp only [relabelCode, Code.toLetCase]; rw [ihl, ihr]; rfl
  | join e b ihe ihb => simp only [relabelCode, Code.toLetCase]; rw [ihe, ihb]; rfl

/-- **The syntactic naturality square of the packed LetCase sentence.** -/
theorem packedPair_map_proof (g : P ⟶ Q) (e : ExitInequality P) :
    packedPair (mapExit g e) = Refinement.Pair.map (casePres.map g) (packedPair e) := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · show (relabelExit g e.2.1).encode.toLetCase = _
    rw [encode_relabelExit, toLetCase_relabelCode]
    exact (translate_relabel g _).symm
  · show (relabelExit g e.2.2).encode.toLetCase = _
    rw [encode_relabelExit, toLetCase_relabelCode]
    exact (translate_relabel g _).symm

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
