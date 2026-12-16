module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Defs

/-! Extend the SSABridge record-tag argument from translated labels
to terms under signature substitution. The result type may change
when a base sort is replaced by a compound type. -/

public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined.Proofs

open _root_.SSA (Sig Ctx Reg Tm lty)
open CalculusInstitution (SigMap eq_iff_of_heq)
open Calculi.SSABridge Relational
open Isotope.Morphism.SSAIter (decode envOfBound_agrees decode_eval_iff)

variable {S T : Sig} {Γ K : Ctx S}

private theorem repack_map (f : SigMap S T) (k n : Nat) :
    (repack k n).mapInstr (opcode f) = repack k n := by
  induction k generalizing n <;> simp only [repack, Isotope.LetIter.LocallyNameless.Tm.mapInstr, *]

private theorem untag_map (f : SigMap S T) (k l : Nat) :
    (Isotope.Morphism.SSAIter.untagFrom k l).mapInstr (opcode f) =
      Isotope.Morphism.SSAIter.untagFrom k l := by
  induction k generalizing l <;> simp only [Isotope.Morphism.SSAIter.untagFrom,
    Isotope.LambdaSSA.Region.mapInstr, Isotope.LambdaSSA.Tm.mapInstr, *]

private theorem expose_map (f : SigMap S T) {n} (k : Nat) (t : Iter S n) :
    (exposeExits k t).mapInstr (opcode f) = exposeExits k (t.mapInstr (opcode f)) := by
  simp only [exposeExits, decode, Isotope.LambdaSSA.Region.sequence,
    Isotope.LambdaSSA.Region.mapInstr, Isotope.LambdaSSA.Region.mapInstr_renameLabels,
    Isotope.Morphism.SSAIter.untag, untag_map, Isotope.Morphism.SSAIter.compileSingle,
    compile_map, Isotope.LetIter.LocallyNameless.Tm.mapInstr, repack_map,
    Isotope.LambdaSSA.Tm.mapInstr]

theorem record_map (f : SigMap S T) (r : Reg S Γ (lty K)) :
    (recordRegion r).mapInstr (opcode f) = exposeExits (f.ctx K).length (toIter (body f r)) := by
  change (exposeExits K.length (toIter r.D)).mapInstr _ = _
  rw [expose_map]
  have hb : HEq (body f r) (f.tm r.D) := eqRec_heq _ _
  have hi := iter_map f r.D
  have ht := record_ty f K
  have hc : (f.ctx Γ).length = Γ.length := List.length_map f.ty
  have hk : (f.ctx K).length = K.length := List.length_map f.ty
  grind only

private theorem context_slots (K : Ctx S) : List.ofFn (context K).get = (context K).toList := by
  induction K with
  | nil => rfl
  | cons A K ih => rw [List.ofFn_succ]; exact congrArg (List.cons (typeCode A)) ih

theorem mapped_typed (f : SigMap S T) (r : Reg S Γ (lty K)) :
    ((recordRegion r).mapInstr (opcode f)).HasType
      (context (f.ctx Γ)).toList (context (f.ctx K)).toList ∧
    ((recordRegion r).mapInstr (opcode f)).Scoped (f.ctx K).length (f.ctx Γ).length := by
  rw [record_map, ← context_slots (f.ctx K)]
  exact ⟨Isotope.Morphism.SSAIter.decode_hasType (.let₁ (toIter_typed (body f r)) (repack_typed _ _)),
    Isotope.Morphism.SSAIter.decode_scoped _ _⟩

universe u
theorem expose_iff (M : Model.{u} S) (a : Tm S .imp Γ (lty K).erase) (d : M.interp.ctx Γ)
    (l : Nat) (v : Isotope.Value (Atom M.interp)) :
    returns M Γ (exposeExits K.length (toIter a)) d l v ↔
      l < K.length ∧ ∃ y, y ∈ M.interp.interp a d ∧ pack M.interp (lty K).erase y = recordTag l v := by
  rw [returns, exposeExits, decode_eval_iff (free := Empty.elim) (envOfBound_agrees (environment M.interp Γ d)),
    ← eval_iff M.interp a d]
  constructor
  · rintro ⟨i, rfl, he⟩
    cases he with
    | let₁ arg tail =>
      obtain ⟨hv, rfl⟩ := (repack_eval_iff i _).mp tail
      simp only [Isotope.LetIter.Semantics.extend_zero] at hv
      exact ⟨i.isLt, hv ▸ arg⟩
  · rintro ⟨hl, ev⟩
    exact ⟨⟨_, hl⟩, rfl, .let₁ ev ((repack_eval_iff _ _).mpr ⟨rfl, rfl⟩)⟩

private theorem expose_eq (M : Model.{u} S) (a b : Tm S .imp Γ (lty K).erase) :
    returns M Γ (exposeExits K.length (toIter a)) = returns M Γ (exposeExits K.length (toIter b)) ↔
      M.interp.interp a = M.interp.interp b := by
  constructor
  · intro h
    funext d
    apply Set.ext
    intro y
    obtain ⟨B, i, v, hv⟩ := tag_decomposition M.interp y
    have ret (w : Tm S .imp Γ (lty K).erase) :
        returns M Γ (exposeExits K.length (toIter w)) d (index i).val (pack M.interp B v) ↔
          y ∈ M.interp.interp w d := by
      rw [expose_iff, ← hv]
      simp only [(index i).isLt, true_and, (pack_injective M.interp _).eq_iff, exists_eq_right]
    rw [← ret, ← ret, h]
  · intro h
    funext d l v
    rw [expose_iff, expose_iff, h]

private theorem interp_body (f : SigMap S T) (M : Model.{u} T) (r : Reg S Γ (lty K)) :
    HEq (M.interp.interp (body f r)) ((M.restrict f).interp.interpL r) := by
  rw [← (M.restrict f).interp.interp_D_reg]
  have hb : HEq (body f r) (f.tm r.D) := eqRec_heq _ _
  have ht := record_ty f K
  exact (show HEq _ (M.interp.interp (f.tm r.D)) by grind only).trans (f.interp_tm M.interp r.D).symm

theorem adequate (f : SigMap S T) (M : Model.{u} T) (r t : Reg S Γ (lty K)) :
    returns M (f.ctx Γ) ((recordRegion r).mapInstr (opcode f)) =
      returns M (f.ctx Γ) ((recordRegion t).mapInstr (opcode f)) ↔
        (M.restrict f).interp.interpL r = (M.restrict f).interp.interpL t := by
  rw [record_map, record_map, expose_eq]
  exact eq_iff_of_heq (interp_body f M r) (interp_body f M t)

end Silmaril.SSA.CompiledInstitution.Exits.Inlined.Proofs
