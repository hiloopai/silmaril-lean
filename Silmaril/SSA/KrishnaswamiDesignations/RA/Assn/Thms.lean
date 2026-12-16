module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Assn.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.Assn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Assn.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {R}

/-! ## (RA-N) (d), and the side condition "pure" -/

/-- **(RA-N) (d)**, for sets: a part that the view is current for has at most one sub-part in the
reading of a set exactly if its erasure has at most one in the set. -/
theorem upL_sub_unique_iff {B : Set (LPart 𝔸 W T.Fml)} {V : RA.View 𝔸} {z : LPart 𝔸 Mem T.Fml}
    (hz : R.Cur V z.1.1) :
    (∀ p ∈ upL R B V, ∀ p' ∈ upL R B V, Sub p z → Sub p' z → p = p') ↔
      ∀ h ∈ B, ∀ h' ∈ B, Sub h (eraseL R z) → Sub h' (eraseL R z) → h = h' :=
  proof_upL_sub_unique_iff hz

variable (R) in
/-- The side condition "pure" is the same statement in the two models: an assertion does not
depend on the state exactly if, at each view, it does not depend on the part among the parts
that the view is current for. -/
theorem CAssn.isPure_iff_satR {Φ : CAssn T Γ} :
    Φ.IsPure ↔ ∀ (γ : I.env Γ) (V : RA.View 𝔸) (q q' : LPart 𝔸 Mem T.Fml),
      q ∈ CAssn.satR R Φ γ V → R.Cur V q'.1.1 → q' ∈ CAssn.satR R Φ γ V :=
  CAssn.proof_isPure_iff_satR R

/-! ## (RA-N) (c): the clauses -/

section Clauses

variable {γ : I.env Γ} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml}

/-- `⊤` at `V`: the parts that `V` is current for. -/
theorem satR_top : CAssn.satR R (Assn.top : CAssn T Γ) γ V = {q | R.Cur V q.1.1} :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem satR_bot : CAssn.satR R (Assn.bot : CAssn T Γ) γ V = ∅ :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => h.elim⟩

/-- `∧`: the intersection, at the view. -/
theorem satR_and (P Q : CAssn T Γ) :
    CAssn.satR R (Assn.and P Q) γ V = CAssn.satR R P γ V ∩ CAssn.satR R Q γ V :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

/-- `∨`: the union, at the view. -/
theorem satR_or (P Q : CAssn T Γ) :
    CAssn.satR R (Assn.or P Q) γ V = CAssn.satR R P γ V ∪ CAssn.satR R Q γ V :=
  Set.ext fun _ => ⟨fun h => h.1.elim (fun h1 => Or.inl ⟨h1, h.2⟩) fun h1 => Or.inr ⟨h1, h.2⟩,
    fun h => h.elim (fun h1 => ⟨Or.inl h1.1, h1.2⟩) fun h1 => ⟨Or.inr h1.1, h1.2⟩⟩

/-- `∃`: the union over the witnesses, at the view. -/
theorem mem_satR_ex {A : S.Ty} (P : CAssn T (A :: Γ)) :
    q ∈ CAssn.satR R (Assn.ex P) γ V ↔ ∃ a : I.ty A, q ∈ CAssn.satR R P (γ, a) V :=
  ⟨fun ⟨⟨a, h⟩, hc⟩ => ⟨a, h, hc⟩, fun ⟨a, h, hc⟩ => ⟨⟨a, h⟩, hc⟩⟩

/-- Reindexing, so weakening and substitution too, is at the environment, at the view. -/
theorem satR_map {Δ : Ctx S} (f : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) (P : CAssn T Γ) (δ : I.env Δ) :
    CAssn.satR R (P.map f hf) δ V = CAssn.satR R P (f δ) V := rfl

/-- A pure assertion at `V`: the parts that `V` is current for, if the condition holds. -/
theorem satR_pure (φ : I.env Γ → Prop) (hφ : ∀ (π : FinPerm 𝔸) γ, φ γ → φ (π • γ)) :
    CAssn.satR R (Assn.pure φ hφ : CAssn T Γ) γ V = {q | φ γ ∧ R.Cur V q.1.1} := rfl

/-- `v = w` at `V`. -/
theorem mem_satR_eq {A : S.Ty} (v w : Tm S .pure Γ A) :
    q ∈ CAssn.satR R (Assn.eq v w : CAssn T Γ) γ V ↔
      T.parts.val v γ = T.parts.val w γ ∧ R.Cur V q.1.1 := Iff.rfl

/-- The reading of the empty part is the empty part, at every view. -/
theorem upL_emp : upL R ({emp} : Set (LPart 𝔸 W T.Fml)) V = {emp} :=
  proof_upL_emp

/-- `emp`: the empty part. -/
theorem satR_emp : CAssn.satR R (Assn.emp : CAssn T Γ) γ V = {emp} := upL_emp

/-- The reading of a product of sets is the product of the readings, both at the view: an RA
part over a product splits over it, and the view is current for both sides. -/
theorem upL_star (A B : Set (LPart 𝔸 W T.Fml)) :
    upL R (SepAlg.star A B) V = SepAlg.star (upL R A V) (upL R B V) :=
  proof_upL_star A B

/-- `P ∗ Q`: the products of a part of `P` and a part of `Q`, both at the view. -/
theorem satR_star (P Q : CAssn T Γ) :
    CAssn.satR R (Assn.star P Q) γ V = SepAlg.star (CAssn.satR R P γ V) (CAssn.satR R Q γ V) :=
  upL_star _ _

/-- The meaning of a formula at a view is `Over.semUp`, with no obligation token. -/
theorem mem_satR_assn (Q : FmlIn T Γ) :
    q ∈ CAssn.satR R Q.assn γ V ↔ q.1 ∈ R.semUp T.sem (Q.at γ) V ∧ q.2 = Obs.none :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- An assertion about the state, at a view: the erasure of the memory is a state of the
assertion, the view is current for the memory, and there is no token. -/
theorem mem_satR_liftA (P : Assn I.toInterpretation Γ) :
    q ∈ CAssn.satR R (liftA T P) γ V ↔
      R.erase q.1.1 ∈ P.sat γ ∧ q.1.2 = emp ∧ q.2 = Obs.none ∧ R.Cur V q.1.1 :=
  proof_mem_satR_liftA P

/-- `handle(v, Q)` is as in SC: the handle, and no memory; at every view. -/
theorem mem_satR_handle (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) :
    q ∈ CAssn.satR R (handle v Q) γ V ↔
      q.1 = hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ) ∧ q.2 = Obs.none :=
  proof_mem_satR_handle v Q

/-- `lock_q(v, R)` and `held_q(v, R)` are as in SC: the cell, and no memory; at every view. -/
theorem mem_satR_cellA (fr : ℚ) (hfr : 0 < fr) (hfr' : fr ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (Rf : FmlIn T Γ) :
    q ∈ CAssn.satR R (cellA fr hfr hfr' s v Rf) γ V ↔
      q.1 = cell Mem (T.lckN.nm (I.val v γ)) ⟨fr, s, Rf.at γ, hfr, hfr'⟩ ∧ q.2 = Obs.none ∧
        Precise T.sem (Rf.at γ) :=
  proof_mem_satR_cellA fr hfr hfr' s v Rf

/-- `obs(m, O)` is as in SC: the obligation token, and nothing else; at every view. -/
theorem satR_obsA (m : WithTop ℕ) (O : Finset ℕ) :
    CAssn.satR R (obsA T Γ m O) γ V = obsL 𝔸 Mem T.Fml m O :=
  proof_satR_obsA m O

/-- `obs(_)` is as in SC. -/
theorem mem_satR_obsAny :
    q ∈ CAssn.satR R (obsAny T Γ) γ V ↔ q.1 = emp ∧ q.2 ≠ Obs.none :=
  proof_mem_satR_obsAny

end Clauses

end Ref

/-! ## The standard model: `l ↦ v` at a view -/

namespace RAV

open _root_.SSA.RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **`l ↦ v` at the view `V`**, for the RA machine of the standard model: the memory is one
history at `l`; its last entry has the value `v`, a view below `V`, and a timestamp that `V` has
seen at `l`; and there is no token.  The timestamps and the views of the history are not in the
assertion. -/
theorem mem_satR_pt {Γ : Ctx Std.sigD16} (l : Tm Std.sigD16 .pure Γ (.base .loc))
    (v : Tm Std.sigD16 .pure Γ (.base .val)) {γ : (SC.Std.model 𝔸).env Γ} {V : RA.View 𝔸}
    {q : LPart 𝔸 (Mem 𝔸) (SC.Std.thr 𝔸).Fml} :
    q ∈ CAssn.satR (overT 𝔸) (liftA (SC.Std.thr 𝔸) (SC.Std.pt l v)) γ V ↔
      ∃ h : Hist 𝔸, q.1.1 = FMap.single ((SC.Std.model 𝔸).val l γ) ⟨h⟩ ∧
        h.lastVal = (SC.Std.model 𝔸).val v γ ∧ h.lastVw ≤ V ∧
        h.lastTs ≤ V.ts ((SC.Std.model 𝔸).val l γ) ∧ q.1.2 = emp ∧ q.2 = Obs.none :=
  proof_mem_satR_pt l v

end RAV

end SSA.Designated
