module

public import Silmaril.SSA.Krishnaswami9BA.RA.Assn.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Assn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Assn.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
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
theorem CAssnD16.isPure_iff_satR {Φ : CAssnD16 T Γ} :
    Φ.IsPure ↔ ∀ (γ : I.env Γ) (V : RA.View 𝔸) (q q' : LPart 𝔸 Mem T.Fml),
      q ∈ CAssnD16.satR R Φ γ V → R.Cur V q'.1.1 → q' ∈ CAssnD16.satR R Φ γ V :=
  CAssnD16.proof_isPure_iff_satR R

/-! ## (RA-N) (c): the clauses -/

section Clauses

variable {γ : I.env Γ} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml}

/-- `⊤` at `V`: the parts that `V` is current for. -/
theorem satR_top : CAssnD16.satR R (AssnD16.top : CAssnD16 T Γ) γ V = {q | R.Cur V q.1.1} :=
  Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem satR_bot : CAssnD16.satR R (AssnD16.bot : CAssnD16 T Γ) γ V = ∅ :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => h.elim⟩

/-- `∧`: the intersection, at the view. -/
theorem satR_and (P Q : CAssnD16 T Γ) :
    CAssnD16.satR R (AssnD16.and P Q) γ V = CAssnD16.satR R P γ V ∩ CAssnD16.satR R Q γ V :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

/-- `∨`: the union, at the view. -/
theorem satR_or (P Q : CAssnD16 T Γ) :
    CAssnD16.satR R (AssnD16.or P Q) γ V = CAssnD16.satR R P γ V ∪ CAssnD16.satR R Q γ V :=
  Set.ext fun _ => ⟨fun h => h.1.elim (fun h1 => Or.inl ⟨h1, h.2⟩) fun h1 => Or.inr ⟨h1, h.2⟩,
    fun h => h.elim (fun h1 => ⟨Or.inl h1.1, h1.2⟩) fun h1 => ⟨Or.inr h1.1, h1.2⟩⟩

/-- `∃`: the union over the witnesses, at the view. -/
theorem mem_satR_ex {A : S.Ty} (P : CAssnD16 T (A :: Γ)) :
    q ∈ CAssnD16.satR R (AssnD16.ex P) γ V ↔ ∃ a : I.ty A, q ∈ CAssnD16.satR R P (γ, a) V :=
  ⟨fun ⟨⟨a, h⟩, hc⟩ => ⟨a, h, hc⟩, fun ⟨a, h, hc⟩ => ⟨⟨a, h⟩, hc⟩⟩

/-- Reindexing, so weakening and substitution too, is at the environment, at the view. -/
theorem satR_map {Δ : Ctx S} (f : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) (P : CAssnD16 T Γ) (δ : I.env Δ) :
    CAssnD16.satR R (P.map f hf) δ V = CAssnD16.satR R P (f δ) V := rfl

/-- A pure assertion at `V`: the parts that `V` is current for, if the condition holds. -/
theorem satR_pure (φ : I.env Γ → Prop) (hφ : ∀ (π : FinPerm 𝔸) γ, φ γ → φ (π • γ)) :
    CAssnD16.satR R (AssnD16.pure φ hφ : CAssnD16 T Γ) γ V = {q | φ γ ∧ R.Cur V q.1.1} := rfl

/-- `v = w` at `V`. -/
theorem mem_satR_eq {A : S.Ty} (v w : Tm S .pure Γ A) :
    q ∈ CAssnD16.satR R (AssnD16.eq v w : CAssnD16 T Γ) γ V ↔
      T.parts.val v γ = T.parts.val w γ ∧ R.Cur V q.1.1 := Iff.rfl

/-- The reading of the empty part is the empty part, at every view. -/
theorem upL_emp : upL R ({emp} : Set (LPart 𝔸 W T.Fml)) V = {emp} :=
  proof_upL_emp

/-- `emp`: the empty part. -/
theorem satR_emp : CAssnD16.satR R (AssnD16.emp : CAssnD16 T Γ) γ V = {emp} := upL_emp

/-- The reading of a product of sets is the product of the readings, both at the view: an RA
part over a product splits over it, and the view is current for both sides. -/
theorem upL_star (A B : Set (LPart 𝔸 W T.Fml)) :
    upL R (SepAlg.star A B) V = SepAlg.star (upL R A V) (upL R B V) :=
  proof_upL_star A B

/-- `P ∗ Q`: the products of a part of `P` and a part of `Q`, both at the view. -/
theorem satR_star (P Q : CAssnD16 T Γ) :
    CAssnD16.satR R (AssnD16.star P Q) γ V = SepAlg.star (CAssnD16.satR R P γ V) (CAssnD16.satR R Q γ V) :=
  upL_star _ _

/-- The meaning of a formula at a view is `Over.semUp`, with no obligation token. -/
theorem mem_satR_assn (Q : FmlInD16 T Γ) :
    q ∈ CAssnD16.satR R Q.assn γ V ↔ q.1 ∈ R.semUp T.sem (Q.at γ) V ∧ q.2 = Obs.none :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- An assertion about the state, at a view: the erasure of the memory is a state of the
assertion, the view is current for the memory, and there is no token. -/
theorem mem_satR_liftA (P : AssnD16 I Γ) :
    q ∈ CAssnD16.satR R (liftAD16 T P) γ V ↔
      R.erase q.1.1 ∈ P.sat γ ∧ q.1.2 = emp ∧ q.2 = Obs.none ∧ R.Cur V q.1.1 :=
  proof_mem_satR_liftA P

/-- `handle(v, Q)` is as in SC: the handle, and no memory; at every view. -/
theorem mem_satR_handle (v : Tm S .pure Γ (.base T.tid)) (Q : FmlInD16 T Γ) :
    q ∈ CAssnD16.satR R (handleD16 v Q) γ V ↔
      q.1 = hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ) ∧ q.2 = Obs.none :=
  proof_mem_satR_handle v Q

/-- `lock_q(v, R)` and `held_q(v, R)` are as in SC: the cell, and no memory; at every view. -/
theorem mem_satR_cellA (fr : ℚ) (hfr : 0 < fr) (hfr' : fr ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (Rf : FmlInD16 T Γ) :
    q ∈ CAssnD16.satR R (cellAD16 fr hfr hfr' s v Rf) γ V ↔
      q.1 = cell Mem (T.lckN.nm (I.val v γ)) ⟨fr, s, Rf.at γ, hfr, hfr'⟩ ∧ q.2 = Obs.none ∧
        Precise T.sem (Rf.at γ) :=
  proof_mem_satR_cellA fr hfr hfr' s v Rf

/-- `obs(m, O)` is as in SC: the obligation token, and nothing else; at every view. -/
theorem satR_obsA (m : WithTop ℕ) (O : Finset ℕ) :
    CAssnD16.satR R (obsAD16 T Γ m O) γ V = obsL 𝔸 Mem T.Fml m O :=
  proof_satR_obsA m O

/-- `obs(_)` is as in SC. -/
theorem mem_satR_obsAny :
    q ∈ CAssnD16.satR R (obsAnyD16 T Γ) γ V ↔ q.1 = emp ∧ q.2 ≠ Obs.none :=
  proof_mem_satR_obsAny

end Clauses

end Ref

/-! ## The standard model: `l ↦ v` at a view -/

namespace RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- The memories over the heap with the one cell `l ↦ v`: one history at `l`, whose last entry
has the value `v`. -/
theorem erase_eq_single {m : Mem 𝔸} {l : 𝔸} {v : Val 𝔸} :
    erase m = Heap.single l v ↔ ∃ h : Hist 𝔸, m = FMap.single l ⟨h⟩ ∧ h.lastVal = v :=
  proof_erase_eq_single

omit [Infinite 𝔸] in
/-- A view is current for a memory with one history exactly if it is above the view of the last
entry and has seen its timestamp. -/
theorem cur_single {V : RA.View 𝔸} {l : 𝔸} {h : Hist 𝔸} :
    Cur V (FMap.single l ⟨h⟩ : Mem 𝔸) ↔ h.lastVw ≤ V ∧ h.lastTs ≤ V.ts l :=
  proof_cur_single

/-- **`l ↦ v` at the view `V`**, for the RA machine of the standard model: the memory is one
history at `l`; its last entry has the value `v`, a view below `V`, and a timestamp that `V` has
seen at `l`; and there is no token.  The timestamps and the views of the history are not in the
assertion. -/
theorem mem_satR_pt {Γ : Ctx Std.sigD16} (l : Tm Std.sigD16 .pure Γ (.base .loc))
    (v : Tm Std.sigD16 .pure Γ (.base .val)) {γ : (Std.modelD16 𝔸).env Γ} {V : RA.View 𝔸}
    {q : LPart 𝔸 (Mem 𝔸) (Std.thrD16 𝔸).Fml} :
    q ∈ CAssnD16.satR (overT 𝔸) (liftAD16 (Std.thrD16 𝔸) (Std.ptD16 l v)) γ V ↔
      ∃ h : Hist 𝔸, q.1.1 = FMap.single ((Std.modelD16 𝔸).val l γ) ⟨h⟩ ∧
        h.lastVal = (Std.modelD16 𝔸).val v γ ∧ h.lastVw ≤ V ∧
        h.lastTs ≤ V.ts ((Std.modelD16 𝔸).val l γ) ∧ q.1.2 = emp ∧ q.2 = Obs.none :=
  proof_mem_satR_pt l v

end RAV

end SSA
