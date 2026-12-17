module

public import Silmaril.SSA.SignatureRestriction.SC.Thms
public import Silmaril.SSA.SignatureRestriction.Effects.Safety.Thms

/-! Preservation of the standard SC interpretation of an effect under a signature morphism. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

local notation "env" => envEq (𝔸 := 𝔸) h I.base
local notation "exitEq" => labEq (𝔸 := 𝔸) h I.base
open Designated.SC
open scoped ProdAlg

local notation "mapR" => term h I hf hl T
local notation "mapL" => label h I hf hl T
local notation "mapP" => pre h I hf hl T
local notation "hb" => actionReplies h I hf hl

/-- The effect promised at a label exit uses the same bit triple. -/
theorem label_fx (R : LTyR (T₀).parts Γ L) (x : (I₀).lab L) :
    (mapL R).fx (elem (exitEq L) x) = R.fx x := by
  induction R with
  | top => exact x.elim
  | arr => rfl
  | @prod A B R S ih ih' =>
    cases x with
    | inl a => erw [elem_inl (exitEq A) (exitEq B)]; exact ih a
    | inr a => erw [elem_inr (exitEq A) (exitEq B)]; exact ih' a

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

local notation "srcEff" => EffSem.std (equivariant h I hf hl hE) (noInvent h I hf hl hI)
  hW (localActions h I hf hl hL)
local notation "dstEff" => EffSem.std hE hI hW hL

private theorem effectTree {X Y : NomCat.{0,0} 𝔸} (e : X = Y) (π : Pred)
    (D : Finset 𝔸) (c : (T₀).Tr X) (q : Part 𝔸 W T.Fml)
    (Q : Set (X × Part 𝔸 W T.Fml)) (Q' : Set (Y × Part 𝔸 W T.Fml))
    (he : ∀ x z, (elem e x, z) ∈ Q' ↔ (x, z) ∈ Q)
    (hv : (I₀).Mt.PiSafeRev (T₀).sem ((srcEff).Ψ π) (thrGen π) (fun _ => Q) (fun _ => ∅) D c q) :
    I.Mt.PiSafeRev T.sem ((dstEff).Ψ π) (thrGen π) (fun _ => Q') (fun _ => ∅) D (tree hb e c) q := by
  cases e
  have eq : Q' = Q := Set.ext fun y => he y.1 y.2
  subst Q'
  have eqv := Model.mt_equivariant hE
  have inv := Model.mt_noInvent hI hW
  cases π <;> simp only [EffSem.std, stdPsi] at hv ⊢ <;> rw [threadMachine h I hf hl] at hv
  · exact piSafe hb (fun ht hz => psiRo hb eqv inv hW ht hz) hv
  · exact piSafe hb (fun ht hz => psiDet hb eqv inv hW ht hz) hv
  · exact piSafe hb (fun ht hz => psiNb hb eqv inv hW ht hz) hv

/-- Relabel an effect-safe tree at its translated label type. -/
theorem effAt (π : Pred) (R : LTyR (T₀).parts Γ L) (γ : (I₀).env Γ) (D : Finset 𝔸)
    (c : (T₀).Tr ((I₀).lab L)) (q : LPart 𝔸 W T.Fml) (hv : EffAt srcEff π R γ D c q) :
    EffAt dstEff π (mapL R) (elem (env Γ) γ) D (tree hb (exitEq L) c) q := by
  refine effectTree h I hf hl T hE hI hW hL (exitEq L) π D c q.1 _ _ ?_ hv
  intro a z
  simp only [postE, Set.mem_ofPred_eq]
  erw [label_at h I hf hl T, label_fx h I hf hl T]
  rfl

/-- Semantic transport accepts a weaker set of promised predicates in the target. -/
theorem effReg (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L .reg) (H : CAssn T₀ Γ)
    {δ δ' : Fx} (bd : δ.le δ') (hv : CEffReg srcEff R r H δ) :
    CEffReg dstEff (mapL R) (mapR r) (mapP H) δ' := by
  intro π ht γ q hq D hg hp
  obtain ⟨g, rfl⟩ := (elem_bijective (env Γ)).2 γ
  erw [supp_elem] at hg
  erw [← den h I hf hl T r g]
  exact effAt h I hf hl T hE hI hW hL π R g D _ q
    (hv π (bd.has ht) g q (pre_sat h I hf hl T H g ▸ hq) D hg hp)

/-- At every label argument, all predicates promised by the input label survive. -/
theorem effLab {K : s.LTy} (R : LTyR (T₀).parts Γ L) (r : CTm T₀ Γ ξ L (.lab K))
    (H : LTyR (T₀).parts Γ K) (hv : CEffLab srcEff R r H) :
    CEffLab dstEff (mapL R) (mapR r) (mapL H) := by
  intro π γ a ht q hq D hg hp
  obtain ⟨g, rfl⟩ := (elem_bijective (env Γ)).2 γ
  obtain ⟨x, rfl⟩ := (elem_bijective (exitEq K)).2 a
  erw [supp_elem, supp_elem] at hg
  erw [label_fx h I hf hl T] at ht
  erw [← den h I hf hl T r g x]
  exact effAt h I hf hl T hE hI hW hL π R g D _ q
    (hv π g x ht q (label_at h I hf hl T H g x ▸ hq) D hg hp)

end SSA.SignatureRestriction.Proofs
