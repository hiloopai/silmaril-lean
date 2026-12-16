module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Release.Contexts
import Silmaril.Proofs.SSA.ParallelAudit.Release.Match
import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms

/-! Closed tests of exhale followed by divergence in **Neel Krishnaswami**'s
`notes/lab-assertions-threads.md` §10.5. See NOTICES/KrishnaswamiSSA.
An exhale with two extra, indistinguishable witnesses is never safe.
Use it to mark each hole without adding actions or changing the model. -/

public section

universe u

namespace SSA.Pool.ReleaseProofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 Fml X Y : Type u} {S : ActSig.{u}}
local notation "U" => thrSigF 𝔸 Fml S
local notation "Tr" => Tree (ActSig.R (thrSigF 𝔸 Fml S))

section

variable [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] [Nonempty Fml] {H : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {s : Finset 𝔸} {l r m : Fill 𝔸 S Fml H} {f : S.Act → Option S.Act}

private theorem via_marker (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hf : ∀ (π : FinPerm 𝔸) a, f (π • a) = (f a).map (π • ·))
    (hi : ∀ a w, M.step a w ≠ none → f a = none)
    (ready : ∀ marker a, f marker = some a → ∀ w, M.step a w ≠ none → ∃ b v, M.ActStep a w ∅ b v)
    (hl : Fill.Has M sem ty s l) (hr : Fill.Has M sem ty s r) (hm : Fill.Supports s m)
    (el : ∀ k γ, restore f false (m k γ) = l k γ) (er : ∀ k γ, restore f true (m k γ) = r k γ) :
    Fill.CtxEq M sem ty s l r := by
  refine ⟨hl, hr, ?_⟩
  intro X _ Φ Q D h g w ho hs hh hg hj
  obtain ⟨_, eq₁⟩ := holed_map hW hM hE hI hsem false hf hi hl hm el ho hs
  obtain ⟨_, eq₂⟩ := holed_map hW hM hE hI hsem true hf hi hr hm er ho hs
  rw [(Equiv.out_closed hE hI hW eq₁ hh hg hj).1, (Equiv.out_closed hE hI hW eq₂ hh hg hj).1]
  exact closed_eq ready hE hW eq₁.1.safe' eq₂.1.safe' hh hj

end

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (A : S.Ty)

private abbrev markTy := A.sum (.sum .unit .unit)

private def markFam (F : Fam 𝔸 (I.ty A) W) : Fam 𝔸 (I.ty (markTy A)) W where
  sat := Sum.elim F.sat fun _ => Set.univ
  fs := by
    obtain ⟨s, h⟩ := F.fs
    refine ⟨s, fun π hπ x => ?_⟩
    cases x
    · exact h π hπ _
    · exact Set.smul_set_univ

private theorem markFam_smul (π : FinPerm 𝔸) (F : Fam 𝔸 (I.ty A) W) :
    π • markFam A F = markFam A (π • F) := by
  apply Fam.ext
  funext x
  cases x
  · rfl
  · exact Set.smul_set_univ

private theorem markFam_not_determinate (F : Fam 𝔸 (I.ty A) W) : ¬ (markFam A F).Determinate := by
  intro h
  have h₁ : emp ∈ (markFam A F).sat (.inr (.inl ())) := Set.mem_univ _
  have h₂ : emp ∈ (markFam A F).sat (.inr (.inr ())) := Set.mem_univ _
  exact Sum.inl_ne_inr (Sum.inr.inj (h (join_emp emp) (join_emp emp) h₁ h₂).1)

private def action (F : Fam 𝔸 (I.ty A) W) : I.sig.Act := exhA (actSigOf S I.base) A F

private def mark (F : Fam 𝔸 (I.ty A) W) : I.sig.Act := action (markTy A) (markFam A F)

private theorem mark_smul (π : FinPerm 𝔸) (F : Fam 𝔸 (I.ty A) W) : π • mark A F = mark A (π • F) :=
  congrArg (action (markTy A)) (markFam_smul A π F)

private theorem mark_inj {F G : Fam 𝔸 (I.ty A) W} (h : mark A F = mark A G) : F = G := by
  have e : markFam A F = markFam A G := by injection h
  exact Fam.ext (funext (fun x => congrArg (fun K => K.sat (.inl x)) e))

private noncomputable def decode (a : I.sig.Act) : Option I.sig.Act := by
  classical
  exact if h : ∃ F, mark A F = a then some (action A h.choose) else none

private theorem decode_mark (F : Fam 𝔸 (I.ty A) W) : decode A (mark A F) = some (action A F) := by
  have h : ∃ G, mark A G = mark A F := ⟨F, rfl⟩
  rw [decode, dite_eq_left h, mark_inj A h.choose_spec]

private theorem decode_smul (π : FinPerm 𝔸) (a : I.sig.Act) :
    decode A (π • a) = (decode A a).map (π • ·) := by
  by_cases h : ∃ F, mark A F = a
  · obtain ⟨F, rfl⟩ := h
    rw [mark_smul, decode_mark, decode_mark]
    rfl
  have hn : ¬ ∃ F, mark A F = π • a := by
    rintro ⟨F, he⟩
    exact h ⟨π⁻¹ • F, by rw [← mark_smul, he, inv_smul_smul]⟩
  rw [decode, decode, dite_eq_right hn, dite_eq_right h, Option.map_none]

private theorem decode_none (a : I.sig.Act) (w : W) (ok : I.Mt.step a w ≠ none) : decode A a = none := by
  have hn : ¬ ∃ F, mark A F = a := by
    rintro ⟨F, rfl⟩
    exact ok (only_step_not (M := I.mach.withGhost (TyDen I.base)) (a := mark A F)
      (markFam_not_determinate A F) w)
  rw [decode, dite_eq_right hn]

private theorem ready_exhale (hW : NomSepAlg.W1 𝔸 W) (F : Fam 𝔸 (I.ty A) W) (w : W)
    (ok : I.Mt.step (action A F) w ≠ none) : ∃ b v, I.Mt.ActStep (action A F) w ∅ b v := by
  have hd : F.Determinate := by
    by_contra hn
    exact ok (only_step_not (M := I.mach.withGhost (TyDen I.base)) (a := action A F) hn w)
  have e := withGhostT_step_exhale (M₀ := I.mach) hd w
  obtain ⟨_, b, v, p, j, hp, _⟩ := orFault_ne_none (e.symm.trans_ne ok)
  exact ⟨b, v, _, withGhostT_step_exhale_of hW hd j hp, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

private theorem decode_ready (hW : NomSepAlg.W1 𝔸 W) (a d : I.sig.Act) (he : decode A a = some d)
    (w : W) (ok : I.Mt.step d w ≠ none) : ∃ b v, I.Mt.ActStep d w ∅ b v := by
  unfold decode at he
  split at he
  · cases Option.some.inj he
    exact ready_exhale A hW _ w ok
  · cases he

variable {T : ThrModel I} [Nonempty T.Fml] {H : ActSig.{0}}
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {ty : HoleTy 𝔸 W T.Fml H} {s : Finset 𝔸} {l r : Fill 𝔸 I.sig T.Fml H}

theorem ctxEq_exhale_bot (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hr : Fill.Has I.Mt T.sem ty s r) (hl : ∀ k γ, l k γ = ⊥)
    (F : (k : H.Kind) → H.Arg k → Fam 𝔸 (I.ty A) W)
    (he : ∀ k γ, r k γ = Tree.thrF ((I.exhale A (F k γ)).bind fun _ => ⊥)) :
    Fill.CtxEq I.Mt T.sem ty s l r := by
  have e (k : H.Kind) (γ : H.Arg k) : r k γ = last true (action A (F k γ)) := by
    erw [he, Model.exhale, exhaleT, Tree.op, Tree.bind_node, Tree.thrF_node]
    unfold last
    simp only [↓reduceIte]
    congr 1
    funext b
    erw [Tree.ret_bind, Tree.thrF_bot]
  have hf (k : H.Kind) : FunSupports (↑s : Set 𝔸) (F k) := by
    intro π hπ γ
    have eq := hr.1 k π hπ γ
    rw [e, e] at eq
    simp only [last, ↓reduceIte] at eq
    erw [Tree.smul_node_mk] at eq
    have h := Tree.node_act_inj eq
    injection h
  have valid : Fill.Has I.Mt T.sem ty s l := by
    refine ⟨fun k π _ γ => ?_, fun k γ _ _ _ _ _ _ => ?_⟩
    · rw [hl, hl, Tree.smul_bot]
    · rw [hl]
      exact safeD_bot _ _ _ _
  let m : Fill 𝔸 I.sig T.Fml H := fun k γ => last true (mark A (F k γ))
  have hm : Fill.Supports s m := by
    intro k π hπ γ
    unfold m
    rw [← hf k π hπ γ, ← mark_smul]
    simp only [last, ↓reduceIte]
    erw [Tree.smul_node_mk]
    simp only [Tree.smul_bot]
    rfl
  have read (bit : Bool) (k : H.Kind) (γ : H.Arg k) :
      restore (decode A) bit (m k γ) = last bit (action A (F k γ)) := by
    unfold m
    simp only [last, ↓reduceIte]
    rw [map_node, show tag _ _ = decode A (mark A (F k γ)) from rfl, decode_mark]
    rfl
  exact via_marker hW (Model.mt_persAct hL hW) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW) T.sem_smul (decode_smul A) (decode_none A) (decode_ready A hW)
    valid hr hm (fun k γ => (read false k γ).trans (hl k γ).symm)
    (fun k γ => (read true k γ).trans (e k γ).symm)

end SSA.Pool.ReleaseProofs
