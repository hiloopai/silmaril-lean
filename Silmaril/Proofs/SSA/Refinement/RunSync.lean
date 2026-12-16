module

public import Silmaril.SSA.Refinement.RunAction.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms

/-! Thread and lock clauses for Neel Krishnaswami's partial SC run validity. -/

public section

namespace SSA.Refinement.RunSync.Proofs

open Nom Ref RunValidity.Bridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
  (hi : I.mach.NoInvent) (hl : ∀ a, I.mach.LocalAct a)

include he hw hi hl in
theorem node {k l : S.LTy} {Mid : PostL T k} {Post : PostL T l}
    {s : Finset A} {Pre : Set (LPart A W T.Fml)} (a : (thrSigF A T.Fml I.sig).Act)
    (encode : (thrSigF A T.Fml I.sig).Ret a.kind → I.lab k)
    (decode : I.lab k → (thrSigF A T.Fml I.sig).Ret a.kind)
    (left : Function.LeftInverse decode encode)
    (enc : ∀ (π : FinPerm A) r, encode (π • r) = π • encode r)
    (dec : ∀ (π : FinPerm A) x, decode (π • x) = π • decode x)
    {κ : (thrSigF A T.Fml I.sig).R a → T.Tr (I.lab l)}
    (first : (scPart T).ValidAtS Mid s (Tree.node a fun r => Tree.ret (encode r)) Pre)
    (next : ∀ x, (livePart T).ValidAt Post (s ∪ supp x) (κ (decode x)) (Mid x)) :
    (livePart T).ValidAtS Post s (Tree.node a κ) Pre := by
  intro q hq D hs sup hk
  let c : T.Tr (I.lab k) := Tree.node a fun r => Tree.ret (encode r)
  let d := fun x => κ (decode x)
  have ha := Tree.supports_node_act sup
  have hc : Supports (↑D : Set A) c := by
    intro π fixes
    unfold c
    rw [Tree.smul_node_fixed π (ha π fixes)]
    congr 1
    funext r
    rw [Tree.smul_ret, enc, smul_inv_smul]
  have hd : FunSupports (↑D : Set A) d := by
    intro π fixes x
    have eq := sup π fixes
    rw [Tree.smul_node_fixed π (ha π fixes)] at eq
    have h := congrFun (Tree.node_inj eq) (π • decode x)
    change π • κ (decode x) = κ (decode (π • x))
    rw [dec]
    simpa only [inv_smul_smul] using h
  have eq : Tree.bind c d = Tree.node a κ := by
    unfold c d
    rw [Tree.bind_node]
    congr 1
    funext b
    rw [Tree.ret_bind, left]
  rw [← eq]
  refine RunAction.bind_at he hw hi hl (Mid := Mid) hd ?_ ?_ q hq D subset_rfl hk
  · exact fun r hr B more known => first r hr B (hs.trans more) (hc.mono more) known
  · exact fun x r hr B more known =>
      next x r hr B ((Finset.union_subset_union_left hs).trans more) known

private theorem unit_ret (s : Finset A) (P : Set (LPart A W T.Fml)) :
    (scPart T).ValidAt (l := .arr .unit) (fun _ => P) s (Tree.ret .unit) P := by
  intro q hq D _ hk
  exact scPart_ret (supp_subset fun _ _ => rfl) hk hq

include he hw hi hl

private theorem unit_node {l : S.LTy} {Post : PostL T l}
    {s : Finset A} {Pre Mid : Set (LPart A W T.Fml)} {c : T.Tr (I.lab l)}
    (a : (thrSigF A T.Fml I.sig).Act) (u : (thrSigF A T.Fml I.sig).Ret a.kind)
    (only : ∀ r, u = r) (next : (livePart T).ValidAt Post s c Mid)
    (first : (scPart T).ValidAtS (l := .arr .unit) (fun _ => Mid) s
      (Tree.node a fun _ => Tree.ret .unit) Pre) :
    (livePart T).ValidAtS Post s (Tree.node a fun _ => c) Pre :=
  node he hw hi hl (k := .arr .unit) a (fun _ => .unit) (fun _ => u)
    only (fun _ _ => rfl) (fun π _ => only (π • u)) (κ := fun _ => c) first
    (fun _ q hq D hs hk => next q hq D (Finset.union_subset_left hs) hk)

theorem join : (livePart T).Join := by
  intro Γ l Post Q F v γ c next
  exact unit_node he hw hi hl ⟨.inr .join, T.tidN.nm (I.val v γ)⟩ .unit (fun _ => rfl) next
    (scPart_join hw (v := v) (unit_ret _ _))

theorem detach : (livePart T).Detach := by
  intro Γ l Post Q F v γ c empty next
  exact unit_node he hw hi hl ⟨.inr .detach, T.tidN.nm (I.val v γ)⟩ .unit (fun _ => rfl) next
    (scPart_detach hw (v := v) empty (unit_ret _ _))

theorem acquire {tot : Prop} : (livePart T).Acquire tot := by
  intro Γ l Post R F v m O x hx hx' γ c below next
  exact unit_node he hw hi hl ⟨.inr .acquire, T.lckN.nm (I.val v γ)⟩ .unit (fun _ => rfl) next
    (scPart_acquire hw (v := v) below (unit_ret _ _))

theorem release {tot : Prop} : (livePart T).Release tot := by
  intro Γ l Post R F v m O x hx hx' γ c held next
  exact unit_node he hw hi hl ⟨.inr .release, T.lckN.nm (I.val v γ)⟩ .unit (fun _ => rfl) next
    (scPart_release hw (v := v) held (unit_ret _ _))

theorem destroy : (livePart T).Destroy := by
  intro Γ l Post R F v γ c next
  exact unit_node he hw hi hl ⟨.inr .destroy, T.lckN.nm (I.val v γ)⟩ .unit (fun _ => rfl) next
    (scPart_destroy hw (v := v) (unit_ret _ _))

theorem newlock {tot : Prop} : (livePart T).Newlock tot := by
  intro Γ l Post R F γ d prec held next
  let Mid : PostL T (.arr (.base T.lck)) := fun x => {q |
    ∃ a, T.lckN.of a = x ∧ q ∈
      (((lockAD16 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk).sat (γ, T.lckN.of a))}
  refine node he hw hi hl (Mid := Mid) ⟨.inr .newlock, R.at γ⟩ T.lckN.of T.lckN.nm
    T.lckN.nm_of T.lckN.of_smul T.lckN.nm_smul ?_ ?_
  · refine scPart_newlock hw prec held ?_
    intro a q hq D hs hk
    have names := (supp_consD16 (A := .base T.lck) γ (T.lckN.of a)) ▸ hs
    exact scPart_ret (Finset.union_subset_right names) hk
      ⟨a, rfl, hq⟩
  · rintro x q ⟨a, rfl, hq⟩ D hs hk
    rw [T.lckN.nm_of]
    exact next a q hq D ((supp_consD16 (A := .base T.lck) γ (T.lckN.of a)).symm ▸ hs) hk

end SSA.Refinement.RunSync.Proofs
