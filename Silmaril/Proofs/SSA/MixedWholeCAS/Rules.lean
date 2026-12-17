module

public import Silmaril.SSA.MixedWholeCAS.Rules.Defs
import Silmaril.Proofs.SSA.MixedWholeCAS.Clauses

public section

namespace SSA.MixedWholeCAS.Proofs

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic Designated.Ref
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {N : sig.ThrDes} {T : ThrModel (interp A F) N} {app : F → Val A → T.Fml}
  (he : ∀ (π : FinPerm A) (q : F) (v : Val A), app (π • q) (π • v) = π • app q v)

local notation "I" => interp A F
local notation "R" => relation T app

/-- Bind an intermediate post recording both the reply and the original
rule's resource condition. Exit names come from the strengthened family. -/
private theorem bind {k l : sig.LTy} {M : PostL T k} {P : PostL T l} {s D : Finset A}
    {c : T.Tr ((I).lab k)} {d : (I).lab k → T.Tr ((I).lab l)} {ρ : (R).Rs}
    (hd : FunSupports (↑s : Set A) d) (hD : s ⊆ D) (known : (R).Kn D ρ) (hc : (R).safe M D c ρ)
    (hk : ∀ x, (R).ValidAt P (s ∪ supp x) (d x) (M x)) :
    (R).safe P D (Tree.bind c d) ρ := by
  obtain ⟨V, q⟩ := ρ
  have ns := RSafeX.names cmem_w1 (Silmaril.SSA.MixedSafety.ghostFamily_names _ _ names) hc known.2.2
  refine RSafeX.bind hd hD (ns.conseq (fun _ => subset_rfl) fun _ _ y => y.1)
    fun D' x V' p' dd hx hv hm => ?_
  obtain ⟨⟨⟨O, ho⟩, cur⟩, hp⟩ := hm
  have h := hk x (V', p', q.2.set O) ho D'
    (Finset.union_subset (hD.trans dd) (SSA.Ref.supp_of_supports_ret hx)) ⟨cur, hv, hp⟩
  change RSafeXP _ _ _ P D' V' (d x) (p', q.2.set O) at h
  unfold RSafeXP at h
  rwa [poolPost_set] at h

private theorem original : Specified.Ref.SafeRel.Op (aPart T app) (specs T app he) := by
  rintro (k | (_ | _ | _ | _)) <;> try exact aPart_op he _
  intro Γ l Post a v e B C γ d _ hd ex hk
  exact aPart_cas he ⟨a.at, a.at_smul⟩ v e trivial hd ex hk

private theorem guard {Γ : Ctx sig} (k : sig.EOp) (a : ((specs T app he).sp k).AnnIn Γ)
    (v : Tm sig .pure Γ (sig.esrc k)) (e : Tm sig .pure Γ ((specs T app he).sp k).G)
    {B : CAssn T Γ} {γ : (I).env Γ} {ρ : (R).Rs} {D : Finset A}
    (side : ((specs T app he).sp k).side (a.at γ)) (known : (R).Kn D ρ)
    (pre : (R).er ρ ∈ ((OpSpec.preAt a v e).star B).sat γ) :
    guardAt (.inl k) ((I).val v γ) ρ.2.1 := by
  rcases k with (k | (_ | _ | _ | _)) <;> try exact trivial
  obtain ⟨c, f, r, eq, _, _, _, _, j, _⟩ := at_split known.1 known.2.2 pre
  have full : c = ACell.full c.fam c.t0 := ACell.ext (eq.trans side) rfl rfl
  rw [full] at j
  exact ⟨_, _, _, j⟩

theorem op : Specified.Ref.SafeRel.Op (relation T app) (specs T app he) := by
  intro k Γ l Post a v e B C γ d side hd ex hk ρ pre D hD known
  let M : PostL T (.arr (sig.etrg k)) := fun x => {q |
    ((specs T app he).fresh k → Disjoint (supp (𝔸 := A) x) (supp γ)) ∧
      q ∈ ((OpSpec.postAt a v e).star C).sat (γ, x)}
  have h := original he k (Post := M) a v e (d := Tree.ret) side (fun π _ x => Tree.smul_ret π x)
    ex (fun x hf ρ' hp D' hx kn => aPart_ret (Finset.subset_union_right.trans
      ((Finset.subset_of_eq (supp_prod γ x).symm).trans hx)) kn ⟨hf, hp⟩) ρ pre D hD known
  refine bind (k := .arr (sig.etrg k)) (M := M) hd hD known ?_ ?_
  · rw [act_bind] at h
    rw [← Tree.bind_ret (Tree.thrF _), act_bind]
    exact one (guard he k a v e side known pre) h
  · intro x ρ' hm D' hx kn
    exact hk x hm.1 ρ' hm.2 D' ((Finset.subset_of_eq (supp_prod γ x)).trans hx) kn

theorem observe : (relation T app).Observe := by
  intro Γ l Post B P C e γ d hf ho hd hk ρ pre D hD known
  let M : PostL T (.arr B) := fun x => (((liftA T (P.subst e)).star C).wk.and (Assn.eqTop e)).sat (γ, x)
  have h := aPart_observe (app := app) (Post := M) e (d := Tree.ret) hf ho (fun π _ x => Tree.smul_ret π x)
    (fun x ρ' hp D' hx kn => aPart_ret (Finset.subset_union_right.trans
      ((Finset.subset_of_eq (supp_prod γ x).symm).trans hx)) kn hp) ρ pre D hD known
  refine bind (k := .arr B) (M := M) hd hD known ?_ ?_
  · rw [observe_bind] at h
    rw [← Tree.bind_ret (Tree.thrF _), observe_bind]
    exact one (k := .inr (.observe B)) trivial h
  · intro x ρ' hm D' hx kn
    exact hk x ρ' hm D' ((Finset.subset_of_eq (supp_prod γ x)).trans hx) kn

end SSA.MixedWholeCAS.Proofs
