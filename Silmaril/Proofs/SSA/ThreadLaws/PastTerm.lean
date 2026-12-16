module

public import Silmaril.Proofs.SSA.ThreadLaws.Past
public import Silmaril.Proofs.SSA.ThreadLaws.LocalDen

/-! The typed fork-past law, at the hypotheses of the pinned pool semantics. -/

public section

namespace SSA.Ref.ThreadLaws

open Nom SepAlg Pool.ThreadLaws
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem local_total (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {F : CAssn T Γ} {d : CTm T Γ l .reg} (hl : d.Local) (hv : CValidRegT L d F)
    {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} (hq : q ∈ F.sat γ)
    {D : Finset 𝔸} (hγ : supp γ ⊆ D) (hp : supp q.1 ⊆ D) :
    Total I.Mt D (d.den γ) q.1 := by
  have hex : ∃ m O, q.2.Allows m O := by
    cases q.2 with
    | none => exact ⟨⊤, ∅, .inl rfl⟩
    | obs m O => exact ⟨m, O, .inr rfl⟩
  obtain ⟨m, O, hm⟩ := hex
  exact total_of_safe (hv γ q hq D hγ hp m O hm) (acts_local hW hL hl γ)

theorem past_term (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {F : CAssn T Γ} {A : S.Ty} (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
    {d : CTm T Γ (.arr A) .reg} {Ld : LTyR T.parts Γ (.arr A)}
    (r : CTm T (A :: .base T.tid :: Γ) l .reg) (hl : d.Local) (hv : CValidRegT Ld d F)
    (hlhs : CValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (hrhs : CValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F)) :
    PoolEqAt (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F) := by
  intro γ q hq D hγ hp
  let k := fun a x => r.den ((γ, T.tidN.of a), x)
  have left : (CTm.fork P Q c (.slet (.lam r) d.wk)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) (fun a => Tree.bind (d.den γ) (k a)) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext a
    rw [den_seq, CTm.den_wk]
  have right : (CTm.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d).den γ =
      Tree.bind (d.den γ) (fun x => forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => k a x) := by
    rw [den_seq]
    congr 1
    funext x
    rw [CTm.den_fork, CTm.den_wk]
    congr 1
    congr 1
    funext a
    rw [CTm.den_ren, Model.renEnv_swap]
  have hs := safeD_univ (hlhs γ q hq D hγ hp)
  have hs' := safeD_univ (hrhs γ q hq D hγ hp)
  obtain ⟨pc, y, hc, hy, hj⟩ := hq
  have hyD : supp y.1 ⊆ D := by
    rw [part_W1 hW _ _ _ hj.1] at hp
    exact Finset.subset_union_right.trans hp
  have ht := local_total hW hL hl hv hy hγ hyD
  rw [left] at hs
  rw [right] at hs'
  rw [left, right]
  have he := past hW (Model.mt_noInvent hI hW) (Model.mt_persAct hL hW)
    (Model.mt_equivariant hE) T.sem_smul ht hc.1 hj.1 hs hs'
  exact ⟨he.1.shows, he.2.shows⟩

end SSA.Ref.ThreadLaws
