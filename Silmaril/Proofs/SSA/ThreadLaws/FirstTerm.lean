module

public import Silmaril.Proofs.SSA.ThreadLaws.First
public import Silmaril.Proofs.SSA.ThreadLaws.ScopedJoin
public import Silmaril.Proofs.SSA.ThreadLaws.PastTerm

/-! Typed laws. The fork-join and fork-fork denotation calculations follow Neel Krishnaswami,
`lean/SSA/Conc/EqPoolGoals.lean`. The proofs do not assume any of the pool laws. -/

public section

namespace SSA.Ref.ThreadLaws

open Nom SepAlg Pool.ThreadLaws
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem join_term_of {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg)
    (hlhs : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hrhs : CValidReg L (.slet (.lam r.wk) c) P₀)
    (eq : ∀ γ, PoolEqT T (forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => joinT T a (r.den γ))
      (Tree.bind (c.den γ) fun _ => r.den γ)) :
    PoolEqAt (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ := by
  refine poolEqAt_of hlhs hrhs fun γ => ?_
  have left : (CTm.fork P Q c (.join (.var .z) r.wk)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) fun a => joinT T a (r.den γ) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext a
    rw [CTm.den_join, val_var_z, T.tidN.nm_of, CTm.den_wk]
  have right : (CTm.slet (.lam (r.wk (A := .unit))) c).den γ =
      Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seq]
    congr 1
    funext a
    rw [CTm.den_wk]
  rw [left, right]
  exact eq γ

theorem join_term (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {P₀ : CAssn T Γ}
    (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) (r : CTm T Γ l .reg)
    (hlhs : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hrhs : CValidReg L (.slet (.lam r.wk) c) P₀) :
    PoolEqAt (.fork P Q c (.join (.var .z) r.wk)) (.slet (.lam r.wk) c) P₀ := by
  refine join_term_of P Q c r hlhs hrhs fun γ => ?_
  exact fun _ _ _ hs hs' => scopedJoin hW (Model.mt_noInvent hI hW) (Model.mt_persAct hL hW)
    (Model.mt_equivariant hE) T.sem_smul (scoped_region c γ) (r.den γ) hs hs'

theorem first_term (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {P₀ : CAssn T Γ} {A : S.Ty} (P Q : FmlIn T Γ) {c : CTm T Γ (.arr .unit) .reg}
    {Lc : LTyR T.parts Γ (.arr .unit)} (d : CTm T Γ (.arr A) .reg) (r : CTm T (A :: Γ) l .reg)
    (hl : c.Local) (hv : CValidRegT Lc c ((obsA T Γ Q.lv ∅).star P.assn))
    (hlhs : CValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)) P₀)
    (hrhs : CValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀) :
    PoolEqAt (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) P₀ := by
  intro γ q hq D hγ hp
  let k := fun x => r.den (γ, x)
  have left : (CTm.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren Ren.wk.lift))) d.wk)).den γ =
      forkT T (P.at γ) (Q.at γ) (c.den γ) (parent (d.den γ) k) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext a
    rw [den_seq, CTm.den_wk]
    unfold parent
    congr 1
    funext x
    rw [CTm.den_join, CTm.den_ren, Model.renEnv_lift, Model.renEnv_wk]
    have he : I.val (.var (.s .z)) (((γ, T.tidN.of a), x) : I.env (A :: .base T.tid :: Γ)) = T.tidN.of a := by
      simp only [Model.val, Model.var]
    rw [he, T.tidN.nm_of]
    rfl
  have right : (CTm.slet (.lam (CTm.wk (.slet (.lam r) d))) c).den γ =
      Tree.bind (c.den γ) fun _ => Tree.bind (d.den γ) k := by
    rw [den_seq]
    congr 1
    funext x
    rw [CTm.den_wk, den_seq]
  have hs := safeD_univ (hlhs γ q hq D hγ hp)
  have hs' := safeD_univ (hrhs γ q hq D hγ hp)
  rw [left] at hs
  rw [right] at hs'
  rw [left, right]
  have ht : ∀ pc pp, pc ∈ T.sem (P.at γ) → Join pc pp q.1 → Total I.Mt D (c.den γ) pc := by
    intro pc pp hc hj
    have hd : supp pc ⊆ D := by
      rw [part_W1 hW _ _ _ hj] at hp
      exact Finset.subset_union_left.trans hp
    apply local_total hW hL hl hv (q := (pc, .obs Q.lv ∅)) _ hγ hd
    exact ⟨(emp, .obs Q.lv ∅), (pc, .none), ⟨rfl, rfl⟩, ⟨hc, rfl⟩, join_comm (join_emp pc), join_emp _⟩
  have he := first hW (Model.mt_noInvent hI hW) (Model.mt_persAct hL hW)
    (Model.mt_equivariant hE) T.sem_smul (scoped_region d γ) ht hs hs'
  exact ⟨he.1.shows, he.2.shows⟩

theorem exchange_term (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {P₀ : CAssn T Γ} (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ (.arr .unit) .reg)
    (r : CTm T (.base T.tid :: .base T.tid :: Γ) l .reg)
    (hlhs : CValidReg L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)) P₀)
    (hrhs : CValidReg L (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀) :
    PoolEqAt (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
      (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀ := by
  refine poolEqAt_of hlhs hrhs fun γ => ?_
  have e1 : (CTm.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r)).den γ =
      forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
        forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext a
    rw [CTm.den_fork, CTm.den_wk]
    rfl
  have e2 : (CTm.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))).den γ =
      forkT T (P₂.at γ) (Q₂.at γ) (c₂.den γ) fun b =>
        forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) fun a =>
          r.den ((γ, T.tidN.of a), T.tidN.of b) := by
    rw [CTm.den_fork]
    congr 1
    congr 1
    funext b
    rw [CTm.den_fork, CTm.den_wk]
    show forkT T (P₁.at γ) (Q₁.at γ) (c₁.den γ) _ = _
    congr 1
    funext a
    rw [CTm.den_ren, Model.renEnv_swap]
  rw [e1, e2]
  exact fun _ _ _ hs hs' =>
    ⟨exchange_le hW (Model.mt_equivariant hE) T.sem_smul hs hs',
     exchange_le hW (Model.mt_equivariant hE) T.sem_smul hs' hs⟩

end SSA.Ref.ThreadLaws
