module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Relabel.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {f : ActSig.Hom 𝔸 S S'}
  {M' : Machine 𝔸 (S'.withView 𝔸) Mem} {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

omit [Infinite 𝔸] in
theorem _root_.SSA.ActSig.Hom.RetBij.proof_withView (hf : f.RetBij) : f.withView.RetBij :=
  fun k => Function.Bijective.prodMap (hf k) Function.bijective_id

/-- The names of an exit of an action and of its image. -/
private theorem supp_exit (hf : f.RetBij) (k : S.Kind) (b' : S'.Ret (f.kind k)) (V' : RA.View 𝔸)
    (m' : Mem) :
    supp (𝔸 := 𝔸) (((f.ret k b', V'), m') : (S.Ret k × RA.View 𝔸) × Mem) =
      supp (𝔸 := 𝔸) (((b', V'), m') : (S'.Ret (f.kind k) × RA.View 𝔸) × Mem) := by
  rw [supp_prod, supp_prod, supp_prod, supp_prod, f.supp_ret hf]

theorem RSafeDF.proof_relabel (hf : f.RetBij) {R : RSafeRel 𝔸 S Mem Fml X}
    {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V (Tree.relabel f hf c) p)
    (hF : RSafeDF (M'.restrict f.withView) semR R Q Sp D V c p) :
    RSafeDF M' semR R' Q Sp D V (Tree.relabel f hf c) p :=
  have hF' : RSafeDF (M'.restrict f.withView) semR
      (fun Q Sp D V c p => R' Q Sp D V (Tree.relabel f hf c) p) Q Sp D V c p := hF.mono hR
  { sup := Tree.relabel_supports hF.sup
    view := hF.view
    ret := fun x e => hF.ret x (Tree.relabel_eq_ret.1 e)
    stop := fun κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF.stop κ rfl
    base := fun k' v' κ' e g m hj => by
      rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
      · rw [Tree.relabel_bot] at e
        exact (Tree.bot_ne_node _ _ e).elim
      · rw [Tree.relabel_ret] at e
        exact (Tree.ret_ne_node _ _ _ e).elim
      · replace e := (Tree.relabel_act f hf k v κ).symm.trans e
        have ha := Tree.node_act_inj e
        cases ha
        obtain rfl := Tree.node_inj e
        obtain ⟨hnf, hst⟩ := hF'.base k v κ rfl g m hj
        refine ⟨fun h0 => hnf ((Machine.restrict_step_eq_none M' f.withView
          (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m).2 h0), fun B b' V' m' hs hd => ?_⟩
        obtain ⟨p', hj', hr⟩ := hst B (f.ret k b') V' m'
          ((Machine.restrict_actStep hf.proof_withView (a := (⟨k, (v, V)⟩ : (S.withView 𝔸).Act))
            (b' := (b', V'))).2 hs) hd
        refine ⟨p', hj', ?_⟩
        rw [← supp_exit hf k b' V' m']
        exact hr
      · replace e := (Tree.relabel_thr f hf k v κ).symm.trans e
        exact (Sum.inr_ne_inl (ActSig.Act.mk.inj (Tree.node_act_inj e)).1).elim
    fork := fun P Qf κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.fork P Qf κ rfl
    join := fun a κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.join a κ rfl
    detach := fun a κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.detach a κ rfl
    newlock := fun Rf κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.newlock Rf κ rfl
    acquire := fun ℓ κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.acquire ℓ κ rfl
    release := fun ℓ κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.release ℓ κ rfl
    destroy := fun ℓ κ' e => by
      obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr e
      exact hF'.destroy ℓ κ rfl }

theorem RSafeDF.proof_of_relabel (hf : f.RetBij) (hi : f.Inj) {R' : RSafeRel 𝔸 S' Mem Fml X}
    (hF : RSafeDF M' semR R' Q Sp D V (Tree.relabel f hf c) p) :
    RSafeDF (M'.restrict f.withView) semR
      (fun Q Sp D V c p => R' Q Sp D V (Tree.relabel f hf c) p) Q Sp D V c p where
  sup := (Tree.supports_relabel_iff hi).1 hF.sup
  view := hF.view
  ret x e := by
    subst e
    exact hF.ret x (Tree.relabel_ret f hf x)
  stop κ e := by
    subst e
    exact hF.stop _ (Tree.relabel_thr f hf .stop PUnit.unit κ)
  base k v κ e g m hj := by
    subst e
    obtain ⟨hnf, hst⟩ := hF.base (f.kind k) (f.arg k v) _ (Tree.relabel_act f hf k v κ) g m hj
    refine ⟨fun h0 => hnf ((Machine.restrict_step_eq_none M' f.withView
      (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m).1 h0), fun B b V' m' hs hd => ?_⟩
    obtain ⟨b', rfl⟩ := (hf k).2 b
    obtain ⟨p', hj', hr⟩ := hst B b' V' m'
      ((Machine.restrict_actStep hf.proof_withView (a := (⟨k, (v, V)⟩ : (S.withView 𝔸).Act))
        (b' := (b', V'))).1 hs) hd
    refine ⟨p', hj', ?_⟩
    rw [supp_exit hf k b' V' m']
    exact hr
  fork P Qf κ e := by
    subst e
    exact hF.fork P Qf _ (Tree.relabel_thr f hf .fork (P, Qf) κ)
  join a κ e := by
    subst e
    exact hF.join a _ (Tree.relabel_thr f hf .join a κ)
  detach a κ e := by
    subst e
    exact hF.detach a _ (Tree.relabel_thr f hf .detach a κ)
  newlock Rf κ e := by
    subst e
    exact hF.newlock Rf _ (Tree.relabel_thr f hf .newlock Rf κ)
  acquire ℓ κ e := by
    subst e
    exact hF.acquire ℓ _ (Tree.relabel_thr f hf .acquire ℓ κ)
  release ℓ κ e := by
    subst e
    exact hF.release ℓ _ (Tree.relabel_thr f hf .release ℓ κ)
  destroy ℓ κ e := by
    subst e
    exact hF.destroy ℓ _ (Tree.relabel_thr f hf .destroy ℓ κ)

theorem RSafeD.proof_relabel (hf : f.RetBij)
    (hs : RSafeD (M'.restrict f.withView) semR Q Sp D V c p) :
    RSafeD M' semR Q Sp D V (Tree.relabel f hf c) p := by
  refine RSafeD.coind (R := fun Q Sp D V c' p => ∃ c : Tree (thrSigF 𝔸 Fml S).R X,
    c' = Tree.relabel f hf c ∧ RSafeD (M'.restrict f.withView) semR Q Sp D V c p) ?_
    ⟨c, rfl, hs⟩
  rintro Q Sp D V _ p ⟨c, rfl, hs⟩
  exact RSafeDF.proof_relabel hf (fun _ _ _ _ c _ h => ⟨c, rfl, h⟩) hs.unfold

theorem proof_rSafeD_relabel_iff (hf : f.RetBij) (hi : f.Inj) :
    RSafeD M' semR Q Sp D V (Tree.relabel f hf c) p ↔
      RSafeD (M'.restrict f.withView) semR Q Sp D V c p := by
  refine ⟨fun hs => ?_, RSafeD.proof_relabel hf⟩
  refine RSafeD.coind
    (R := fun Q Sp D V c p => RSafeD M' semR Q Sp D V (Tree.relabel f hf c) p) ?_ hs
  intro Q Sp D V c p hs
  exact RSafeDF.proof_of_relabel hf hi hs.unfold

end RAV

end SSA
