module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankChoice
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankThreads

/-!
# Discharging the inner region laws for marked SC tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)


open Pool.UniformSwap.Proofs

namespace MarkProofs

include he hi hw hl in
theorem inner (branch : ∀ (X : Type) [Nominal A X], LocalDivergence.FiniteBranching I.Mt T.sem X)
    (h0 : ∀ a w, I.mach.step a w ≠ some ∅) (𝓔 : CEffAlg T) (Ax : CAx T)
    (bounds : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}, Ax L s s' P → ReturnsAt s s' P) :
    (EqSem.marks T he hi hw hl).SatRun (EffSem.std he hi hw hl) 𝓔 Ax false := by
  intro Γ ξ l L f g pre law vf vg γ q mem D sd hp
  have a := safeD_univ (vf γ q mem D sd hp)
  have b := safeD_univ (vg γ q mem D sd hp)
  have H := Model.mt_equivariant he
  have J := Model.mt_noInvent hi hw
  have P := Model.mt_persAct hl hw
  have loc := Model.mt_localAct hl hw
  have nb := Model.mt_not_blocked h0
  suffices c : ReturnsEq I.Mt T.sem D (f.den γ) (g.den γ) q.1 from
    ⟨(vf γ q mem D sd hp).names he hw sd hp, (vg γ q mem D sd hp).names he hw sd hp, c.forward, c.backward⟩
  cases law with
  | ax h => exact (bounds h).marks he hi hw hl branch h0 mem sd hp a b
  | observe e r h₁ h₂ => exact (returns_observe hw e r h₁ h₂).marks he hi hw hl branch h0 mem sd hp a b
  | observeDiscard Q r => exact (returns_observeDiscard hw Q g).marks he hi hw hl branch h0 mem sd hp a b
  | discard _ hd ro =>
    rw [den_seq_wk] at a ⊢
    have safe := safeD_univ (CValidRegT.forget hd.1 γ q mem D sd hp)
    have read := CEffReg.roReg hd.2 (𝓔.has_fx.2 ro) γ q mem D sd hp
    obtain ⟨_, form⟩ := read_form hw P H J safe hp read
    cases form with
    | bot h => exact (CValidRegT.not_diverges_cut he hi hw hd.1 mem sd hp h.diverges_of_bot).elim
    | ret sx eq =>
      exact read_bind hw P H J T.sem_smul branch loc nb safe hp read (.ret sx eq)
        (fun _ h _ => b.supports _ h) a
  | @duplicate _ _ _ _ _ X _ _ c _ r hd ro =>
    have safe := safeD_univ (hd.1 γ q mem D sd hp)
    have read := CEffReg.roReg hd.2 (𝓔.has_fx.2 ro) γ q mem D sd hp
    obtain ⟨v, form⟩ := read_form hw P H J safe hp read
    let k := fun x y => r.den (((γ, x), y) : I.env (X :: X :: Γ))
    have ks : FunSupports (↑D : Set A) (fun p : I.ty X × I.ty X => k p.1 p.2) :=
      funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) sd
    have ds : FunSupports (↑D : Set A) (fun x => k x x) := fun π h x => ks π h (x, x)
    simp only [den_seq, CTm.den_wk, CTm.den_subst₁, Interpretation.val_lg_z] at a b ⊢
    have left := read_pair hw P H J T.sem_smul branch loc nb hp safe safe read read form form ks a
    have right := read_bind hw P H J T.sem_smul branch loc nb safe hp read form ds b
    cases v <;> exact mark_trans left (mark_symm right)
  | @commuteRo _ _ _ _ _ X Y _ _ _ c d _ _ r hc rc hd rd =>
    have s := safeD_univ (hc.1 γ q mem D sd hp)
    have t := safeD_univ (hd.1 γ q mem D sd hp)
    have read := CEffReg.roReg hc.2 (𝓔.has_fx.2 rc) γ q mem D sd hp
    have read' := CEffReg.roReg hd.2 (𝓔.has_fx.2 rd) γ q mem D sd hp
    obtain ⟨v, u⟩ := read_form hw P H J s hp read
    obtain ⟨w, z⟩ := read_form hw P H J t hp read'
    let k := fun x y => r.den (((γ, x), y) : I.env (Y :: X :: Γ))
    have ks : FunSupports (↑D : Set A) (fun p : I.ty X × I.ty Y => k p.1 p.2) :=
      funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) sd
    have sk : FunSupports (↑D : Set A) (fun p : I.ty Y × I.ty X => k p.2 p.1) :=
      fun π h p => ks π h (p.2, p.1)
    have eq : (CTm.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c.wk)) d).den γ =
        Tree.bind (d.den γ) fun y => Tree.bind (c.den γ) fun x => k x y := by
      rw [den_seq]
      congr 1
      funext y
      rw [den_seq, CTm.den_wk]
      congr 1
      funext x
      exact den_swap r γ x y
    rw [eq] at b ⊢
    simp only [den_seq, CTm.den_wk] at a ⊢
    have left := read_pair hw P H J T.sem_smul branch loc nb hp s t read read' u z ks a
    have right := read_pair hw P H J T.sem_smul branch loc nb (r := fun y x => k x y)
      hp t s read' read z u sk b
    cases v <;> cases w <;> exact mark_trans left (mark_symm right)

end MarkProofs

end SSA.Designated.SC
