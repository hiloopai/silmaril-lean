module

public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.StepRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawsRuns.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA.Guarded

open _root_.SSA.Ref

open _root_.SSA.Guarded.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {l k k' : S.LTy}

theorem _root_.SSA.Guarded.SC.ValidP.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {Post : PostL T l} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml} (h : ValidP Post D c q)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) :
    ValidP (fun e => SepAlg.star (Post e) F) D c qf := by
  refine _root_.SSA.Pool.ValidRuns.conseq
    (_root_.SSA.Pool.ValidRuns.frame hW1 T.sem_smul h (f := f.1) (pf := qf.1) hj.1)
    (fun _ y hy => ?_) fun _ => subset_rfl
  obtain ⟨p, hp, O, hO⟩ := hy
  show ∃ O', _ ∈ SepAlg.star (Post y.1) F
  rcases Obs.join_iff.1 hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨O', hO'⟩ := f.2.exists_set
    refine ⟨O', (p, q.2.set O), f, hO, hf, hp, ?_⟩
    show Join (q.2.set O) f.2 (qf.2.set O')
    rw [h1, h2, hO']
    exact Obs.join_none_left _
  · refine ⟨O, (p, q.2.set O), f, hO, hf, hp, ?_⟩
    show Join (q.2.set O) f.2 (qf.2.set O)
    rw [h1, h2]
    exact Obs.join_none_right _

theorem proof_scRuns_ret : (scRuns T).Ret := fun {_ Post _ e q} he _ hq => by
  obtain ⟨O, hO⟩ := q.2.exists_set
  refine _root_.SSA.Pool.ValidRuns.ret (supports_ret_of he) fun _ _ => ⟨O, ?_⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ Post e
  rw [hO]
  exact hq

theorem proof_scRuns_forget (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scRuns T).Forget :=
  fun {_ Post D D' c q} hP hc hDD _ h => by
    have e : D' = D ∪ D' := (Finset.union_eq_right.2 hDD).symm
    have h' : ValidP Post (D ∪ D') c q := e ▸ h
    exact _root_.SSA.Pool.ValidRuns.forget_const hW1 (Model.mt_equivariant hE) T.sem_smul hc
      (supports_postP hP q.2) (supports_emptyParts _) h'

section Sim

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hW1 hI hL

theorem proof_scRuns_seq : (scRuns T).Seq :=
  fun {_ _ _ Post _ D _ d q} hd _ hsD _ hc hk => by
    refine _root_.SSA.Pool.ValidRuns.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hsD (_root_.SSA.Pool.ValidRuns.names hW1 hc)
      fun D' x p' hDD hx hm => ?_
    obtain ⟨⟨O, hO⟩, hp'⟩ := hm
    have : ValidP Post D' (d x) (p', q.2.set O) :=
      hk x (p', q.2.set O) D' hDD (supp_of_supports_ret hx) hp' hO
    unfold ValidP at this
    rwa [postP_set] at this

theorem proof_scRuns_loop : (scRuns T).Loop :=
  fun {k k' K M s D b e q} hb _ _ hsD hbody he hqD hq => by
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    show ValidP K D _ q
    unfold ValidP
    refine _root_.SSA.Pool.ValidRuns.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (J := Machine.namesPost (postP M q.2))
      (fun _ _ _ => Set.Subset.rfl) hb (fun D' x p hsc hx hm => ?_) hsD (supports_ret_of he)
      ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
    obtain ⟨⟨O, hO⟩, hp⟩ := hm
    have h1 : ValidP (l := .prod k k') (Sum.elim K M) D' (b x) (p, q.2.set O) :=
      hbody x (p, q.2.set O) D' hsc (supp_of_supports_ret hx) hp hO
    refine _root_.SSA.Pool.ValidRuns.conseq (_root_.SSA.Pool.ValidRuns.names hW1 h1) (fun D'' y hy => ?_)
      fun _ => subset_rfl
    obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
    rw [Obs.set_set] at hO'
    obtain ⟨z, p'⟩ := y
    cases z with
    | inl a => exact ⟨O', hO'⟩
    | inr b => exact ⟨⟨O', hO'⟩, hy2⟩

end Sim

end Ref

end SSA.Guarded
