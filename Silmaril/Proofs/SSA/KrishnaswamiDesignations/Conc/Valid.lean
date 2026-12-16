module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Valid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

open _root_.SSA.Designated.SC

section Rel

variable {l k k' : S.LTy}

theorem _root_.SSA.Designated.SC.SafeP.proof_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {s D : Finset 𝔸}
    {Post : PostL T l} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hP : PostSupp s Post)
    (hD : s ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeP Post D c q) :
    I.Mt.SafeDRev T.sem (Machine.namesPost (postP Post q.2)) (fun _ => ∅) D c q.1 :=
  Machine.SafeDRev.conseq
    (Machine.SafeDRev.names (Model.mt_equivariant hE) hW1 T.sem_smul
      (supports_mono hD (supports_postP hP q.2)) (supports_emptyParts _) h.supports hq h)
    (fun _ => subset_rfl) fun _ _ hy => hy.1

theorem _root_.SSA.Designated.SC.SafeP.proof_frame {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (h : SafeP Post D c q) {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F)
    (hj : Join q f qf) : SafeP (fun e => SepAlg.star (Post e) F) D c qf := by
  refine Machine.SafeDRev.conseq (Machine.SafeDRev.frame h (f := f.1) (pf := qf.1) hj.1)
    (fun _ y hy => ?_) (fun _ y hy => ?_)
  · obtain ⟨p, hp, O, hO⟩ := hy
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
  · obtain ⟨p, -, hp⟩ := hy
    exact hp

theorem proof_scPart_ret : (scPart T).Ret := fun {_ Post _ e q} he _ hq => by
  obtain ⟨O, hO⟩ := q.2.exists_set
  refine Machine.safeD_retRev (supports_ret_of he) ⟨O, ?_⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ Post e
  rw [hO]
  exact hq

theorem proof_scPart_cons : (scPart T).Cons := fun hP h =>
  Machine.SafeDRev.conseq h (fun _ y ⟨O, hy⟩ => ⟨O, hP y.1 hy⟩) fun _ => subset_rfl

theorem proof_scPart_seq (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Seq :=
  fun {_ _ _ Post _ D _ d q} hd hM hsD hq hc hk => by
    refine Machine.SafeDRev.bind hd hsD (SafeP.proof_names hE hW1 hM hsD hq hc) fun D' x p' hDD hx hm => ?_
    obtain ⟨⟨O, hO⟩, hp'⟩ := hm
    have : SafeP Post D' (d x) (p', q.2.set O) :=
      hk x (p', q.2.set O) D' hDD (supp_of_supports_ret hx) hp' hO
    unfold SC.SafeP at this
    rwa [postP_set] at this

theorem proof_scPart_forget (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Forget :=
  fun {_ Post D D' c q} hP hc hDD hq h => by
    have e : D' = D ∪ D' := (Finset.union_eq_right.2 hDD).symm
    have h' : SafeP Post (D ∪ D') c q := e ▸ h
    exact Machine.SafeDRev.conseq
      (Machine.SafeDRev.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul (supports_postP hP q.2)
        (supports_emptyParts _) hc hq h')
      (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem proof_scPart_loop (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Loop :=
  fun {k k' K M s D b e q} hb hK hM hsD hbody he hqD hq => by
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    have hKM : PostSupp (T := T) (l := .prod k k') s (Sum.elim K M) := fun π hπ z p hp => by
      cases z with
      | inl a => exact hK π hπ a p hp
      | inr a => exact hM π hπ a p hp
    -- the loop, for the postcondition `K` with the names of the part known
    have hloop : I.Mt.SafeDRev T.sem (Machine.namesPost (postP K q.2)) (fun _ => ∅) D
        (Tree.dagger b e) q.1 := by
      refine Machine.SafeDRev.dagger hb (J := Machine.namesPost (postP M q.2))
        (fun D' x p hsc hx hm => ?_) hsD (supports_ret_of he)
        ⟨⟨O₀, by rw [hO₀]; exact hq⟩, hqD⟩
      obtain ⟨⟨O, hO⟩, hp⟩ := hm
      have h1 : SafeP (l := .prod k k') (Sum.elim K M) D' (b x) (p, q.2.set O) :=
        hbody x (p, q.2.set O) D' hsc (supp_of_supports_ret hx) hp hO
      refine Machine.SafeDRev.conseq (SafeP.proof_names hE hW1 hKM hsc hp h1) (fun D'' y hy => ?_)
        fun _ => subset_rfl
      obtain ⟨⟨O', hO'⟩, hy2⟩ := hy
      rw [Obs.set_set] at hO'
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl a => exact ⟨⟨O', hO'⟩, hy2⟩
      | inr b => exact ⟨⟨O', hO'⟩, hy2⟩
    exact Machine.SafeDRev.conseq hloop (fun _ _ hy => hy.1) fun _ => subset_rfl

end Rel

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.SafeAt.proof_frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml}
    (h : SafeAt L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    SafeAt (L.star F) γ D c qf := by
  have h' : SafeP (L.at γ) D c q := h
  have h2 : SafeP ((L.star F).at γ) D c qf :=
    proof_scPart_cons (fun e => (LTyR.at_star L F γ e).ge) (h'.proof_frame hf hj)
  exact h2

end Laws

end Ref

end SSA.Designated
