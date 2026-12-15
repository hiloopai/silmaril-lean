module

public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Reorder.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem GVar.proof_relab_id {Γ N : Ctx S} {bnd : Option (Lab N) → Ctx S}
    (hb : ∀ n, bnd n = bnd (mapNode (fun _ x => x) n)) ⦃A : S.Ty⦄ (v : GVar Γ N bnd A) :
    GVar.relab (fun _ x => x) hb v = v := by
  cases v with
  | inp x => rfl
  | param ℓ => rfl
  | bnd n y => cases n <;> rfl

section Tree

variable {N N' : Ctx S}

variable {f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A} {g : ∀ ⦃A : S.Ty⦄, Var N A → Var N' A}

theorem proof_mapK_mapK (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x) (b : TLab N') :
    mapK g (mapK f b) = b := by
  obtain ⟨⟨A, ℓ⟩, _⟩ := b
  show (⟨⟨A, g (f ℓ)⟩, trivial⟩ : TLab N') = _
  rw [gf]

theorem proof_mapPar_mapK (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
    (par' : TLab N' → Option (TLab N')) (b : TLab N') :
    mapPar f g par' (mapK f b) = (par' b).map (mapK f) := by
  show (par' (mapK g (mapK f b))).map (mapK f) = _
  rw [proof_mapK_mapK gf]

theorem proof_anc_mapPar (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
    {par' : TLab N' → Option (TLab N')} {a n : Option (TLab N')}
    (h : Anc par' a n) : Anc (mapPar f g par') (a.map (mapK f)) (n.map (mapK f)) := by
  induction h with
  | refl => exact .refl _
  | @step b _ ih =>
    refine Anc.step (b := mapK f b) ?_
    rw [proof_mapPar_mapK gf]
    exact ih

end Tree

namespace Iface

section Pull

variable {Γ L : Ctx S} {P : Iface S Γ L} {N' : Ctx S}
  {f : ∀ ⦃A : S.Ty⦄, Var N' A → Var P.N A} {g : ∀ ⦃A : S.Ty⦄, Var P.N A → Var N' A}
  {use' jmp' : Option (Lab N') → Ctx S}
  {un : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (use' n) A →
    GVar Γ N' (fun n => P.bnd (mapNode f n)) A}
  {jn : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (jmp' n) A → GLab N' L A}

variable {hb : ∀ n : Option (Lab N'), P.bnd (mapNode f n) = P.bnd (mapNode f n)}

theorem proof_labName_pull {Ks C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N' A}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → GLab N' L A} {μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
    (hμ : ∀ ⦃A : S.Ty⦄ (x : Var Ks A), μ x = GLab.relab f (νK x)) ⦃A : S.Ty⦄ (x : Var (C ++ Ks) A) :
    P.labName C (fun _ c => f (ch c)) μ x =
      GLab.relab f ((P.pulled f use' jmp' un jn).labName C ch νK x) := by
  rcases Var.app_cases C x with ⟨c, rfl⟩ | ⟨k, rfl⟩
  · simp only [labName, Var.appCases_appL]
    rfl
  · simp only [labName, Var.appCases_appR]
    exact hμ k

theorem proof_scopeName_pull_none {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x)) ⦃A : S.Ty⦄
    (x : Var (ext ([] ++ Γs) (P.bnd none)) A) :
    P.scopeName none ν x =
      GVar.relab f hb ((P.pulled f use' jmp' un jn).scopeName none νΓ x) := by
  rcases Var.ext_cases (P.bnd none) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (scopeName_extL_appR none ν y).trans ((hν y).trans (congrArg (GVar.relab f hb (A := A))
      (scopeName_extL_appR (P := P.pulled f use' jmp' un jn) none νΓ y).symm))
  · exact (scopeName_extR none ν y).trans (congrArg (GVar.relab f hb (A := A))
      (scopeName_extR (P := P.pulled f use' jmp' un jn) none νΓ y).symm)

theorem proof_scopeName_pull_some {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x)) (b : Lab N') ⦃A : S.Ty⦄
    (x : Var (ext ([b.1] ++ Γs) (P.bnd (some ⟨b.1, f b.2⟩))) A) :
    P.scopeName (some ⟨b.1, f b.2⟩) ν x =
      GVar.relab f hb ((P.pulled f use' jmp' un jn).scopeName (some b) νΓ x) := by
  obtain ⟨B, ℓ⟩ := b
  rcases Var.ext_cases (P.bnd (some ⟨B, f ℓ⟩)) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases Var.app_cases (ent (some ⟨B, f ℓ⟩ : Option (Lab P.N))) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
    · refine (scopeName_extL_appL (some ⟨B, f ℓ⟩) ν e).trans (Eq.trans ?_
        (congrArg (GVar.relab f hb (A := A))
          (scopeName_extL_appL (P := P.pulled f use' jmp' un jn) (some ⟨B, ℓ⟩) νΓ e).symm))
      cases e with
      | z => rfl
      | s e => cases e
    · exact (scopeName_extL_appR (some ⟨B, f ℓ⟩) ν z).trans ((hν z).trans
        (congrArg (GVar.relab f hb (A := A))
          (scopeName_extL_appR (P := P.pulled f use' jmp' un jn) (some ⟨B, ℓ⟩) νΓ z).symm))
  · exact (scopeName_extR (some ⟨B, f ℓ⟩) ν y).trans (congrArg (GVar.relab f hb (A := A))
      (scopeName_extR (P := P.pulled f use' jmp' un jn) (some ⟨B, ℓ⟩) νΓ y).symm)

end Pull

end Iface

end SSA.Ord
