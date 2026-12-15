module

public import Silmaril.SSA.Krishnaswami.Ord.DC2.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.DC2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DC2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-- (DC1) for a level: the children `W₂` can be removed when the terminator and the children `W₁`
do not jump to them. -/
theorem lvl_dc1 {Γ' Γ Δ J K : Ctx S} (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) {C₁ C₂ : Ctx S}
    (κ : Ren J (C₁ ++ K)) (W₁ : ∀ ⦃A : S.Ty⦄, Var C₁ A → Rgn S (A :: ext Γ Δ) (C₁ ++ K))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var C₂ A → Rgn S (A :: ext Γ Δ) (C₂ ++ (C₁ ++ K))) :
    Rgn.Eqv
      (lvl B ρ (C₂ ++ C₁) ((κ.comp (Ren.appR C₂)).comp (Ren.assocInv C₂))
        (Rgn.catBlocks (fun _ x => (W₁ x).lren (Ren.appR C₂)) W₂))
      (lvl B ρ C₁ κ W₁) :=
  proof_lvl_dc1 B ρ κ W₁ W₂

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep keep' : Lab P.N → Prop}

theorem kincl_injective (hsub : ∀ b, keep' b → keep b) :
    Function.Injective (kincl (P := P) hsub) :=
  proof_kincl_injective hsub

theorem map_val_kincl (hsub : ∀ b, keep' b → keep b) (n : Option (P.KLab keep')) :
    (n.map (kincl hsub)).map Subtype.val = n.map Subtype.val :=
  proof_map_val_kincl hsub n

open Classical in
theorem isRestr_restrictPar (hsub : ∀ b, keep' b → keep b)
    (par : P.KLab keep → Option (P.KLab keep))
    (hcl : ∀ (b : P.KLab keep') (p : P.KLab keep), par (kincl hsub b) = some p → keep' p.1) :
    IsRestr hsub par (restrictPar hsub par) :=
  proof_isRestr_restrictPar hsub par hcl

section Restr

variable {hsub : ∀ b, keep' b → keep b} {par : P.KLab keep → Option (P.KLab keep)}
  {par' : P.KLab keep' → Option (P.KLab keep')}

/-- An ancestor in `par` of a block of `keep'` is in `keep'`, and is an ancestor in `par'`: the
blocks that are removed are closed under descendants. -/
theorem IsRestr.anc_lift (h : IsRestr hsub par par') {a : Option (P.KLab keep)}
    {n' : Option (P.KLab keep')} (ha : Anc par a (n'.map (kincl hsub))) :
    ∃ a', a'.map (kincl hsub) = a ∧ Anc par' a' n' :=
  IsRestr.proof_anc_lift h ha

/-- The restriction of a tree is a tree. -/
theorem IsRestr.rooted (h : IsRestr hsub par par') (hroot : Rooted par) : Rooted par' :=
  IsRestr.proof_rooted h hroot

/-- (DC2), ssa.md §4.4: the restriction of a dominance tree is a dominance tree for the remaining
blocks, when no remaining block jumps to a removed block.  "The scope premise of dom is unchanged,
because its ancestors remain.  Its jump premise holds in `D∖U`, because a block it jumps to …
remains, with the same parent." -/
theorem IsRestr.isDer (h : IsRestr hsub par par')
    (hedge : ∀ (n' : Option (P.KLab keep')) (c : P.KLab keep),
      (P.flowOn keep).edge (n'.map (kincl hsub)) c → keep' c.1)
    (hD : (P.flowOn keep).IsDer par) : (P.flowOn keep').IsDer par' :=
  IsRestr.proof_isDer h hedge hD

/-- The children of a node of the restricted tree are the children of that node in the tree that
remain. -/
theorem IsRestr.enum (h : IsRestr hsub par par') {n' : Option (P.KLab keep')} {C : Ctx S}
    {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep' ⟨A, ch c⟩)
    (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par' ⟨⟨A, ch c⟩, hk c⟩ = n')
    (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c')
    (hsurj : ∀ b : P.KLab keep', par' b = n' → ∃ c : Var C b.1.1, ch c = b.1.2) :
    Enum (keep := keep) C ch {x | par x = n'.map (kincl hsub) ∧ keep' x.1} :=
  IsRestr.proof_enum h hk hpar hinj hsurj

end Restr

/-! ## The regions -/

section Reg

variable (G : Prog P) {par : P.KLab keep → Option (P.KLab keep)}

/-- The step of (DC2), ssa.md §4.4, at one block.  A renamed `reg(D)` at the block `m` is `≈` to
a level for `m` that declares only the children of `m` in `keep'`, when the terminator of `m` is
typed with those labels only (`κ₀`), and the blocks `W'` of the level are `≈` to the renamed regions
of those children, and typed without the labels of the other children.  The other children are
removed by (DC1), after (Perm). -/
theorem Der.rr_eqv_lvl_sub (hroot : Rooted par) (keep' : Lab P.N → Prop) {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) {m : Option (Lab P.N)} (hn : n.map Subtype.val = m)
    {Γ₀ K₀ : Ctx S} {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (σ : Ren Γs Γ₀) (lam : Ren Ks K₀)
    (hσ : NP νΓ ν₀ σ) (hlam : NP νK νK₀ lam) (hg : Good par n ν₀ νK₀) {C' : Ctx S}
    (ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A)
    (hE : Enum (keep := keep) C' ch' {x | par x = n ∧ keep' x.1})
    (ρ₀ : Ren (P.use m) Γ₀) (hρ₀ : NP (P.useName m) ν₀ ρ₀) (κ₀ : Ren (P.jmp m) (C' ++ K₀))
    (hκ₀ : NP (P.jmpName m) (P.labName C' ch' νK₀) κ₀)
    (W' : ∀ ⦃A : S.Ty⦄, Var C' A → Rgn S (A :: ext (ent m ++ Γ₀) (P.bnd m)) (C' ++ K₀))
    (hW : ∀ ⦃A : S.Ty⦄ (c' : Var C' A) (x : Var P.N A) (hx : keep ⟨A, x⟩), ch' c' = x →
      ∀ {Γc Kc : Ctx S} {νc : ∀ ⦃A : S.Ty⦄, Var Γc A → P.VarName A}
        {νKc : ∀ ⦃A : S.Ty⦄, Var Kc A → P.LabName A}
        (dc : P.Der keep par Γc νc Kc νKc (some ⟨⟨A, x⟩, hx⟩)) {K₁ : Ctx S}
        (νK₁ : ∀ ⦃A : S.Ty⦄, Var K₁ A → P.LabName A)
        (σc : Ren Γc (ext (ent m ++ Γ₀) (P.bnd m))) (μ : Ren Kc K₁) (μ' : Ren (C' ++ K₀) K₁),
        NP νc (P.scopeName m ν₀) σc → NP νKc νK₁ μ → NP (P.labName C' ch' νK₀) νK₁ μ' →
        Good par (some ⟨⟨A, x⟩, hx⟩) (P.scopeName m ν₀) νK₁ →
        Rgn.Eqv (dc.rr G σc μ) ((W' c').lren μ')) :
    Rgn.Eqv (castN hn (d.rr G σ lam)) (lvl (G.blk m) (Ren.appLift _ ρ₀) C' κ₀ W') :=
  Der.proof_rr_eqv_lvl_sub G hroot keep' d hn σ lam hσ hlam hg ch' hE ρ₀ hρ₀ κ₀ hκ₀ W' hW

variable {hsub : ∀ b, keep' b → keep b} {par' : P.KLab keep' → Option (P.KLab keep')}

/-- (DC2), ssa.md §4.4, at every node: a derivation over a tree and a derivation over its
restriction, at nodes with the same label, have `≈` regions in every good scope and labels to
which both map.  ("Induction on `D`.") -/
theorem Der.rr_eqv_restrict (hR : IsRestr hsub par par') (hroot : Rooted par) {Γs' : Ctx S}
    {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {Ks' : Ctx S}
    {νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A} {n' : Option (P.KLab keep')}
    (d' : P.Der keep' par' Γs' νΓ' Ks' νK' n') :
    ∀ {n : Option (P.KLab keep)} (hn : n.map Subtype.val = n'.map Subtype.val) {Γs : Ctx S}
      {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
      {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} (d : P.Der keep par Γs νΓ Ks νK n)
      {Γ₀ K₀ : Ctx S} (ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A)
      (νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A) (σ : Ren Γs Γ₀) (σ' : Ren Γs' Γ₀)
      (lam : Ren Ks K₀) (lam' : Ren Ks' K₀), NP νΓ ν₀ σ → NP νΓ' ν₀ σ' → NP νK νK₀ lam →
      NP νK' νK₀ lam' → Good par n ν₀ νK₀ →
      Rgn.Eqv (castN hn (d.rr G σ lam)) (d'.rr G σ' lam') :=
  @Der.proof_rr_eqv_restrict S Γ L P keep keep' G par hsub par' hR hroot Γs' νΓ' Ks' νK' n' d'

/-- (DC2), ssa.md §4.4: `reg(D) ≈ reg(D∖U)`, for a derivation over a tree `D` and a derivation over
its restriction `D∖U` to a subset of the blocks.  The blocks of `U` need not be unreachable: it is
enough that `D∖U` is a derivation. -/
theorem Der.reg_eqv_restrict (hR : IsRestr hsub par par') (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : P.Der keep' par' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv_restrict G hR hroot d d'

end Reg

section Reach

/-- A block of `G∖U`, and `main`, are reachable in `G`. -/
theorem reach_kincl (n' : Option (P.KLab (P.reachKeep keep))) :
    (P.flowOn keep).Reach (n'.map (kincl reachKeep_sub)) :=
  proof_reach_kincl n'

/-- A path from `main` is a path of the program with the blocks of `keep'`, when `keep'` has the
reachable blocks. -/
theorem path_restrict (hsub : ∀ b, keep' b → keep b)
    (hr : ∀ b : P.KLab keep, (P.flowOn keep).Reach (some b) → keep' b.1)
    {n : Option (P.KLab keep)} {l : List (Option (P.KLab keep))}
    (h : (P.flowOn keep).Path none n l) :
    ∃ n' l', (P.flowOn keep').Path none n' l' ∧ n'.map (kincl hsub) = n :=
  proof_path_restrict hsub hr h

/-- (DC2): every block of `G∖U` is reachable in `G∖U`. -/
theorem reach_reachKeep (b : P.KLab (P.reachKeep keep)) :
    (P.flowOn (P.reachKeep keep)).Reach (some b) :=
  proof_reach_reachKeep b

variable {par par' : P.KLab keep → Option (P.KLab keep)}

/-- (DC2), ssa.md §4.4: "`U` is a union of whole subtrees of `D`": the parent of a reachable block
is reachable, so every reachable block has the same parent in `D∖U` as in `D`. -/
theorem isRestr_reachPar (hD : (P.flowOn keep).IsDer par) :
    IsRestr reachKeep_sub par (reachPar par) :=
  proof_isRestr_reachPar hD

/-- (DC2), ssa.md §4.4: `D∖U` is a dominance tree for `G∖U`. -/
theorem isDer_reachPar (hD : (P.flowOn keep).IsDer par) :
    (P.flowOn (P.reachKeep keep)).IsDer (reachPar par) :=
  proof_isDer_reachPar hD

/-- (DC2), ssa.md §4.4: "`U` is closed under descendants".  A block below an unreachable block of
a dominance tree is unreachable. -/
theorem Der.unreach_of_anc (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none) {a n : Option (P.KLab keep)}
    (ha : Anc par a n) (hu : ¬ (P.flowOn keep).Reach a) : ¬ (P.flowOn keep).Reach n :=
  fun hn => hu ((derives_iff.1 ⟨hroot, ⟨d⟩⟩).reach_anc ha hn)

/-- (DC2): `D∖U` is a tree. -/
theorem Der.rooted_reachPar (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none) : Rooted (reachPar par) :=
  Der.proof_rooted_reachPar hroot d

/-- (DC2), ssa.md §4.4: removing the unreachable blocks "gives a program `G∖U` and a dominance
tree `D∖U` for it". -/
theorem Der.exists_der_reachPar (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none) :
    Nonempty (P.Der (P.reachKeep keep) (reachPar par) Γ P.inpName L P.exitName none) :=
  Der.proof_exists_der_reachPar hroot d

variable {G : Prog P}

/-- (DC2), ssa.md §4.4: `reg(D) ≈ reg(D∖U)`, for `U` the unreachable blocks and every derivation
over `D∖U`. -/
theorem Der.reg_eqv_reachPar (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : P.Der (P.reachKeep keep) (reachPar par) Γ P.inpName L P.exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv_reachPar hroot d d'

/-- (R3), ssa.md §4.3, without assuming that the blocks are reachable (§4.4, "Consequences"): any
two dominance derivations `Σ | Γ; L ⊢ D` and `Σ | Γ; L ⊢ D'` have `reg(D) ≈ reg(D')`.  "By (DC2) the
unreachable blocks can be removed from both trees first." -/
theorem Der.reg_eqv_general (hroot : Rooted par) (hroot' : Rooted par')
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : P.Der keep par' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv_general hroot hroot' d d'

end Reach

end Iface

end SSA.Ord
