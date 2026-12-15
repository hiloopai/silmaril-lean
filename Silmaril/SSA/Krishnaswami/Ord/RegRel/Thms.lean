module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.RegRel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegRel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} (G : Prog P)
  {par par' : P.KLab keep → Option (P.KLab keep)}

variable {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
  {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {Γs' : Ctx S}
  {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {Ks' : Ctx S}
  {νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A} {Γ₀ K₀ Γ₁ K₁ : Ctx S}

section Dom

variable (n : Option (P.KLab keep)) (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
  (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩)
  (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n)
  (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c')
  (hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2)
  (ρ : Ren (P.use (n.map Subtype.val)) Γs)
  (hρ : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ (ρ x) = P.useName _ x)
  (κ : Ren (P.jmp (n.map Subtype.val)) (C ++ Ks))
  (hκ : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
    P.labName C ch νK (κ x) = P.jmpName _ x)
  (sub : ∀ ⦃A : S.Ty⦄ (c : Var C A),
    P.Der keep par (ext (ent (n.map Subtype.val) ++ Γs) (P.bnd (n.map Subtype.val)))
      (P.scopeName (n.map Subtype.val) νΓ) (C ++ Ks) (P.labName C ch νK)
      (some ⟨⟨A, ch c⟩, hk c⟩))

/-- A renamed `reg(D)` is a level whose blocks are the renamed regions of the children. -/
theorem Der.rr_dom (σ : Ren Γs Γ₀) (lam : Ren Ks K₀) :
    (Der.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub).rr G σ lam =
      lvl (G.blk (n.map Subtype.val)) (Ren.appLift _ (ρ.comp σ)) C (κ.comp (Ren.appLift C lam))
        (fun _ c => (sub c).rr G (extLift _ (Ren.appLift _ σ)) (Ren.appLift C lam)) :=
  Der.proof_rr_dom G n C ch hk hpar hinj hsurj ρ hρ κ hκ sub σ lam

/-- A renamed `reg(D)` is `≈` to a level for the block of its root, in the same scope, whose
blocks are `≈` to the renamed regions of the children.  The level may list the children in
another order. -/
theorem Der.rr_eqv_lvl {ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A}
    {νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A} (σ : Ren Γs Γ₀) (lam : Ren Ks K₀)
    (hσ : NP νΓ ν₀ σ) (hlam : NP νK νK₀ lam) (hν₀ : Inj ν₀) {C₀ : Ctx S}
    (ch₀ : ∀ ⦃A : S.Ty⦄, Var C₀ A → Var P.N A) (hE₀ : Enum C₀ ch₀ {x | par x = n})
    (hinjK : Inj (P.labName C₀ ch₀ νK₀)) (ρ₀ : Ren (P.use (n.map Subtype.val)) Γ₀)
    (hρ₀ : NP (P.useName (n.map Subtype.val)) ν₀ ρ₀)
    (κ₀ : Ren (P.jmp (n.map Subtype.val)) (C₀ ++ K₀))
    (hκ₀ : NP (P.jmpName (n.map Subtype.val)) (P.labName C₀ ch₀ νK₀) κ₀)
    (W₀ : ∀ ⦃A : S.Ty⦄, Var C₀ A →
      Rgn S (A :: ext (ent (n.map Subtype.val) ++ Γ₀) (P.bnd (n.map Subtype.val))) (C₀ ++ K₀))
    (hW : ∀ ⦃A : S.Ty⦄ (c : Var C A) (c₀ : Var C₀ A), ch c = ch₀ c₀ →
      ∀ μ : Ren (C ++ Ks) (C₀ ++ K₀), NP (P.labName C ch νK) (P.labName C₀ ch₀ νK₀) μ →
        Rgn.Eqv ((sub c).rr G (extLift _ (Ren.appLift _ σ)) μ) (W₀ c₀)) :
    Rgn.Eqv ((Der.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub).rr G σ lam)
      (lvl (G.blk (n.map Subtype.val)) (Ren.appLift _ ρ₀) C₀ κ₀ W₀) :=
  Der.proof_rr_eqv_lvl G n C ch hk hpar hinj hsurj ρ hρ κ hκ sub σ lam hσ hlam hν₀ ch₀ hE₀ hinjK ρ₀ hρ₀ κ₀ hκ₀ W₀ hW

end Dom

variable {G}

theorem Rel₁.of_rel {A : S.Ty} {x x' : Var P.N A} {hx : keep ⟨A, x⟩} {hx' : keep ⟨A, x'⟩}
    (e : x = x') (d : P.Der keep par Γs νΓ Ks νK (some ⟨⟨A, x⟩, hx⟩))
    (d' : P.Der keep par' Γs' νΓ' Ks' νK' (some ⟨⟨A, x'⟩, hx'⟩))
    (h : ∀ d'' : P.Der keep par' Γs' νΓ' Ks' νK' (some ⟨⟨A, x⟩, hx⟩), Rel G d d'') :
    Rel₁ G d d' :=
  Rel₁.proof_of_rel e d d' h

/-- Two instances of the rule dom at a node with the same children in the two trees are related
when the derivations of each child are. -/
theorem Rel.dom (hroot' : Rooted par') {n : Option (P.KLab keep)}
    (hch : ∀ x, par x = n ↔ par' x = n)
    {C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A}
    {hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩}
    {hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n}
    {hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c'}
    {hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2}
    {ρ : Ren (P.use (n.map Subtype.val)) Γs}
    {hρ : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ (ρ x) = P.useName _ x}
    {κ : Ren (P.jmp (n.map Subtype.val)) (C ++ Ks)}
    {hκ : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
      P.labName C ch νK (κ x) = P.jmpName _ x}
    {sub : ∀ ⦃A : S.Ty⦄ (c : Var C A),
      P.Der keep par (ext (ent (n.map Subtype.val) ++ Γs) (P.bnd (n.map Subtype.val)))
        (P.scopeName (n.map Subtype.val) νΓ) (C ++ Ks) (P.labName C ch νK)
        (some ⟨⟨A, ch c⟩, hk c⟩)}
    {C' : Ctx S} {ch' : ∀ ⦃A : S.Ty⦄, Var C' A → Var P.N A}
    {hk' : ∀ ⦃A : S.Ty⦄ (c : Var C' A), keep ⟨A, ch' c⟩}
    {hpar' : ∀ ⦃A : S.Ty⦄ (c : Var C' A), par' ⟨⟨A, ch' c⟩, hk' c⟩ = n}
    {hinj' : ∀ ⦃A : S.Ty⦄ (c c' : Var C' A), ch' c = ch' c' → c = c'}
    {hsurj' : ∀ b : P.KLab keep, par' b = n → ∃ c : Var C' b.1.1, ch' c = b.1.2}
    {ρ' : Ren (P.use (n.map Subtype.val)) Γs'}
    {hρ' : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A), νΓ' (ρ' x) = P.useName _ x}
    {κ' : Ren (P.jmp (n.map Subtype.val)) (C' ++ Ks')}
    {hκ' : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
      P.labName C' ch' νK' (κ' x) = P.jmpName _ x}
    {sub' : ∀ ⦃A : S.Ty⦄ (c : Var C' A),
      P.Der keep par' (ext (ent (n.map Subtype.val) ++ Γs') (P.bnd (n.map Subtype.val)))
        (P.scopeName (n.map Subtype.val) νΓ') (C' ++ Ks') (P.labName C' ch' νK')
        (some ⟨⟨A, ch' c⟩, hk' c⟩)}
    (hsub : ∀ ⦃A : S.Ty⦄ (c : Var C A) (c' : Var C' A), ch c = ch' c' →
      Rel₁ G (sub c) (sub' c')) :
    Rel G (Der.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub)
      (Der.dom n C' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub') :=
  Rel.proof_dom hroot' hch hsub

/-- (T).  Let `Q` be a set of nodes at which the trees `par` and `par'` have the same children,
each of them in `Q` or in `Sp`.  If any two derivations at a node of `Sp` are related, then so
are any two derivations at a node of `Q`. -/
theorem RelAt.of_agree (hroot' : Rooted par') (Q Sp : Set (Option (P.KLab keep)))
    (hQ : ∀ n ∈ Q, ∀ x, par x = n ↔ par' x = n)
    (hQc : ∀ n ∈ Q, ∀ x, par' x = n → some x ∈ Q ∨ some x ∈ Sp)
    (hSp : ∀ n ∈ Sp, RelAt G par par' n) : ∀ n ∈ Q, RelAt G par par' n :=
  RelAt.proof_of_agree hroot' Q Sp hQ hQc hSp

end Iface

end SSA.Ord
