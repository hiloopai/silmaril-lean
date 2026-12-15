module

public import Silmaril.SSA.Krishnaswami.Ord.Shrink.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Shrink.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Shrink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## Renaming twice -/

theorem Tmr.ren_comp {J K K' : Ctx S} (κ : Ren J K) (κ' : Ren K K') : {Γ Δ Θ : Ctx S} →
    (ρ : Ren Γ Δ) → (ρ' : Ren Δ Θ) → (τ : Tmr S Γ J) →
    (τ.ren κ ρ).ren κ' ρ' = τ.ren (κ.comp κ') (ρ.comp ρ') :=
  @Tmr.proof_ren_comp S J K K' κ κ'

theorem Blk.ren_comp {J K K' : Ctx S} (κ : Ren J K) (κ' : Ren K K') : {Γ Γ' Γ'' Δ : Ctx S} →
    (ρ : Ren Γ Γ') → (ρ' : Ren Γ' Γ'') → (β : Blk S Γ Δ J) →
    (β.ren κ ρ).ren κ' ρ' = β.ren (κ.comp κ') (ρ.comp ρ') :=
  @Blk.proof_ren_comp S J K K' κ κ'

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {use' : P.Node → Ctx S} {ι : ∀ n, Ren (use' n) (P.use n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem entName_shrink (n : P.Node) ⦃A : S.Ty⦄ (e : Var (ent n) A) :
    (P.shrink use' ι).entName n e = P.entName n e :=
  proof_entName_shrink n e

/-- The names of the scope `Γ, x : A, Δ` are the same for the smaller interfaces. -/
theorem scopeName_shrink (n : P.Node) {Γs : Ctx S} {ν ν' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν' x = ν x) ⦃A : S.Ty⦄
    (x : Var (ext (ent n ++ Γs) (P.bnd n)) A) :
    (P.shrink use' ι).scopeName n ν' x = P.scopeName n ν x :=
  proof_scopeName_shrink n h x

/-- (R5), ssa.md §4.2, second half: `Σ⁻ | Γ; K ⊢ D`.  A derivation for `Σ` is a derivation for the
interfaces with smaller assumed scopes, over the same tree and in the same scope and labels: "in
the rule dom only the premise `Γ' ⊆ Γ` mentions `Γ'`, and it is weakened".  (The names `νΓ'` of the
scope are those of the derivation, `νΓ`; the two are kept apart because the names of the scope of
a child are equal for `Σ` and `Σ⁻`, but not by definition.) -/
def Der.shrinkTo : {Γs : Ctx S} → {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} → {Ks : Ctx S} →
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} → {n : Option (P.KLab keep)} →
    P.Der keep par Γs νΓ Ks νK n → (ν' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) →
    (∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν' x = νΓ x) → (P.shrink use' ι).Der keep par Γs ν' Ks νK n
  | _, _, _, _, _, .dom n C ch hk hpar hinj hsurj ρ hρ κ hκ sub, _, h =>
      Der.dom (P := P.shrink use' ι) n C ch hk hpar hinj hsurj ((ι (n.map Subtype.val)).comp ρ)
        (fun _ x => (h _).trans (hρ (ι (n.map Subtype.val) x))) κ hκ fun _ c =>
          (sub c).shrinkTo _ (scopeName_shrink _ h)

/-- (R5): a derivation for `Σ` is a derivation for the interfaces with smaller assumed scopes. -/
def Der.shrink {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (P.shrink use' ι).Der keep par Γs νΓ Ks νK n :=
  d.shrinkTo νΓ fun _ _ => rfl

/-- (R5): the tree is still a dominance tree for the smaller interfaces. -/
theorem Derives.shrink (h : P.Derives keep par) : (P.shrink use' ι).Derives keep par :=
  ⟨h.1, h.2.map Der.shrink⟩

end Iface

section Strengthen

variable {Γ Γ' : Ctx S}

/-- A renaming that has in its range the free variables of a term has those of the term under a
binder. -/
theorem cover_lift {ι : Ren Γ' Γ} {A : S.Ty} {q : ∀ ⦃B : S.Ty⦄, Var (A :: Γ) B → Prop}
    (h : ∀ ⦃B : S.Ty⦄ (x : Var Γ B), q (.s x) → ∃ y, ι y = x) ⦃B : S.Ty⦄ (x : Var (A :: Γ) B)
    (hx : q x) : ∃ y, ι.lift y = x :=
  proof_cover_lift h x hx

/-- A value is the renaming of a value typed in any scope that has its variables. -/
theorem Val.strengthen (ι : Ren Γ' Γ) : {A : S.Ty} → (v : Val S Γ A) →
    (∀ ⦃B : S.Ty⦄ (x : Var Γ B), v.FV x → ∃ y, ι y = x) → ∃ v' : Val S Γ' A, v'.ren ι = v :=
  @Val.proof_strengthen S Γ Γ' ι

/-- A terminator is the renaming of a terminator typed in any scope that has its free
variables. -/
theorem Tmr.strengthen {J : Ctx S} : {Γ Γ' : Ctx S} → (ι : Ren Γ' Γ) → (τ : Tmr S Γ J) →
    (∀ ⦃B : S.Ty⦄ (x : Var Γ B), τ.FV x → ∃ y, ι y = x) →
    ∃ τ' : Tmr S Γ' J, τ'.ren (Ren.id J) ι = τ :=
  @Tmr.proof_strengthen S J

/-- (R5), ssa.md §4.2, first half: "a block typed in `Γ'` is typed in the restriction of `Γ'` to its
free variables, with the same `Δ` and `J`".  A block is the renaming of a block typed in any scope
that has its free variables. -/
theorem Blk.strengthen {J : Ctx S} : {Γ Γ' Δ : Ctx S} → (ι : Ren Γ' Γ) → (β : Blk S Γ Δ J) →
    (∀ ⦃B : S.Ty⦄ (x : Var Γ B), β.FV x → ∃ y, ι y = x) →
    ∃ β' : Blk S Γ' Δ J, β'.ren (Ren.id J) ι = β :=
  @Blk.proof_strengthen S J

/-! The free variables of a renaming are the images of the free variables. -/

theorem Val.FV_of_ren (ρ : Ren Γ' Γ) {B : S.Ty} (y : Var Γ B) : {A : S.Ty} → (v : Val S Γ' A) →
    (v.ren ρ).FV y → ∃ x, v.FV x ∧ ρ x = y :=
  @Val.proof_FV_of_ren S Γ Γ' ρ B y

theorem lift_s_inv {ρ : Ren Γ' Γ} {A B : S.Ty} {q : Var (A :: Γ') B → Prop} {y : Var Γ B}
    (h : ∃ x, q x ∧ ρ.lift x = .s y) : ∃ x, q (.s x) ∧ ρ x = y :=
  proof_lift_s_inv h

theorem Tmr.FV_of_ren {J K : Ctx S} (κ : Ren J K) {B : S.Ty} : {Γ Γ' : Ctx S} → (ρ : Ren Γ' Γ) →
    (y : Var Γ B) → (τ : Tmr S Γ' J) → (τ.ren κ ρ).FV y → ∃ x, τ.FV x ∧ ρ x = y :=
  @Tmr.proof_FV_of_ren S J K κ B

theorem Blk.FV_of_ren {J K : Ctx S} (κ : Ren J K) {B : S.Ty} : {Γ Γ' Δ : Ctx S} →
    (ρ : Ren Γ' Γ) → (y : Var Γ B) → (β : Blk S Γ' Δ J) → (β.ren κ ρ).FV y →
    ∃ x, β.FV x ∧ ρ x = y :=
  @Blk.proof_FV_of_ren S J K κ B

end Strengthen

/-! ## The interfaces `Σ⁻` -/

theorem Var.appR_inj {K : Ctx S} {A : S.Ty} : (N : Ctx S) → {x y : Var K A} →
    Var.appR N x = Var.appR N y → x = y
  | [], _, _, h => h
  | _ :: N, _, _, h => Var.appR_inj N (Var.s.inj h)

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

/-- The restricted scope lists each variable once. -/
theorem fvRen_inj (n : P.Node) ⦃A : S.Ty⦄ (c c' : Var (G.fvCtx n) A)
    (h : G.fvRen n c = G.fvRen n c') : c = c' :=
  (G.exists_fv n).choose_spec.choose_spec.1 c c' h

/-- The restricted scope lists exactly the variables of `Γ'` that are free in the block. -/
theorem fvRen_range (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A) :
    (∃ c, G.fvRen n c = x) ↔ (G.blk n).FV (Var.appR (ent n) x) :=
  proof_fvRen_range G n x

theorem exists_fv_blk (n : P.Node) :
    ∃ β' : Blk S (ent n ++ G.fvCtx n) (P.bnd n) (P.jmp n),
      β'.ren (Ren.id _) (Ren.appLift (ent n) (G.fvRen n)) = G.blk n :=
  proof_exists_fv_blk G n

/-- (R5), ssa.md §4.2, first half: `Σ⁻ ⊢ G`.  The program `G`, each block typed in the restriction of
its `Γ'` to its free variables. -/
noncomputable def fv : Prog G.fvIface where
  blk n := (G.exists_fv_blk n).choose

/-- The blocks of `G` are those of `G.fv`, read in the larger scopes. -/
theorem fv_blk (n : P.Node) :
    (G.fv.blk n).ren (Ren.id _) (Ren.appLift (ent n) (G.fvRen n)) = G.blk n :=
  (G.exists_fv_blk n).choose_spec

end Prog

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- (R5) Shrinking, ssa.md §4.2: if `Σ | Γ; L ⊢ D` then `Σ⁻ | Γ; L ⊢ D`, where `Σ⁻` is `Σ` with each
`Γ'` restricted to the free variables of its block. -/
theorem Derives.fv (G : Prog P) (h : P.Derives keep par) : G.fvIface.Derives keep par :=
  h.shrink

end Iface

end SSA.Ord
