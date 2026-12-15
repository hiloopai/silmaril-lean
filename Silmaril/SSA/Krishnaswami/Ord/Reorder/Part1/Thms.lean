module

public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Reorder.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Reorder.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem GVar.relab_id {Γ N : Ctx S} {bnd : Option (Lab N) → Ctx S}
    (hb : ∀ n, bnd n = bnd (mapNode (fun _ x => x) n)) ⦃A : S.Ty⦄ (v : GVar Γ N bnd A) :
    GVar.relab (fun _ x => x) hb v = v :=
  GVar.proof_relab_id hb v

theorem GLab.relab_id {N L : Ctx S} ⦃A : S.Ty⦄ (w : GLab N L A) :
    GLab.relab (fun _ x => x) w = w := by
  cases w <;> rfl

/-- A program is itself, with its blocks in the same order. -/
def Prog.Reorder.refl {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P) : G.Reorder G where
  f := fun _ x => x
  g := fun _ x => x
  fg := fun _ _ => rfl
  gf := fun _ _ => rfl
  bnd := fun n => by cases n <;> rfl
  use := fun n => match n with
    | none => Ren.id _
    | some _ => Ren.id _
  useName := fun n A x => by
    cases n <;> exact GVar.relab_id _ _
  jmp := fun n => match n with
    | none => Ren.id _
    | some _ => Ren.id _
  jmpName := fun n A x => by
    cases n <;> exact GLab.relab_id _
  blk := fun n => by
    cases n <;> refine heq_of_eq ?_ <;> simp only [mapNode, Ren.appLift_id, Blk.ren_id]

/-- A block read along two inclusions in turn is the block read along their composite. -/
theorem Blk.ren_comp_of_eq {E Γ₁ Γ₂ Γ₃ Δ J₁ J₂ J₃ : Ctx S} (β : Blk S (E ++ Γ₁) Δ J₁)
    (β' : Blk S (E ++ Γ₂) Δ J₂) (κ₁ : Ren J₁ J₂) (ρ₁ : Ren Γ₁ Γ₂)
    (h : β' = β.ren κ₁ (Ren.appLift E ρ₁)) (κ₂ : Ren J₂ J₃) (ρ₂ : Ren Γ₂ Γ₃) :
    β.ren (κ₁.comp κ₂) (Ren.appLift E (ρ₁.comp ρ₂)) = β'.ren κ₂ (Ren.appLift E ρ₂) := by
  subst h
  rw [Blk.ren_comp, Ren.appLift_comp]

section Tree

variable {N N' : Ctx S}

variable {f : ∀ ⦃A : S.Ty⦄, Var N' A → Var N A} {g : ∀ ⦃A : S.Ty⦄, Var N A → Var N' A}

theorem mapK_mapK (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x) (b : TLab N') :
    mapK g (mapK f b) = b :=
  proof_mapK_mapK gf b

theorem mapK_injective (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x) :
    Function.Injective (mapK f) := fun b b' h => by
  rw [← mapK_mapK gf b, h, mapK_mapK gf]

theorem mapPar_mapK (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
    (par' : TLab N' → Option (TLab N')) (b : TLab N') :
    mapPar f g par' (mapK f b) = (par' b).map (mapK f) :=
  proof_mapPar_mapK gf par' b

theorem anc_mapPar (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
    {par' : TLab N' → Option (TLab N')} {a n : Option (TLab N')}
    (h : Anc par' a n) : Anc (mapPar f g par') (a.map (mapK f)) (n.map (mapK f)) :=
  proof_anc_mapPar gf h

/-- The tree with its labels renamed is a tree with root `main`. -/
theorem rooted_mapPar (fg : ∀ ⦃A : S.Ty⦄ (x : Var N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
    {par' : TLab N' → Option (TLab N')} (h : Rooted par') :
    Rooted (mapPar f g par') := fun b => by
  have := anc_mapPar (f := f) gf (h (mapK g b))
  rwa [Option.map_some, mapK_mapK fg] at this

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

theorem labName_pull {Ks C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N' A}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → GLab N' L A} {μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
    (hμ : ∀ ⦃A : S.Ty⦄ (x : Var Ks A), μ x = GLab.relab f (νK x)) ⦃A : S.Ty⦄ (x : Var (C ++ Ks) A) :
    P.labName C (fun _ c => f (ch c)) μ x =
      GLab.relab f ((P.pulled f use' jmp' un jn).labName C ch νK x) :=
  proof_labName_pull hμ x

theorem scopeName_pull_none {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x)) ⦃A : S.Ty⦄
    (x : Var (ext ([] ++ Γs) (P.bnd none)) A) :
    P.scopeName none ν x =
      GVar.relab f hb ((P.pulled f use' jmp' un jn).scopeName none νΓ x) :=
  proof_scopeName_pull_none hν x

theorem scopeName_pull_some {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x)) (b : Lab N') ⦃A : S.Ty⦄
    (x : Var (ext ([b.1] ++ Γs) (P.bnd (some ⟨b.1, f b.2⟩))) A) :
    P.scopeName (some ⟨b.1, f b.2⟩) ν x =
      GVar.relab f hb ((P.pulled f use' jmp' un jn).scopeName (some b) νΓ x) :=
  proof_scopeName_pull_some hν b x

variable (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
  (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
  (ρu : ∀ n, Ren (P.use (mapNode f n)) (use' n))
  (hu : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use (mapNode f n)) A),
    GVar.relab f hb (un n (ρu n x)) = P.useName (mapNode f n) x)
  (κj : ∀ n, Ren (P.jmp (mapNode f n)) (jmp' n))
  (hj : ∀ n ⦃A : S.Ty⦄ (x : Var (P.jmp (mapNode f n)) A),
    GLab.relab f (jn n (κj n x)) = P.jmpName (mapNode f n) x)
  {par' : TLab N' → Option (TLab N')}

include gf in
theorem pull_hpar {C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N' A}
    {n : Option (TLab N')}
    (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par' ⟨⟨A, ch c⟩, trivial⟩ = n) ⦃A : S.Ty⦄ (c : Var C A) :
    mapPar f g par' ⟨⟨A, f (ch c)⟩, trivial⟩ = n.map (mapK f) := by
  have := mapPar_mapK (f := f) gf par' ⟨⟨A, ch c⟩, trivial⟩
  rw [hpar c] at this
  exact this

include gf in
theorem pull_hinj {C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N' A}
    (hinj : ∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') ⦃A : S.Ty⦄ (c c' : Var C A)
    (h : f (ch c) = f (ch c')) : c = c' :=
  hinj c c' (by rw [← gf (ch c), h, gf])

include fg gf in
theorem pull_hsurj {C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N' A}
    {n : Option (TLab N')}
    (hsurj : ∀ b : TLab N', par' b = n → ∃ c : Var C b.1.1, ch c = b.1.2)
    (b : TLab P.N) (h : mapPar f g par' b = n.map (mapK f)) :
    ∃ c : Var C b.1.1, f (ch c) = b.1.2 := by
  obtain ⟨c, hc⟩ := hsurj (mapK g b) (Option.map_injective (mapK_injective gf) h)
  exact ⟨c, (congrArg (f (A := b.1.1)) hc).trans (fg _)⟩

include hu in
theorem pull_hρ {Γs : Ctx S}
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x)) (m : Option (Lab N'))
    {ρ : Ren (use' m) Γs} (hρ : ∀ ⦃A : S.Ty⦄ (x : Var (use' m) A), νΓ (ρ x) = un m x) ⦃A : S.Ty⦄
    (x : Var (P.use (mapNode f m)) A) : ν (((ρu m).comp ρ) x) = P.useName (mapNode f m) x := by
  show ν (ρ (ρu m x)) = _
  rw [hν, hρ, hu]

include hj in
theorem pull_hκ {Ks C : Ctx S} {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N' A}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → GLab N' L A} {μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A}
    (hμ : ∀ ⦃A : S.Ty⦄ (x : Var Ks A), μ x = GLab.relab f (νK x)) (m : Option (Lab N'))
    {κ : Ren (jmp' m) (C ++ Ks)}
    (hκ : ∀ ⦃A : S.Ty⦄ (x : Var (jmp' m) A),
      (P.pulled f use' jmp' un jn).labName C ch νK (κ x) = jn m x) ⦃A : S.Ty⦄
    (x : Var (P.jmp (mapNode f m)) A) :
    P.labName C (fun _ c => f (ch c)) μ (((κj m).comp κ) x) = P.jmpName (mapNode f m) x := by
  show P.labName C (fun _ c => f (ch c)) μ (κ (κj m x)) = _
  rw [labName_pull (use' := use') (un := un) (jn := jn) hμ, hκ, hj]

/-- A derivation for the reordered interfaces is a derivation for `P`, over the tree with its
labels renamed, in the same scope and labels with the corresponding names. -/
def Der.pull : {Γs : Ctx S} →
    {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A} → {Ks : Ctx S} →
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → (P.pulled f use' jmp' un jn).LabName A} →
    {n : Option ((P.pulled f use' jmp' un jn).KLab fun _ => True)} →
    (P.pulled f use' jmp' un jn).Der (fun _ => True) par' Γs νΓ Ks νK n →
    (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) →
    (∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x)) →
    (μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) →
    (∀ ⦃A : S.Ty⦄ (x : Var Ks A), μ x = GLab.relab f (νK x)) →
    P.Der (fun _ => True) (mapPar f g par') Γs ν Ks μ (n.map (mapK f))
  | _, _, _, _, _, .dom none C ch _ hpar hinj hsurj ρ hρ κ hκ sub, _, hν, _, hμ =>
      Der.dom (P := P) (par := mapPar f g par') none C (fun _ c => f (ch c)) (fun _ _ => trivial)
        (pull_hpar gf hpar) (pull_hinj gf hinj) (pull_hsurj fg gf hsurj)
        ((ρu none).comp ρ) (pull_hρ ρu hu hν none hρ)
        ((κj none).comp κ) (pull_hκ κj hj hμ none hκ)
        fun _ c => (sub c).pull _ (scopeName_pull_none hν) _ (labName_pull hμ)
  | _, _, _, _, _, .dom (some b) C ch _ hpar hinj hsurj ρ hρ κ hκ sub, _, hν, _, hμ =>
      Der.dom (P := P) (par := mapPar f g par') (some (mapK f b)) C (fun _ c => f (ch c))
        (fun _ _ => trivial)
        (pull_hpar gf hpar) (pull_hinj gf hinj) (pull_hsurj fg gf hsurj)
        ((ρu (some b.1)).comp ρ) (pull_hρ ρu hu hν (some b.1) hρ)
        ((κj (some b.1)).comp κ) (pull_hκ κj hj hμ (some b.1) hκ)
        fun _ c => (sub c).pull _ (scopeName_pull_some hν b.1) _ (labName_pull hμ)

end Pull

end Iface

namespace SRgn

variable {Γ L : Ctx S}

/-- (R4) and (R5): `reg(D_β) = β` for the blocks of `β`. -/
theorem reg_blocksDer (β : SRgn S Γ L) : β.blocksDer.reg β.blocks = β.rgn :=
  (Iface.Der.reg_fv β.prog.exact _).trans ((Iface.Der.reg_exact β.prog β.der).trans β.reg_der)

end SRgn

end SSA.Ord
