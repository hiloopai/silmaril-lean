module

public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Reorder.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

section Pull

variable {Γ L : Ctx S} {P : Iface S Γ L} {N' : Ctx S}
  {f : ∀ ⦃A : S.Ty⦄, Var N' A → Var P.N A} {g : ∀ ⦃A : S.Ty⦄, Var P.N A → Var N' A}
  {use' jmp' : Option (Lab N') → Ctx S}
  {un : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (use' n) A →
    GVar Γ N' (fun n => P.bnd (mapNode f n)) A}
  {jn : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (jmp' n) A → GLab N' L A}

variable {hb : ∀ n : Option (Lab N'), P.bnd (mapNode f n) = P.bnd (mapNode f n)}

variable (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
  (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
  (ρu : ∀ n, Ren (P.use (mapNode f n)) (use' n))
  (hu : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use (mapNode f n)) A),
    GVar.relab f hb (un n (ρu n x)) = P.useName (mapNode f n) x)
  (κj : ∀ n, Ren (P.jmp (mapNode f n)) (jmp' n))
  (hj : ∀ n ⦃A : S.Ty⦄ (x : Var (P.jmp (mapNode f n)) A),
    GLab.relab f (jn n (κj n x)) = P.jmpName (mapNode f n) x)
  {par' : TLab N' → Option (TLab N')}

theorem Der.proof_reg_pull (G : Prog P) (G' : Prog (P.pulled f use' jmp' un jn))
    (hG : ∀ n, HEq (G'.blk n) ((G.blk (mapNode f n)).ren (κj n) (Ren.appLift _ (ρu n))))
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → (P.pulled f use' jmp' un jn).VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → (P.pulled f use' jmp' un jn).LabName A}
    {n : Option ((P.pulled f use' jmp' un jn).KLab fun _ => True)}
    (d : (P.pulled f use' jmp' un jn).Der (fun _ => True) par' Γs νΓ Ks νK n)
    (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A)
    (hν : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν x = GVar.relab f hb (νΓ x))
    (μ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A)
    (hμ : ∀ ⦃A : S.Ty⦄ (x : Var Ks A), μ x = GLab.relab f (νK x)) :
    HEq ((d.pull fg gf ρu hu κj hj ν hν μ hμ).reg G) (d.reg G') := by
  induction d with
  | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ hκ sub ih =>
    rcases n with _ | b
    · refine heq_of_eq ?_
      have hβ : (G.blk none).ren ((κj none).comp κ) (Ren.appLift (ent (none : P.Node))
            ((ρu none).comp ρ)) =
          (G'.blk none).ren κ (Ren.appLift (ent (none : Option (Lab N'))) ρ) :=
        Blk.ren_comp_of_eq (E := []) (G.blk none) (G'.blk none) (κj none) (ρu none)
          (eq_of_heq (hG none)) κ ρ
      have hW : (fun (A : S.Ty) (c : Var C A) =>
            ((sub c).pull fg gf ρu hu κj hj (P.scopeName none ν) (scopeName_pull_none hν)
              (P.labName C (fun _ c => f (ch c)) μ) (labName_pull hμ)).reg G) =
          fun (A : S.Ty) (c : Var C A) => (sub c).reg G' := by
        funext A c
        exact eq_of_heq (ih c _ _ _ _)
      show ((G.blk none).ren ((κj none).comp κ) (Ren.appLift (ent (none : P.Node))
            ((ρu none).comp ρ))).lets.plug
          (.wh C ((G.blk none).ren ((κj none).comp κ) (Ren.appLift (ent (none : P.Node))
            ((ρu none).comp ρ))).tmr.rgn
            fun A c => ((sub c).pull fg gf ρu hu κj hj (P.scopeName none ν)
              (scopeName_pull_none hν) (P.labName C (fun _ c => f (ch c)) μ)
              (labName_pull hμ)).reg G) =
        ((G'.blk none).ren κ (Ren.appLift (ent (none : Option (Lab N'))) ρ)).lets.plug
          (.wh C ((G'.blk none).ren κ (Ren.appLift (ent (none : Option (Lab N'))) ρ)).tmr.rgn
            fun A c => (sub c).reg G')
      rw [hβ, hW]
      rfl
    · refine heq_of_eq ?_
      have hβ : (G.blk (some ⟨b.1.1, f b.1.2⟩)).ren ((κj (some b.1)).comp κ)
            (Ren.appLift [b.1.1] ((ρu (some b.1)).comp ρ)) =
          (G'.blk (some b.1)).ren κ (Ren.appLift [b.1.1] ρ) :=
        Blk.ren_comp_of_eq (E := [b.1.1]) (G.blk (some ⟨b.1.1, f b.1.2⟩)) (G'.blk (some b.1))
          (κj (some b.1)) (ρu (some b.1)) (eq_of_heq (hG (some b.1))) κ ρ
      have hW : (fun (A : S.Ty) (c : Var C A) =>
            ((sub c).pull fg gf ρu hu κj hj (P.scopeName (some ⟨b.1.1, f b.1.2⟩) ν)
              (scopeName_pull_some hν b.1) (P.labName C (fun _ c => f (ch c)) μ)
              (labName_pull hμ)).reg G) =
          fun (A : S.Ty) (c : Var C A) => (sub c).reg G' := by
        funext A c
        exact eq_of_heq (ih c _ _ _ _)
      show ((G.blk (some ⟨b.1.1, f b.1.2⟩)).ren ((κj (some b.1)).comp κ)
            (Ren.appLift [b.1.1] ((ρu (some b.1)).comp ρ))).lets.plug
          (.wh C ((G.blk (some ⟨b.1.1, f b.1.2⟩)).ren ((κj (some b.1)).comp κ)
            (Ren.appLift [b.1.1] ((ρu (some b.1)).comp ρ))).tmr.rgn
            fun A c => ((sub c).pull fg gf ρu hu κj hj (P.scopeName (some ⟨b.1.1, f b.1.2⟩) ν)
              (scopeName_pull_some hν b.1) (P.labName C (fun _ c => f (ch c)) μ)
              (labName_pull hμ)).reg G) =
        ((G'.blk (some b.1)).ren κ (Ren.appLift [b.1.1] ρ)).lets.plug
          (.wh C ((G'.blk (some b.1)).ren κ (Ren.appLift [b.1.1] ρ)).tmr.rgn
            fun A c => (sub c).reg G')
      rw [hβ, hW]
      rfl

end Pull

end Iface

/-- `Prog.Reorder.reg_eqv` with the reordered interfaces given by their fields, so that the
equation between the types of the bound variables can be substituted. -/
theorem proof_reg_eqv_of_fields {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P) (N' : Ctx S)
    (use' bnd' jmp' : Option (Lab N') → Ctx S)
    (un : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (use' n) A → GVar Γ N' bnd' A)
    (jn : ∀ (n : Option (Lab N')) ⦃A : S.Ty⦄, Var (jmp' n) A → GLab N' L A)
    (G' : Prog (⟨N', use', bnd', jmp', un, jn⟩ : Iface S Γ L))
    (f : ∀ ⦃A : S.Ty⦄, Var N' A → Var P.N A) (g : ∀ ⦃A : S.Ty⦄, Var P.N A → Var N' A)
    (fg : ∀ ⦃A : S.Ty⦄ (x : Var P.N A), f (g x) = x)
    (gf : ∀ ⦃A : S.Ty⦄ (x : Var N' A), g (f x) = x)
    (hb : ∀ n, bnd' n = P.bnd (mapNode f n))
    (ρu : ∀ n, Ren (P.use (mapNode f n)) (use' n))
    (hu : ∀ n ⦃A : S.Ty⦄ (x : Var (P.use (mapNode f n)) A),
      GVar.relab f hb (un n (ρu n x)) = P.useName (mapNode f n) x)
    (κj : ∀ n, Ren (P.jmp (mapNode f n)) (jmp' n))
    (hj : ∀ n ⦃A : S.Ty⦄ (x : Var (P.jmp (mapNode f n)) A),
      GLab.relab f (jn n (κj n x)) = P.jmpName (mapNode f n) x)
    (hG : ∀ n, HEq (G'.blk n) ((G.blk (mapNode f n)).ren (κj n) (Ren.appLift _ (ρu n))))
    {par : P.KLab (fun _ => True) → Option (P.KLab fun _ => True)}
    {par' : TLab N' → Option (TLab N')} (hroot : Rooted par) (hroot' : Rooted par')
    (d : P.Der (fun _ => True) par Γ P.inpName L P.exitName none)
    (d' : (⟨N', use', bnd', jmp', un, jn⟩ : Iface S Γ L).Der (fun _ => True) par' Γ
      (fun _ x => .inp x) L (fun _ x => .exit x) none) :
    Rgn.Eqv (d.reg G) (d'.reg G') := by
  obtain rfl : bnd' = fun n => P.bnd (mapNode f n) := funext hb
  have e : (d'.pull fg gf ρu hu κj hj P.inpName (fun _ _ => rfl) P.exitName
      (fun _ _ => rfl)).reg G = d'.reg G' :=
    eq_of_heq (Iface.Der.proof_reg_pull fg gf ρu hu κj hj G G' hG d' P.inpName (fun _ _ => rfl)
      P.exitName (fun _ _ => rfl))
  rw [← e]
  exact Iface.Der.reg_eqv_general hroot (rooted_mapPar fg gf hroot') d _

end SSA.Ord
