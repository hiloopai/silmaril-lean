module

public import Silmaril.SSA.ConcurrentSyntax.Defs
import Silmaril.SSA.Krishnaswami.Std.Specs.Thms

/-!
# S12. A transfer of ownership that cannot be erased

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

private def labExit : {k : S.LTy} → CTm T Γ l (.lab k) → I.lab k → Option (I.lab l)
  | _, .stoup, a => some a
  | _, _, _ => none

private def regExit : CTm T Γ l .reg → I.env Γ → Option (I.lab l)
  | .app t v, γ => labExit t (I.val v γ)
  | _, _ => none

private theorem labExit_wk {A : S.Ty} (t : CTm T Γ l (.lab k)) (b : I.lab k) :
    labExit (t.wk (A := A)) b = labExit t b := by cases t <;> rfl

private theorem regExit_wk {A : S.Ty} (r : CTm T Γ l .reg) (γ : I.env Γ) (a : I.ty A) :
    regExit r.wk (γ, a) = regExit r γ := by
  cases r <;> try rfl
  rename_i v t
  change labExit t.wk (I.val v.wk (γ, a)) = labExit t (I.val v γ)
  rw [labExit_wk, I.val_ren, I.renEnv_wk]

private def LabOK (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k)) (M : LTyR T.parts Γ k) :=
  ∀ γ a b, labExit t a = some b → M.at γ a ⊆ L.at γ b

private def RegOK (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (Q : CAssn T Γ) :=
  ∀ γ b, regExit r γ = some b → Q.sat γ ⊆ L.at γ b

private def JumpOK : CJudg T 𝓔 → Prop
  | .lab _ L t M => LabOK L t M
  | .reg _ L r Q _ => RegOK L r Q
  | .eqLab _ L t u M => LabOK L t M ∧ LabOK L u M
  | .eqReg _ L r s Q => RegOK L r Q ∧ RegOK L s Q

variable {Q Q' : CAssn T Γ} {r : CTm T Γ l .reg} {t : CTm T Γ l (.lab k)}
  {M M' : LTyR T.parts Γ k} {L' : LTyR T.parts Γ l}

private theorem reg_sub (h : RegOK L r Q) (hl : SubD L' L) (hq : Q'.Entails Q) : RegOK L' r Q' :=
  fun γ b e _ hw => hl.sound.1 γ b (h γ b e (hq γ hw))

private theorem lab_sub (h : LabOK L t M) (hl : SubD L' L) (hm : SubD M M') : LabOK L' t M' :=
  fun γ a b e _ hw => hl.sound.1 γ b (h γ a b e (hm.sound.1 γ a hw))

private theorem reg_frame (h : RegOK L r Q) (F : CAssn T Γ) : RegOK (L.star F) r (Q.star F) := by
  intro γ b e w hw
  rw [LTyR.at_star]
  obtain ⟨a, f, ha, hf, hj⟩ := hw
  exact ⟨a, f, h γ b e ha, hf, hj⟩

private theorem lab_frame (h : LabOK L t M) (F : CAssn T Γ) : LabOK (L.star F) t (M.star F) := by
  intro γ a b e w hw
  rw [LTyR.at_star] at hw ⊢
  obtain ⟨p, f, hp, hf, hj⟩ := hw
  exact ⟨p, f, h γ a b e hp, hf, hj⟩

private theorem reg_ex {A : S.Ty} {P : CAssn T (A :: Γ)} (h : RegOK L.wk r.wk P) :
    RegOK L r P.ex := by
  rintro γ b e w ⟨a, ha⟩
  have hw := h (γ, a) b ((regExit_wk r γ a).trans e) ha
  simpa only [LTyR.wk, LTyR.at_map] using hw

private theorem lab_app {A : S.Ty} {t : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)}
    {φ : Fx} (h : LabOK L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    RegOK L (.app t v) (P.subst v) := by
  intro γ b e w hw
  change w ∈ P.sat (γ, T.parts.val v γ) at hw
  rw [T.val_eq] at hw
  exact h γ _ b e hw

private theorem reg_or (h : RegOK L r Q) (g : RegOK L r Q') : RegOK L r (Q.or Q') :=
  fun γ b e _ hw => hw.elim (fun a => h γ b e a) (fun a => g γ b e a)

private theorem reg_eff (h : RegOK L r Q) (he : L.set Fx.none = L'.set Fx.none) :
    RegOK L' r Q := by
  intro γ b e
  rw [← LTyR.at_eq_of_set_eq he]
  exact h γ b e

private theorem lab_eff (h : LabOK L t M) (he : L.set Fx.none = L'.set Fx.none)
    (hf : M.set Fx.none = M'.set Fx.none) : LabOK L' t M' := by
  intro γ a b e
  rw [← LTyR.at_eq_of_set_eq he, ← LTyR.at_eq_of_set_eq hf]
  exact h γ a b e

private theorem impossible {A : Type} {a : A} {p : Prop} (e : none = some a) : p := by cases e

-- Track direct exits on both sides of equations to cover eq-effect.
-- A term with a different head has no direct exit.
set_option maxHeartbeats 1000000 in
private theorem jumps {j : CJudg T 𝓔} (d : CDer Sg 𝓔 Ax j) : JumpOK j := by
  induction d
  case stoup => intro γ a b e; cases e; exact fun _ h => h
  case app v _ h => exact lab_app h v
  case congApp v h => exact ⟨lab_app h.1 v, lab_app h.2 v⟩
  case subLab he h => exact lab_sub h (.refl _) he
  case narrowLab he h => exact lab_sub h he (.refl _)
  case meet h g =>
    intro γ a b e w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (fun z => h γ a b e z) (fun z => g γ a b e z)
  case frameLab F h => exact lab_frame h F
  case exLab t _ h =>
    intro γ a b e w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨y, hy⟩ := hw
    have g := h (γ, y) a b ((labExit_wk t a).trans e) hy
    simpa only [LTyR.wk, LTyR.at_map] using g
  case conseq he h => exact reg_sub h (.refl _) he
  case narrowReg he h => exact reg_sub h he (fun _ _ a => a)
  case or h g => exact reg_or h g
  case bot => exact fun _ _ _ _ h => h.elim
  case frameReg F h => exact reg_frame h F
  case exReg h => exact reg_ex h
  case thenReg h => exact reg_eff h (LTyR.set_seq _ _ _).symm
  case thenLab h => exact lab_eff h (LTyR.set_seq _ _ _).symm (LTyR.set_seq _ _ _).symm
  case roInv h =>
    intro γ b e w hw
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    obtain ⟨a, f, ⟨ha, ha'⟩, hf, hj⟩ := hw
    exact ⟨a, f, ⟨h γ b e ha, ha'⟩, hf, hj⟩
  case eqEffectLab _ he _ _ h _ _ => exact lab_eff h rfl he
  case reflReg h => exact ⟨h, h⟩
  case reflLab h => exact ⟨h, h⟩
  case symmReg h => exact ⟨h.2, h.1⟩
  case symmLab h => exact ⟨h.2, h.1⟩
  case transReg h g => exact ⟨h.1, g.2⟩
  case transLab h g => exact ⟨h.1, g.2⟩
  case eqConseq he h => exact ⟨reg_sub h.1 (.refl _) he, reg_sub h.2 (.refl _) he⟩
  case eqNarrowReg he h =>
    exact ⟨reg_sub h.1 he (fun _ _ a => a), reg_sub h.2 he (fun _ _ a => a)⟩
  case eqOr h g => exact ⟨reg_or h.1 g.1, reg_or h.2 g.2⟩
  case eqEx h => exact ⟨reg_ex h.1, reg_ex h.2⟩
  case eqBot => exact ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
  case eqFrameReg F h => exact ⟨reg_frame h.1 F, reg_frame h.2 F⟩
  case effReg he h => exact ⟨reg_eff h.1 he, reg_eff h.2 he⟩
  case eqSubLab he h => exact ⟨lab_sub h.1 (.refl _) he, lab_sub h.2 (.refl _) he⟩
  case eqNarrowLab he h => exact ⟨lab_sub h.1 he (.refl _), lab_sub h.2 he (.refl _)⟩
  case eqFrameLab F h => exact ⟨lab_frame h.1 F, lab_frame h.2 F⟩
  case effLab he hf h => exact ⟨lab_eff h.1 he hf, lab_eff h.2 he hf⟩
  case fixUnique h => exact ⟨h.1, fun _ _ _ e => impossible e⟩
  all_goals try apply And.intro
  all_goals first | assumption | exact fun _ _ e => impossible e | exact fun _ _ _ e => impossible e

/-- Every typing of a direct jump, even using equation-to-effect transfer,
    entails the instantiated exit assertion. -/
theorem direct_jump {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {μ : Mode} {v : Tm S .pure Γ A} {ε : 𝓔.E Γ}
    (h : CDer Sg 𝓔 Ax (.reg μ (.arr A P φ) (.app .stoup v) Q ε)) :
    Q.Entails (P.subst v) := by
  intro γ w hw
  change w ∈ P.sat (γ, T.parts.val v γ)
  rw [T.val_eq]
  exact jumps h γ _ rfl hw

/-- Exhale a heap cell and jump to an exit that requires the empty resource.
    The ghost result is unused. Even total typing of the original gives neither
    partial typing nor a refined equation for its syntactically valid erasure. -/
theorem exhale_separates (a : 𝔸) (Sg : Specs (Std.model 𝔸)) (𝓔 : CEffAlg (Std.thr 𝔸))
    (Ax : CAx (Std.thr 𝔸)) :
    ∃ (H : Assn (Std.model 𝔸) [.unit, .base .loc])
      (U : CAssn (Std.thr 𝔸) [.base .loc]),
      let r := CTm.exhale (T := Std.thr 𝔸) .unit H (.app .stoup .unit)
      let u : Reg Std.sig [.base .loc] (.arr .unit) := .app .stoup .unit
      let K : LTyR (Std.thr 𝔸).parts [.base .loc] (.arr .unit) := .arr _ .emp Fx.one
      (U.sat (PUnit.unit, a)).Nonempty ∧ r.erase = some u ∧
      CDer Sg 𝓔 Ax (.reg .tot K r U (𝓔.seq 𝓔.exhale 𝓔.one)) ∧
      (∀ μ ε, ¬ CDer Sg 𝓔 Ax (.reg μ K (u.emb _) U ε)) ∧
      (∀ b, ¬ CDer Sg 𝓔 Ax (.eqReg b K r (u.emb _) U)) := by
  let H : Assn (Std.model 𝔸) [.unit, .base .loc] :=
    Std.pt (.var (.s .z)) (.pop (Std.SPOp.num 0) .unit)
  let U := (liftA (Std.thr 𝔸) (H.subst .unit)).star .emp
  let z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸) := ((Heap.single a (.num 0), emp), emp)
  have hz : z ∈ U.sat (PUnit.unit, a) := by
    refine ⟨z, emp, ⟨?_, rfl, rfl⟩, rfl, join_emp z⟩
    simp [z, H, Assn.subst, Std.pt, Ref.Model.val, Ref.Model.var, Std.pop]
  have hn : z ≠ emp := fun e => Finset.singleton_ne_empty a (congrArg (fun a => a.1.1.dom) e)
  refine ⟨H, U, ⟨z, hz⟩, rfl, ?_, ?_, ?_⟩
  · apply CDer.exhale .tot .unit
    · rintro γ _ _ _ _ _ _ _ j k rfl rfl
      exact ⟨rfl, join_cancel j k⟩
    · exact .conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ h => h.1)
  · intro μ ε d
    exact hn (direct_jump d _ hz)
  · intro b d
    exact hn ((jumps d).2 (PUnit.unit, a) PUnit.unit rfl hz)

end SSA.ConcurrentSyntax.Proofs
