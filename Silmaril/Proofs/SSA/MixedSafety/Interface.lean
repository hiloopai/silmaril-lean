module

public import Silmaril.SSA.MixedSafety.Interface.Defs
public import Silmaril.SSA.MixedSafety.Stage.Thms
public import Silmaril.SSA.MixedSafety.CellTest.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Ref
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : ModelD16 𝔸 S (State 𝔸 F)} (T : ThrModelD16 I)
  (f : ActSig.Hom 𝔸 (actSigOf S I.base) (Atomic.asig 𝔸))
  (sem : RSem 𝔸 (Atomic.CMem 𝔸 F) T.Fml) (app : F → Val 𝔸 → T.Fml)

private theorem mapped (A : S.Ty) (P : Fam 𝔸 (I.ty A) (State 𝔸 F))
    (V : RA.View 𝔸) (m : Atomic.CMem 𝔸 F) :
    ((parts 𝔸 F I.ty).restrict (ghostMap I.ty (State 𝔸 F) f).withView).step
      ⟨.inr (.observe A), (P, V)⟩ m =
      (read P (physical F m.1)).map fun b => {Res.mk ∅ ((b, V), m)} := by
  unfold parts
  rw [ghostMach_restrict]
  exact ghost_reply I.ty _ _ _ state_w1 (.observe A) P V m

/-- Decision 68 on the actual stage. The signature map is arbitrary.
No assumption on the continuation beyond the typed rule is used. -/
theorem aPart_observe : ObserveWhen (aPart T f sem app) (fun _ P => NoCell P) := by
  apply observeWhen T (see := physical F ∘ Prod.fst)
  · exact fun _ _ _ hj => logical_join hj
  · exact fun _ => rfl
  · exact fun _ _ hn m b hr => noCell_visible hn _ m.2 b hr
  · exact mapped f

private theorem invisible (m : Mem 𝔸) :
    read ((needsCell I).fam ()) (physical F m) = none := by
  change read _ (RAV.erase m, FMap.empty) = _
  rw [cell_reply]
  simp

/-- With unrestricted families, the released Observe field fails for
this very holding judgement. Any one full cell suffices. -/
theorem aPart_not_observe (q : F) (a : 𝔸) (V : RA.View 𝔸) :
    ¬ (aPart T f sem app).Observe := by
  let m : Atomic.CMem 𝔸 F := (emp, FMap.single a (ACell.full q 0))
  refine cell_failure T (V := V) (m := m) (cur_emp V) ?_ rfl ?_
  · exact Finset.singleton_nonempty a
  · rw [mapped, invisible]
    rfl

/-- Giving the logical machine access to cells instead breaks fault
reflection. No choice of the memory map can repair this comparison. -/
theorem no_beside_logical (I : ModelD16 𝔸 S (State 𝔸 F)) (q : F) (a : 𝔸) (V : RA.View 𝔸) :
    ¬ Nonempty (Beside (pool 𝔸 F I.ty)
      (ghostMach I.ty (Atomic.machC 𝔸 F) logical (auxiliary 𝔸 F))) := by
  rintro ⟨B⟩
  let c := FMap.single a (ACell.full q 0)
  let m : Atomic.CMem 𝔸 F := (emp, c)
  have hr : read ((needsCell I).fam ()) (logical m) = some () := by
    change read _ (RAV.erase emp, c) = _
    rw [cell_reply, ite_eq_left (show c.dom.Nonempty from Finset.singleton_nonempty a)]
  let P := (needsCell I).fam ()
  have h := B.fault (zm := m) (a := ⟨.inr (.observe .unit), (P, V)⟩)
  unfold pool at h
  erw [ghost_reply I.ty _ _ _ state_w1, ghost_reply I.ty _ _ _ state_w1] at h
  simp only [reply, P] at h
  erw [hr, invisible] at h
  exact h (Option.some_ne_none _) rfl

/-- A valid typed region starts a good physical pool on its actual
denotation. Existing atomic cells are allowed if their invariant
already holds. Preservation alone requires no injectivity. -/
theorem region_good [Nonempty T.Fml] (hb : f.RetBij)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
    {r : CTm9BA T Γ ξ l .reg} (hr : (aPart T f sem app).ValidReg L r P)
    {γ : I.env Γ} {V : RA.View 𝔸} {p : LPart 𝔸 (Atomic.CMem 𝔸 F) T.Fml}
    {x g gx z : Atomic.APart 𝔸 F T.Fml} {D : Finset 𝔸}
    (hP : (aPart T f sem app).er (V, p) ∈ P.sat γ)
    (hγ : supp (𝔸 := 𝔸) γ ⊆ D) (hK : (aPart T f sem app).Kn D (V, p))
    (hi : Atomic.AtInv sem app x z.1) (hx : Join x g gx) (hj : Join p.1 gx z)
    (hh : z.2.1 = FMap.empty) (hl : z.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    let c := Tree.relabel (ghostMap I.ty (State 𝔸 F) f) (ghostMap_retBij hb) (r.den γ)
    ∃ d, AGoodG I.ty sem app (fun _ => {y |
      (y.1, (logical y.2.2.1, y.2.2.2)) ∈ postP (L.at γ) p.2 ∧ Cur y.2.1 y.2.2.1.1})
      (fun _ => ∅) g D (St.init (Tree.forget c)) (Views.init V) z.1.1 d z := by
  have hs := hr γ (V, p) hP D hγ hK
  change RSafeX _ _ _ _ _ D V (r.den γ) p.1 at hs
  have hm := relabel_safe (ghostMap_retBij hb) hs
  let qf : 𝔸 → T.Fml := fun _ => Classical.arbitrary T.Fml
  exact ⟨_, Good.init (W := stageWorld I.ty sem app) qf qf hm hi hx hj hh hl hz⟩

end Silmaril.Proofs.SSA.MixedSafety
