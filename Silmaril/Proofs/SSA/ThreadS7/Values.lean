module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.ConcurrentSyntax.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.ThreadS7.Actions

/-! # Reintroducing a value binder can invalidate global checks

New tests of Neel Krishnaswami's pinned calculus. The induction
extends the observation test in `ConcurrentSyntax` to jumps into an
abstraction and to nested observations. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref
open ConcurrentSyntax (bit checks check_typing splitSum)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ Δ : Ctx S} {l : S.LTy} {A B : S.Ty} {μ : Mode}
  {P : CAssn T Γ} {ε : E.E Γ}

private inductive Direct : {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → Prop
  | jump {A : S.Ty} (v : Tm S .pure Γ A) : Direct (.app .stoup v)

private def Chain : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → Prop
  | _, _, _, .lam r | _, _, _, .app r _ => Chain r
  | _, _, _, .slet t r => Direct r → Chain t
  | _, _, _, .observe _ Q r => (∀ γ, (Q.fam γ).Functional) ∧ Chain r
  | _, _, _, _ => True

private theorem lift_surj {ρ : Ren Γ Δ} (h : Function.Surjective (I.renEnv ρ)) :
    Function.Surjective (I.renEnv (ρ.lift (A := A))) := by
  rintro ⟨γ, x⟩
  obtain ⟨δ, rfl⟩ := h γ
  exact ⟨(δ, x), I.renEnv_lift ρ δ x⟩

private theorem unrename {p : S.CTy} (r : CTm T Γ l p) (ρ : Ren Γ Δ)
    (h : Function.Surjective (I.renEnv ρ)) (g : Chain (r.ren ρ)) : Chain r := by
  induction r generalizing Δ <;> try exact trivial
  case app ih => exact ih _ h g
  case lam ih => exact ih _ (lift_surj h) g
  case slet ih _ =>
    intro hd
    cases hd with
    | jump v => exact ih _ h (g (.jump (v.ren ρ)))
  case observe Q r ih =>
    refine ⟨?_, ih _ (lift_surj h) g.2⟩
    intro γ
    obtain ⟨δ, rfl⟩ := h γ
    have e : (Q.ren ρ.lift).fam δ = Q.fam (I.renEnv ρ δ) := by
      apply Fam.ext
      funext a
      change Q.sat (I.renEnv ρ.lift (δ, a)) = _
      rw [I.renEnv_lift]
      rfl
    rw [← e]
    exact g.1 δ

private def Inspect : CJudg T E → Prop
  | .reg _ _ r Q _ => ∀ γ w, w ∈ Q.sat γ → Chain r
  | .lab _ _ t M => ∀ γ x w, w ∈ M.at γ x → Chain t
  | _ => True

private theorem inspect {j : CJudg T E} (d : CDer Sg E Ax j) : Inspect j := by
  induction d <;> try exact trivial
  all_goals try assumption
  all_goals try exact fun _ _ _ => trivial
  all_goals try exact fun _ _ _ _ => trivial
  case app v _ ih => exact fun γ w h => ih γ (T.parts.val v γ) w h
  case lam ih => exact fun γ a w h => ih (γ, a) w h
  case sletLab => intro γ x w h hd; cases hd
  case sletReg M P t r ε b d ih _ =>
    intro γ w h hd
    cases hd with
    | jump v =>
      cases M
      exact ih γ (T.parts.val v γ) w (ConcurrentSyntax.direct_jump d γ h)
  case observe e hf _ ih => exact fun γ w h => ⟨hf, ih (γ, T.parts.val e γ) w ⟨h, rfl⟩⟩
  case bot => exact fun _ _ h => h.elim
  case conseq hp ih => exact fun γ w h => ih γ w (hp γ h)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case frameReg ih =>
    rintro γ _ ⟨p, _, hp, _⟩
    exact ih γ p hp
  case roInv ih =>
    rintro γ _ ⟨p, _, hp, _⟩
    exact ih γ p hp.1
  case exReg r _ _ ih =>
    rintro γ w ⟨a, ha⟩
    exact unrename r Ren.wk (fun θ => ⟨(θ, a), I.renEnv_wk θ a⟩) (ih _ w ha)
  case subLab h ih => exact fun γ x w hw => ih γ x w (h.sound.1 γ x hw)
  case meet h g =>
    intro γ x w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ x w) (g γ x w)
  case frameLab ih =>
    intro γ x w hw
    rw [LTyR.at_star] at hw
    obtain ⟨p, _, hp, _⟩ := hw
    exact ih γ x p hp
  case exLab r _ ih =>
    intro γ x w hw
    rw [LTyR.at_ex] at hw
    obtain ⟨a, ha⟩ := hw
    exact unrename r Ren.wk (fun θ => ⟨(θ, a), I.renEnv_wk θ a⟩) (ih _ x w ha)
  case thenLab ih =>
    intro γ x w hw
    rw [LTyR.at_seq] at hw
    exact ih γ x w hw
  case eqEffectLab h _ _ ih _ _ =>
    intro γ x w hw
    rw [← LTyR.at_set _ Fx.none, ← h, LTyR.at_set] at hw
    exact ih γ x w hw

/-- Substitution can turn the observation into a functional one. -/
theorem agree_subst (u v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (agree T u v).subst σ = agree T (u.subst σ) (v.subst σ) := by
  have h : ((Assn.eqTop u).or (Assn.eqTop v) : Assn I (A :: Γ)).substS σ.lift =
      (Assn.eqTop (u.subst σ)).or (Assn.eqTop (v.subst σ)) := by
    apply Assn.ext
    rintro ⟨δ, a⟩
    dsimp only [Assn.substS, Assn.map]
    rw [I.substEnv_lift]
    simp only [Assn.or, Assn.eqTop, Assn.pure, I.val_subst]
  simp only [agree, CTm.subst, h, Tm.subst]

private theorem global {u v : Tm S .pure Γ A} (γ : I.env Γ)
    (h : (((Assn.eqTop u).or (Assn.eqTop v) : Assn I (A :: Γ)).fam γ).Functional) :
    I.val u γ = I.val v γ :=
  h (join_emp (emp : W)) (join_emp (emp : W)) (.inl rfl) (.inr rfl)

/-- When the check passes, the observation is typed on every input, in total mode. -/
theorem agree_total {u v : Tm S .pure Γ A} (eq : ∀ γ, I.val u γ = I.val v γ) :
    CDer Sg E Ax (.reg .tot (.arr .unit .top Fx.one) (agree T u v) P (E.seq E.observe E.one)) := by
  let Q : Assn I (A :: Γ) := (Assn.eqTop u).or (Assn.eqTop v)
  have hf : ∀ γ, (Q.fam γ).Functional := by
    intro γ _ _ _ _ _ a b _ _ h g
    change a = I.val u γ ∨ a = I.val v γ at h
    change b = I.val u γ ∨ b = I.val v γ at g
    rw [eq] at h g
    exact (h.elim id id).trans (g.elim id id).symm
  apply CDer.conseq .tot (P := (liftA T (Q.subst u)).star .top)
  · exact .observe _ u hf (.conseq _ (.app _ (.stoup _) .unit (Fx.one_le _)) (fun _ _ _ => trivial))
  · exact fun _ w _ => ⟨emp, w, ⟨Or.inl rfl, rfl, rfl⟩, trivial, join_comm (join_emp _)⟩

/-- A single live input forces global agreement, at any mode, exit and grade. -/
theorem agree_requires {u v : Tm S .pure Γ A} {L : LTyR T.parts Γ (.arr .unit)}
    (d : CDer Sg E Ax (.reg μ L (agree T u v) P ε)) (live : ∃ γ, (P.sat γ).Nonempty) :
    ∀ γ, I.val u γ = I.val v γ := by
  obtain ⟨δ, p, hp⟩ := live
  exact fun γ => global γ ((inspect d δ p hp).1 γ)

/-- The same specialized observation refutes five reverse directions.
Both branches of the sum use the same body. The observation expansion
uses an independently functional and available witness. -/
theorem binder_expansions_fail (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let v : Tm S .pure [] (bit S) := .inl .unit
    let r := agree T (.var .z) v.wk
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    CLaw E Ax (CDer Sg E Ax) false L (.observe (bit S) (Assn.eqTop v) r) (r.subst₁ v) .top ∧
    CDer Sg E Ax (.reg .tot L (r.subst₁ v) .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (.app (.lam r) v) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.let_ v r) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.case (.inl v) r r) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.case (.inr v) r r) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.observe (bit S) (Assn.eqTop v) r) .top ε) := by
  intro v r L
  refine ⟨.observe v r ?_ ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ h g
    exact h.trans g.symm
  · exact fun _ w _ => ⟨emp, w, ⟨rfl, rfl, rfl⟩, trivial, join_comm (join_emp _)⟩
  · rw [show r = agree T (.var .z) v.wk from rfl, CTm.subst₁, agree_subst]
    exact agree_total (fun γ => by simp [v, Tm.subst, Subst.cons, Tm.wk, Tm.ren, Tm.up_pure])
  · intro μ ε
    have bad : ¬ checks r (PUnit.unit, Sum.inl PUnit.unit) := by
      intro g
      have e := global _ (g (PUnit.unit, Sum.inr PUnit.unit))
      simp [v, Tm.wk, Tm.ren, Model.val, Model.var] at e
    refine ⟨fun d => bad (inspect d PUnit.unit emp trivial).1,
      fun d => bad (check_typing d PUnit.unit ⟨emp, trivial⟩), ?_, ?_,
      fun d => bad (inspect d PUnit.unit emp trivial).2.1⟩
    all_goals
      intro d
      have g := check_typing d PUnit.unit ⟨emp, trivial⟩
      simp only [checks, Model.val, Sum.elim_inl, Sum.elim_inr] at g
      exact bad g

/-- Even duplicating a constant read-only jump can lose all typings.
The two distinct binders make the global observation test fail. -/
theorem duplicate_expand_fails (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let c : CTm T [] (.arr (bit S)) .reg := .app .stoup (.inl .unit)
    let r : CTm T [bit S, bit S] (.arr .unit) .reg := agree T (.var .z) (.var (.s .z))
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    let s := CTm.slet (.lam (.slet (.lam r) c.wk)) c
    let t := CTm.slet (.lam (r.subst₁ (.var .z))) c
    CLaw E Ax (CDer Sg E Ax) false L s t .top ∧
    CDer Sg E Ax (.reg .tot L t .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L s .top ε) := by
  intro c r L s t
  refine ⟨.duplicate (Q := .top) r ?_ (E.pred_one _), ?_, ?_⟩
  · exact .app _ (.stoup _) (.inl .unit) (Fx.one_le _)
  · have g : CDer Sg E Ax (.reg .tot L.wk (r.subst₁ (.var .z)) .top
        (E.wk (E.seq E.observe E.one))) := by
      rw [E.wk_eq, E.subst_seq, E.subst_observe, E.subst_one,
        show r = agree T (.var .z) (.var (.s .z)) from rfl, CTm.subst₁, agree_subst]
      exact agree_total (fun _ => rfl)
    exact .sletReg _ (.lam _ g) (.app _ (.stoup _) (.inl .unit) (E.fx_wk _))
  · intro μ ε d
    have h := inspect d PUnit.unit emp trivial (.jump (.inl .unit)) (.jump (.inl .unit))
    have e := global _ (h.1 ((PUnit.unit, Sum.inl PUnit.unit), Sum.inr PUnit.unit))
    simp [Model.val, Model.var] at e

/-- The same pair match is the left endpoint of product β and product η. -/
theorem pair_expansions_fail (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let b : Tm S .pure [] (bit S) := .inl .unit
    let v := Tm.pair b .unit
    let r := agree T (.var .z) v.wk
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    (r.subst Subst.pair).subst₂ b .unit = r.subst₁ v ∧
    CDer Sg E Ax (.reg .tot L (r.subst₁ v) .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (.letpair v (r.subst Subst.pair)) .top ε) := by
  intro b v r L
  refine ⟨?_, ?_, ?_⟩
  · simp [r, CTm.subst₂, CTm.subst₁, agree_subst, Tm.subst, Subst.pair, Subst.cons,
      v, b, Tm.wk, Tm.ren, Tm.up_pure]
  · rw [show r = agree T (.var .z) v.wk from rfl, CTm.subst₁, agree_subst]
    exact agree_total (fun γ => by simp [v, b, Tm.subst, Subst.cons, Tm.wk, Tm.ren, Tm.up_pure])
  · intro μ ε d
    have h := check_typing d PUnit.unit ⟨emp, trivial⟩
    simp only [r, agree_subst] at h
    simp only [checks, agree] at h
    have e := global _ (h ((PUnit.unit, Sum.inr PUnit.unit), PUnit.unit))
    simp [v, b, Tm.wk, Tm.ren, Subst.pair, Subst.cons, Tm.subst, Tm.up_pure, Model.val, Model.var] at e

/-- Sum η expansion exposes unused values in the selected summand. -/
theorem split_expansion_fails (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let v : Tm S .pure [] (.sum (bit S) .unit) := .inl (.inl .unit)
    let r := agree T (.var .z) v.wk
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    CDer Sg E Ax (.reg .tot L (r.subst₁ v) .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (splitSum v r) .top ε) := by
  intro v r L
  constructor
  · rw [show r = agree T (.var .z) v.wk from rfl, CTm.subst₁, agree_subst]
    exact agree_total (fun γ => by simp [v, Tm.subst, Subst.cons, Tm.wk, Tm.ren, Tm.up_pure])
  · intro μ ε d
    have h := check_typing d PUnit.unit ⟨emp, trivial⟩
    simp only [splitSum, r, CTm.substTop, agree_subst] at h
    simp only [checks, agree, v, Model.val, Sum.elim_inl] at h
    have e := global _ (h (PUnit.unit, Sum.inr PUnit.unit))
    simp [Tm.wk, Tm.ren, Subst.cons, Tm.subst, Tm.up_pure, Model.val, Model.var] at e

/-- A single input restriction separates the two sides of sum η contraction
and of local value replacement. Both sources are total. -/
theorem split_contraction_fails (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let v : Tm S .pure [bit S] (bit S) := .var .z
    let b : Tm S .pure [bit S] (bit S) := .inl .unit
    let r := agree T (.var .z) b.wk
    let Q : CAssn T [bit S] := Assn.eq v b
    let L := LTyR.arr (I := T.parts) (Γ := [bit S]) .unit .top Fx.one
    (∃ γ, (Q.sat γ).Nonempty) ∧ (∀ γ, (Q.sat γ).Nonempty → I.val v γ = I.val b γ) ∧
    CDer Sg E Ax (.reg .tot L (splitSum v r) Q (E.join (E.seq E.observe E.one) E.one)) ∧
    CDer Sg E Ax (.reg .tot L (r.subst₁ b) Q (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (r.subst₁ v) Q ε) := by
  intro v b r Q L
  have live : ∃ γ, (Q.sat γ).Nonempty := by
    refine ⟨(PUnit.unit, Sum.inl PUnit.unit), emp, ?_⟩
    change T.parts.val v _ = T.parts.val b _
    simp [v, b, Model.val, Model.var]
  refine ⟨live, ?_, .case _ ?_ ?_, ?_, ?_⟩
  · rintro γ ⟨_, h⟩
    change T.parts.val v γ = T.parts.val b γ at h
    simpa only [T.val_eq] using h
  · rw [show r = agree T (.var .z) b.wk from rfl, CTm.substTop, agree_subst, E.wk_eq,
      E.subst_seq, E.subst_observe, E.subst_one]
    apply agree_total
    rintro ⟨γ, ⟨⟩⟩
    simp [b, Tm.subst, Subst.cons, Tm.wk, Tm.ren, Tm.up_pure, Model.val, Model.var]
  · rw [E.wk_one]
    refine .conseq _ (.bot _) ?_
    rintro ⟨γ, x⟩ _ ⟨h, g⟩
    change T.parts.val v γ = T.parts.val b γ at h
    change T.parts.val v γ = Sum.inr x at g
    simp [b, Model.val] at h
    cases h.symm.trans g
  · rw [show r = agree T (.var .z) b.wk from rfl, CTm.subst₁, agree_subst]
    exact agree_total (fun γ => by simp [b, Tm.subst, Subst.cons, Tm.wk, Tm.ren, Tm.up_pure])
  · intro μ ε d
    rw [show r = agree T (.var .z) b.wk from rfl, CTm.subst₁, agree_subst] at d
    have h := agree_requires d live (PUnit.unit, Sum.inr PUnit.unit)
    simp [v, b, Tm.subst, Subst.cons, Tm.wk, Tm.ren, Tm.up_pure, Model.val, Model.var] at h

/-- Reading a known cell specializes the continuation. Reintroducing
the read exposes another possible value to a global observation check. -/
theorem read_expansion_fails {Ξ : Ctx Std.sig} (a : Tm Std.sig .pure Ξ (.base .loc))
    (γ : (Std.model 𝔸).env Ξ) :
    let T := Std.thr 𝔸
    let P := liftA T (Std.pt a (Std.numT 0))
    let r := agree T (.var .z) (Std.numT 0)
    let L := LTyR.arr (I := T.parts) (Γ := Ξ) .unit .top Fx.one
    Std.ax 𝔸 L (.op Std.SEOp.read a r) (r.subst₁ (Std.numT 0)) P ∧
    CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸)
      (.reg .tot L (r.subst₁ (Std.numT 0)) P (Fx.one.both Fx.one)) ∧
    ∀ μ ε, ¬ CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸) (.reg μ L (.op Std.SEOp.read a r) P ε) := by
  intro T P r L
  refine ⟨.read a _ r (fun _ w hw => ⟨w, emp, hw, trivial, join_emp w⟩), ?_, ?_⟩
  · rw [show r = agree T (.var .z) (Std.numT 0) from rfl, CTm.subst₁, agree_subst]
    exact agree_total (E := Std.eff 𝔸) (fun _ => by simp [Std.numT, Tm.subst, Subst.cons, Tm.up_pure])
  · intro μ ε d
    have g := (read_observe_iff a r).mp d
    let w : LPart 𝔸 (Heap 𝔸) T.Fml := ((Heap.single ((Std.model 𝔸).val a γ) ((Std.model 𝔸).val (Std.numT 0) γ), emp), .none)
    have ok := (inspect g γ w ⟨rfl, rfl, rfl⟩).2.1
    have e := global _ (ok (γ, Val.num 1))
    erw [Std.val_var_z, Std.val_numT] at e
    cases e

end SSA.ThreadS7.Arguments
