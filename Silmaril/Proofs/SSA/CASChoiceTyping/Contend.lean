module

public import Silmaril.Proofs.SSA.CASChoiceTyping.Child
public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Thms

public section
namespace SSA.CASChoiceTyping.Proofs
open Nom SepAlg CASChoice Designated.RAV.Atomic RAV.Atomic
open Designated.Ref (CTm CAx CAssn OpSpec FmlIn obsAny handle subst_sat Interpretation)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : Ref.CRuleD16.NoRoInv _))

private theorem swap {W : Type} [SepAlg W] {X Y Z : Set W} :
    SepAlg.star X (SepAlg.star Y Z) ⊆ SepAlg.star Y (SepAlg.star X Z) := by
  rintro _ ⟨a, _, ha, ⟨b, c, hb, hc, hbc⟩, h⟩
  obtain ⟨_, hab, h'⟩ := join_assoc' h hbc
  obtain ⟨ac, hac, h''⟩ := join_assoc (join_comm hab) h'
  exact ⟨b, ac, hb, ⟨a, c, ha, hc, hac⟩, h''⟩

variable (Ax : CAx P.threads) (F : CAssn P.threads []) (φ : Fx)

theorem contend_der {τ : P.sig.Ty} (num : Literal P)
    (hn : ∀ {Γ : Ctx P.sig} (n : ℕ) (γ : P.interp.env Γ), P.interp.val (num n) γ = Val.num n)
    (ret : Tm P.sig .pure (Locals P) τ) :
    Typed P Ax F φ (contend P num ret) := by
  let εc := Fx.both Fx.nbOnly Fx.one
  let εf := Fx.both Fx.nbOnly Fx.none
  let εu := Fx.both Fx.nbOnly εf
  let εj := Fx.both Fx.none (Fx.both Fx.none εu)
  let ε₂ := Fx.both Fx.nbOnly (Fx.both εc εj)
  let ε₁ := Fx.both Fx.nbOnly (Fx.both εc ε₂)
  let Q := share₁ P
  let R := share₂ P
  let H := handle (.var .z) (Q.wk (A := .base Std.SBase.tid))
  let B := F.wk (A := .base Std.SBase.loc)
  let W := (B.wk (A := .base Std.SBase.tid)).wk (A := .base Std.SBase.tid)
  unfold Typed contend
  -- Allocate the whole counter token. Its initial deposit is empty.
  refine CDerOn.subEffectReg ok .part (CDerOn.conseq ok .part
    (CDerOn.op (Sg := specs P) (𝓔 := effects P) (f := .inr .allocAt) (F := F) (F' := B) (ε := ε₁)
      ok .part ⟨fun _ => .counter, fun _ _ => rfl⟩ (num 0) .unit
      (fun _ u => iapp_precise _ u) ?_ ?_)
    (fun _ q h => ⟨emp, q, rfl, h, join_comm (join_emp q)⟩)) (Fx.le_none _)
  · rintro γ q ⟨s, t, hs, ht, hj⟩
    refine ⟨t, s, ?_, hs, join_comm hj⟩
    change t ∈ famE (iThr A) Counting.iapp .counter (P.interp.val ((num 0).lg (c := Comp.nil)) γ.1)
    rw [Interpretation.val_lg, hn]
    obtain rfl : t = emp := ht
    exact ⟨rfl, rfl⟩
  -- Split off the first half and retain the other half beside the input assertion.
  refine CDerOn.conseq ok .part (CDerOn.fork (𝓔 := effects P) (ξ := Comp.nil.c)
    (F := Q.assn.star B) (Φ := .top) (φ := Fx.one) (εc := εc) (ε := ε₂) ok
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun γ _ => tok_precise _ _ _) ?_ ?_) ?_
  · refine child_der P Ax Q _ (fun γ => γ.2) 1 (fun _ => rfl) ?_
    intro γ
    refine (P.interp.val_lg _ γ).trans ?_
    change P.interp.val (.pair (.var .z) (.pair (num 0) (num 1))) γ = _
    simp only [Interpretation.val, Interpretation.var, hn]
  case refine_3 =>
    rintro γ q ⟨s, t, hs, ht, hj⟩
    change s ∈ atE (iThr A) 1 γ.2 .counter at hs
    have e := token_split (A := A) γ.2 .counter
    have hhalf := (tok_assn (A := A) (1/2) γ.2 .counter).symm.subset
    have hs := e.subset hs
    obtain ⟨a, b, ha, hb, hab⟩ := hs
    obtain ⟨bt, hbt, h⟩ := join_assoc hab hj
    exact ⟨a, bt, hhalf ha, ⟨b, t, hhalf hb, ht, hbt⟩, h⟩
  -- The second fork retains the first handle.
  refine CDerOn.conseq ok .part (CDerOn.fork (𝓔 := effects P) (ξ := Comp.nil.c.c)
    (F := H.star B.wk) (Φ := .top) (φ := Fx.one) (εc := εc) (ε := εj) ok
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun γ _ => tok_precise _ _ _) ?_ ?_)
    (fun _ _ h => swap h)
  · refine child_der P Ax R _ (fun γ => γ.1.2) 2 (fun _ => rfl) ?_
    intro γ
    refine (P.interp.val_lg _ γ).trans ?_
    change P.interp.val (.pair (.var (.s .z)) (.pair (num 0) (num 2))) γ = _
    simp only [Interpretation.val, Interpretation.var, hn]
  -- Recover the two shares by joining in the source order.
  refine CDerOn.conseq ok .part (CDerOn.join (𝓔 := effects P) (ξ := Comp.nil.c.c.c)
    (Q := R.wk) (F := (handle (.var .z) R.wk).star W) (ε := Fx.both Fx.none εu) ok ?_) ?_
  case refine_2 =>
    intro γ q h
    obtain ⟨a, b, ha, hb, hj⟩ := swap h
    refine ⟨a, b, ?_, hb, hj⟩
    change a.1 = hdl _ (P.interp.val (.var (.s .z)) γ) _ ∧ a.2 = Obs.none
    change a.1 = hdl _ (P.interp.val (.var .z) γ.1) _ ∧ a.2 = Obs.none at ha
    simp only [Interpretation.val, Interpretation.var] at ha ⊢
    exact ha
  refine CDerOn.conseq ok .part (CDerOn.join (𝓔 := effects P) (ξ := Comp.nil.c.c.c)
    (Q := R.wk) (F := R.wk.assn.star W) (ε := εu) ok ?_) (fun _ _ h => swap h)
  -- Unsharing takes the counter deposit. At a numeral it is empty, at a name impossible.
  refine CDerOn.conseq ok .part (CDerOn.op (Sg := specs P) (𝓔 := effects P) (f := .inr .unshare)
    (ξ := Comp.nil.c.c.c) (F := W) (F' := W.wk) (ε := εf) ok .part
    ⟨fun _ => .counter, fun _ _ => rfl⟩ (.var (.s (.s .z))) .unit
    (fun _ => trivial) ?_ ?_) ?_
  · rintro ⟨γ, x⟩ q ⟨s, t, hs, ht, hj⟩
    refine ⟨t, s, ?_, hs, join_comm hj⟩
    cases x with
    | num n => exact Prod.ext ht.1 ht.2
    | name a => exact ht.1.elim
  case refine_3 =>
    rintro γ q ⟨a, _, ha, ⟨b, t, hb, ht, hbt⟩, h⟩
    obtain ⟨s, hab, hj⟩ := join_assoc' h hbt
    refine ⟨s, t, ?_, ht, hj⟩
    change s ∈ atE (iThr A) 1 (P.interp.val (.var (.s (.s .z))) γ) .counter
    simp only [Interpretation.val, Interpretation.var]
    rw [token_split (A := A), ← tok_assn (A := A)]
    exact ⟨a, b, ha, hb, hab⟩
  -- Free consumes exactly the resulting ordinary points-to part.
  refine CDerOn.conseq ok .part (CDerOn.op (Sg := specs P) (𝓔 := effects P) (f := .inl .free)
    (ξ := Comp.nil.c.c.c.c) (F := W.wk) (F' := W.wk.wk) (ε := Fx.none) ok .part
    ⟨fun _ => .unit, fun _ _ => rfl⟩ (.var (.s (.s (.s .z)))) .unit
    (fun _ => trivial) ?_ ?_) ?_
  · rintro γ q ⟨s, t, hs, ht, hj⟩
    exact ⟨t, s, ht, hs, join_comm hj⟩
  case refine_3 =>
    rintro γ q ⟨s, t, hs, ht, hj⟩
    change s = ptE (iThr A) (P.interp.val (.var (.s (.s .z))) γ.1) γ.2 at hs
    subst s
    refine ⟨_, t, ⟨⟨⟨γ.2, ?_⟩, rfl⟩, rfl, rfl⟩, ht, hj⟩
    change Heap.single (𝔸 := A) (P.interp.val (.var (.s (.s .z))) γ.1) γ.2 =
      Heap.single (𝔸 := A) (P.interp.val (.var (.s (.s (.s .z)))) γ) γ.2
    simp only [Interpretation.val, Interpretation.var]
  refine CDerOn.conseq ok .part (CDerOn.app (ξ := Comp.nil.c.c.c.c.c) ok .part
    (CDerOn.stoup ok .part) ret (Fx.le_none _)) ?_
  rintro γ q ⟨s, t, ⟨⟨hh, hc⟩, ht, ho⟩, hf, hj⟩
  obtain rfl : s = emp := Prod.ext (Prod.ext (Prod.ext hh hc) ht) ho
  rw [join_func hj (join_comm (join_emp t))]
  exact (congrArg (t ∈ ·) (subst_sat (T := P.threads) _ _ γ)).mpr hf

end
end SSA.CASChoiceTyping.Proofs
