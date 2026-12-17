module

public import Silmaril.SSA.CASTypedContext.Defs

public section
namespace SSA.CASTypedContext.Proofs

open Nom SepAlg CASChoice CASChoiceTyping CASContinuation Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {P : Pure A}
  {Γ Δ : Ctx P.sig} {ξ : Comp Γ} {ζ : Comp Δ} {i l : P.sig.LTy}

-- Keep track of the same syntactic path even under the weakening of
-- both context and hole in the existential rule.
private inductive Path (P : Pure A) {Γ : Ctx P.sig} {ξ : Comp Γ} {i : P.sig.LTy} :
    {Δ : Ctx P.sig} → {ζ : Comp Δ} → {l : P.sig.LTy} → {k : P.sig.CTy} →
    CCtx P.threads Γ ξ i Δ ζ l k → Bool → Prop where
  | here : Path P .hole false
  | letLabel {Δ ζ l j b} {t : CTm P.threads Δ ζ l (.lab j)}
      {C : CCtx P.threads Γ ξ i Δ ζ j .reg} :
      Path P C b → Path P (.sletR t C) b
  | fork {Δ ζ l b U W} {C : CCtx P.threads Γ ξ i Δ ζ (.arr .unit) .reg}
      {t : CTm P.threads (.base P.threads.tid :: Δ) ζ.c l .reg} :
      Path P C b → Path P (.forkL U W C t) true

private theorem rename {k : P.sig.CTy} {C : CCtx P.threads Γ ξ i Δ ζ l k} {b : Bool}
    (hs : Path P C b) {Θ : Ctx P.sig} {η : Comp Θ} (ρ : MRen ζ η) : Path P (C.ren ρ) b := by
  induction hs generalizing Θ with
  | here => exact .here
  | letLabel _ ih => exact .letLabel (ih ρ)
  | fork _ ih => exact .fork (ih ρ)

private theorem no_name (a : A) (h : ∀ π : FinPerm A, π • a = a) : False := by
  have sub := supp_subset (t := ∅) (fun π _ => h π)
  rw [supp_name] at sub
  exact Finset.notMem_empty a (sub (Finset.mem_singleton_self a))

private inductive ClosedPath (P : Pure A) (i : P.sig.LTy) :
    {Δ : Ctx P.sig} → {ζ : Comp Δ} → {l : P.sig.LTy} → {k : P.sig.CTy} →
    CCtx P.threads [] .nil i Δ ζ l k → Prop where
  | closed {l b} {C : Context P i l} : Path P C b → ClosedPath P i C

private theorem locate {k : P.sig.CTy} (C : CCtx P.threads [] .nil i Δ ζ l k) :
    ClosedPath P i C := by
  induction C
  case hole => exact .closed .here
  case sletR ih => cases ih with | closed h => exact .closed (.letLabel h)
  case forkL ih => cases ih with | closed h => exact .closed (.fork h)
  case join v C ih | detach v C ih | acquire v C ih | release v C ih | destroy v C ih =>
    cases ih
    exact (no_name (A := A) (P.interp.val v .unit) fun π => (P.interp.val_smul π v .unit).symm).elim
  all_goals rename_i ih; cases ih

private theorem childPath {C : Context P i l} (h : InChild P i C) : Path P C true := by
  induction h with
  | @fork l p q C t => cases locate C with | closed hs => exact .fork hs
  | seq _ ih => exact .letLabel ih

-- At a fork the child's obligation is reset to level zero. Framing
-- can keep that token out of the hole, but cannot replace it.
private def Accepts {Γ : Ctx P.sig} (F : CAssn P.threads Γ) : Prop :=
  ∃ γ q, q ∈ F.sat γ ∧ q.2.Allows 0 ∅

private def AnyChild (F : CAssn P.threads Γ) : CCtxJ P.threads Γ ξ i → Prop
  | .reg _ C G => ∀ {b}, Path P C b → ∀ γ q, q ∈ G.sat γ →
      b = true ∨ q.2.Allows 0 ∅ → Accepts F
  | .lab _ _ _ => True

variable {L : LTyR P.threads.parts Γ i} {F : CAssn P.threads Γ}
  {Sg : Specified.Ref.OpSpecs P.threads} {𝓔 : CEffAlg P.threads}
  {Ax : CAx P.threads} {rules : Bool → Ref.CRuleD16 → Prop}

private theorem inherits {J : CCtxJ P.threads Γ ξ i}
    (h : RunOrder.Ref.CCtxDer Sg 𝓔 Ax rules L F J) : AnyChild F J := by
  induction h
  case hole =>
    rintro b path γ q hq hb
    cases path
    exact ⟨γ, q, hq, hb.resolve_left Bool.false_ne_true⟩
  case conseq h ih => exact fun path γ q hq hb => ih path γ q (h γ hq) hb
  case narrowReg ih | effReg ih => exact ih
  case or ih ih' => exact fun path γ q hq hb => hq.elim (fun h => ih path γ q h hb) (fun h => ih' path γ q h hb)
  case bot => exact fun _ _ _ h _ => h.elim
  case frameReg ih =>
    rintro b path γ q ⟨x, y, hx, hy, hj⟩ hb
    exact ih path γ x hx (hb.imp_right fun h => h.left hj.2)
  case ex B C G _ ih =>
    rintro b path γ q ⟨w, hq⟩ hb
    obtain ⟨δ, x, hx, ha⟩ := ih (rename path MRen.wkG) (γ, w) q hq hb
    exact ⟨_, x, hx, ha⟩
  case sletRegR ih =>
    rintro b path
    cases path with | letLabel h => exact ih h
  case forkL U W F Φ φ C t ε hp he hq _ _ ih =>
    rintro b path γ q hq _
    cases path with
    | fork h =>
      obtain ⟨a, f, ha, hf, hj⟩ := hq
      have hl : W.lv = 0 := (W.lvl_at γ).symm
      let x : LPart A _ P.threads.Fml := (a.1, Obs.obs 0 ∅)
      refine ih h γ x ⟨?_, hp γ q x (he γ ⟨a, f, ha, hf, hj⟩)⟩ (.inr (.inr rfl))
      refine ⟨(emp, Obs.obs 0 ∅), a, ⟨rfl, by rw [hl]; rfl⟩, ha, join_comm (join_emp a.1), ?_⟩
      rw [ha.2]
      exact join_emp _
  all_goals first | exact trivial | (intro b path; cases path)

theorem child_input {C : Context P i l} {L : LTyR P.threads.parts [] i} {F G : CAssn P.threads []}
    {M : LTyR P.threads.parts [] l} (h : RunOrder.Ref.CCtxDer Sg 𝓔 Ax rules L F (.reg M C G))
    (live : (G.sat .unit).Nonempty) (child : InChild P i C) :
    ∃ q ∈ F.sat .unit, q.2.Allows 0 ∅ := by
  obtain ⟨q, hq⟩ := live
  obtain ⟨_, x, hx, ho⟩ := inherits h (childPath child) .unit q hq (.inl rfl)
  exact ⟨x, hx, ho⟩

end SSA.CASTypedContext.Proofs
