module

public import Silmaril.SSA.BaseStructure.Standard.Defs

/-!
# Nonblocking certificates for heap code

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

variable {l : Std.sig.LTy} {A : Std.sig.Ty}

private theorem code_ren {Δ : Ctx Std.sig} {k : Std.sig.CTy}
    (r : RTm (Std.model 𝔸) Γ l k) (ρ : Ren Γ Δ) : HeapCode (r.ren ρ) ↔ HeapCode r := by
  induction r generalizing Δ <;> simp_all [RTm.ren, HeapCode]

private theorem code_wk {k : Std.sig.CTy} {r : RTm (Std.model 𝔸) Γ l k} (h : HeapCode r) :
    HeapCode (r.wk (A := A)) := (code_ren r Ren.wk).mpr h

private theorem set_wk (L : LTyR (Std.model 𝔸) Γ l) :
    (L.wk (A := A)).set .nbOnly = (L.set .nbOnly).wk := by
  induction L <;> simp_all [LTyR.set, LTyR.wk, LTyR.map]

private theorem set_mono {L M : LTyR (Std.model 𝔸) Γ l} (h : SubD L M) :
    SubD (L.set .nbOnly) (M.set .nbOnly) := by
  induction h with
  | arr h _ => exact .arr h (Fx.le_refl _)
  | prod _ _ ih ih' => exact .prod ih ih'
  | top => exact .top

private theorem set_ex (M : LTyR (Std.model 𝔸) (A :: Γ) l) :
    M.ex.set .nbOnly = (M.set .nbOnly).ex := by
  induction M <;> simp_all [LTyR.set, LTyR.ex]

private theorem set_lower (M : LTyR (Std.model 𝔸) (A :: Γ) l)
    (ρ : (Std.model 𝔸).ty A → (Std.model 𝔸).ty A → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    (M.lower ρ hρ).set .nbOnly = (M.set .nbOnly).lower ρ hρ := by
  induction M <;> simp_all [LTyR.set, LTyR.lower]

private theorem set_meet (L M : LTyR (Std.model 𝔸) Γ l) :
    (L.meet M).set .nbOnly = (L.set .nbOnly).meet (M.set .nbOnly) := by
  induction L <;> cases M <;> simp_all [LTyR.set, LTyR.meet, Fx.both, Fx.nbOnly]

private theorem set_agree {L M : LTyR (Std.model 𝔸) Γ l} (h : L.set .none = M.set .none) :
    L.set .nbOnly = M.set .nbOnly := by
  rw [← LTyR.set_set L .none .nbOnly, h, LTyR.set_set]

private theorem action_nb (f : Std.SEOp) : (Std.actFx f).nb := by cases f <;> trivial

private theorem nb {m : Mode} {L : LTyR (Std.model 𝔸) Γ l} {r : RTm (Std.model 𝔸) Γ l .reg}
    {P : Assn (Std.model 𝔸) Γ} {ε : Fx}
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.reg m L r P ε)) (hn : ε.nb) :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.reg m L r P Fx.nbOnly) :=
  .subEffectReg trivial h ⟨False.elim, False.elim, fun _ => hn⟩

private def Nonblocking : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | .reg m L r P _ => HeapCode r →
      On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.reg m (L.set .nbOnly) r P Fx.nbOnly)
  | .lab m L t M => HeapCode t →
      On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) HeapRule (.lab m (L.set .nbOnly) t (M.set .nbOnly))
  | .eqReg .. | .eqLab .. => True

private theorem nonblocking {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv j) : Nonblocking j := by
  induction h with
  | roInv hc => exact (hc rfl).elim
  | eqEffectReg _ _ _ _ ih _ _ => exact ih
  | eqEffectLab _ _ he _ _ ih _ _ => simpa only [Nonblocking, set_agree he] using ih
  | thenReg _ _ _ ih | thenLab _ _ _ ih => simpa only [Nonblocking, LTyR.set_seq] using ih
  | subEffectReg _ _ _ ih => exact ih
  | subLab _ _ h ih => exact fun a => .subLab trivial (ih a) (set_mono h)
  | narrowLab _ _ h ih => exact fun a => .narrowLab trivial (ih a) (set_mono h)
  | narrowReg _ _ h ih => exact fun a => .narrowReg trivial (ih a) (set_mono h)
  | lam _ _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => .lam trivial (ih a)
  | fixTotal _ ρ hρ wf _ _ ih ih' =>
    simp only [Nonblocking, LTyR.set, set_wk, set_lower] at ih'
    simp only [Nonblocking, set_ex]
    exact fun a => .fixTotal trivial ρ hρ wf (ih a.1) (ih' (code_wk a.2))
  | meet _ _ _ ih ih' =>
    simp only [Nonblocking, set_meet]
    exact fun a => .meet trivial (ih a) (ih' a)
  | exLab _ _ ih =>
    simp only [Nonblocking, set_wk] at ih
    simp only [Nonblocking, set_ex]
    exact fun a => .exLab trivial (ih (code_wk a))
  | exReg _ _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => .exReg trivial (ih (code_wk a))
  | frameReg _ _ F ih =>
    simp only [Nonblocking, LTyR.set_star]
    exact fun a => .frameReg trivial (ih a) F
  | frameLab _ _ F ih =>
    simp only [Nonblocking, LTyR.set_star]
    exact fun a => .frameLab trivial (ih a) F
  | app _ _ v _ ih => exact fun a => .app trivial (ih a) v (Fx.le_refl _)
  | op _ v e _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => nb (.op (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.nbOnly) trivial v e (ih a))
      ⟨action_nb _, trivial⟩
  | opFresh _ v e hf _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => nb (.opFresh (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.nbOnly) trivial v e hf (ih a))
      ⟨action_nb _, trivial⟩
  | case _ _ _ ih ih' =>
    simp only [Nonblocking, set_wk] at ih ih'
    exact fun a => nb (.case (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.nbOnly) (ε' := Fx.nbOnly)
      trivial (ih a.1) (ih' a.2)) ⟨trivial, trivial⟩
  | abort _ v => exact fun _ => nb (.abort trivial v) trivial
  | bot _ => exact fun _ => nb (.bot trivial) trivial
  | exhale _ e hd _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => nb (.exhale (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.nbOnly) trivial e hd (ih a))
      ⟨trivial, trivial⟩
  | new _ _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => nb (.new (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.nbOnly) trivial (ih a))
      ⟨trivial, trivial⟩
  | stoup => exact fun _ => .stoup trivial
  | top => exact fun _ => .top trivial
  | fst _ _ ih => exact fun a => .fst trivial (ih a)
  | snd _ _ ih => exact fun a => .snd trivial (ih a)
  | pair _ _ _ ih ih' => exact fun a => .pair trivial (ih a.1) (ih' a.2)
  | fix _ _ _ ih ih' => exact fun a => .fix trivial (ih a.1) (ih' a.2)
  | sletLab _ _ _ ih ih' => exact fun a => .sletLab trivial (ih a.1) (ih' a.2)
  | sletReg _ _ _ ih ih' => exact fun a => .sletReg trivial (ih a.1) (ih' a.2)
  | forgetLab _ _ ih => exact fun a => .forgetLab trivial (ih a)
  | forgetReg _ _ ih => exact fun a => .forgetReg trivial (ih a)
  | conseq _ _ he ih => exact fun a => .conseq trivial (ih a) he
  | or _ _ _ ih ih' => exact fun a => .or trivial (ih a) (ih' a)
  | let_ _ _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => .let_ trivial (ih a)
  | letpair _ _ ih =>
    simp only [Nonblocking, set_wk] at ih
    exact fun a => .letpair trivial (ih a)
  | _ => first | exact trivial | exact fun h => False.elim h

/-- For heap code, a total typing that omits only read-only invariance
suffices. It need not have the nonblocking effect, and its equations
can introduce intermediate programs outside the heap fragment. -/
theorem code_producer {P : Assn (Std.model 𝔸) Γ} {Q : Assn (Std.model 𝔸) (A :: .base .loc :: Γ)}
    {c : RTm (Std.model 𝔸) Γ (.arr A) .reg} {ε : Fx}
    (hc : HeapCode c)
    (h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoInv (.reg .tot (.arr A (freshExit Q) .one) c P ε)) :
    Producer Q c P :=
  .heap (.narrowReg trivial (nonblocking h hc) (.arr (fun _ _ => id) (Fx.one_le _))) trivial

end SSA.BaseStructure.Standard.Proofs
