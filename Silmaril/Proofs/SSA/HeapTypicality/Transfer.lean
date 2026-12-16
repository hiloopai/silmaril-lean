module

public import Silmaril.SSA.HeapTypicality.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Rigidity
import Silmaril.SSA.Krishnaswami.Par.Only.Thms

/-! Transfer equations of real regions without locality on missing cells. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {I : Implementation N}

private theorem var_eq {Γ : Ctx sig} {A : sig.Ty} (v : Var Γ A) :
    I.model.var v = (model N).var v := by
  induction v <;> funext γ <;> simp only [Model.var, *]

private theorem val_eff {e : Eff} {Γ : Ctx sig} {A : sig.Ty} (v : Tm sig e Γ A) :
    ∀ h : e = .pure, I.model.val (h ▸ v) = (model N).val (h ▸ v) := by
  induction v <;> intro h <;> cases h <;> funext γ <;>
    simp only [Model.val, var_eq, *]
  case case.refl v x y hv hx hy => cases (model N).val v γ <;> rfl

private theorem val_eq {Γ : Ctx sig} {A : sig.Ty} (v : Tm sig .pure Γ A) :
    I.model.val v = (model N).val v := val_eff v rfl

private theorem den_eq {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy} (r : LTm sig Γ l p) :
    (realize I.model r).den = (realize (model N) r).den := by
  induction r <;> funext γ <;> simp only [realize, RTm.den, val_eq, *] <;> try rfl
  case pair => funext e; cases e <;> rfl
  case case Γ l A B v r s hr hs => cases (model N).val v γ <;> rfl
  case slet Γ l k p t r ht hr => cases p <;> simp only [RTm.den, ht, hr]

private theorem ghostSub (hs : I.Specified) : (model N).M.Sub I.model.M := by
  rintro ⟨k, v⟩ w
  cases k with
  | inl f => exact standard_sub hs ⟨f, v⟩ w
  | inr f => cases f <;> exact .inr rfl

private theorem out_eq {X : Type} [Nominal N X] {t : (model N).T X} {w : Heap N}
    (hs : I.Specified) (hf : ¬ (model N).M.Faults t w) : I.model.M.out t w = (model N).M.out t w := by
  have sub := ghostSub hs
  have exits : ∀ {c v B x u}, (model N).M.Exits (X := X) c v B x u → I.model.M.Exits c v B x u := by
    intro c v B x u h
    induction h with
    | ret => exact .ret _ _
    | step st _ ih => exact .step (sub.step st) ih
  have div : (model N).M.Diverges t w → I.model.M.Diverges t w := by
    rintro ⟨D, h, hd⟩
    refine ⟨D, h, fun c v hc => ?_⟩
    rcases hd c v hc with e | ⟨B, d, u, st, h⟩
    · exact .inl e
    · exact .inr ⟨B, d, u, sub.step st, h⟩
  have he : ∀ B x u, I.model.M.Exits t w B x u ↔ (model N).M.Exits t w B x u :=
    fun _ _ _ => ⟨fun h => sub.exits_of h hf, exits⟩
  have hd : I.model.M.Diverges t w ↔ (model N).M.Diverges t w := ⟨fun h => sub.diverges_of h hf, div⟩
  simp only [Machine.out, hf, sub.not_faults hf, ↓reduceIte, he, hd]

theorem safe_out (hs : I.Specified) {Γ : Ctx sig} {l : sig.LTy} (r : Reg sig Γ l)
    (γ : (model N).env Γ) (w : Heap N) (hf : ¬ (model N).M.Faults ((realize (model N) r).den γ) w) :
    I.model.M.out ((realize I.model r).den γ) w = (model N).M.out ((realize (model N) r).den γ) w := by
  rw [den_eq, out_eq hs hf]

theorem eqReg_transfer (hs : I.Specified) {Γ : Ctx sig} {l : sig.LTy}
    {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
    {P' : Assn I.model Γ} {L' : LTyR I.model Γ l}
    (hP : P'.sat = P.sat) (hL : L'.post = L.post) {r s : Reg sig Γ l}
    (h : EqReg L (realize (model N) r) (realize (model N) s) P) :
    EqReg L' (realize I.model r) (realize I.model s) P' := by
  obtain ⟨hr, ht, ha⟩ := h
  have transfer (t : Reg sig Γ l) (h : TypReg L (realize (model N) t) P) :
      TypReg L' (realize I.model t) P' := by
    intro γ
    rw [hP, hL, den_eq]
    exact (ghostSub hs).triple (h γ)
  refine ⟨validReg_none_iff.2 (transfer r hr.typ), validReg_none_iff.2 (transfer s ht.typ), ?_⟩
  intro γ v hv g w hj
  rw [hP] at hv
  rw [den_eq, den_eq, out_eq hs (hr.typ γ v hv g w hj).1, out_eq hs (ht.typ γ v hv g w hj).1]
  exact ha γ v hv g w hj

private theorem post_eq (J : Class N) {Γ : Ctx sig} {l : sig.LTy} (L : LTyR (model N) Γ l) :
    (post N J L).post = L.post := by
  suffices he : ∀ γ x, (post N J L).at γ x = L.at γ x by
    funext γ
    exact Set.ext fun ⟨x, w⟩ => by change w ∈ (post N J L).at γ x ↔ w ∈ L.at γ x; rw [he]
  induction L with
  | arr => exact fun _ _ => rfl
  | prod L K hl hk =>
    rintro γ (x | x)
    · exact hl γ x
    · exact hk γ x
  | top => exact fun _ x => x.elim

theorem typical : (language N).Typical (distinguished N) := by
  intro Γ l L r s P h J
  exact eqReg_transfer J.property (P := pre N (distinguished N) P) (P' := pre N J P)
    (L := post N (distinguished N) L) (L' := post N J L)
    rfl ((post_eq J L).trans (post_eq (distinguished N) L).symm) h

end SSA.HeapTypicality.Proofs
