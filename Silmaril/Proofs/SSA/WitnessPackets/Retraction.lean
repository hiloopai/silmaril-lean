module

public import Silmaril.Proofs.SSA.WitnessPackets.Reader

/-! Sending and receiving a packet is the identity at the original stoup. -/

@[expose] public noncomputable section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std HeapTypicality SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z : sig.Ty}
local notation "D" => Der (specs N) (effects N)

def send (Q : Assn (model N) (A :: Z :: Γ)) : RTm (model N) Γ (.arr Z) (.lab (.arr A)) :=
  .lam (.inhale Z (swap Q) (.app .stoup (.var .z)))

private theorem key_call {l : sig.LTy} {L : LTyR (model N) Γ l}
    {t : RTm (model N) (Z :: A :: Γ) l (.lab (.arr Z))}
    {Q : Assn (model N) (A :: Z :: Γ)} {P : Assn (model N) (A :: Γ)}
    (h : D (.lab .part L.wk.wk t (LTyR.arr Z (entry Q P) .none).wk.wk)) :
    D (.reg .part L.wk.wk (.app t (.var .z)) ((swap Q).star P.wk) Fx.none) := by
  refine .conseq (.app h (.var .z) (Fx.le_refl _)) ?_
  rintro ⟨⟨γ, x⟩, z⟩ w hw
  change w ∈ (entry Q P).sat (γ, (model N).val (Γ := Z :: A :: Γ) (.var .z) ((γ, x), z))
  rw [Model.val_var]
  exact ⟨x, hw⟩

private theorem place {l : sig.LTy} {L : LTyR (model N) Γ l}
    {Q : Assn (model N) (A :: Z :: Γ)} {P : Assn (model N) (A :: Γ)}
    {r : RTm (model N) (Z :: A :: Γ) l .reg}
    (h : D (.reg .part L.wk.wk r ((swap Q).star P.wk) Fx.none)) :
    D (.reg .part L.wk (.inhale Z (swap Q) r) P Fx.none) :=
  .subEffectReg (Der.inhale (𝓔 := effects N) (ε := (effects N).inhale) h) (Fx.le_none _)

private theorem reader_subst (Q : Assn (model N) (A :: Z :: Γ)) :
    (reader (insert Q Z)).subst₁ (.var .z) = reader Q := by
  have h : (insert Q Z).substS ((Subst.id (Z :: Γ)).cons (.var .z)).lift = Q := by
    apply Assn.ext
    rintro ⟨⟨γ, z⟩, x⟩
    change (insert Q Z).sat ((model N).substEnv ((Subst.id (Z :: Γ)).cons (.var .z)).lift ((γ, z), x)) = _
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id, Model.val_var]
    rfl
  simp [reader, release, RTm.subst₁, RTm.subst, Assn.substS_wk, h, Tm.subst, Subst.lift, Tm.ren, Ren.wk]

private theorem decode (q : Packet N Γ A Z) (P : Assn (model N) (A :: Γ)) :
    let U := LTyR.arr A P .none
    let r := RTm.app (receive q.store).wk.wk (.var .z)
    let s := release (swap q.store) (.s .z)
    let F := (swap q.store).star P.wk
    D (.reg .part U.wk.wk r F Fx.none) ∧ D (.reg .part U.wk.wk s F Fx.none) ∧
      D (.eqReg U.wk.wk r s F) := by
  let U := LTyR.arr A P .none
  let K := LTyR.arr Z (entry q.store P) .none
  let Q := insert q.store A
  let T := shift (shift P A) Z
  have type : D (.lab (Γ := Z :: A :: Γ) .part U.wk.wk (receive q.store).wk.wk K.wk.wk) := by
    rw [receive_wk, receive_wk]
    exact receive_type (Q := insert Q Z) (fun δ => q.determinate (δ.1.1.1, δ.2)) T
  have call := key_call (L := U) (P := P) (Q := q.store) type
  have hs : Q.subst (.var (.s .z)) = swap q.store := by
    apply Assn.ext
    rintro ⟨⟨γ, x⟩, z⟩
    change q.store.sat ((γ, z), (model N).val (Γ := Z :: A :: Γ) (.var (.s .z)) ((γ, x), z)) = _
    rw [Model.val_var]
    rfl
  have ht : T.subst (.var (.s .z)) = P.wk := by
    apply Assn.ext
    rintro ⟨⟨γ, x⟩, z⟩
    change P.sat (γ, (model N).val (Γ := Z :: A :: Γ) (.var (.s .z)) ((γ, x), z)) = _
    rw [Model.val_var]
    rfl
  obtain ⟨a, b, e⟩ := read_at (Q := Q) (fun δ => q.determinate (δ.1.1, δ.2)) T (.s .z)
  rw [hs, ht] at a b e
  refine ⟨call, b, Der.transReg ?_ e⟩
  rw [receive_wk, receive_wk] at call ⊢
  have h := reader_subst Q
  rw [← h]
  exact .arrBeta call (h.symm ▸ a)

theorem restore (q : Packet N Γ A Z) (P : Assn (model N) (A :: Γ)) :
    let U := LTyR.arr A P .none
    let K := LTyR.arr Z (entry q.store P) .none
    D (.lab .part K (send q.store) U) ∧
      D (.eqLab U (.slet (.slet .stoup (receive q.store)) (send q.store)) .stoup U) := by
  let U := LTyR.arr A P .none
  let K := LTyR.arr Z (entry q.store P) .none
  have sendType : D (.lab .part K (send q.store) U) :=
    Der.lam (𝓔 := effects N) (L := K)
      (place (L := K) (key_call (L := K) (P := P) (Q := q.store) .stoup))
  refine ⟨sendType, ?_⟩
  have recv := receive_type q.determinate P
  have st : D (.lab .part U .stoup U) := .stoup
  have un := Der.stoupBetaLab (.sletLab st recv) recv
  obtain ⟨a, b, e⟩ := decode q P
  have together : D (.lab .part U ((send q.store).ssubst (receive q.store)) U) :=
    Der.lam (𝓔 := effects N) (L := U) (place (L := U) a)
  have beta := Der.stoupBetaLab (.sletLab recv sendType) together
  let jump : RTm (model N) (A :: Γ) (.arr A) .reg := .app .stoup (.var .z)
  have j : D (.reg .part U.wk jump P Fx.none) := by
    have h := var_call (shift P A) .z
    rwa [shift_var] at h
  have det : ∀ δ, (((swap q.store).wk (A := .unit)).fam δ).Determinate :=
    fun δ => precise q.determinate ((δ.1.1, δ.2), δ.1.2)
  have cancel := Der.inhaleExhale jump q.available det (place (L := U) b) j
  have idEq := (Der.congLam (L := U) (φ := Fx.none)
    ((Der.congInhale (L := U.wk) e).transReg cancel)).transLab (BaseRuleRepair.eta st j).2
  exact (Der.congSletLab un sendType.reflLab).transLab (beta.transLab idEq)

end SSA.WitnessPackets.Proofs
