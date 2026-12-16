module

public import Silmaril.SSA.AddressSimulation.Factor.Thms

/-! New M9 derivation for Neel Krishnaswami's λ_lab using deterministic
removal as a simulator. Neither loop has to be deterministic. -/

public section

namespace SSA.AddressSimulation.Proofs

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)

variable (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))

include g hq absorb in
theorem absorption (d : Der Sg E (.lab .part L u (rest P)))
    (z : Der Sg E (.lab .part L (remove Q u) (inv P Q)))
    (left : Der Sg E (.lab .part L (hv Q (remove Q u)) (inv P Q))) :
    Der Sg E (.eqLab L (hv Q (remove Q u)) (remove Q u) (inv P Q)) := by
  have st : On Sg E WithoutReplaceInv (.lab .part (rest P) .stoup (rest P)) := .stoup (by decide)
  have b := remove_insert g hq st
  have cut : (remove Q (.stoup : RTm I Γ (.arr A) (.lab (.arr A)))).ssubst u = remove Q u := rfl
  rw [← cut, ← hv_cut] at left
  have e := Der.congSletLab d.reflLab absorb
  have a := Der.stoupBetaLab (Der.sletLab d (toDer (reset_insert g hq b))) left
  have c := Der.stoupBetaLab (Der.sletLab d (toDer b)) (cut.symm ▸ z)
  rw [hv_cut, cut] at a
  exact a.symmLab.transLab (e.transLab c)

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include g hq absorb in
/-- Use the supplied removal on every recursive exit. Keep the
substitution explicit to avoid any rule restrictions on either body. -/
theorem let_transfer {v : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hv' : Der Sg E (.lab .part (.prod K (inv P Q)) v (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hb' : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q v) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (onBack Q v) (inv P Q))) :
    Der Sg E (.eqLab (.prod K (rest P)) (.slet (back Q) t) (.slet (back Q) v) (inv P Q)) := by
  let M := inv P Q
  let R := rest P
  have st (T : LTyR I Γ (.arr A)) :
      On Sg E WithoutReplaceInv (.lab .part (.prod K T) .stoup (.prod K T)) := .stoup (by decide)
  have x := toDer (st M)
  have y := toDer (st R)
  let z : RTm I Γ (.prod k (.arr A)) (.lab (.prod k (.arr A))) := .pair (.fst .stoup) (hv Q (.snd .stoup))
  let c : RTm I Γ (.prod k (.arr A)) (.lab (.prod k (.arr A))) := back Q
  have hz : Der Sg E (.lab .part (.prod K M) z (.prod K M)) :=
    .pair x.fst (toDer (reset_insert g hq (On.snd (by decide) (st M))))
  have removed := remove_insert g hq (On.snd (by decide) (st R))
  have hrem := toDer removed
  have back : On Sg E WithoutReplaceInv (.lab .part (.prod K R) c (.prod K M)) :=
    .pair (by decide) (On.fst (by decide) (st R)) removed
  have hc := toDer back
  have reset := toDer (reset_insert g hq (On.snd (by decide) back))
  have keep := toDer (reset_insert g hq removed)
  have zc : z.ssubst c = .pair (.fst c) (hv Q (.snd c)) := by simp only [z, RTm.ssubst, hv_cut]
  have hzc : Der Sg E (.lab .part (.prod K R) (z.ssubst c) (.prod K M)) := by
    rw [zc]
    exact .pair hc.fst reset
  have ignores : Der Sg E (.eqLab (.prod K R) c (z.ssubst c) (.prod K M)) := by
    rw [zc]
    have e := hv_cong g hq hc.snd hrem reset keep (Der.andBeta2 hc.snd hrem)
    exact (Der.congPair (Der.andBeta1 hc.fst y.fst) (e.transLab (absorption g hq absorb y.snd hrem keep))).symmLab
  exact RuleCorrespondence.derive_label_use hz hc hzc ignores ht hv' hb hb' eq

include g hq absorb in
theorem transfer
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hr : Der Sg E (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
    (ht' : Der Sg E (.lab .part (.prod K (inv P Q)) (hv Q t) (inv P Q)))
    (hb' : Der Sg E (.lab .part (.prod K (inv P Q)) (hv Q (onBack Q t)) (inv P Q)))
    (hr' : Der Sg E (.lab .part (.prod K (rest P)) (hv Q (t.ssubst (back Q))) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab (.prod K (rest P)) (t.ssubst (back Q)) (hv Q (t.ssubst (back Q))) (inv P Q)) := by
  have st : On Sg E WithoutReplaceInv (.lab .part (.prod K (rest P)) .stoup (.prod K (rest P))) :=
    .stoup (by decide)
  have hc := Der.pair (toDer st).fst (toDer (remove_insert g hq (On.snd (by decide) st)))
  unfold onBack at hb' eq
  unfold ResetSimulation.back at hr'
  rw [← hv_cut] at hb' eq hr'
  have e := let_transfer g hq absorb ht ht' hb hb' eq
  have a := Der.stoupBetaLab (Der.sletLab hc ht) hr
  have b := Der.stoupBetaLab (Der.sletLab hc ht') hr'
  rw [hv_cut] at b
  exact a.symmLab.transLab (e.transLab b)

include g hq hA absorb in
/-- Transfer the original reset premise to the equation with a
removal on the back edge. This uses two contracted typings of t. -/
theorem remove_back
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hr : Der Sg E (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab (.prod K (rest P)) (t.ssubst (back Q)) (hv Q (t.ssubst (back Q))) (inv P Q)) := by
  exact transfer g hq absorb ht hb hr (hv_of_typed g hq hA ht)
    (hv_of_typed g hq hA hb) (hv_of_typed g hq hA hr) eq

include g hq hA absorb in
/-- Derive M9 using the remainder as the second loop invariant.
Only the exhale simulator needs a deterministic effect. -/
theorem fix_remove (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hr : Der Sg E (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  have sq := (remove_back g hq hA absorb ht hb hr eq).transLab (ResetSimulation.factor g hq hA hr).symmLab
  have rd := refill_typed g hA hr
  have sim := ResetSimulation.simulator (P := P) (Sg := Sg) g hq
  have orig := Der.fix hs ht
  have aux := Der.fix hs rd
  have rhs := remove_typed g hq hA aux
  have e := Der.fixSim (φ := Fx.none) (φ' := Fx.none) (h := remove Q .stoup) (Or.inl det)
    (ht.narrowLab (SubD.set_one _)) (rd.narrowLab (SubD.set_one _)) sim orig rhs sq
  have keep := hv_of_typed g hq hA rhs
  have reset := hv_cong g hq orig rhs (hv_of_typed g hq hA orig) keep e
  exact e.transLab ((absorption g hq absorb aux rhs keep).symmLab.transLab reset.symmLab)

end SSA.AddressSimulation.Proofs
