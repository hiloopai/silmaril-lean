module

public import Silmaril.SSA.ImplementationMaps.Validity.Defs

/-! Derive (I9) for the pulled-back steps from the region locality theorem (M12). -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine SepAlg LocalOutcomes

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {U V : Specs I} {E D : EffAlg I} {G : Effects F E D}
  (keep : F.body I.sched.ch.kind = none)

theorem collapse_out {X : Type} [Nominal 𝔸 X] {c : I.T X} {w O}
    (hs : collapse I.M c w = some O) : I.M.out c w = some (some '' O) := by
  obtain ⟨⟨hf, hd, _⟩, rfl⟩ := collapse_some.mp hs
  exact out_set.mpr ⟨hf, by simp [hd], fun o => by simp⟩

theorem input_val (K : Logic F) (U : Specs I) (f : S.EOp) (a : I.ty (S.esrc f)) (b : I.ty (U.sp f).G) :
    I.val (F.value (input U f)) (((), a), b) = a := by
  simp only [K.val, input, Model.val, Model.var]

theorem instance_den (K : Logic F) (U : Specs I) {f : S.EOp} {t : Body I f} (hb : F.body f = some t)
    (a : I.ty (S.esrc f)) (b : I.ty (U.sp f).G) :
    (t.subst (argument (F.value (input U f)))).den (((), a), b) = F.code ⟨f, a⟩ := by
  rw [RTm.den_subst]
  change t.den ((), I.val (F.value (input U f)) (((), a), b)) = _
  rw [input_val K]
  simp only [Syntax.code, hb]

theorem implementation_local (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (h9 : I9 V) (nb : Nonblocking F U E) (f : S.EOp) (a : I.ty (S.esrc f)) (b : I.ty (U.sp f).G) :
    Local I.M (F.code ⟨f, a⟩) ((contract F keep (U.sp f)).pre a b) := by
  let v := input U f
  let z : Tm S .pure [(U.sp f).G, S.esrc f] (U.sp f).G := .var .z
  let γ : I.env [(U.sp f).G, S.esrc f] := (((), a), b)
  change Local I.M _ ((F.assn ((U.sp f).preAt v z)).sat γ)
  cases hb : F.body f with
  | none =>
    obtain ⟨z', e, _, _⟩ := H.kept hb v z
    rw [e]
    have hv : I.val (F.value v) γ = a := input_val K U f a b
    simp only [Spec.preAt, hv, Syntax.code, hb]
    exact local_action m.w1 h9 f a (I.val z' γ)
  | some t =>
    rw [← instance_den K U hb a b]
    exact LocalOutcomes.region m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms h9
      (H.typed hb v z) ((G.pred .nb _).mpr (nb f (by simp [hb]))) γ

theorem reduct_i9 (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (h9 : I9 V) (nb : Nonblocking F U E) : I9 (theory F keep U) := by
  intro f a b h hp
  have hv := contract_valid keep H K m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms f (nb f)
  obtain ⟨O, hO, _, _⟩ := hv a b h hp emp h (join_emp h)
  have k := implementation_local keep H K m h9 nb f a b h hp
  obtain ⟨B, hB, ht⟩ := (localAt_iff_framed m.w1).mp k
  have eq : B = some '' O := Option.some.inj (hB.symm.trans (collapse_out hO))
  subst B
  refine ⟨O, hO, fun g w j => ?_⟩
  obtain ⟨A, hA, _, _⟩ := hv a b h hp g w j
  obtain ⟨fits, eq⟩ := ht g w j
  exact ⟨fits, A, hA, Option.some.inj ((collapse_out hA).symm.trans eq)⟩

end SSA.Ref.ImplementationMaps.Proofs
