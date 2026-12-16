module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms

/-! The necessity test prescribes one lockset at a time in the exit post.
The region rule adapts Neel Krishnaswami's frame argument in SC/Conc/RoRuns.lean. -/

public section

namespace SSA.Refinement.RunOrder.Locksets.Proofs

open Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {l : S.LTy} {D : Finset A}
  {c : T.Tr (I.lab l)} {q : LPart A W T.Fml} {Q : PostL T l} {H : Set (LPart A W T.Fml)}

theorem uniform_iff (h : ValidP Q D c q) :
    (∀ P : PostL T l, ValidP P D c q → ValidP (fun x => P x ∩ H) D c q) ↔
      Pool.ValidRuns I.Mt T.sem (fun _ => {y | ∀ O, (y.2, q.2.set O) ∈ H})
        (fun _ => ∅) D c q.1 := by
  constructor
  · intro all
    refine ⟨h.sup, fun E _ K a t tbl o incl start stop fit K' s a' run => ?_⟩
    have ok := h.runs E K a t tbl o incl start stop fit K' s a' run
    refine ⟨ok.nofault, fun i x p out => ⟨(ok.out i x p out).1, ?_⟩, ok.stop⟩
    intro O
    let P : PostL T l := fun _ => {r | r.2 = q.2.set O}
    have chooseO : ValidP P D c q :=
      Pool.ValidRuns.conseq h (fun _ _ _ => ⟨O, rfl⟩) fun _ => subset_rfl
    have both := (all P chooseO).runs E K a t tbl o incl start stop fit K' s a' run
    obtain ⟨U, he, hh⟩ := (both.out i x p out).2
    change q.2.set U = q.2.set O at he
    exact he ▸ hh
  · intro every P hp
    refine ⟨hp.sup, fun E _ K a t tbl o incl start stop fit K' s a' run => ?_⟩
    have ok := hp.runs E K a t tbl o incl start stop fit K' s a' run
    have stronger := every.runs E K a t tbl o incl start stop fit K' s a' run
    refine ⟨ok.nofault, ?_, ok.stop⟩
    intro i x p out
    obtain ⟨eq, O, hO⟩ := ok.out i x p out
    exact ⟨eq, O, hO, (stronger.out i x p out).2 O⟩

theorem unchanged (h : ValidP Q D c q)
    (same : Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 = q.1}) (fun _ => ∅) D c q.1)
    (reset : ∀ O, (q.1, q.2.set O) ∈ H) : ValidP (fun x => Q x ∩ H) D c q := by
  apply (uniform_iff h).mpr _ Q h
  refine same.conseq (fun _ y hy O => ?_) fun _ => subset_rfl
  change y.2 = q.1 at hy
  rw [hy]
  exact reset O

theorem region {Γ : Ctx S} {ξ : Comp Γ} {r : CTm T Γ ξ l .reg}
    {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ} (hw : NomSepAlg.W1 A W)
    (valid : (scRuns T).ValidReg L r P)
    (same : ∀ γ : I.env Γ, ∀ q ∈ (P.and F').sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.ValidRuns I.Mt T.sem (fun _ => {y | y.2 = q.1}) (fun _ => ∅) D (r.den γ) q.1)
    (reset : ∀ γ : I.env Γ, ∀ q ∈ (P.and F').sat γ, ∀ O, (q.1, q.2.set O) ∈ F'.sat γ)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) := by
  intro γ q hq D hγ hD
  obtain ⟨p, f, hp, hf, hj⟩ := hq
  have hs : supp (𝔸 := A) p.1 ⊆ D := (supp_left_of_join hw hj).trans hD
  have v : ValidP (L.at γ) D (r.den γ) p := valid γ p hp.1 D hγ hs
  have both := unchanged v (same γ p hp D hγ hs) (reset γ p hp)
  have framed := ValidP.frame hw both hf hj
  exact scRuns_cons (fun x => by rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]) framed

end SSA.Refinement.RunOrder.Locksets.Proofs
