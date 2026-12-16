module

public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Atoms

/-! Choose an atom outside the exceptions of the entire derivation.
At this atom the requested exit cannot hide the two distinct results. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Total.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open _root_.SSA.TotalTest
open _root_.SSA.RestrictiveTest (Answer NoFormula select pick chooseValue)
open scoped ProdAlg _root_.SSA.Conservativity.Uniformity
open Witness (sig)

variable {T : ThrModel model} {E : CEffAlg T} {j : CJudg T E}

private theorem step (nf : NoFormula T) {c : CRule}
    (h : CStep specs E (noAx T) (fun j => Many (fun i => Holds (zone i) o j)) c j) :
    Many (fun i => Holds (zone i) o j) :=
  (manyStep h).modus ((guards j).modus (.all fun _ g d =>
    test_step nf ok (fun _ => id) (fun _ _ _ _ => id) d g))

private theorem rules (nf : NoFormula T) (d : CDer specs E (noAx T) j) :
    Many (fun i => Holds (zone i) o j) :=
  CDerOn.induction_step (motive := fun j => Many (fun i => Holds (zone i) o j))
    (fun _ _ _ hs => step nf (hs.mono (fun _ h => h.2))) d.toOn

private theorem choice {Γ : Ctx sig} {l : sig.LTy} (r s : CTm T Γ l .reg) (γ : model.env Γ) :
    test o (CTm.choice r s) γ () = test o r γ () := by
  have e : select (Assn.emp (I := model) (Γ := .sum .unit .unit :: Γ)) γ Answer.mark =
      Answer.ret (Sum.inl PUnit.unit) := by
    change pick (fun _ : PUnit ⊕ PUnit => (emp : State) = emp) Answer.mark = _
    simp [RestrictiveTest.pick, chooseValue]
  simp only [CTm.choice, test, e, Answer.ret_then, Model.val_var]
  change test o ((r.wk (A := .sum .unit .unit)).wk (A := .unit)) ((γ, Sum.inl ()), ()) () = _
  rw [test_wk, test_wk]

private theorem rules_det (nf : NoFormula T) (d : DeterministicRule.Der specs E (noAx T) j) :
    Many (fun i => Holds (zone i) o j) := by
  induction d with
  | rule h _ ih => exact step nf (h.mono ih)
  | det _ _ _ _ _ _ _ _ ih =>
    refine ih.modus (.all fun _ h γ w z hw => ?_)
    simpa only [choice] using h γ w z hw

local instance : SepAlg (Tok ℕ T.Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ T.Fml)).toSepAlg

theorem at_atom (i : Set ℕ) : ∃ w ∈ (input T).sat (), w.1.1 = State.atom i :=
  ⟨((State.atom i, emp), .none), ⟨⟨i, rfl⟩, rfl, rfl⟩, rfl⟩

private theorem reject (i : Set ℕ) {b : Bool} :
    ¬ Holds (zone i) o (𝓔 := E) (.eqReg b (tight T) (direct.emb T) (bound.emb T) (input T)) := by
  intro h
  obtain ⟨w, hw, e⟩ := at_atom (T := T) i
  have tag := (h () w (.inr e) hw).agrees
  have x : test o (direct.emb T) () () = .out false (.inr ()) := by
    simp only [direct, LTm.emb, jump, test, Model.val_var]; rfl
  have y : test o (bound.emb T) () () = .out false (.inl ()) := by
    simp only [bound, LTm.emb, jump, test, Model.val_var]; rfl
  rw [x, y] at tag
  cases tag with
  | hidden a _ =>
    obtain ⟨u, ⟨q, hn, hj⟩, hu⟩ := a
    obtain ⟨k, hk⟩ := hu.1
    rcases hj.1.1 with ⟨hem, _⟩|⟨hem, _⟩|⟨_, _, _, he⟩
    · exact hn hem
    · cases hk.trans hem
    · cases e.symm.trans he

theorem separate (b : Bool) (E : CEffAlg outer) :
    ¬ CDer specs E (noAx outer) (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) := by
  intro d
  obtain ⟨i, h⟩ := (rules no_formula d).get
  exact reject i h

theorem separate_det (b : Bool) (E : CEffAlg outer) :
    ¬ DeterministicRule.Der specs E (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) := by
  intro d
  obtain ⟨i, h⟩ := (rules_det no_formula d).get
  exact reject i h

theorem separate_lab (b : Bool) (E : CEffAlg outer) (φ : Fx) :
    ¬ CDer specs E (noAx outer)
      (.eqLab b (tight outer) ((block direct).emb outer) ((block bound).emb outer) (entry outer φ)) := by
  intro d
  obtain ⟨i, h⟩ := (rules no_formula d).get
  refine reject (b := b) (E := E) i ?_
  intro γ w z hw
  have e := h γ w z () hw
  change Equal (tight outer) γ w (test o (direct.emb outer).wk (γ, ()) ())
    (test o (bound.emb outer).wk (γ, ()) ()) at e
  rwa [test_wk, test_wk] at e

end Silmaril.SSA.RestrictiveExits.Total.Proofs
