module

public import Silmaril.SSA.RestrictiveExits.Witness
public import Silmaril.Proofs.SSA.RestrictiveExits.TestRules

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Witness.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg

open _root_.SSA.RestrictiveTest

variable (T : ThrModel model)

local instance : Peak ℕ State where
  full := full
  covers w := by
    cases w with
    | inl => exact ⟨full, .inr ⟨rfl, rfl⟩⟩
    | inr => exact ⟨free, .inl ⟨rfl, rfl⟩⟩
  maximal h := by
    rcases h with ⟨h, _⟩|⟨h, _⟩
    · exact h
    · cases h

def o : Oracle model := ⟨fun _ => .inr (), fun _ => .inl (), fun f => decide (f = .read)⟩

theorem ok : Admissible o specs := by
  constructor
  · intro f a g q h; cases f <;> trivial
  · intro f a g q h; cases f <;> trivial
  · intro f a g q h hf
    cases f with
    | schedule => cases hf
    | read =>
      obtain rfl : q = full := h
      exact ⟨Sum.inr_ne_inl, trivial⟩

theorem self_loop {X Y : Type} (a : X) :
    Answer.iter (fun x : X => Answer.ret (Sum.inr x : Y ⊕ X)) a = .loop := by
  have h := Answer.least (fun x : X => Answer.ret (Sum.inr x : Y ⊕ X))
    (fun _ => .loop) (fun _ => .inr rfl) a
  exact h.elim id id

theorem left_loop : test o (branch.emb T) ((), .inl ()) () = .loop := by
  simp only [branch, LTm.emb, test, model.val_var]
  change (Answer.iter (fun x : PUnit => Answer.ret (Sum.inr x : PUnit ⊕ PUnit)) ()).thenDo _ = _
  rw [self_loop]
  rfl

theorem right_return : test o (branch.emb T) ((), .inr ()) () = .out false () := by
  simp only [branch, LTm.emb, test, model.val_var]
  rfl

theorem direct_test : test o (direct.emb T) () () = .out false () := by
  change Answer.add false (test o (branch.emb T) ((), .inr ()) ()) = _
  rw [right_return]
  rfl

theorem bound_test : test o (bound.emb T) () () = .out true () := by
  change Answer.add (true && loops (test o (branch.emb T) ((), .inl ()) ()))
    ((test o (branch.emb T) ((), .inr ()) ()).thenDo Answer.ret) = _
  rw [left_loop, right_return, Answer.then_ret]
  simp [loops, Answer.add]

local instance : SepAlg (Tok ℕ T.Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ T.Fml)).toSepAlg

theorem inhabited : ∃ w, w ∈ (input T).sat () := ⟨((full, emp), .none), rfl, rfl, rfl⟩

private theorem reject (E : CEffAlg T) {b : Bool} (active : b = false ∨ NoFormula T) :
    ¬ Holds o (𝓔 := E) (.eqReg b (tight T) (direct.emb T) (bound.emb T) (input T)) := by
  intro h
  obtain ⟨w, hw⟩ := inhabited T
  have ha := (h active () w hw).2
  rw [direct_test, bound_test] at ha
  cases ha with
  | hides h =>
    obtain ⟨u, ⟨q, hn, hj⟩, hu⟩ := h
    have e : u.1.1 = full := hu.1
    rcases hj.1.1 with ⟨hq, _⟩|⟨hfree, _⟩
    · exact hn hq
    · exact Sum.inr_ne_inl (e.symm.trans hfree)

theorem separate (E : CEffAlg T) {b : Bool} (active : b = false ∨ NoFormula T) :
    ¬ CDer specs E (noAx T) (.eqReg b (tight T) (direct.emb T) (bound.emb T) (input T)) := by
  exact fun d => reject T E active (test_rules ok (fun _ => id) (fun _ _ _ _ => id) d)

theorem separate_det (E : CEffAlg T) {b : Bool} (active : b = false ∨ NoFormula T) :
    ¬ DeterministicRule.Der specs E (noAx T) (.eqReg b (tight T) (direct.emb T) (bound.emb T) (input T)) := by
  exact fun d => reject T E active (test_det ok (fun _ => id) (fun _ _ _ _ => id) d)

end Silmaril.SSA.RestrictiveExits.Witness.Proofs
