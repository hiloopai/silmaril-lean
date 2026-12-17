module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Join
import Silmaril.Proofs.SSA.PoolScripts.Cut
import Silmaril.Proofs.SSA.PoolScripts.Relabel
import Silmaril.Proofs.SSA.PoolScripts.Selection

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

variable {v v' : Apart S E} {u₀ u₁ : Whole S E}

variable {σ σ' : Cfg A S W F X} {out : Finish A S W F X} {n : ℕ}

theorem dead_iff (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hs : Sound M sem E u₀) (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) :
    (sys M sem E).Dead u₀ ↔
      ¬ v.2.1.AtBot ∧ ¬ v.2.2.1.AtBot ∧
      (∀ r, ¬ (W3 M sem E).a v r) ∧ (∀ r, ¬ (W3 M sem E).b v r) ∧
      (∀ b r, ¬ (W3 M sem E).m v b r) := by
  have iff : (sys M sem E).Dead u₀ ↔ (W3 M sem E).joined.Dead v :=
    ⟨(merge_sim hw hm).dead hj, (split_sim_sound hw).dead ⟨hj, hd, hs⟩⟩
  rw [iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨fun x => hb (.inl x), fun x => hb (.inr x), fun r a => h r (.inl (.inl a)),
      fun r b => h r (.inl (.inr b)), fun b r m => h r (.inr ⟨b, m⟩)⟩
  · rintro ⟨h₁, h₂, ha, hb, hm⟩
    refine ⟨fun h => h.elim h₁ h₂, ?_⟩
    rintro r ((a | b) | ⟨b, m⟩)
    · exact ha _ a
    · exact hb _ b
    · exact hm _ _ m

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem same_pair (a : JRel sem E u₀ v) (b : JRel sem E u₁ v) : u₀.2 = u₁.2 := by
  cases a with
  | mk h₁ _ _ _ _ =>
    cases b with
    | mk h₂ _ _ _ _ => exact Prod.ext (h₁.func h₂) rfl

variable [MulAction (FinPerm A) E.Q]

theorem characterize (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (keep : A → Bool) {a : E.Q} (hk : Known E D σ a) (hs : Sound M sem E (D, σ, a)) :
    ∃ g, let v : Apart S E := (D, select keep σ, (others keep σ, g, a))
      JRel sem E (D, σ, a) v ∧
      (∀ τ b, (∃ d, (sys M sem E).Reach (D, σ, a) (d, τ, b)) ↔
        ∃ w n v' d, Visible w D ∧ Word M sem E v v' w n ∧ JRel sem E (d, τ, b) v') ∧
      ((sys M sem E).Inf (D, σ, a) ↔ ∃ w, Visible w D ∧ Stream M sem E v w ∧ w.marked) ∧
      ((sys M sem E).Div (D, σ, a) ↔ Divergent M sem E v) := by
  obtain ⟨g, hj, h₀, _⟩ := start keep hk hs.here.fits
  refine ⟨g, hj, ?_, ?_, ⟨cut_div hw hs hj rfl, join_div hw hm hj⟩⟩
  · intro τ b
    constructor
    · rintro ⟨d, hr⟩
      obtain ⟨v', w, n, word, he, _⟩ := cut_word hw hs hj rfl hr
      refine ⟨w, n, v', d, ?_, word, he⟩
      obtain ⟨xs, q, t, rc, len, eq, _⟩ := word
      have hq : q 0 = _ := congrArg (·.2.2) eq
      exact visible hw hm hn hk.env rc.toBacking (hq.symm ▸ h₀)
        (fun j i lt hi => (len j).mpr (lt.trans ((len i).mp hi)))
    · rintro ⟨w, n, v', d, _, word, he⟩
      obtain ⟨⟨d', rest⟩, hnew, hr, _⟩ := join_word hw hm hj word
      have eq : rest = (τ, b) := same_pair hnew he
      exact ⟨d', eq ▸ hr⟩
  · constructor
    · intro h
      obtain ⟨w, stream, marks⟩ := cut_inf hw hs hj rfl h
      refine ⟨w, ?_, stream, marks⟩
      obtain ⟨xs, q, rc, live, eq⟩ := stream
      have hq : q 0 = _ := congrArg (·.2.2) eq
      exact visible hw hm hn hk.env rc.toBacking (hq.symm ▸ h₀) (fun j _ _ _ => live j)
    · rintro ⟨_, _, stream, marks⟩
      exact join_inf hw hm hj stream marks

end SSA.PoolScripts.Proofs
