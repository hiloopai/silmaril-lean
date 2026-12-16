module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Split

/-! # At most one argument can constrain a finite return -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

local instance : SepAlg Piece := (inferInstance : NomSepAlg ℤ Piece).toSepAlg
local instance : SepAlg (Tok ℤ Unit) := (inferInstance : NomSepAlg ℤ (Tok ℤ Unit)).toSepAlg

variable {X : Type} [Nominal ℤ X] {Q : Finset ℤ → Set (X × Piece)}
  {Sp : Finset ℤ → Set Piece} {p : Piece} {D : Finset ℤ} {Φ : Fills → threads.Tr X}

/-- The frame of the hole also fits beside the opposite piece. -/
private theorem swap {f : Piece} {w : World}
    (hj : Join (piece red) f p) (j : Join p.1 blue w) :
    ∃ q : Piece, Join (piece blue) f q ∧ Join q.1 red w := by
  obtain ⟨v, hv, he⟩ := join_xchg (join_comm hj.1) j
  exact ⟨(v, f.2), ⟨join_comm hv, join_comm (join_emp _)⟩, he⟩

theorem one_query (hc : Safe Φ Q Sp D p) :
    ∀ {n w t x}, Join p.1 blue w → Trace n (D, w) (Φ good) t x →
      Control (fun r => Trace n (D, w) (Φ r) t x) Q t x := by
  induction hc with
  | tree => exact fun _ h => .inl fun _ _ => h
  | @hole i z Q Sp D p v f hj hm _ _ hp =>
    intro n w t x j h
    have ret : good i z = Tree.ret (answer true true z.1.2) := den true true _
    obtain ⟨e, _, _⟩ := h.of_ret ret
    subst t
    refine .inr ⟨⟨i, z, fun r _ eq => ?_⟩, ?_⟩
    · dsimp only
      rwa [← eq]
    rcases z with ⟨γ, o⟩
    rcases hm with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    · obtain ⟨q, jq, ju⟩ := swap hj j
      exact ⟨q, ju, hp D ⟨piece blue, jq, (posted γ x ∅).2⟩⟩
    · obtain ⟨_, bad, _⟩ := join_xchg hj.1 j
      exact (Obs.not_join_obs bad.2).elim
  | conseq _ hQ _ ih =>
    exact fun j h => (ih j h).map (fun _ _ e => e) (fun _ m => hQ _ m)
  | fork =>
    intro n w t x j h
    dsimp only at h
    generalize he : Tree.node _ _ = c at h
    cases h with
    | ret => exact (Tree.ret_ne_node _ _ _ he.symm).elim
    | node st _ => cases st; cases congrArg ActSig.Act.kind (Tree.node_act_inj he)
  | bind _ _ _ _ hc hd ih ih' =>
    intro n w t x j h
    obtain ⟨i, k, u, z, rfl, h₁, h₂⟩ := h.split rfl
    obtain ⟨le, hz, v, hv, hm⟩ := post h₁ j (hc.safe has_good (Finset.empty_subset _))
    exact compose (ih j h₁) hv hm (fun q => hd _ z q le hz) h₂
      (ih' _ z _ le hz hm hv h₂) (fun _ l r => l.bind r)
  | @loop Y A _ _ Q D p C J sC a hJ hD hC hc ha hm ih =>
    intro n w t x j h
    have steps := Rounds.of_path h
    clear h
    generalize he : (D, w) = s at steps
    dsimp only
    induction steps generalizing D w p with
    | done h =>
      subst_vars
      refine (ih D _ _ hD ha hm j h).map ?_ (fun _ m => m)
      intro r _ h'
      rw [Tree.dagger_fix]
      simpa only [Nat.zero_add] using h'.bind
        (d := Sum.elim Tree.ret (Tree.dagger fun a => C a r)) (.ret _ _)
    | @more i k s u t a z x h rest next =>
      subst s
      obtain ⟨le, hz, v, hv, hj⟩ := post h j ((hc D _ _ hD ha hm).safe has_good (Finset.empty_subset _))
      have hs := Machine.supports_ret_inr.mp hz
      have suffix := next (hD.trans le) hs hj hv rfl
      have path : Trace k u (Tree.dagger (fun a => C a good) z) t x := by
        rcases suffix with h | ⟨⟨_, _, h⟩, _⟩
        · exact h _ has_good
        · exact h _ has_good rfl
      refine compose (ih D _ _ hD ha hm j h) hv hj
        (fun q m => Pool.Holed.loop hJ (hD.trans le) hC hc hs m) path suffix ?_
      intro r h₁ h₂
      rw [Tree.dagger_fix]
      exact h₁.bind h₂

end SSA.ContextsComparison.Opaque.Proofs
