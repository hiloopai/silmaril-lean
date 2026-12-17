module

public import Silmaril.SSA.Refinement.UniformSwap.Entry.Thms

/-!
# Gated infinite runs and autonomous divergence

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

namespace Proofs

section Abstract

variable {St I P Q P' : Type*} {U V : Sys St} {f g : St → Prop} {u v : St}

/-- A single winning run in the gated system. A divergence may be in
the active pool or already witnessed by bottom in the peer pool. -/
@[expose] def Win (U : Sys St) (f g : St → Prop) (u : St) : Prop :=
  U.Inf u ∨ ∃ v, U.Reach u v ∧ f v ∧ (U.Div v ∨ g v)

theorem Win.pre (r : U.Reach u v) (h : Win U f g v) : Win U f g u :=
  h.elim (fun i => .inl (Sys.Inf.of_reach r i)) fun ⟨w, s, k⟩ => .inr ⟨w, r.trans s, k⟩

theorem Win.agree {T : St → Bool → St → Prop} (h : Sys.AgreeM U V T) (w : Win U f g u) :
    Win V f g u ∨ ∃ v b z, V.Reach u v ∧ U.move v b z ∧ T v b z ∧ Win U f g z := by
  rcases w with i | ⟨z, r, e, d⟩
  · rcases h.inf i with i | ⟨v, b, y, r, m, t, i⟩
    · exact .inl (.inl i)
    · exact .inr ⟨v, b, y, r, m, t, .inl i⟩
  · rcases h.reach r with r | ⟨v, b, y, r, m, t, s⟩
    · exact .inl (.inr ⟨z, r, e, d.imp_left h.div⟩)
    · exact .inr ⟨v, b, y, r, m, t, .inr ⟨z, s, e, d⟩⟩

theorem Win.transfer {L : Sys (I × P × Q)} {R : Sys (I × P' × Q)}
    {x : I × P × Q} {y : I × P' × Q} {f g : Q → Prop} (cmp : Sys.XLe L R x y)
    (h : Win L (fun z => f z.2.2) (fun z => g z.2.2) x) :
    Win R (fun z => f z.2.2) (fun z => g z.2.2) y := by
  rcases h with i | ⟨v, r, a, d | b⟩
  · exact .inl (cmp.infs i)
  · obtain ⟨w, r', e, d'⟩ := cmp.divAt _ r d
    exact .inr ⟨w, r', (congrArg f e).mpr a, .inl d'⟩
  · obtain ⟨w, r', e⟩ := cmp.covers _ r
    exact .inr ⟨w, r', (congrArg f e).mpr a, .inr ((congrArg g e).mpr b)⟩

end Abstract

abbrev Peer (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) :=
  Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q

abbrev GState (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (A : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Peer S E × Bool)

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

abbrev AtEnd (F : E.Q → Prop) (x : Peer S E) := F x.2.2

abbrev Goal (F : E.Q → Prop) (U : Sys (GState S E A)) :=
  Win U (fun z => AtEnd F z.2.2.1) (fun z => z.2.2.1.1.AtBot)

abbrev Halted (E : Env 𝔸 W Fml Y) (F : E.Q → Prop) :=
  (∀ q B N l q', ¬ E.move q B N l true q') ∧ (∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')

omit [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem goal_transfer {U : Sys (GState S E A)} {V : Sys (GState S E A')} {x y}
    (cmp : Sys.XLe U V x y) (h : Goal F U x) : Goal F V y :=
  Win.transfer (f := fun z => AtEnd F z.1) (g := fun z => z.1.1.AtBot) cmp h

theorem goal_div {v : GState S E A} (stop : Halted E F)
    (h : Goal F (sys M sem (E.loop M sem c F)) v) :
    FutJ M sem E (Tree.go c) F (v.1, v.2.1, v.2.2.1) := by
  rcases h with i | ⟨w, r, e, d | b⟩
  · exact futJ_of_inf stop.1 stop.2 i
  · exact futJ_of_reach r (futJ_of_div d e)
  · exact futJ_of_reach r (futJ_of_bot b e)

theorem goal_inf {v : GState S E A}
    (h : Goal (fun _ => False) (sys M sem (E.loop M sem c fun _ => False)) v) :
    (W3r M sem E (Tree.go c)).joined.Inf (v.1, v.2.1, v.2.2.1) := by
  rcases h with i | ⟨_, _, e, _⟩
  · have j := (gate_sim (E₀ := E.resume M sem (Tree.go c) fun _ => False) _).inf rfl i
    exact Sys3.inf_apart_false_iff.mp (inf_resume_iff.mp j)
  · exact e.elim

-- Adapted from Krishnaswami's bdry_div_stageD16, separating the three
-- possible sources of divergence before transferring a round.
theorem goal_of_div {v : GState S E A} (stop : Halted E F) (e : F v.2.2.1.2.2)
    (d : (W3r M sem E (Tree.go c)).joined.Div (v.1, v.2.1, v.2.2.1)) :
    Goal F (sys M sem (E.loop M sem c F)) v := by
  obtain ⟨D, σ, x, fl⟩ := v
  have g := gate_of_ok (M := M) (sem := sem) (E₀ := E.resume M sem (Tree.go c) F)
    (AtEnd F) (fun u u' ho h => resume_keep stop.2 ho h)
  rcases Sys3.div_cases (fun v => F v.2.2.2.2) d with ⟨_, r, d⟩ | ⟨_, r, b⟩ | i
  · obtain ⟨_, s, e', b', rfl⟩ := g.reach ⟨e, fl, rfl⟩ (reach_resume_iff.mpr r.reach)
    exact .inr ⟨_, s, e', .inl (g.div ⟨e', b', rfl⟩ (div_resume_iff.mpr d))⟩
  · obtain ⟨_, s, e', _, rfl⟩ := g.reach ⟨e, fl, rfl⟩ (reach_resume_iff.mpr r.reach)
    exact .inr ⟨_, s, e', .inr b⟩
  · have j := Sys3.inf_apart_of_infB (w3r_keep (M := M) (sem := sem) (d := Tree.go c) F) e i
    exact .inl (g.inf ⟨e, fl, rfl⟩ (inf_resume_iff.mpr j))

end Proofs

end SSA.Pool.UniformSwap
