module

public import Silmaril.SSA.Krishnaswami.Thread.Ends.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Ends.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

variable {Q' : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {h : W}

theorem SafeDRev.proof_of_ends {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D c p) (he : M.EndsIn Q' D c p.1) :
    M.SafeDRev sem (endsPost Q Q' p.2) Sp D c p := by
  refine ⟨fun Q₁ Sp₁ D₁ c₁ p₁ => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Q' : Finset 𝔸 → Set (X × W)), Q₁ = endsPost Q Q' p₁.2 ∧ M.SafeDRev sem Q Sp₁ D₁ c₁ p₁ ∧
      M.EndsIn Q' D₁ c₁ p₁.1, ⟨Q, Q', rfl, hs, he⟩, ?_⟩
  rintro _ Sp D c p ⟨Q, Q', rfl, hs, he⟩
  have hF := hs.unfold
  exact
    { sup := hF.sup
      ret := fun x e => by
        subst e
        exact ⟨hF.ret x rfl, he.ret, rfl⟩
      stop := fun κ e => hF.stop κ e
      base := fun k v κ e g w hj => by
        subst e
        obtain ⟨hnf, hst⟩ := hF.base k v κ rfl g w hj
        refine ⟨hnf, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
        exact ⟨h', hj', Q, Q', rfl, hr, he.step hj hstep hd hj'⟩
      fork := fun P Qf κ e => by subst e; exact he.not_thr.elim
      join := fun a κ e => by subst e; exact he.not_thr.elim
      detach := fun a κ e => by subst e; exact he.not_thr.elim
      newlock := fun Rf κ e => by subst e; exact he.not_thr.elim
      acquire := fun ℓ κ e => by subst e; exact he.not_thr.elim
      release := fun ℓ κ e => by subst e; exact he.not_thr.elim
      destroy := fun ℓ κ e => by subst e; exact he.not_thr.elim }

section Total

variable {tot : Prop} {lvl : Fml → ℕ}

theorem SafeDTotRev.proof_of_ends {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) (he : M.EndsIn Q' D c p.1) :
    M.SafeDTotRev tot sem lvl (endsPostT Q Q' p.2 O) Sp D c p m O := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p m O => ∀ Q' : Finset 𝔸 → Set (X × W),
    M.EndsIn Q' D c p.1 → M.SafeDTotRev tot sem lvl (endsPostT Q Q' p.2 O) Sp D c p m O) ?_ hs Q' he
  intro Q Sp D c p m O hF Q' he
  refine SafeDTotRev.fold ?_
  exact
    { sup := hF.sup
      bot := hF.bot
      ret := fun x e => by
        subst e
        exact ⟨rfl, hF.ret x rfl, he.ret, rfl⟩
      stop := fun κ e => hF.stop κ e
      base := fun k v κ e g w hj => by
        subst e
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hj
        refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', -, hr⟩ := hst B b w' hstep hd
        exact ⟨h', hj', hr Q' (he.step hj hstep hd hj')⟩
      fork := fun P Qf κ e => by subst e; exact he.not_thr.elim
      join := fun a κ e => by subst e; exact he.not_thr.elim
      detach := fun a κ e => by subst e; exact he.not_thr.elim
      newlock := fun Rf κ e => by subst e; exact he.not_thr.elim
      acquire := fun ℓ κ e => by subst e; exact he.not_thr.elim
      release := fun ℓ κ e => by subst e; exact he.not_thr.elim
      destroy := fun ℓ κ e => by subst e; exact he.not_thr.elim }

end Total

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

theorem PiSafeRev.proof_of_ends {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) (he : M.EndsIn Q' D c p.1) :
    M.PiSafeRev sem Ψ gen (endsPost Q Q' p.2) Sp D c p := by
  have hF := hs.unfold
  refine PiSafeRev.fold ⟨hF.sup, hF.seg, fun D' x h' hx => ?_, fun D' t h' hx => ?_⟩
  · obtain ⟨x', e, hx'⟩ := he D' _ h' hx
    obtain rfl := Sum.inl.inj e
    exact ⟨hF.exit D' x h' hx, hx', rfl⟩
  · obtain ⟨x', e, -⟩ := he D' _ h' hx
    cases e

theorem PiSafeRev.proof_endsIn {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.PiSafeRev sem Ψ gen Q (fun _ => ∅) D c p)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop)
    (hend : ∀ D' e h', M.SegEnd D (Tree.cut c) p.1 D' e h' → h' = p.1) :
    M.EndsIn (fun D' => {y | (y.1, ((y.2, p.2) : Part 𝔸 W Fml)) ∈ Q D' ∧ y.2 = p.1}) D c p.1 := by
  have hF := hs.unfold
  intro D' e h' hx
  cases e with
  | inl x => exact ⟨x, rfl, hF.exit D' x h' hx, hend D' _ h' hx⟩
  | inr t =>
    obtain ⟨hg, hn⟩ := hF.node D' t h' hx
    obtain ⟨k, v, κ, e⟩ := hx.thr_of_cut hF.sup
    obtain rfl := hgen k v _ (hg _ _ e)
    rw [e] at hn
    exact (hn.stop κ rfl).elim

end Machine

end SSA
