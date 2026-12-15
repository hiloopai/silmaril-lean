module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Run.Rounds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SafeTotal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Safe.proof_exits_perm (hE : M.Equivariant) {D D' : Finset 𝔸} {c : Tree S.R X} {h g w w' : W}
    {Q : Set (X × W)} (hs : M.Safe {emp} D c h (fun _ => Q)) (hj : Join h g w)
    {B : Finset 𝔸} {x : X} (hex : M.Exits c w B x w') (hD : D ⊆ D') (hB : Disjoint B D') :
    ∃ (π : FinPerm 𝔸) (h' : W), (∀ a ∈ D', π a = a) ∧ Join h' g (π • w') ∧ (π • x, h') ∈ Q := by
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := hex.avoiding hE D'
  obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq D' hB hav.disjoint
  have e1 : π • x = x₁ := congrArg Prod.fst hπ
  have e2 : π • w' = w₁ := congrArg Prod.snd hπ
  subst e1 e2
  obtain ⟨h', s', hs', rfl, hj', hg', hm⟩ :=
    Safe.exitsAv (hav.mono hD) hs rfl (join_emp h) hj
  obtain rfl := join_func (join_emp h') hj'
  exact ⟨π, h', hfix, hg', hm⟩

theorem Safe.proof_dagger_total (hE : M.Equivariant) {c : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop} (hwf : WellFounded r)
    {Q : Set (Y × W)} {J : ι → Set (X × W)}
    (hc : ∀ n x h, (x, h) ∈ J n →
      ∃ D, M.Safe {emp} D (c x) h (fun _ => sumPost Q {p | ∃ m, r m n ∧ p ∈ J m}))
    (ht : ∀ n x h, (x, h) ∈ J n → ∀ g w, SepAlg.Join h g w →
      ¬ M.Diverges (c x) w ∧ ¬ M.Blocked (c x) w)
    {n : ι} {x : X} {h : W} (hx : (x, h) ∈ J n) {g w : W} (hj : SepAlg.Join h g w) :
    ¬ M.Diverges (Tree.dagger c x) w ∧ ¬ M.Blocked (Tree.dagger c x) w := by
  induction n using hwf.induction generalizing x h w with
  | _ n ih =>
    obtain ⟨D, hsafe⟩ := hc n x h hx
    obtain ⟨hnd, hnb⟩ := ht n x h hx g w hj
    have hD : D ⊆ D ∪ sc ∪ supp x := Finset.subset_union_left.trans Finset.subset_union_left
    have hsc : sc ⊆ D ∪ sc ∪ supp x := Finset.subset_union_right.trans Finset.subset_union_left
    have hscx : sc ∪ supp x ⊆ D ∪ sc ∪ supp x :=
      Finset.union_subset_union_left Finset.subset_union_right
    -- a round that goes back to the loop: the rest of the loop, renamed, is lower
    have round : ∀ {B : Finset 𝔸} {x' : X} {w₁ : W}, M.Exits (c x) w B (Sum.inr x') w₁ →
        Disjoint B (D ∪ sc ∪ supp x) → ∃ π : FinPerm 𝔸, (∀ a ∈ (↑sc : Set 𝔸), π a = a) ∧
          ¬ M.Diverges (Tree.dagger c (π • x')) (π • w₁) ∧
          ¬ M.Blocked (Tree.dagger c (π • x')) (π • w₁) := by
      intro B x' w₁ hex hB
      obtain ⟨π, h₁, hπ, hj₁, hm⟩ := hsafe.proof_exits_perm hE hj hex hD hB
      obtain ⟨m, hm, hm₁⟩ : ∃ m, r m n ∧ (π • x', h₁) ∈ J m := hm
      exact ⟨π, fun a ha => hπ a (hsc (Finset.mem_coe.1 ha)), ih m hm hm₁ hj₁⟩
    constructor
    · intro hdiv
      rcases (hdiv.rounds hE hcs (D ∪ sc ∪ supp x)).unfold with h1 | ⟨B, x', w₁, hex, hB, hl⟩
      · exact hnd h1
      · obtain ⟨π, hπ, hd, -⟩ := round hex hB
        have hdiv' := (hl.diverges hE hcs hsc).smul hE π
        rw [hcs.dagger π hπ x'] at hdiv'
        exact hd hdiv'
    · intro hbl
      have hr := Halts.rounds hE hE.block hcs ((M.blocked_iff_halts _ _).1 hbl)
        (D := D ∪ sc ∪ supp x) hscx
      cases hr with
      | here h1 => exact hnb h1
      | @next _ _ w₁ _ x' hex hB hr' =>
        obtain ⟨π, hπ, -, hb⟩ := round hex hB
        have hbl' := hr'.halts hE hE.block hcs hsc
        rw [← Tree.dagger_fix] at hbl'
        have hbl'' := Blocked.smul hE hbl' π
        rw [hcs.dagger π hπ x'] at hbl''
        exact hb hbl''

end Machine

end SSA
