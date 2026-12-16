module

public import Silmaril.SSA.RetainedNames.Pool

/-! # From the pool to the scheduler and nominal outcomes -/

public section

namespace Silmaril.SSA.RetainedNames.Proofs

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable {M : Machine 𝔸 S W} {L : Context 𝔸 El W}

private theorem reply_fixed (π : FinPerm 𝔸) (i : ι) : π • L.reply i = L.reply i :=
  smul_eq_of_fixes_supp (by simp [L.nameless])

theorem locks_closed (hf : ∀ (π : FinPerm 𝔸) i, π • L.family i = L.family i) :
    (locks M L).Closed := by
  constructor
  · rintro π ⟨k | (i | i), _⟩ <;> rfl
  · rintro π ⟨k | (i | i), _⟩ b
    · rfl
    all_goals
      change π • (b : El i) = L.reply i ↔ (b : El i) = L.reply i
      exact ⟨fun e => smul_left_cancel π (e.trans (reply_fixed π i).symm),
        fun e => (congrArg (π • ·) e).trans (reply_fixed π i)⟩
  · intro π i r hr
    have hm := (Fam.mem_smul_sat (π := π) (𝓟 := L.family i) (a := L.reply i)).2 hr
    rwa [hf, reply_fixed] at hm

variable [DecidableEq ι]

theorem shared_equivariant (hE : M.Equivariant)
    (hf : ∀ (π : FinPerm 𝔸) i, π • L.family i = L.family i) :
    (shared M L).Equivariant := by
  apply lockMachine_equivariant _ (locks_closed hf)
  rintro π ⟨k | (i | i), v⟩ w
  · exact hE π ⟨k, v⟩ w
  · have he := withTake_equivariant (El := El) hE π ⟨.inr i, L.family i⟩ w
    change some (takeSet (π • L.family i) (π • w)) = _ at he
    rw [hf π i] at he
    exact he
  · change orFault (exhaleSet (L.family i) (π • w)) =
      (orFault (exhaleSet (L.family i) w)).map (fun O => (π • ·) '' O)
    rw [← orFault_image, exhaleSet_equivariant, hf]

omit [DecidableEq ι] in
private theorem reply_bound (i : ι) (w : W) (F F' : Free ι) (t : Finset 𝔸) :
    supp (Res.mk (∅ : Finset 𝔸) (L.reply i, (w, F'))) ⊆ t ∪ supp (w, F) := by
  rw [Res.supp_mk, supp_res_lockState, supp_prod, L.nameless, Finset.empty_union,
    Finset.sdiff_empty, supp_lockState]
  exact Finset.subset_union_right

theorem shared_noInvent (hi : M.NoInvent) : (shared M L).NoInvent := by
  rintro ⟨k | (i | i), v⟩ ⟨w, F⟩ O he o hm
  · change (M.step ⟨k, v⟩ w).map _ = some O at he
    cases h : M.step ⟨k, v⟩ w with
    | none => rw [h] at he; cases he
    | some O' =>
      rw [h] at he
      cases Option.some.inj he
      obtain ⟨B, b, w', hz, rfl⟩ := hm
      let b' : S.Ret k := b
      let a : S.Act := ⟨k, v⟩
      have hb : supp (Res.mk B (b', w')) ⊆ supp (𝔸 := 𝔸) a ∪ supp w := hi a w O' h _ hz
      rw [Res.supp_mk, ActSig.supp_act] at hb
      rw [ActSig.supp_act, supp_lockState]
      have hm' : supp (Res.mk B (b', (w', F))) ⊆ supp (𝔸 := 𝔸) a.arg ∪ supp w := by
        rw [Res.supp_mk, supp_res_lockState]
        exact hb
      exact hm'
  · cases Option.some.inj he
    obtain ⟨b, F', _, _, hb, rfl⟩ := hm
    change b = L.reply i at hb
    subst b
    exact reply_bound i w F _ _
  · cases Option.some.inj he
    obtain ⟨b, F', _, hb, rfl⟩ := hm
    change b = L.reply i at hb
    subst b
    exact reply_bound i w F _ _

variable {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
  {c₁ : Tree (knownSig 𝔸 S El W).R X} {c₂ : Tree (knownSig 𝔸 S El W).R Y}
  {s₁ s₂ sQ₁ sQ₂ : Finset 𝔸}

theorem inter_triple (𝒮 : (shared M L).Sched) (hE : M.Equivariant) (hi : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hf : ∀ (π : FinPerm 𝔸) i, π • L.family i = L.family i)
    (a₁ : Acts (Allowed M L) c₁) (a₂ : Acts (Allowed M L) c₂)
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (t₁ : (M.withKnown El).Triple c₁ (kn P₁) (knPost Q₁))
    (t₂ : (M.withKnown El).Triple c₂ (kn P₂) (knPost Q₂))
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) :
    (shared M L).Triple (𝒮.inter c₁ c₂) (star (up ι (star P₁ P₂)) (LockInv (locks M L)))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv (locks M L))) := by
  intro q init g w frame
  let D := (s₁ ∪ s₂) ∪ (sQ₁ ∪ sQ₂) ∪ (supp w ∪ supp g)
  have hc : s₁ ∪ s₂ ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hq : sQ₁ ∪ sQ₂ ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hw : supp w ∪ supp g ⊆ D := Finset.subset_union_right
  have known : Known D c₁ c₂ w :=
    ⟨supports_mono (Finset.subset_union_left.trans hc) hs₁,
      supports_mono (Finset.subset_union_right.trans hc) hs₂, Finset.subset_union_left.trans hw⟩
  have q₁ : Supports (↑D : Set 𝔸) Q₁ := supports_mono (Finset.subset_union_left.trans hq) hQ₁
  have q₂ : Supports (↑D : Set 𝔸) Q₂ := supports_mono (Finset.subset_union_right.trans hq) hQ₂
  have qout := supports_starPost (supports_upPost (ι := ι) (supports_parPost q₁ q₂))
    (supports_lockInv (locks_closed (M := M) hf))
  rw [Set.union_self, Finset.coe_empty, Set.union_empty] at qout
  have e := shared_equivariant hE hf
  have i := shared_noInvent (L := L) hi
  constructor
  · apply 𝒮.not_faults_inter e i known
    intro d₁ d₂ w' hr
    obtain ⟨hn₁, hn₂, _⟩ := pool_reaches hW hi a₁ a₂ t₁ t₂ known q₁ q₂ init frame hr
    exact ⟨hn₁, hn₂⟩
  · intro B r w' ex
    obtain ⟨A, x, y, z, run, eq⟩ :=
      (𝒮.exitsTo_inter_iff e i known (Res.mk B (r, w'))).1 ⟨B, r, w', ex, rfl⟩
    obtain ⟨q', hj, hp⟩ := pool_exits hW hi a₁ a₂ t₁ t₂ known q₁ q₂ init frame run
    exact ⟨A, (x, y), q', z, eq, run.disjoint.mono_right (Finset.subset_union_right.trans hw),
      ⟨D, qout, run.disjoint⟩, hj, hp⟩

end Silmaril.SSA.RetainedNames.Proofs
