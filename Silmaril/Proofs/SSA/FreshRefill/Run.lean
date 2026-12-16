module

public import Silmaril.SSA.FreshRefill.Defs
import Silmaril.SSA.Krishnaswami.Seg.Names.Thms

/-! New proofs on Neel Krishnaswami's ghost machine, theory §§5.1–3.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FreshRefill.Proofs

open Nom SepAlg Ref Machine

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}

theorem exists_choices (n : ℕ) (γ : I.env Γ) (D : Finset N) :
    ∃ δ B, Choices I n γ D δ B := by
  induction n generalizing Γ D with
  | zero => exact ⟨γ, ∅, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := D.exists_notMem
    obtain ⟨δ, B, h⟩ := ih (Γ := .base I.loc :: Γ) (γ, I.ofName x) (insert x D)
    exact ⟨δ, insert x B, x, hx, B, h, rfl⟩

variable {n : ℕ} {γ : I.env Γ} {D B : Finset N} {δ : I.env (context I n Γ)}

theorem count (h : Choices I n γ D δ B) : B.card = n ∧ Disjoint B D := by
  induction n generalizing Γ D B with
  | zero => rw [h.2]; simp
  | succ n ih =>
    obtain ⟨x, hx, C, hc, rfl⟩ := h
    obtain ⟨hn, hd⟩ := ih hc
    rw [Finset.disjoint_insert_right] at hd
    exact ⟨by rw [Finset.card_insert_of_notMem hd.1, hn], Finset.disjoint_insert_left.mpr ⟨hx, hd.2⟩⟩

private theorem extend_subset (hs : supp (𝔸 := N) γ ⊆ D) (x : N) :
    supp (𝔸 := N) ((γ, I.ofName x) : I.env (.base I.loc :: Γ)) ⊆ insert x D := by
  rw [supp_cons γ (A := .base I.loc) (I.ofName x)]
  exact Finset.union_subset (hs.trans (Finset.subset_insert _ _))
    ((supp_ofName_subset x).trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))

theorem pre_holds (h : Choices I n γ D δ B) (hs : supp (𝔸 := N) γ ⊆ D)
    {F : Assn I Γ} {p : W} (hp : p ∈ F.sat γ) : p ∈ (freshPre n F).sat δ := by
  induction n generalizing Γ D B with
  | zero => exact h.1 ▸ hp
  | succ n ih =>
    obtain ⟨x, hx, C, hc, _⟩ := h
    refine ih hc (extend_subset hs x) (F := F.wk.and Assn.fresh) ⟨hp, ?_⟩
    exact (Finset.disjoint_singleton_left.mpr (fun k => hx (hs k))).mono_left (supp_ofName_subset x)

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 N W)

include he hi h1 in
/-- Use any one fresh vector. Only the exits are restricted. Faulting,
blocking and divergence agree separately, even on unsafe inputs. -/
theorem behavior (h : Choices I n γ D δ B) (r : RTm I (context I n Γ) k .reg) (w : W)
    (hs : supp (𝔸 := N) γ ∪ supp w ⊆ D) :
    (I.M.Faults ((generate n r).den γ) w ↔ I.M.Faults (r.den δ) w) ∧
    (I.M.Blocked ((generate n r).den γ) w ↔ I.M.Blocked (r.den δ) w) ∧
    (I.M.Diverges ((generate n r).den γ) w ↔ I.M.Diverges (r.den δ) w) ∧
    (∀ o, I.M.ExitsTo ((generate n r).den γ) w o ↔ ∃ u, I.M.ExitsTo (r.den δ) w u ∧ o = Res.nu B u) := by
  induction n generalizing Γ D B with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, fun _ => by simp [Res.nu_empty, generate]⟩
  | succ n ih =>
    obtain ⟨x, hx, C, hc, rfl⟩ := h
    have hd := Finset.disjoint_singleton_left.mpr (show x ∉ supp (𝔸 := N) γ from
      fun k => hx (hs (Finset.mem_union_left _ k)))
    have hw : x ∉ supp (𝔸 := N) w := fun k => hx (hs (Finset.mem_union_right _ k))
    have eqv : I.M.Equivariant := withGhost_equivariant he
    have ni : I.M.NoInvent := withGhost_noInvent hi h1
    have sn : Supports (↑(∅ : Finset N) : Set N) (I.new : I.T N) := fun π _ => I.smul_new π
    have sd := funSupports_cont (generate (Γ := .base I.loc :: Γ) n r) γ I.ofName I.ofName_smul
    have one : I.M.OutIs I.new w (newSet w) := outIs_op rfl
    rw [newSet_eq hw] at one
    have ex := (one.2.2 _).mpr rfl
    have uniq := fun o => (one.2.2 o).mp
    obtain ⟨f, e, d⟩ := bind_uniq eqv ni sn sd one.1 one.2.1 ex uniq hd
    have nb : ¬ I.M.Blocked I.new w := fun b =>
      (newSet_nonempty w).ne_empty (Option.some.inj (blocked_op_iff.mp b))
    have bl : I.M.Blocked ((generate (n+1) r).den γ) w ↔
        I.M.Blocked ((generate n r).den (γ, I.ofName x)) w :=
      ⟨fun b => halts_bind_uniq (x := x) eqv eqv.block sn sd uniq hd b nb, ex.halts_bind eqv eqv.block sd hd⟩
    obtain ⟨f', b', d', e'⟩ := ih hc r (Finset.union_subset
      (extend_subset (Finset.subset_union_left.trans hs) x)
      (Finset.subset_union_right.trans (hs.trans (Finset.subset_insert _ _))))
    refine ⟨f.trans f', bl.trans b', d.trans d', fun o => (e o).trans ?_⟩
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (e' v).mp hv
      exact ⟨u, hu, by rw [← Seg.nu_union, Finset.singleton_union]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, (e' _).mpr ⟨u, hu, rfl⟩, by rw [← Seg.nu_union, Finset.singleton_union]⟩

end SSA.FreshRefill.Proofs
