module

public import Silmaril.SSA.Krishnaswami.Par.Joined.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Joined.lean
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

attribute [local instance] instNominalPUnit

theorem Safe.proof_and₀ {D : Finset 𝔸} {c : Tree S.R X} {h : W} {Q₁ Q₂ : Finset 𝔸 → Set (X × W)}
    (s₁ : M.Safe {emp} D c h Q₁) (s₂ : M.Safe {emp} D c h Q₂) :
    M.Safe {emp} D c h (fun D => Q₁ D ∩ Q₂ D) := by
  refine ⟨fun D c h => M.Safe {emp} D c h Q₁ ∧ M.Safe {emp} D c h Q₂, ⟨s₁, s₂⟩, ?_⟩
  rintro D c h ⟨s₁, s₂⟩
  obtain ⟨hsup, hret₁, hstep₁⟩ := s₁.unfold
  obtain ⟨-, hret₂, hstep₂⟩ := s₂.unfold
  refine ⟨hsup, fun x e => ⟨hret₁ x e, hret₂ x e⟩, fun s hs g w hsI hj hg => ?_⟩
  obtain ⟨hnf, hst₁⟩ := hstep₁ s hs g w hsI hj hg
  obtain ⟨-, hst₂⟩ := hstep₂ s hs g w hsI hj hg
  refine ⟨hnf, fun B N c' w' hs₁ hd => ?_⟩
  obtain ⟨h₁, e₁, k₁, he₁, hj₁, hg₁, hr₁⟩ := hst₁ B N c' w' hs₁ hd
  obtain ⟨h₂, e₂, k₂, he₂, hj₂, hg₂, hr₂⟩ := hst₂ B N c' w' hs₁ hd
  obtain rfl : e₁ = emp := he₁
  obtain rfl : e₂ = emp := he₂
  obtain rfl : h₁ = k₁ := join_func (join_emp h₁) hj₁
  obtain rfl : h₂ = k₂ := join_func (join_emp h₂) hj₂
  obtain rfl : h₁ = h₂ := join_cancel hg₁ hg₂
  exact ⟨h₁, emp, h₁, rfl, join_emp h₁, hg₁, hr₁, hr₂⟩

theorem Safe.proof_thread_ret {I : Set W} {D : Finset 𝔸} {h : W}
    (s : M.Safe I D (Tree.fs 𝔸 (Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1})).1 h
      (thPost 𝔸 W)) : h = emp := by
  rw [fs_ret_val] at s
  exact s.ret_mem

omit [Infinite 𝔸] in
theorem proof_supports_of_lift {D : Finset 𝔸} {c : Tree S.R X}
    (h : Supports (↑D : Set 𝔸) (Sched.lift 𝔸 c : Tree S.R (X × Th 𝔸 S))) :
    Supports (↑D : Set 𝔸) c := fun π hπ => by
  have := congrArg Sched.close (h π hπ)
  rwa [← Sched.smul_close, Sched.close_lift] at this

omit [Infinite 𝔸] in
theorem proof_funSupports_liftRet : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) fun x : X =>
    (Tree.ret (x, Tree.fs 𝔸 (Tree.ret PUnit.unit)) : Tree S.R (X × Th 𝔸 S)) :=
  fun π _ x => by
    rw [Tree.smul_ret]
    show Tree.ret (π • x, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret]

theorem Safe.proof_lift_inv {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    {Q : Finset 𝔸 → Set ((X × Th 𝔸 S) × W)} (s : M.Safe I D (Sched.lift 𝔸 c) h Q) :
    M.Safe I D c h
      (fun D => {p | ((p.1, Tree.fs 𝔸 (Tree.ret PUnit.unit)), p.2) ∈ Q D}) := by
  refine ⟨fun D c h => M.Safe I D (Sched.lift 𝔸 c) h Q, s, ?_⟩
  intro D c h s
  obtain ⟨hsup, hret, hstep⟩ := s.unfold
  refine ⟨proof_supports_of_lift hsup, fun x e => ?_, fun s hs g w hsI hj hg => ?_⟩
  · subst e
    exact hret (x, Tree.fs 𝔸 (Tree.ret PUnit.unit)) (Tree.ret_bind _ _)
  · obtain ⟨hnf, hst⟩ := hstep s hs g w hsI hj hg
    refine ⟨fun a κ e => ?_, fun B N c' w' hs₁ hd => ?_⟩
    · subst e
      exact hnf a _ (Tree.bind_node a κ _)
    · exact hst B N _ w' (hs₁.bind proof_funSupports_liftRet (Finset.disjoint_empty_right B)) hd

theorem Safe.proof_roInv_joined {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} (hc : Sched.Joined c)
    {h : W} {Q : Finset 𝔸 → Set (X × W)} (s : M.Safe {emp} D c h (spawnPost M {emp} Q))
    (r : M.Safe {emp} D c h (keepPost h)) :
    M.Safe {emp} D c h (spawnPost M {emp} fun D => {p | p ∈ Q D ∧ p.2 = h}) := by
  obtain ⟨c, rfl⟩ := hc
  refine Safe.lift (((s.proof_and₀ r).proof_lift_inv).conseq ?_)
  rintro D ⟨x, k⟩ ⟨⟨h₁, h₂, hj, hm, ht⟩, hk⟩
  obtain rfl : h₂ = emp := Safe.proof_thread_ret ht
  obtain rfl : h₁ = k := join_func (join_emp h₁) hj
  exact ⟨hm, hk⟩

theorem Holds.proof_roInv_lift (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c : Tree S.R X} (hA : Acts 𝒜 c) {m : Mode} {ε : Fx}
    {D₀ : Finset 𝔸} {P F' : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (hH : M.Holds m ε D₀ c P Q) (hro : ε.ro) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ∪ sF ⊆ D) {h : W} (hh : h ∈ P ∩ F') :
    M.Safe {emp} D (Sched.lift 𝔸 c) h
      (spawnPost M {emp} fun _ => {q | q ∈ Q ∧ q.2 ∈ F'}) := by
  have hQ' : Supports (↑(sQ ∪ sF) : Set 𝔸) {q : X × W | q ∈ Q ∧ q.2 ∈ F'} :=
    supports_set fun π hπ q hq =>
      ⟨Supports.smul_mem hQ (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) hq.1,
        Supports.smul_mem hF (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) hq.2⟩
  exact Safe.lift ((hH.roInv hE hQ hF hro).triple.safe hW h𝒜 hA hQ' hs hsQ hh)

theorem Holds.proof_keep_lift (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c : Tree S.R X} (hA : Acts 𝒜 c) {m : Mode} {ε : Fx}
    {D₀ : Finset 𝔸} {P : Set W} {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hH : M.Holds m ε D₀ c P Q) (hro : ε.ro) {D : Finset 𝔸}
    (hs : Supports (↑D : Set 𝔸) c) {h : W} (hsQ : sQ ∪ supp h ⊆ D) (hh : h ∈ P) :
    M.Safe {emp} D (Sched.lift 𝔸 c) h (keepPost h) := by
  have hF : Supports (↑(supp (𝔸 := 𝔸) h) : Set 𝔸) ({h} : Set W) := supports_set fun π hπ p hp => by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp, smul_eq_of_fixes_supp hπ]
  have s := (Holds.proof_roInv_lift hE hW h𝒜 hA hQ hF hH hro hs hsQ ⟨hh, rfl⟩).proof_lift_inv
  refine Safe.bind (sd := ∅) proof_funSupports_liftRet (Finset.empty_subset _) s ?_
  rintro D' x h' - hx ⟨h₁, h₂, hj, ⟨-, hk⟩, ht⟩
  obtain rfl : h₂ = emp := Safe.proof_thread_ret ht
  obtain rfl : h₁ = h' := join_func (join_emp h₁) hj
  refine safe_ret (fun π hπ => ?_) hk
  rw [proof_funSupports_liftRet π (fun _ ha => (Finset.notMem_empty _ ha).elim) x,
    Tree.ret_inj ((Tree.smul_ret π x).symm.trans (hx π hπ))]

end Machine

end SSA
