module

public import Silmaril.Proofs.SSA.SeparationComparison.Inhale

/-! New moving-frame proofs of Neel Krishnaswami's havoc-past and
commute-havoc (A5), using the exhale and inhale exchanges separately.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {M : Machine A S W} {T : Type} {V : T → Type} [∀ t, Nominal A (V t)]
  {t : T} {Q : Fam A (V t) W} {a : (ghostSig A S V W).Act}
  {n : Finset A} {h : W}

variable {X : Type} [Nominal A X] {k : (ghostSig A S V W).R a → Tree (ghostSig A S V W).R X}
  {p r : W} {u : V t}

private theorem exhale_exchange (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a)
    (nb : ∀ v O, (M.withGhostT V).step a v = some O → O.Nonempty)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat u)
    (ok : (M.withGhostT V).step a r ≠ none) :
    (M.withGhostT V).AgreeNom n
      (two (exhA S t Q) a (fun _ x => x)) (two a (exhA S t Q) (fun x _ => x)) h := by
  have hl : (M.withGhostT V).LocalAct (exhA S t Q) :=
    only_localAct_of hd (localAct_exhale w1 hd)
  have hn : supp (𝔸 := A) (exhA S t Q) ⊆ n := by rw [ActSig.supp_act]; exact hq
  have h0 : (M.withGhostT V).step (exhA S t Q) p ≠ none := by
    rw [withGhostT_step_exhale_of w1 hd (join_comm (join_emp p)) hp]
    exact Option.some_ne_none _
  refine agreeNom_commute_local (withGhostT_equivariant e) (withGhostT_noInvent i w1)
    w1 (fun _ _ _ => rfl) hn ha hh hl loc h0 ok (join_comm j) (join_emp h) ?_ nb
  intro v O eq
  rw [withGhostT_step_exhale hd] at eq
  obtain rfl := orFault_eq_some eq
  exact orFault_ne_none (fun h => Option.some_ne_none _ (eq.symm.trans h))

private theorem swap_tail (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    {b : (ghostSig A S V W).Act} (ha : supp a ⊆ n) (hb : supp b ⊆ n)
    (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (sw : (M.withGhostT V).AgreeNom n (two b a (fun _ x => x)) (two a b (fun x _ => x)) h) :
    (M.withGhostT V).AgreeNom n
      ((Tree.op b).bind fun _ => (Tree.op a).bind k)
      ((Tree.op a).bind fun x => (Tree.op b).bind fun _ => k x) h := by
  have hs := (supports_two (a := b) (b := a) (f := fun _ x => x) (fun _ _ _ => rfl)).mono
    (Finset.coe_subset.mpr (Finset.union_subset hb ha))
  have ht := (supports_two (a := a) (b := b) (f := fun x _ => x) (fun _ _ _ => rfl)).mono
    (Finset.coe_subset.mpr (Finset.union_subset ha hb))
  have res := AgreeNom.bind (withGhostT_equivariant e) (withGhostT_noInvent i w1) w1 hs ht hh hk hk
    sw (fun _ _ _ => AgreeNom.refl ..)
  simpa only [two, Tree.bind_assoc, Tree.ret_bind] using res

private theorem exit_op {b : (ghostSig A S V W).Act} {z : (ghostSig A S V W).R b} {v : W}
    (ex : (M.withGhostT V).AExit n (Tree.op b) h z v) :
    ∃ g w B w', Join h g w ∧ (M.withGhostT V).Step (Tree.op b) w B (Tree.ret z) w' ∧
      Join v g w' := by
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, ex⟩ := ex
  obtain ⟨_, _, _, _, _, _, _, _, _, _, j, step, j', _, tail, _⟩ :=
    ex.of_op_bind (Tree.bind_ret _).symm
  obtain ⟨_, rfl, rfl⟩ := tail.of_ret
  exact ⟨_, _, _, _, j, step, j'⟩

private theorem after_exhale (w1 : NomSepAlg.W1 A W) (hd : Q.Determinate) (j : Join r p h)
    (hp : p ∈ Q.sat u) {x : V t} {v : W}
    (ex : (M.withGhostT V).AExit n (exhaleT S t Q) h x v) : v = r := by
  obtain ⟨_, _, _, _, j₁, step, j₂⟩ := exit_op (b := exhA S t Q) ex
  obtain ⟨_, hp', j', _⟩ := exhale_step_part w1 hd j₁ step j₂
  exact (hd j' j hp' hp).2

section Bind
variable {Y : Type} [Nominal A Y] {b : Tree (ghostSig A S V W).R Y}
  {c d : Tree (ghostSig A S V W).R X}

private theorem after (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (hh : supp h ⊆ n) (hb : Supports (↑n : Set A) b)
    (hc : Supports (↑n : Set A) c) (hd : Supports (↑n : Set A) d)
    (post : ∀ x v, (M.withGhostT V).AExit n b h x v →
      (M.withGhostT V).AgreeNom (n ∪ supp x ∪ supp v) c d v) :
    (M.withGhostT V).AgreeNom n (b.bind fun _ => c) (b.bind fun _ => d) h :=
  AgreeNom.bind (withGhostT_equivariant e) (withGhostT_noInvent i w1) w1 hb hb hh
    (fun π f _ => hc π f) (fun π f _ => hd π f) (AgreeNom.refl ..) post

omit [DecidableEq A] [Infinite A] in
private theorem prepend (hb : Supports (↑n : Set A) b) (hc : Supports (↑n : Set A) c) :
    Supports (↑n : Set A) (b.bind fun _ => c) := by
  intro π fix
  rw [Tree.smul_bind, hb π fix, hc π fix]

omit [DecidableEq A] [Infinite A] in
private theorem before_tail (hb : Supports (↑n : Set A) b) (hk : FunSupports (↑n : Set A) k) :
    FunSupports (↑n : Set A) (fun x => b.bind fun _ => k x) := by
  intro π fix x
  rw [Tree.smul_bind, hb π fix, hk π fix]

private theorem act_supp (ha : supp a ⊆ n) (hk : FunSupports (↑n : Set A) k) :
    Supports (↑n : Set A) ((Tree.op a).bind k) := by
  have hs := Tree.supports_op ((supp_supports a).mono (Finset.coe_subset.mpr ha))
  simpa only [Set.union_self] using Tree.supports_bind hs hk

end Bind

theorem commute_havoc (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (loc : (M.withGhostT V).LocalAct a) (nr : NoRelease (M.withGhostT V) a)
    (nb : ∀ v O, (M.withGhostT V).step a v = some O → O.Nonempty)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat u)
    (ok : (M.withGhostT V).step a r ≠ none) :
    (M.withGhostT V).AgreeNom n
      ((exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => (Tree.op a).bind k)
      ((Tree.op a).bind fun x => (exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => k x) h := by
  have hx := supports_exhaleT (S₀ := S) hq
  have hy := supports_inhaleT (S₀ := S) hq
  have he : supp (𝔸 := A) (exhA S t Q) ⊆ n := by rw [ActSig.supp_act]; exact hq
  refine AgreeNom.trans ?_ (swap_tail e i w1 ha he hh (before_tail hy hk)
    (exhale_exchange e i w1 loc nb ha hq hh hd j hp ok))
  refine after e i w1 hh hx (prepend hy (act_supp ha hk)) (act_supp ha (before_tail hy hk)) ?_
  intro x v ex
  obtain rfl := after_exhale w1 hd j hp ex
  have ext : n ⊆ n ∪ supp x ∪ supp v := Finset.subset_union_left.trans Finset.subset_union_left
  have hi : supp (𝔸 := A) (inhA S t Q) ⊆ n := by rw [ActSig.supp_act]; exact hq
  exact swap_tail e i w1 (ha.trans ext) (hi.trans ext) Finset.subset_union_right
    (hk.mono (Finset.coe_subset.mpr ext))
    (inhale_exchange i w1 loc nr (ha.trans ext) (hq.trans ext) Finset.subset_union_right ok)

private theorem absorb (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (w2 : NomSepAlg.W2 A W) (hq : supp Q ⊆ n) (hh : supp h ⊆ n)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat u)
    {z : Tree (ghostSig A S V W).R X} (hz : Supports (↑n : Set A) z) :
    (M.withGhostT V).AgreeNom n
      ((exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => (exhaleT S t Q).bind fun _ => z)
      ((exhaleT S t Q).bind fun _ => z) h := by
  have pre : h ∈ star (Q.sat u) Set.univ := ⟨_, _, hp, Set.mem_univ _, join_comm j⟩
  have agr := agreeNom_havoc_exhale i w1 w2 (fun a _ p => ⟨a, p⟩) hd hd hq hq hh hh pre
  have kz : FunSupports (↑n : Set A) (fun _ : W => z) := fun π fix _ => hz π fix
  have res := AgreeNom.bind (withGhostT_equivariant e) (withGhostT_noInvent i w1) w1
    (supports_havoc_exhale_ret hq hq hh) (supports_exhale_ret hq hh) hh kz kz agr
    (fun _ _ _ => AgreeNom.refl ..)
  simpa only [Tree.bind_assoc, Tree.ret_bind] using res

theorem havoc_past (e : M.Equivariant) (i : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (w2 : NomSepAlg.W2 A W) (loc : (M.withGhostT V).LocalAct a)
    (nb : ∀ v O, (M.withGhostT V).step a v = some O → O.Nonempty)
    (ha : supp a ⊆ n) (hq : supp Q ⊆ n) (hh : supp h ⊆ n) (hk : FunSupports (↑n : Set A) k)
    (hd : Q.Determinate) (j : Join r p h) (hp : p ∈ Q.sat u)
    (ok : (M.withGhostT V).step a r ≠ none) :
    (M.withGhostT V).AgreeNom n
      ((exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ =>
        (Tree.op a).bind fun x => (exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => k x)
      ((Tree.op a).bind fun x => (exhaleT S t Q).bind fun _ => (inhaleT S t Q).bind fun _ => k x) h := by
  have hx := supports_exhaleT (S₀ := S) hq
  have hy := supports_inhaleT (S₀ := S) hq
  have he : supp (𝔸 := A) (exhA S t Q) ⊆ n := by rw [ActSig.supp_act]; exact hq
  have kt := before_tail hy hk
  have hs := act_supp ha kt
  have su := act_supp ha (before_tail hx kt)
  have sv := prepend hx hs
  refine AgreeNom.trans ?_ (swap_tail e i w1 ha he hh kt
    (exhale_exchange e i w1 loc nb ha hq hh hd j hp ok))
  refine AgreeNom.trans ?_ (absorb e i w1 w2 hq hh hd j hp hs)
  refine after e i w1 hh hx (prepend hy su) (prepend hy sv) ?_
  intro x v ex
  obtain rfl := after_exhale w1 hd j hp ex
  have ext : n ⊆ n ∪ supp x ∪ supp v := Finset.subset_union_left.trans Finset.subset_union_left
  have sub := Finset.coe_subset.mpr ext
  refine after e i w1 Finset.subset_union_right (hy.mono sub) (su.mono sub) (sv.mono sub) ?_
  intro y w ex'
  obtain ⟨_, _, _, _, j₁, step, j₂⟩ := exit_op (b := inhA S t Q) ex'
  obtain ⟨_, hp', j', _⟩ := inhale_step_part w1 j₁ step j₂
  have more : n ⊆ n ∪ supp x ∪ supp v ∪ supp y ∪ supp w :=
    ext.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  exact (swap_tail e i w1 (ha.trans more) (he.trans more) Finset.subset_union_right
    (kt.mono (Finset.coe_subset.mpr more))
    (exhale_exchange e i w1 loc nb (ha.trans more) (hq.trans more) Finset.subset_union_right
      hd j' hp' ok)).symm

end SSA.SeparationComparison.Proofs
