module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidEx.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidEx.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {P : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {x : X} {p p₁ : Part 𝔸 W Fml} {D : Finset 𝔸}

omit [Infinite 𝔸] in
theorem proof_supports_fjThen {s : Set 𝔸} (hP : Supports s P) (hr : Supports s r) :
    Supports s (fjThen P κs r) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .fork) (P, P) _).trans ?_
  refine node_congr (Prod.ext (hP π hπ) (hP π hπ)) fun b => ?_
  rcases b with a | u
  · refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .join) (π⁻¹ • a) fun _ => r).trans ?_
    exact node_congr (smul_inv_smul π a) fun _ => hr π hπ
  · have e : ∀ v : PUnit.{u + 1}, fjK (P := P) (Q := P) κs
        (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) r (Sum.inr v) = stopN κs :=
      fun _ => Tree.ret_bind _ _
    refine (congrArg (π • ·) (e _)).trans (Eq.trans ?_ (e u).symm)
    refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .stop) PUnit.unit κs).trans ?_
    exact node_congr rfl fun e => nomatch e

theorem proof_fjThen_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjThen P κs r))
    (hr : ∀ D', D ⊆ D' → ∀ p' ∈ sem P, M.SafeDRev sem Q Sp D' r p') :
    M.SafeDRev sem Q Sp D (fjThen P κs r) p := by
  refine Machine.safeD_forkRev hsup hP hp (join_emp p) fun a ha => ⟨?_, fun pp' hj => ?_⟩
  · have hc := Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) hsup
      (Finset.subset_insert a D) (r := Sum.inr PUnit.unit) (fun π _ => rfl)
    have e : fjK (P := P) (Q := P) κs
        (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) r
        (Sum.inr PUnit.unit) = stopN κs := Tree.ret_bind _ _
    rw [e] at hc ⊢
    exact Machine.safeD_stopRev hc hp
  · have hj' := Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) hsup
      (Finset.subset_insert a D) (r := Sum.inl a)
      (fun π hπ => congrArg Sum.inl (hπ a (Finset.mem_coe.2 (Finset.mem_insert_self a D))))
    refine Machine.safeD_joinRev hj' hj fun pq hpq p' hj₂ => ?_
    obtain rfl : pq = p' := join_func (join_comm (join_emp pq)) hj₂
    exact hr _ ((Finset.subset_insert a D).trans Finset.subset_union_left) pq hpq

theorem proof_fjThen_validRuns (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hmono : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂)
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjThen P κs r))
    (hr : ∀ D', D ⊆ D' → ∀ p' ∈ sem P, M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' r p')
    (hrp : M.SafeDRev sem Post (fun _ => ∅) D r p) :
    ValidRuns M sem Post (fun _ => ∅) D (fjThen P κs r) p := by
  have e : Tree.bind (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1})
      (fun _ => r) = r := Tree.ret_bind _ _
  have he := EquivSRev.fork_join (P := P) (Q := P) (κs := κs)
    (c := (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1})) (r := r) hW
    hE hsem (Tree.childStops_ret PUnit.unit) (proof_fjThen_safeD hP hp hsup hr)
    (e.symm ▸ hr D subset_rfl p hp)
  rw [e] at he
  exact LeSRev.validRuns hW (fun _ _ _ => Set.Subset.rfl) hPost he.1
    (hrp.validRuns hmono (fun _ _ _ => Set.Subset.rfl))

theorem proof_fork_join_not_safeD {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hp : p ∈ sem P) (hp₁ : p₁ ∈ sem P)
    (hne : ∀ D', ¬ M.SafeDRev sem Q Sp D' r p₁) :
    ¬ M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, P)⟩ (fjK κs c r)) p := by
  intro hs
  obtain ⟨hP, pc, pp, hpc, hsplit, hall⟩ := hs.unfold.fork P P _ rfl
  obtain rfl : pc = p :=
    hP _ _ _ hpc hp (Sub.of_join_left hsplit) (Sub.of_join_left (join_emp p))
  obtain rfl : pp = emp := join_cancel (join_comm hsplit) (join_comm (join_emp pc))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have h1 := (hall a ha).2 (hdl W a P) (join_comm (join_emp _))
  obtain ⟨Qf, p₀, hj, hrest⟩ := h1.unfold.join a _ rfl
  have e := hdl_sub (Sub.of_join_right hj)
  rw [show (hdl W a P).2.1.val a = some ⟨P⟩ from FMap.val_single_self a _] at e
  obtain rfl : P = Qf := congrArg Excl.val (Option.some.inj e)
  obtain rfl : p₀ = emp := join_cancel hj (join_comm (join_emp _))
  exact hne _ (hrest p₁ hp₁ p₁ (join_comm (join_emp p₁)))

omit [Infinite 𝔸] in
theorem proof_supports_fjBot {s : Set 𝔸} (hP : Supports s P) (hx : Supports s x) :
    Supports s (fjBot P κs x) := by
  intro π hπ
  refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .fork) (P, P) _).trans ?_
  refine node_congr (Prod.ext (hP π hπ) (hP π hπ)) fun b => ?_
  rcases b with a | u
  · refine (Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr .join) (π⁻¹ • a)
      fun _ => Tree.ret x).trans ?_
    exact node_congr (smul_inv_smul π a) fun _ => (Tree.smul_ret π x).trans (congrArg _ (hx π hπ))
  · have e : ∀ v : PUnit.{u + 1}, fjK (P := P) (Q := P) κs
        (⊥ : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) (Tree.ret x) (Sum.inr v) = ⊥ :=
      fun _ => Tree.bot_bind _
    exact (congrArg (π • ·) (e _)).trans ((Tree.smul_bot π).trans (e u).symm)

theorem proof_fjBot_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjBot P κs x))
    (hQ : ∀ D', ∀ p' ∈ sem P, (x, p') ∈ Q D') :
    M.SafeDRev sem Q Sp D (fjBot P κs x) p := by
  refine Machine.safeD_forkRev hsup hP hp (join_emp p) fun a ha => ⟨?_, fun pp' hj => ?_⟩
  · have e : fjK (P := P) (Q := P) κs
        (⊥ : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) (Tree.ret x)
        (Sum.inr PUnit.unit) = ⊥ := Tree.bot_bind _
    rw [e]
    exact Machine.safeD_botRev _ _ _ _
  · have hj' := Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) hsup
      (Finset.subset_insert a D) (r := Sum.inl a)
      (fun π hπ => congrArg Sum.inl (hπ a (Finset.mem_coe.2 (Finset.mem_insert_self a D))))
    refine Machine.safeD_joinRev hj' hj fun pq hpq p' hj₂ => ?_
    obtain rfl : pq = p' := join_func (join_comm (join_emp pq)) hj₂
    exact Machine.safeD_retRev (Tree.supports_sub_of_supports (S := thrSigF 𝔸 Fml S) hj'
      Finset.subset_union_left (r := PUnit.unit) (fun _ _ => rfl)) (hQ _ pq hpq)

theorem proof_fjBot_equivS (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hP : Precise sem P) (hp : p ∈ sem P) (hsup : Supports (↑D : Set 𝔸) (fjBot P κs x)) :
    EquivSRev M sem (fun _ => ∅) D (fjBot P κs x) ⊥ p := by
  have e : Tree.bind (⊥ : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1})
      (fun _ => (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) = ⊥ := Tree.bot_bind _
  have he := EquivSRev.fork_join (P := P) (Q := P) (κs := κs)
    (c := (⊥ : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1})) (r := Tree.ret x) hW
    hE hsem Tree.stops_bot (proof_fjBot_safeD hP hp hsup fun _ _ _ => trivial)
    (e.symm ▸ Machine.safeD_botRev _ _ _ _)
  rw [e] at he
  exact he

end Pool

end SSA
