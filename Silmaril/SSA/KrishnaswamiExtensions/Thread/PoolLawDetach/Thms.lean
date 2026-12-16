module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawDetach.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

/-! ## Parts with a handle -/

/-- A part that composes with a handle of `a` has none of `a`. -/
theorem not_mem_of_join_hdl {a : 𝔸} {Q : Fml} {p z : Part 𝔸 W Fml}
    (h : Join p (hdl W a Q) z) : p.2.1.val a = none :=
  proof_not_mem_of_join_hdl h

/-- A part of a part with no handle of `a` has none. -/
theorem hdl_none_of_sub {a : 𝔸} {u w : Part 𝔸 W Fml} (h : Sub u w) (hw : w.2.1.val a = none) :
    u.2.1.val a = none :=
  proof_hdl_none_of_sub h hw

/-- A part with a handle of `a` is two parts, of which the first has no handle of `a`: the second
has the handle. -/
theorem join_split_hdl {a : 𝔸} {Q : Fml} {u v w w₀ : Part 𝔸 W Fml} (h : Join u v w)
    (hw : Join w₀ (hdl W a Q) w) (hu : u.2.1.val a = none) :
    ∃ v₀, Join v₀ (hdl W a Q) v ∧ Join u v₀ w₀ :=
  proof_join_split_hdl h hw hu

/-- The same, for the parts in the other order. -/
theorem join_hdl_left {a : 𝔸} {Q : Fml} {y f w w₀ : Part 𝔸 W Fml} (h : Join y f w)
    (hw : Join w₀ (hdl W a Q) w) (hf : f.2.1.val a = none) :
    ∃ y₀, Join y₀ (hdl W a Q) y ∧ Join y₀ f w₀ :=
  proof_join_hdl_left h hw hf

theorem NodeOf.made {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    (h : NodeOf c l B N c') : l.made = B :=
  NodeOf.proof_made h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## The step of a thread at a node of the table -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at a node of the table other than `fork` and `stop`: the label, the result
of the node, and what the node does to the table and to the part.  The node with any other
continuation has the same label. -/
theorem Step.node_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Step M sem σ g s B N σ₁) (hs : σ.pool.val s = some (Tree.node ⟨.inr k, v⟩ κ, p))
    (hk : k ≠ .fork) (hk' : k ≠ .stop) :
    ∃ (l : Lbl 𝔸 W Fml) (x : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩) (T' : Tbl 𝔸 W Fml)
      (p' : Part 𝔸 W Fml),
      (∀ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X,
        NodeOf (Tree.node ⟨.inr k, v⟩ κ') l B N (κ' x)) ∧
      TAct sem σ.toTbl p l T' p' ∧ σ₁ = (σ.withTbl T').setThr s (κ x) p' :=
  Step.proof_node_inv h hs hk hk'

/-! ## A node, without the handle -/

/-- **A node done with a part that has the handle of `a` is done without the handle**, and the part
after is the part after with the handle: for a thread at the node that is safe without the
handle.  The node is not a `join` or a `detach` of `a`, and a `newlock` or a `release` gives up a part
that has not the handle, because the formula is precise. -/
theorem TAct.unframe_hdl {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    {T T₁ : Tbl 𝔸 W Fml} {p p₀ p₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    (hLP : ∀ ℓ κ, c = Tree.node ⟨.inr .release, ℓ⟩ κ → LocksPrecise sem p)
    (hs₀ : M.SafeD sem Qr Sp D₀ c p₀) (hn : NodeOf c l B N c') (hact : TAct sem T p l T₁ p₁)
    (hj : Join p₀ (hdl W a Q) p) :
    ∃ p₁', TAct sem T p₀ l T₁ p₁' ∧ Join p₁' (hdl W a Q) p₁ :=
  TAct.proof_unframe_hdl hLP hs₀ hn hact hj

variable {E : Env 𝔸 W Fml X} {t a : 𝔸} {k : ThrKind.{u}}
  {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- For a node of the table other than `fork`: the right does the node, with the handle, and the
`detach`. -/
theorem da_mid (hk : k ≠ .fork) (hk' : k ≠ .stop) :
    DAMid (S := S) M sem E t a κ (fun x => detachN a (κ x)) p :=
  proof_da_mid hk hk'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The relation is kept**, beside an environment whose moves make the names of their labels,
if the right has the steps for the node of the left.  The `detach` of the left is no step of the
right. -/
theorem da_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B)
    (hmid : DAMid (S := S) M sem E t a κ κ' p) :
    (sys M sem E).ISim (sys M sem E) (DARel (S := S) sem E t a κ κ' p) :=
  proof_da_isim hfr hmid

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem DARel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DARel sem E t a κ κ' p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  DARel.proof_same h

/-- **The relation is kept.**  When the left does the node, the right does the `detach` and the node:
it can do the node without the handle, since it is safe after the `detach`.  The `detach` of the
left is then no step of the right. -/
theorem db_isim {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml}
    (hLP : k = .release → LocksPrecise sem p) (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hj : Join p₀ (hdl W a Q) p) (hQ : ∀ x ∈ sem Q, x = emp)
    (hs₀ : M.SafeD sem Qr Sp D₀ (Tree.node ⟨.inr k, v⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DBRel (S := S) sem E t a κ p Q) :=
  proof_db_isim hLP hk hk' hj hQ hs₀

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem DBRel.same {Q : Fml} {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : DBRel sem E t a κ p Q n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  DBRel.proof_same h

/-! ## The law -/

/-- **What `detach a; N; κ` shows, `N; detach a; κ` shows**, at each part with which both are safe: for
`N` a node of the table other than `fork` and `stop`. -/
theorem LeS.detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeS M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p :=
  LeS.proof_detach_past hk hk' hs hs'

/-- **What `N; detach a; κ` shows, `detach a; N; κ` shows**, at each part with which both are safe.
For `release`, the lock invariants in the part must be precise. -/
theorem LeS.past_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hLP : k = .release → LocksPrecise sem p) (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    LeS M sem Sp D (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x))
      (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p :=
  LeS.proof_past_detach hLP hk hk' hs hs'

/-- **`detach-past`**, for a node of the table other than `fork`: `detach a; N; κ ≃ N; detach a; κ`, at
each part with which both are safe.  That `N` is not a `join` or a `detach` of `a` is not asked: then
the left is not safe. For `release`, the lock invariants in the part must be precise. -/
theorem EquivS.detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hLP : k = .release → LocksPrecise sem p) (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivS M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p :=
  ⟨LeS.detach_past hk hk' hs hs', LeS.past_detach hLP hk hk' hs hs'⟩

end Pool

end SSA
