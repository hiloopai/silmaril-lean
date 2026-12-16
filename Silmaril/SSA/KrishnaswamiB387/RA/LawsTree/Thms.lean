module

public import Silmaril.SSA.KrishnaswamiB387.RA.LawsTree.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.LawsTree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/LawsTree.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Code: equality, and `bind` with `ret` -/

namespace Code

variable {X Y : Type}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Two pieces of code with the same faults and the same ends are equal. -/
theorem ext {c c' : Code 𝔸 X} (hf : ∀ D V m, c.fault D V m ↔ c'.fault D V m)
    (he : ∀ D V m B x V' m', c.ends D V m B x V' m' ↔ c'.ends D V m B x V' m') : c = c' :=
  proof_ext hf he

/-- Code, and then `ret` of a function of its result: the code with that result. -/
theorem bind_ret_map [Nominal 𝔸 X] (c : Code 𝔸 X) (f : X → Y) :
    (c.bind fun x => Code.ret (f x)) = c.map f :=
  proof_bind_ret_map c f

/-- Code, and then `ret` of its result: the code. -/
theorem bind_ret [Nominal 𝔸 X] (c : Code 𝔸 X) : (c.bind fun x => Code.ret x) = c :=
  proof_bind_ret c

end Code

variable {Fml : Type} {X : Type}

/-- A run that ends is at `ret`, or its first step is an action of the model. -/
theorem TEnds.inv {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    {m m' : Mem 𝔸} {B : Finset 𝔸} {x : X} (h : TEnds D V c m B x V' m') :
    (c = Tree.ret x ∧ B = ∅ ∧ V' = V ∧ m' = m) ∨
      ∃ (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
        (κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X)
        (B₁ B₂ : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸),
        c = Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ ∧
          (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B₁ (b, V₁) m₁ ∧ Disjoint B₁ D ∧
          TEnds (D ∪ supp (𝔸 := 𝔸) b) V₁ (κ b) m₁ B₂ x V' m' ∧ B = B₁ ∪ B₂ :=
  TEnds.proof_inv h

/-- A run that faults is at an action of the model: the action faults, or a step of it goes to a
run that faults. -/
theorem TFaults.inv {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    {m : Mem 𝔸} (h : TFaults D V c m) :
    ∃ (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
      (κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X),
      c = Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ ∧
        ((mach 𝔸).step ⟨k, (a, V)⟩ m = none ∨
          ∃ (B₁ : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸),
            (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B₁ (b, V₁) m₁ ∧ Disjoint B₁ D ∧
              TFaults (D ∪ supp (𝔸 := 𝔸) b) V₁ (κ b) m₁) :=
  TFaults.proof_inv h

/-- The tree `ret x` as code: no step. -/
theorem ofTree_ret (x : X) :
    Code.ofTree (Tree.ret x : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) = Code.ret x :=
  proof_ofTree_ret x

/-- A tree at an action of the model, as code: the action, and then the rest with its result. -/
theorem ofTree_node (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
    (κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R ⟨.inl k, a⟩ → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X) :
    Code.ofTree (Tree.node (⟨.inl k, a⟩ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).Act) κ) =
      (Code.act k a).bind fun b => Code.ofTree (κ b) :=
  proof_ofTree_node k a κ

section Trees

open Code

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸} {l : 𝔸}

/-- The tree of one action, as code: the action. -/
theorem ofTree_op (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) :
    ofTree (Tree.node (actA Fml k a) fun r => Tree.ret r) = Code.act k a :=
  (ofTree_node k a _).trans ((congrArg (Code.bind (Code.act k a))
    (funext fun b => ofTree_ret b)).trans (Code.bind_ret _))

/-- The tree of two actions, as code. -/
theorem ofTree_op_op (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (k' : (Std.asigD16 𝔸).Kind)
    (a' : (Std.asigD16 𝔸).Ret k → (Std.asigD16 𝔸).Arg k') :
    ofTree (Tree.node (actA Fml k a) fun x => Tree.node (actA Fml k' (a' x)) fun r => Tree.ret r) =
      (Code.act k a).bind fun x => Code.act k' (a' x) :=
  (ofTree_node k a _).trans (congrArg (Code.bind (Code.act k a))
    (funext fun x => ofTree_op k' (a' x)))

/-- The tree of two actions and a result, as code. -/
theorem ofTree_op_map {Y : Type} (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k)
    (k' : (Std.asigD16 𝔸).Kind) (a' : (Std.asigD16 𝔸).Ret k → (Std.asigD16 𝔸).Arg k')
    (f : (Std.asigD16 𝔸).Ret k → (Std.asigD16 𝔸).Ret k' → Y) :
    ofTree (Tree.node (actA Fml k a) fun x =>
        Tree.node (actA Fml k' (a' x)) fun y => Tree.ret (f x y)) =
      (Code.act k a).bind fun x => (Code.act k' (a' x)).map (f x) :=
  (ofTree_node k a _).trans (congrArg (Code.bind (Code.act k a)) (funext fun x =>
    (ofTree_node k' (a' x) _).trans ((congrArg (Code.bind (Code.act k' (a' x)))
      (funext fun y => ofTree_ret (f x y))).trans (Code.bind_ret_map _ (f x)))))

/-- (RA-Q) for two pieces of code that are equal to two others. -/
theorem EqAt.of_eq [Nominal 𝔸 X] {c₁ c₁' c₂ c₂' : Code 𝔸 X} (e₁ : c₁ = c₁') (e₂ : c₂ = c₂')
    (h : EqAt c₁' c₂' D V p) : EqAt c₁ c₂ D V p :=
  e₁ ▸ e₂ ▸ h

/-- `read`: the trees `read(l)` and `ret w`. -/
theorem tree_read (D : Finset 𝔸) (hc : Cur V p) {w : Val 𝔸} (hl : (erase p).val l = some w) :
    EqAt (ofTree (Tree.node (actA Fml SEOpD16.read l) fun r => Tree.ret r))
      (ofTree (Fml := Fml) (Tree.ret w)) D V p :=
  EqAt.of_eq (ofTree_op SEOpD16.read l) (ofTree_ret w) (law_read D hc hl)

/-- `write-same`: the trees `write(l, w)` and `ret ()`. -/
theorem tree_write_same (D : Finset 𝔸) (hc : Cur V p) {w : Val 𝔸}
    (hl : (erase p).val l = some w) :
    EqAt (ofTree (Tree.node (actA Fml SEOpD16.write (l, w)) fun r => Tree.ret r))
      (ofTree (Fml := Fml) (Tree.ret PUnit.unit)) D V p :=
  EqAt.of_eq (ofTree_op SEOpD16.write (l, w)) (ofTree_ret PUnit.unit) (law_write_same D hc hl)

/-- `write-write`: the trees `write(l, w); write(l, w')` and `write(l, w')`. -/
theorem tree_write_write (D : Finset 𝔸) (hc : Cur V p) (hl : l ∈ p.dom) (w w' : Val 𝔸) :
    EqAt (ofTree (Tree.node (actA Fml SEOpD16.write (l, w)) fun _ =>
        Tree.node (actA Fml SEOpD16.write (l, w')) fun r => Tree.ret r))
      (ofTree (Tree.node (actA Fml SEOpD16.write (l, w')) fun r => Tree.ret r)) D V p :=
  EqAt.of_eq (ofTree_op_op SEOpD16.write (l, w) SEOpD16.write fun _ => (l, w'))
    (ofTree_op SEOpD16.write (l, w')) (law_write_write D hc hl w w')

/-- `write-free`: the trees `write(l, w); free(l)` and `free(l)`. -/
theorem tree_write_free (D : Finset 𝔸) (hc : Cur V p) (hl : l ∈ p.dom) (w : Val 𝔸) :
    EqAt (ofTree (Tree.node (actA Fml SEOpD16.write (l, w)) fun _ =>
        Tree.node (actA Fml SEOpD16.free l) fun r => Tree.ret r))
      (ofTree (Tree.node (actA Fml SEOpD16.free l) fun r => Tree.ret r)) D V p :=
  EqAt.of_eq (ofTree_op_op SEOpD16.write (l, w) SEOpD16.free fun _ => l) (ofTree_op SEOpD16.free l)
    (law_write_free D hc hl w)

/-- `alloc-write`: the trees `alloc(w); write(x, w'); ret x` and `alloc(w')`, with the names of the
two values known. -/
theorem tree_alloc_write (hc : Cur V p) {w w' : Val 𝔸} (hD : supp (𝔸 := 𝔸) w ⊆ D)
    (hD' : supp (𝔸 := 𝔸) w' ⊆ D) :
    EqAt (ofTree (Tree.node (actA Fml SEOpD16.alloc w) fun x =>
        Tree.node (actA Fml SEOpD16.write (x, w')) fun _ => Tree.ret x))
      (ofTree (Tree.node (actA Fml SEOpD16.alloc w') fun r => Tree.ret r)) D V p :=
  EqAt.of_eq (ofTree_op_map SEOpD16.alloc w SEOpD16.write (fun x => (x, w')) fun x _ => x)
    (ofTree_op SEOpD16.alloc w') (law_alloc_write hc hD hD')

/-- `alloc-free`: the trees `alloc(w); free(x)` and `ret ()`. -/
theorem tree_alloc_free (D : Finset 𝔸) (hc : Cur V p) (w : Val 𝔸) :
    EqAt (ofTree (Tree.node (actA Fml SEOpD16.alloc w) fun x =>
        Tree.node (actA Fml SEOpD16.free x) fun r => Tree.ret r))
      (ofTree (Fml := Fml) (Tree.ret PUnit.unit)) D V p :=
  EqAt.of_eq (ofTree_op_op SEOpD16.alloc w SEOpD16.free fun x => x) (ofTree_ret PUnit.unit)
    (law_alloc_free D hc w)

/-- `commute`: the trees of two actions on separate parts, in the two orders, with the names of
the two arguments known. -/
theorem tree_commute {p₁ p₂ : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ k₂ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (hD₁ : supp (𝔸 := 𝔸) a₁ ⊆ D) (hD₂ : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt (ofTree (Tree.node (actA Fml k₁ a₁) fun x =>
        Tree.node (actA Fml k₂ a₂) fun y => Tree.ret (x, y)))
      (ofTree (Tree.node (actA Fml k₂ a₂) fun y =>
        Tree.node (actA Fml k₁ a₁) fun x => Tree.ret (x, y))) D V p :=
  EqAt.of_eq (ofTree_op_map k₁ a₁ k₂ (fun _ => a₂) fun x y => (x, y))
    (ofTree_op_map k₂ a₂ k₁ (fun _ => a₁) fun y x => (x, y))
    (law_commute_names hc hp k₁ k₂ a₁ a₂ hD₁ hD₂ s₁ s₂)

end Trees

/-! ## `write-write` for RA-safety -/

section Safety

variable [Nominal 𝔸 Fml] [Nominal 𝔸 X] {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 (Mem 𝔸) Fml} {l : 𝔸}
  {w w' : Val 𝔸}
  {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R (writeA Fml l w') → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}

/-- The names known by a thread at a `write` have the names of the value. -/
theorem supp_val_of_supports {v : Val 𝔸}
    {κ : (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R (writeA Fml l v) → Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    (h : Supports (↑D : Set 𝔸) (Tree.node (writeA Fml l v) κ)) : supp (𝔸 := 𝔸) v ⊆ D :=
  proof_supp_val_of_supports h

/-- The names of the outcome of a `write` are names of the memory before, of the value and of the
view. -/
theorem supp_out_write {m : Mem 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) (b : PUnit) (t : ℕ)
    (ht : 0 < t) (v : Val 𝔸) (hv : supp (𝔸 := 𝔸) v ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    supp (𝔸 := 𝔸) (((b, V.set l t), wr m l t ht v V) : (PUnit × RA.View 𝔸) × Mem 𝔸) ⊆
      D ∪ supp m :=
  proof_supp_out_write e b t ht v hv hV

/-- The names of a part are names of the outcome with the memory of the part and a frame. -/
theorem supp_part_subset_out (b : PUnit) (V' : RA.View 𝔸) {p' g m' : Mem 𝔸} (hj : Join p' g m') :
    supp (𝔸 := 𝔸) p' ⊆ supp (𝔸 := 𝔸) (((b, V'), m') : (PUnit × RA.View 𝔸) × Mem 𝔸) :=
  proof_supp_part_subset_out b V' hj

/-- **`write-write` for RA-safety, from the one write to the two.**  If `write(l, w'); r` is
RA-safe then `write(l, w); write(l, w'); r` is, at the same view with the same part, for all
postconditions that are monotone in the names known and every meaning of the formulas: an end of
the two writes, along a frame that changes between them, is an end of the one write. -/
theorem rSafeD_write_write_of_write {semR : RSem 𝔸 (Mem 𝔸) Fml} {Q : RPostQ 𝔸 (Mem 𝔸) Fml X}
    {Sp : RPostS 𝔸 (Mem 𝔸) Fml} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ))
    (hs : RSafeD (mach 𝔸) semR Q Sp D V (Tree.node (writeA Fml l w') κ) p) :
    RSafeD (mach 𝔸) semR Q Sp D V
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ) p :=
  proof_rSafeD_write_write_of_write hQ hSp hsup hs

variable {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)} {Q : Finset 𝔸 → Set (X × Part 𝔸 (Heap 𝔸) Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) Fml)}

/-- **`write-write` for RA-safety, from the two writes to the one**, for lifted postconditions, at
a view that is current for the part.  The one write has the end at each timestamp `t` above the
view and the history; the two writes have the end at `t + 1`, with the same erasure, and by (RA-C)
the rest is RA-safe from the one exactly if it is from the other. -/
theorem rSafeD_write_of_write_write (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (hc : Cur V p.1)
    (hs : RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ) p) :
    RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V
      (Tree.node (writeA Fml l w') κ) p :=
  proof_rSafeD_write_of_write_write hQ hSp hc hs

/-- **`write-write` for RA-safety**, for lifted postconditions at a view that is current for the
part: `write(l, w); write(l, w'); r` is RA-safe exactly if `write(l, w'); r` is. -/
theorem rSafeD_write_write_iff (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (hc : Cur V p.1)
    (hsup : Supports (↑D : Set 𝔸)
      (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ)) :
    RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V
        (Tree.node (writeA Fml l w) fun _ => Tree.node (writeA Fml l w') κ) p ↔
      RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V
        (Tree.node (writeA Fml l w') κ) p :=
  ⟨rSafeD_write_of_write_write hQ hSp hc,
    rSafeD_write_write_of_write (fun D₁ D₂ hD _ hy => ⟨hQ D₁ D₂ hD hy.1, hy.2⟩)
      (fun D₁ D₂ hD _ hy => ⟨hSp D₁ D₂ hD hy.1, hy.2⟩) hsup⟩

end Safety

end RAV

end SSA
