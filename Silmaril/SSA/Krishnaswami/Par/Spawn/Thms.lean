module

public import Silmaril.SSA.Krishnaswami.Par.Spawn.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Spawn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Spawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

/-! ## Until the main tree ends, when its last step returns -/

section Map

variable {U Z V : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z] [Nominal 𝔸 V]

/-- The end of a run up to the end of the main tree: the names are known. -/
theorem PUntil.known (hI : M.NoInvent) {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z}
    {w w₁ : W} {B₁ : Finset 𝔸} {z : Z} (h : M.PUntil D t d w B₁ t' z w₁) :
    Known D t d w → Known (D ∪ B₁) t' (Tree.ret z : Tree S.R Z) w₁ :=
  PUntil.proof_known hI h

/-- The main tree, and then a function of its result: the same runs. -/
theorem PUntil.map {f : Z → V} (hf : ∀ (π : FinPerm 𝔸) (z : Z), π • f z = f (π • z))
    {D : Finset 𝔸} {t t' : Tree S.R U} {d : Tree S.R Z} {w w₁ : W} {B₁ : Finset 𝔸} {z : Z}
    (h : M.PUntil D t d w B₁ t' z w₁) :
    M.PUntil D t (Tree.bind d fun z => Tree.ret (f z)) w B₁ t' (f z) w₁ :=
  PUntil.proof_map hf h

/-- The converse. -/
theorem PUntil.of_map (hI : M.NoInvent) {f : Z → V} {D : Finset 𝔸} {t t' : Tree S.R U}
    {e : Tree S.R V} {w w₁ : W} {B₁ : Finset 𝔸} {v : V} (h : M.PUntil D t e w B₁ t' v w₁) :
    ∀ d : Tree S.R Z, e = (Tree.bind d fun z => Tree.ret (f z)) → Known D t d w →
      ∃ z, v = f z ∧ M.PUntil D t d w B₁ t' z w₁ :=
  PUntil.proof_of_map hI h

/-- The same, for a pool that diverges before the main tree ends. -/
theorem PDivUntil.map {f : Z → V} (hf : ∀ (π : FinPerm 𝔸) (z : Z), π • f z = f (π • z))
    {D : Finset 𝔸} {t : Tree S.R U} {d : Tree S.R Z} {w : W} (h : M.PDivUntil D t d w) :
    M.PDivUntil D t (Tree.bind d fun z => Tree.ret (f z)) w :=
  PDivUntil.proof_map hf h

/-- The converse. -/
theorem PDivUntil.of_map (hI : M.NoInvent) {f : Z → V} {D : Finset 𝔸} {t : Tree S.R U}
    {d : Tree S.R Z} {w : W} (h : M.PDivUntil D t (Tree.bind d fun z => Tree.ret (f z)) w)
    (g : Known D t d w) : M.PDivUntil D t d w :=
  PDivUntil.proof_of_map hI h g

/-- A configuration that the pool of `t` and `d ; ret ∘ f` reaches is one of a configuration
that the pool of `t` and `d` reaches. -/
theorem PReaches.of_map (hI : M.NoInvent) {f : Z → V} {D : Finset 𝔸} {t e₁ : Tree S.R U}
    {e e₂ : Tree S.R V} {w w' : W} (h : M.PReaches D t e w e₁ e₂ w') :
    ∀ d : Tree S.R Z, e = (Tree.bind d fun z => Tree.ret (f z)) → Known D t d w →
      ∃ d' : Tree S.R Z, e₂ = (Tree.bind d' fun z => Tree.ret (f z)) ∧
        M.PReaches D t d w e₁ d' w' :=
  PReaches.proof_of_map hI h

end Map

/-- The names of a pool are known when its main tree is followed by a function of its result. -/
theorem Known.map {U Z V : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z] [Nominal 𝔸 V] {f : Z → V}
    (hf : ∀ (π : FinPerm 𝔸) (z : Z), π • f z = f (π • z)) {D : Finset 𝔸} {t : Tree S.R U}
    {d : Tree S.R Z} {w : W} (g : Known D t d w) :
    Known D t (Tree.bind d fun z => Tree.ret (f z)) w :=
  Known.proof_map hf g

namespace Sched

variable (𝒮 : M.Sched)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
theorem close_lift (c : Tree S.R X) : close (lift 𝔸 c) = c :=
  proof_close_lift c

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- `;;` after `;`: `(c ; f) ;; k = c ; (x ↦ f x ;; k)`. -/
theorem seqS_bind {V : Type u} (c : Tree S.R V) (f : V → Tree S.R (X × Th 𝔸 S))
    (k : X → Tree S.R (Y × Th 𝔸 S)) :
    𝒮.seqS (Tree.bind c f) k = Tree.bind c fun v => 𝒮.seqS (f v) k := by
  unfold seqS
  rw [Tree.bind_assoc]

/-! ## The laws that are equations

The scheduler does not choose a thread that has ended.  So a region that returns no thread is
sequenced as a tree of the note is, and `lift (ret x)` is a unit of `;;` on both sides. -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A tree with finite support is the tree that `Tree.fs` makes of it. -/
theorem fs_val_self (t : Th 𝔸 S) : Tree.fs 𝔸 t.1 = t :=
  proof_fs_val_self t

/-- A thread that has ended, beside a thread, is that thread. -/
theorem join2_ret_left (t : Tree S.R PUnit.{u + 1}) : 𝒮.join2 (Tree.ret PUnit.unit) t = t :=
  proof_join2_ret_left 𝒮 t

/-- A thread, beside a thread that has ended, is that thread. -/
theorem join2_ret_right (t : Tree S.R PUnit.{u + 1}) : 𝒮.join2 t (Tree.ret PUnit.unit) = t :=
  proof_join2_ret_right 𝒮 t

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- After a region that does not spawn, `;;` is `;`. -/
theorem seqS_lift (c : Tree S.R X) (k : X → Tree S.R (Y × Th 𝔸 S)) :
    𝒮.seqS (lift 𝔸 c) k = Tree.bind c k :=
  proof_seqS_lift 𝒮 c k

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The left unit law of `;;`. -/
theorem seqS_lift_ret (x : X) (k : X → Tree S.R (Y × Th 𝔸 S)) :
    𝒮.seqS (lift 𝔸 (Tree.ret x)) k = k x := by
  rw [seqS_lift, Tree.ret_bind]

omit [Nominal 𝔸 X] in
/-- The right unit law of `;;`. -/
theorem seqS_ret_lift (c : Tree S.R (X × Th 𝔸 S)) :
    𝒮.seqS c (fun x => lift 𝔸 (Tree.ret x)) = c :=
  proof_seqS_ret_lift 𝒮 c

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- `lift` carries `;` to `;;`. -/
theorem lift_bind (c : Tree S.R X) (k : X → Tree S.R Y) :
    lift 𝔸 (Tree.bind c k) = 𝒮.seqS (lift 𝔸 c) fun x => lift 𝔸 (k x) := by
  rw [seqS_lift]
  unfold lift
  rw [Tree.bind_assoc]

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- A turn of the loop, and then the loop or its exit. -/
theorem iterS_fix (c : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)) (p : X × Th 𝔸 S) :
    𝒮.iterS c p = Tree.bind (𝒮.seqS (Tree.ret p) c) fun q =>
      match q.1 with
      | Sum.inl y => Tree.ret (y, q.2)
      | Sum.inr x => 𝒮.iterS c (x, q.2) :=
  proof_iterS_fix 𝒮 c p

/-! ## A closed program that spawns has the runs of the pool -/

theorem smul_join2 (π : FinPerm 𝔸) (t₁ t₂ : Tree S.R PUnit.{u + 1}) :
    π • 𝒮.join2 t₁ t₂ = 𝒮.join2 (π • t₁) (π • t₂) :=
  proof_smul_join2 𝒮 π t₁ t₂

theorem smul_rest (π : FinPerm 𝔸) (q : (Y × Th 𝔸 S) × Th 𝔸 S) :
    π • (𝒮.rest q : Tree S.R Y) = 𝒮.rest (π • q) :=
  proof_smul_rest 𝒮 π q

omit [Nominal 𝔸 Y] in
theorem close_spawn_eq {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    (hs : Supports (↑D : Set 𝔸) t) (d : Tree S.R Y) :
    close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d) =
      Tree.bind (𝒮.race t (lift 𝔸 d)) 𝒮.rest :=
  proof_close_spawn_eq 𝒮 hs d

omit [Nominal 𝔸 Y] in
theorem rest_eq {D : Finset 𝔸} {t' : Tree S.R PUnit.{u + 1}} (hs : Supports (↑D : Set 𝔸) t')
    (y : Y) :
    𝒮.rest ((y, Tree.fs 𝔸 (Tree.ret PUnit.unit)), Tree.fs 𝔸 t') =
      Tree.bind (𝒮.inter t' (Tree.ret PUnit.unit)) fun _ => (Tree.ret y : Tree S.R Y) :=
  proof_rest_eq 𝒮 hs y

/-- `close (spawn t ;; lift d)` has the runs of the pool of `t` and `d`. -/
theorem exitsD_close_spawn (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    {d : Tree S.R Y} {w w' : W} (g : Known D t d w) {B : Finset 𝔸} {y : Y} :
    M.ExitsD D (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w B y w' ↔
      M.PExits D t d w B PUnit.unit y w' :=
  proof_exitsD_close_spawn 𝒮 hI g

/-- `close (spawn t ;; lift d)` diverges exactly when the pool of `t` and `d` does. -/
theorem divD_close_spawn (hI : M.NoInvent) {D : Finset 𝔸} {t : Tree S.R PUnit.{u + 1}}
    {d : Tree S.R Y} {w : W} (g : Known D t d w) :
    M.DivD D (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w ↔ M.PDiv D t d w :=
  proof_divD_close_spawn 𝒮 hI g

/-- The same, for a run whose names need not be apart. -/
theorem diverges_close_spawn (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y} {w : W} (g : Known D t d w) :
    M.Diverges (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w ↔ M.PDiv D t d w :=
  proof_diverges_close_spawn 𝒮 hE hI g

/-- `close (spawn t ;; lift d)` does not fault, if no thread of the pool of `t` and `d` does. -/
theorem not_faults_close_spawn (hE : M.Equivariant) (hI : M.NoInvent) {D : Finset 𝔸}
    {t : Tree S.R PUnit.{u + 1}} {d : Tree S.R Y} {w : W} (g : Known D t d w)
    (hsafe : ∀ e₁ e₂ w', M.PReaches D t d w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ none)) :
    ¬ M.Faults (close (𝒮.seqS (spawnR 𝔸 t) fun _ => lift 𝔸 d)) w :=
  proof_not_faults_close_spawn 𝒮 hE hI g hsafe

end Sched

end Machine

end SSA
