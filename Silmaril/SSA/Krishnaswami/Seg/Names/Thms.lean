module

public import Silmaril.SSA.Krishnaswami.Seg.Names.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Names

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Names.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]

section Res

variable {A : Type*} [Nominal 𝔸 A]

theorem supp_nu_subset (B : Finset 𝔸) (o : Res 𝔸 A) : supp (Res.nu B o) ⊆ supp o \ B :=
  proof_supp_nu_subset B o

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A set of names apart from a set that a permutation fixes stays apart from it. -/
theorem disjoint_map_of_fixes {π : FinPerm 𝔸} {s C : Finset 𝔸} (hπ : ∀ a ∈ s, π a = a)
    (h : Disjoint C s) : Disjoint (C.map π.toEmbedding) s :=
  proof_disjoint_map_of_fixes hπ h

/-- The change of a representative, under a binder: if `π` fixes the names of `t` outside `B` and
takes those in `B` to `B'` and the others outside `B'`, and `o` has its names in `t`, then `π • o`
under `B'` is `o` under `B`. -/
theorem nu_perm_eq (o : Res 𝔸 A) {B B' t : Finset 𝔸} {π : FinPerm 𝔸} (ho : supp o ⊆ t)
    (h1 : ∀ a ∈ t, a ∉ B → π a = a) (h2 : ∀ a ∈ t, (a ∈ B ↔ π a ∈ B')) :
    Res.nu B' (π • o) = Res.nu B o :=
  proof_nu_perm_eq o ho h1 h2

end Res

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

section NuO

variable {A : Type*} [Nominal 𝔸 A] {A' : Type*} [Nominal 𝔸 A']

theorem nuO_empty (O : Obs (Res 𝔸 L) (Res 𝔸 A)) : nuO ∅ O = O :=
  proof_nuO_empty O

theorem nuO_union (B C : Finset 𝔸) (O : Obs (Res 𝔸 L) (Res 𝔸 A)) :
    nuO (B ∪ C) O = nuO B (nuO C O) :=
  proof_nuO_union B C O

theorem nuO_ret (B : Finset 𝔸) (o : Res 𝔸 A) :
    nuO B (Obs.ret o : Obs (Res 𝔸 L) (Res 𝔸 A)) = Obs.ret (Res.nu B o) :=
  proof_nuO_ret B o

/-- The binder goes through sequencing, if the second map takes it. -/
theorem nuO_bind (B : Finset 𝔸) (O : Obs (Res 𝔸 L) (Res 𝔸 A))
    (h h' : Res 𝔸 A → Obs (Res 𝔸 L) (Res 𝔸 A'))
    (hh : ∀ m o, (m, o) ∈ O.ex → h' (Res.nu B o) = nuO B (h o)) :
    nuO B (Obs.bind O h) = Obs.bind (nuO B O) h' :=
  proof_nuO_bind B O h h' hh

end NuO

theorem NSupp.mono {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (h : NSupp s f) (hst : s ⊆ t) :
    NSupp t f :=
  NSupp.proof_mono h hst

/-- The change of a representative: what `f` shows at one representative, under its names, is
shown at any other. -/
theorem nuO_rep_le {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f)
    {B B' : Finset 𝔸} {x x' : X} {p p' : P} (hB : Disjoint B s) (hB' : Disjoint B' s)
    (h : Res.mk B (x, p) = Res.mk B' (x', p')) :
    Obs.Le (nuO B (f x p)) (nuO B' (f x' p')) :=
  proof_nuO_rep_le hf hB hB' h

/-- The choice of the representative does not matter. -/
theorem ext_mk {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) {B : Finset 𝔸}
    (hB : Disjoint B s) (x : X) (p : P) : ext f (Res.mk B (x, p)) = nuO B (f x p) :=
  proof_ext_mk hf hB x p

/-- The extension takes a binder apart from the support. -/
theorem ext_nu {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) {B : Finset 𝔸}
    (hB : Disjoint B s) (k : Res 𝔸 (X × P)) : ext f (Res.nu B k) = nuO B (ext f k) :=
  proof_ext_nu hf hB k

/-- The extension commutes with the permutations that fix the support, and what it shows has its
names in the support and the class. -/
theorem NSupp.ext {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f)
    (k : Res 𝔸 (X × P)) :
    (∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) →
      (∀ m o, (m, o) ∈ (ext f k).ex → (m, π • o) ∈ (ext f (π • k)).ex) ∧
      (∀ d, d ∈ (ext f k).dead → π • d ∈ (ext f (π • k)).dead) ∧
      ((ext f k).inf → (ext f (π • k)).inf)) ∧
    (∀ m o, (m, o) ∈ (ext f k).ex → supp o ⊆ s ∪ supp k) ∧
    (∀ d, d ∈ (ext f k).dead → supp d ⊆ s ∪ supp k) :=
  NSupp.proof_ext hf k

theorem nsupp_nret : NSupp (∅ : Finset 𝔸) (nret : X → P → NObs 𝔸 P L X) :=
  proof_nsupp_nret

theorem ext_nret (k : Res 𝔸 (X × P)) : ext (nret : X → P → NObs 𝔸 P L X) k = Obs.ret k :=
  proof_ext_nret k

/-- Left unit. -/
theorem nret_nbind {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) (x : X) (p : P) :
    nbind (nret x) f p = f x p := by
  show Obs.bind (Obs.ret (Res.mk ∅ (x, p))) (ext f) = f x p
  rw [Obs.ret_bind, ext_mk hf (Finset.disjoint_empty_left s), nuO_empty]

/-- Right unit. -/
theorem nbind_nret (s : P → NObs 𝔸 P L X) (p : P) : nbind s nret p = s p := by
  show Obs.bind (s p) (ext nret) = s p
  rw [funext ext_nret, Obs.bind_ret]

/-- Sequencing keeps the supports. -/
theorem NSupp.nbind {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {g : Y → P → NObs 𝔸 P L Z}
    (hf : NSupp s f) (hg : NSupp t g) : NSupp (s ∪ t) fun x p => nbind (f x) g p :=
  NSupp.proof_nbind hf hg

/-- The extension of a sequencing is the sequencing of the extensions. -/
theorem ext_nbind {s t : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} {g : Y → P → NObs 𝔸 P L Z}
    (hf : NSupp s f) (hg : NSupp t g) (k : Res 𝔸 (X × P)) :
    ext (fun x p => nbind (f x) g p) k = Obs.bind (ext f k) (ext g) :=
  proof_ext_nbind hf hg k

/-- Associativity. -/
theorem nbind_assoc {s t : Finset 𝔸} (m : P → NObs 𝔸 P L X) {f : X → P → NObs 𝔸 P L Y}
    {g : Y → P → NObs 𝔸 P L Z} (hf : NSupp s f) (hg : NSupp t g) (p : P) :
    nbind (nbind m f) g p = nbind m (fun x p => nbind (f x) g p) p := by
  show Obs.bind (Obs.bind (m p) (ext f)) (ext g) = Obs.bind (m p) (ext fun x p => nbind (f x) g p)
  rw [Obs.bind_assoc, funext (ext_nbind hf hg)]

end SSA.Seg
