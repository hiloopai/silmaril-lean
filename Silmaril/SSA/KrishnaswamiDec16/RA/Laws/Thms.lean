module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Laws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Laws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `a · (g · b)` is `b · (g · a)`. -/
theorem join_swap {W : Type} [SepAlg W] {a b g u r n n' : W} (hu : Join g b u) (hn : Join a u n)
    (hr : Join g a r) (hn' : Join b r n') : n = n' :=
  proof_join_swap hu hn hr hn'

theorem ne_none_of_eq_some {α : Type*} {x : Option α} {a : α} (h : x = some a) : x ≠ none :=
  proof_ne_none_of_eq_some h

omit [Infinite 𝔸] in
/-- A second timestamp at a location replaces the first. -/
theorem set_set (V : RA.View 𝔸) (l : 𝔸) (t t' : ℕ) : (V.set l t).set l t' = V.set l t' :=
  proof_set_set V l t t'

omit [Infinite 𝔸] in
/-- A second entry at a location replaces the first. -/
theorem wr_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) (t' : ℕ)
    (ht' : 0 < t') (v' : Val 𝔸) (V' : RA.View 𝔸) :
    wr (wr m l t ht v V) l t' ht' v' V' = wr m l t' ht' v' V' :=
  proof_wr_wr m l t ht v V t' ht' v' V'

omit [Infinite 𝔸] in
/-- The entry does not depend on the timestamp that the view had at the location. -/
theorem wr_set (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) (s : ℕ) :
    wr m l t ht v (V.set l s) = wr m l t ht v V :=
  proof_wr_set m l t ht v V s

omit [Infinite 𝔸] in
/-- The memory with an entry at `l`, without `l`. -/
theorem remove_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    FMap.erase (wr m l t ht v V) l = FMap.erase m l :=
  proof_remove_wr m l t ht v V

omit [Infinite 𝔸] in
theorem remove_of_not_mem {m : Mem 𝔸} {l : 𝔸} (hl : l ∉ m.dom) : FMap.erase m l = m :=
  proof_remove_of_not_mem hl

omit [Infinite 𝔸] in
/-- A heap with the value that it has. -/
theorem heap_set_self {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) : w.set l v = w :=
  proof_heap_set_self e

/-- A cell of `p' · g` at a location that `g` has not is a cell of `p'`. -/
theorem part_val {p' g m' : Mem 𝔸} (hj : Join p' g m') {l : 𝔸} {c : Excl (Hist 𝔸)}
    (e : m'.val l = some c) (hg : l ∉ g.dom) : p'.val l = some c :=
  proof_part_val hj e hg

/-- Private names that do not occur can be dropped. -/
theorem mk_of_disjoint {X : Type} [Nominal 𝔸 X] {B : Finset 𝔸} {x : X}
    (h : Disjoint B (supp (𝔸 := 𝔸) x)) : Res.mk B x = Res.mk ∅ x :=
  proof_mk_of_disjoint h

/-- Two cells of a memory are in two separate parts of it. -/
theorem split_cells {p : Mem 𝔸} {l l' : 𝔸} (hl : l ∈ p.dom) (hl' : l' ∈ p.dom) (hne : l ≠ l') :
    ∃ p₁ p₂ : Mem 𝔸, Join p₁ p₂ p ∧ l ∈ p₁.dom ∧ l' ∈ p₂.dom :=
  proof_split_cells hl hl' hne

/-! ## The standard actions do not fault where the erased part has the cell -/

theorem std_read_ne {p : Mem 𝔸} {l : 𝔸} (hl : l ∈ p.dom) :
    (Std.machD16 𝔸).step ⟨SEOpD16.read, l⟩ (erase p) ≠ none :=
  proof_std_read_ne hl

theorem std_write_ne {p : Mem 𝔸} {l : 𝔸} (hl : l ∈ p.dom) (w : Val 𝔸) :
    (Std.machD16 𝔸).step ⟨SEOpD16.write, (l, w)⟩ (erase p) ≠ none :=
  proof_std_write_ne hl w

theorem std_free_ne {p : Mem 𝔸} {l : 𝔸} (hl : l ∈ p.dom) :
    (Std.machD16 𝔸).step ⟨SEOpD16.free, l⟩ (erase p) ≠ none :=
  proof_std_free_ne hl

theorem std_alloc_ne (p : Mem 𝔸) (w : Val 𝔸) :
    (Std.machD16 𝔸).step ⟨SEOpD16.alloc, w⟩ (erase p) ≠ none :=
  proof_std_alloc_ne p w

/-! ## Steps that make no name, and steps beside another frame -/

/-- A step of an action other than `alloc` makes no name. -/
theorem actStep_binder (k : (Std.asigD16 𝔸).Kind) (hk : k ≠ SEOpD16.alloc) (a : (Std.asigD16 𝔸).Arg k)
    (V : RA.View 𝔸) (m : Mem 𝔸) :
    ∀ (B : Finset 𝔸) (b : (Std.asigD16 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
      (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' → B = ∅ :=
  proof_actStep_binder k hk a V m

/-- A step that makes no name, from `p · g` to `p' · g`, is a step at every view that is current
for `p` and beside every frame, with the same result and a part with the same erasure.  The
erased outcome of an action is a function of the erased part. -/
theorem transfer (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {V V₂ V' : RA.View 𝔸}
    {p p' g m m' g₂ m₂ : Mem 𝔸} {b : (Std.asigD16 𝔸).Ret k} (hc₂ : Cur V₂ p)
    (h0 : (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none) (hj : Join p g m)
    (hs : (mach 𝔸).ActStep ⟨k, (a, V)⟩ m ∅ (b, V') m') (hj' : Join p' g m')
    (hj₂ : Join p g₂ m₂) :
    ∃ (V₂' : RA.View 𝔸) (p₂' m₂' : Mem 𝔸), (mach 𝔸).ActStep ⟨k, (a, V₂)⟩ m₂ ∅ (b, V₂') m₂' ∧
      Join p₂' g₂ m₂' ∧ Cur V₂' p₂' ∧ V₂ ≤ V₂' ∧ erase p₂' = erase p' :=
  proof_transfer k a hc₂ h0 hj hs hj' hj₂

namespace Code

variable {X Y : Type}

/-! ### Safety -/

theorem safeAt_ret (x : X) {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸} (hc : Cur V p) :
    (ret x : Code 𝔸 X).SafeAt D V p :=
  proof_safeAt_ret x hc

/-- (RA-A) (1) and (2): an action whose standard action does not fault from the erased part is
safe at a view that is current for the part. -/
theorem safeAt_act (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Mem 𝔸} (hc : Cur V p)
    (h0 : (Std.machD16 𝔸).step ⟨k, a⟩ (erase p) ≠ none) : (act k a).SafeAt D V p :=
  proof_safeAt_act k a hc h0

theorem SafeAt.bind [Nominal 𝔸 X] {c : Code 𝔸 X} {f : X → Code 𝔸 Y} {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Mem 𝔸} (h : c.SafeAt D V p)
    (hf : ∀ g m, Join p g m → ∀ B x V' m' p', c.ends D V m B x V' m' → Join p' g m' → Cur V' p' →
      V ≤ V' → (f x).SafeAt (D ∪ supp (𝔸 := 𝔸) x) V' p') : (c.bind f).SafeAt D V p :=
  SafeAt.proof_bind h hf

theorem SafeAt.map {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸} (f : X → Y)
    (h : c.SafeAt D V p) : (c.map f).SafeAt D V p :=
  SafeAt.proof_map f h

/-- Code that is safe with a part is safe with a larger part that the view is current for. -/
theorem SafeAt.frame {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸} {p₁ p₂ p : Mem 𝔸}
    (h : c.SafeAt D V p₁) (hp : Join p₁ p₂ p) (hc₂ : Cur V p₂) : c.SafeAt D V p :=
  SafeAt.proof_frame h hp hc₂

/-! ### The erased ends -/

theorem erased_congr [Nominal 𝔸 X] {c c' : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h : ∀ B x V' m', c.ends D V m B x V' m' ↔ c'.ends D V m B x V' m') :
    c.erased D V m = c'.erased D V m :=
  proof_erased_congr h

theorem erased_ret [Nominal 𝔸 X] (x : X) (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (ret x : Code 𝔸 X).erased D V m = {Res.mk ∅ (x, erase m)} :=
  proof_erased_ret x D V m

/-- Code that has an end, and whose ends all have the same erasure, has one erased end. -/
theorem erased_eq_singleton [Nominal 𝔸 X] {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸}
    {m : Mem 𝔸} {o : Res 𝔸 (X × Heap 𝔸)} (hne : ∃ B x V' m', c.ends D V m B x V' m')
    (hall : ∀ B x V' m', c.ends D V m B x V' m' → Res.mk B (x, erase m') = o) :
    c.erased D V m = {o} :=
  proof_erased_eq_singleton hne hall

/-- (RA-A′) for the ends of one action: if the action at the view does not fault, its erased ends
are the outcomes of the standard action from the erased memory. -/
theorem erased_act (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) (D : Finset 𝔸)
    (V : RA.View 𝔸) (m : Mem 𝔸) (h0 : (mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase m) = some ((act k a).erased D V m) :=
  proof_erased_act k a D V m h0

/-- Code that is equal to one action has, erased, the outcomes of the standard action from the
erased memory. -/
theorem EqAt.std {k : (Std.asigD16 𝔸).Kind} {a : (Std.asigD16 𝔸).Arg k}
    {c : Code 𝔸 ((Std.asigD16 𝔸).Ret k)} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Mem 𝔸}
    (h : EqAt c (act k a) D V p) {g m : Mem 𝔸} (hj : Join p g m) :
    (Std.machD16 𝔸).step ⟨k, a⟩ (erase m) = some (c.erased D V m) := by
  rw [h.erased g m hj]
  exact erased_act k a D V m (h.right g m hj).1

/-- Code that is equal to no step has one erased end: the result and the erased memory. -/
theorem EqAt.erased_ret [Nominal 𝔸 X] {x : X} {c : Code 𝔸 X} {D : Finset 𝔸} {V : RA.View 𝔸}
    {p : Mem 𝔸} (h : EqAt c (ret x) D V p) {g m : Mem 𝔸} (hj : Join p g m) :
    c.erased D V m = {Res.mk ∅ (x, erase m)} :=
  (h.erased g m hj).trans (Code.erased_ret x D V m)

end Code

open Code

variable {D : Finset 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {l : 𝔸} {h : Hist 𝔸}

/-! ## The ends of the four heap actions, as they are -/

/-- The ends of `read(l)`: the value of the last entry, the join with its view, and the memory. -/
theorem read_ends {x : Val 𝔸} (e : m.val l = some ⟨h⟩) :
    (read l).ends D V m B x V' m' ↔
      h.lastTs ≤ V.ts l ∧ B = ∅ ∧ x = h.lastVal ∧ V' = V ⊔ h.lastVw ∧ m' = m :=
  proof_read_ends e

/-- The ends of `write(l, w)`: one for each timestamp above the view and the history. -/
theorem write_ends {x : PUnit} {w : Val 𝔸} (e : m.val l = some ⟨h⟩) :
    (write l w).ends D V m B x V' m' ↔ h.firstTs ≤ V.ts l ∧ B = ∅ ∧
      ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ h.lastTs < t ∧ V' = V.set l t ∧ m' = wr m l t ht w V :=
  proof_write_ends e

/-- The ends of `free(l)`: the view, and the memory without the location. -/
theorem free_ends {x : PUnit} (e : m.val l = some ⟨h⟩) :
    (free l).ends D V m B x V' m' ↔
      h.firstTs ≤ V.ts l ∧ B = ∅ ∧ V' = V ∧ m' = FMap.erase m l :=
  proof_free_ends e

/-- The ends of `alloc(w)`: one for each name that is new to the memory, the value, the view and
the names known, and each timestamp. -/
theorem alloc_ends {x : 𝔸} {w : Val 𝔸} :
    (alloc w).ends D V m B x V' m' ↔ B = {x} ∧ x ∉ supp (𝔸 := 𝔸) m ∧ x ∉ supp (𝔸 := 𝔸) w ∧
      x ∉ supp (𝔸 := 𝔸) V ∧ x ∉ D ∧ ∃ t, ∃ ht : 0 < t, V' = V.set x t ∧ m' = wr m x t ht w V :=
  proof_alloc_ends

/-- A location that is written has a history. -/
theorem write_hist {x : PUnit} {w : Val 𝔸} (he : (write l w).ends D V m B x V' m') :
    ∃ h, m.val l = some ⟨h⟩ :=
  proof_write_hist he

/-- An end of `write(l, w)`, at a timestamp above the view and the history. -/
theorem write_end (D : Finset 𝔸) (w : Val 𝔸) (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l)
    {t : ℕ} (ht : 0 < t) (h1 : V.ts l < t) (h2 : h.lastTs < t) :
    (write l w).ends D V m ∅ PUnit.unit (V.set l t) (wr m l t ht w V) :=
  proof_write_end D w e hV ht h1 h2

/-- The erased ends of a `write` that does not fault: one. -/
theorem erased_write (D : Finset 𝔸) (w : Val 𝔸) (e : m.val l = some ⟨h⟩)
    (hV : h.firstTs ≤ V.ts l) :
    (write l w).erased D V m = {Res.mk ∅ (PUnit.unit, (erase m).set l w)} :=
  proof_erased_write D w e hV

/-- The erased ends of a `free` that does not fault: one. -/
theorem erased_free (D : Finset 𝔸) (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    (free l).erased D V m = {Res.mk ∅ (PUnit.unit, (erase m).erase l)} :=
  proof_erased_free D e hV

/-! ## (RA-Q): read -/

/-- `read`, as it is: at a view that is current for a part with `l`, the ends of `read(l)` are the
one end of no step with the value of the last entry: the view and the memory are as they were. -/
theorem read_ends_cur {p g : Mem 𝔸} (hc : Cur V p) (hj : Join p g m) (e : p.val l = some ⟨h⟩)
    {x : Val 𝔸} :
    (read l).ends D V m B x V' m' ↔ (ret h.lastVal : Code 𝔸 (Val 𝔸)).ends D V m B x V' m' :=
  proof_read_ends_cur hc hj e

/-- (RA-Q), `read`: where the erased part has `l ↦ w` and the view is current for the part,
`read(l)` and no step with the result `w`. -/
theorem law_read (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) {w : Val 𝔸}
    (hl : (erase p).val l = some w) : EqAt (read l) (ret w) D V p :=
  proof_law_read D hc hl

/-! ## (RA-Q): write-same -/

/-- (RA-Q), `write-same`: where the erased part has `l ↦ w` and the view is current for the part,
`write(l, w)` and no step. -/
theorem law_write_same (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) {w : Val 𝔸}
    (hl : (erase p).val l = some w) : EqAt (write l w) (ret PUnit.unit) D V p :=
  proof_law_write_same D hc hl

/-- `write-same`, as it is: a `write` ends at another view, in another memory. -/
theorem write_same_states {x : PUnit} {w : Val 𝔸} (he : (write l w).ends D V m B x V' m') :
    V' ≠ V ∧ m' ≠ m :=
  proof_write_same_states he

/-! ## (RA-Q): write-write -/

/-- `write(l, w); write(l, w')`, as it is: the ends of `write(l, w')` at a timestamp that is `2` or
more above the view and the history. -/
theorem write_write_ends {x : PUnit} (e : m.val l = some ⟨h⟩) (w w' : Val 𝔸) :
    ((write l w).bind fun _ => write l w').ends D V m B x V' m' ↔ h.firstTs ≤ V.ts l ∧ B = ∅ ∧
      ∃ t, ∃ ht : 0 < t, V.ts l + 2 ≤ t ∧ h.lastTs + 2 ≤ t ∧ V' = V.set l t ∧
        m' = wr m l t ht w' V :=
  proof_write_write_ends e w w'

/-- (RA-Q), `write-write`: where the part has `l` and the view is current for the part,
`write(l, w); write(l, w')` and `write(l, w')`. -/
theorem law_write_write (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) (hl : l ∈ p.dom)
    (w w' : Val 𝔸) : EqAt ((write l w).bind fun _ => write l w') (write l w') D V p :=
  proof_law_write_write D hc hl w w'

/-! ## (RA-Q): write-free -/

/-- `write(l, w); free(l)`, as it is: the memory without `l`, and the view with a later timestamp
at `l`. -/
theorem write_free_ends {x : PUnit} (e : m.val l = some ⟨h⟩) (w : Val 𝔸) :
    ((write l w).bind fun _ => free l).ends D V m B x V' m' ↔ h.firstTs ≤ V.ts l ∧ B = ∅ ∧
      ∃ t, V.ts l < t ∧ h.lastTs < t ∧ V' = V.set l t ∧ m' = FMap.erase m l :=
  proof_write_free_ends e w

/-- (RA-Q), `write-free`: where the part has `l` and the view is current for the part,
`write(l, w); free(l)` and `free(l)`. -/
theorem law_write_free (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) (hl : l ∈ p.dom) (w : Val 𝔸) :
    EqAt ((write l w).bind fun _ => free l) (free l) D V p :=
  proof_law_write_free D hc hl w

/-- `write-free`, as it is: the two sides end in the same memory, at different views. -/
theorem write_free_view {x x' : PUnit} {B' : Finset 𝔸} {V'' : RA.View 𝔸} {m'' : Mem 𝔸}
    (w : Val 𝔸) (he : ((write l w).bind fun _ => free l).ends D V m B x V' m')
    (he' : (free l).ends D V m B' x' V'' m'') : m' = m'' ∧ V' ≠ V'' :=
  proof_write_free_view w he he'

/-! ## (RA-Q): alloc-write -/

/-- `alloc(w); write(x, w')`, as it is: the ends of `alloc(w')` at a timestamp that is `2` or more,
for the names that are new to `w`. -/
theorem alloc_write_ends {x : 𝔸} (w w' : Val 𝔸) :
    ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m' ↔
      B = {x} ∧ x ∉ supp (𝔸 := 𝔸) m ∧ x ∉ supp (𝔸 := 𝔸) w ∧ x ∉ supp (𝔸 := 𝔸) V ∧ x ∉ D ∧
        ∃ t, ∃ ht : 0 < t, 2 ≤ t ∧ V' = V.set x t ∧ m' = wr m x t ht w' V :=
  proof_alloc_write_ends w w'

/-- (RA-Q), `alloc-write`: at a view that is current for the part, knowing the names of `w` and
`w'`, `alloc(w); write(x, w')` and `alloc(w')`. -/
theorem law_alloc_write {D : Finset 𝔸} {p : Mem 𝔸} (hc : Cur V p) {w w' : Val 𝔸}
    (hD : supp (𝔸 := 𝔸) w ⊆ D) (hD' : supp (𝔸 := 𝔸) w' ⊆ D) :
    EqAt ((alloc w).bind fun x => (write x w').map fun _ => x) (alloc w') D V p :=
  proof_law_alloc_write hc hD hD'

/-! ## (RA-Q): alloc-free -/

/-- `alloc(w); free(x)`, as it is: the memory, and the view with a timestamp at a new name. -/
theorem alloc_free_ends {u : PUnit} (w : Val 𝔸) :
    ((alloc w).bind fun x => free x).ends D V m B u V' m' ↔
      ∃ x t, B = {x} ∧ x ∉ supp (𝔸 := 𝔸) m ∧ x ∉ supp (𝔸 := 𝔸) w ∧ x ∉ supp (𝔸 := 𝔸) V ∧ x ∉ D ∧
        0 < t ∧ V' = V.set x t ∧ m' = m :=
  proof_alloc_free_ends w

/-- (RA-Q), `alloc-free`: at a view that is current for the part, `alloc(w); free(x)` and no
step. -/
theorem law_alloc_free (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) (w : Val 𝔸) :
    EqAt ((alloc w).bind fun x => free x) (ret PUnit.unit) D V p :=
  proof_law_alloc_free D hc w

/-- `alloc-free`, as it is: the memory is as it was, and the view is not. -/
theorem alloc_free_view {u : PUnit} (w : Val 𝔸)
    (he : ((alloc w).bind fun x => free x).ends D V m B u V' m') : m' = m ∧ V' ≠ V :=
  proof_alloc_free_view w he

/-! ## (RA-Q): commute -/

/-- Two actions on separate parts, one after the other, are safe with the product of the parts. -/
theorem safeAt_two {X : Type} {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (k₂ : (Std.asigD16 𝔸).Kind)
    (a₂ : (Std.asigD16 𝔸).Arg k₂) (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : (Std.asigD16 𝔸).Ret k₁ → (Std.asigD16 𝔸).Ret k₂ → X) :
    ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => f x y).SafeAt D V p :=
  proof_safeAt_two hc hp k₁ a₁ k₂ a₂ s₁ s₂ f

/-- Two actions that make no name, on separate parts: each erased end of one order is an erased
end of the other. -/
theorem commute_sub (D : Finset 𝔸) {X : Type} [Nominal 𝔸 X] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) {k₁ k₂ : (Std.asigD16 𝔸).Kind} (hk₁ : k₁ ≠ SEOpD16.alloc)
    (hk₂ : k₂ ≠ SEOpD16.alloc) (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : (Std.asigD16 𝔸).Ret k₁ → (Std.asigD16 𝔸).Ret k₂ → X) :
    ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m ⊆
      ((act k₂ a₂).bind fun y => (act k₁ a₁).map fun x => f x y).erased D V m :=
  proof_commute_sub D hc hp hj hk₁ hk₂ a₁ a₂ s₁ s₂ f

/-- (RA-Q), `commute`: two actions, neither of them `alloc`, whose standard actions do not fault
from the erasures of two separate parts, at a view that is current for the product: the two
orders. -/
theorem law_commute (D : Finset 𝔸) {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    {k₁ k₂ : (Std.asigD16 𝔸).Kind} (hk₁ : k₁ ≠ SEOpD16.alloc) (hk₂ : k₂ ≠ SEOpD16.alloc)
    (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (act k₁ a₁).map fun x => (x, y)) D V p :=
  proof_law_commute D hc hp hk₁ hk₂ a₁ a₂ s₁ s₂

/-- (RA-Q), `commute` for two writes to different cells of the part. -/
theorem law_commute_write_write (D : Finset 𝔸) {p : Mem 𝔸} (hc : Cur V p) {l' : 𝔸}
    (hl : l ∈ p.dom) (hl' : l' ∈ p.dom) (hne : l ≠ l') (v v' : Val 𝔸) :
    EqAt ((write l v).bind fun x => (write l' v').map fun y => (x, y))
      ((write l' v').bind fun y => (write l v).map fun x => (x, y)) D V p :=
  proof_law_commute_write_write D hc hl hl' hne v v'

/-- `commute`, as it is, for a `read`: where the view is current for the part with `l`, `read(l)`
before an action on another part and after it have the same ends, with the views and the
memories.  The other action may be `alloc`. -/
theorem commute_read_ends {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p) (hj : Join p g m)
    (e : p₁.val l = some ⟨h⟩) (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) {z : Val 𝔸 × (Std.asigD16 𝔸).Ret k₂} :
    ((read l).bind fun x => (act k₂ a₂).map fun y => (x, y)).ends D V m B z V' m' ↔
      ((act k₂ a₂).bind fun y => (read l).map fun x => (x, y)).ends D V m B z V' m' :=
  proof_commute_read_ends hc hp hj e k₂ a₂ s₂

/-- (RA-Q), `commute` for a `read` and any action, `alloc` too, on separate parts. -/
theorem law_commute_read (D : Finset 𝔸) {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (hl : l ∈ p₁.dom) (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((read l).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (read l).map fun x => (x, y)) D V p :=
  proof_law_commute_read D hc hp hl k₂ a₂ s₂

/-! ## (RA-Q): commute, with `alloc` -/

/-- An element `νB. z`, and its image by a permutation that fixes the names of `z` not in `B`. -/
theorem mk_smul_eq {Z : Type} [Nominal 𝔸 Z] (π : FinPerm 𝔸) (B : Finset 𝔸) (z : Z)
    (hπ : ∀ a ∈ supp (𝔸 := 𝔸) z, a ∉ B → π a = a) :
    Res.mk (B.map π.toEmbedding) (π • z) = Res.mk B z :=
  proof_mk_smul_eq π B z hπ

/-- The new name of an erased end can be any name that is new to the rest of it: the result of
the other action, the erased memory without the new cell, and the value. -/
theorem res_new_cell {Y Z : Type} [Nominal 𝔸 Y] [Nominal 𝔸 Z] (f : 𝔸 → Y → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x : 𝔸) (y : Y), π • f x y = f (π x) (π • y))
    (hfs : ∀ (x : 𝔸) (y : Y), supp (𝔸 := 𝔸) (f x y) ⊆ insert x (supp y)) (y : Y) (H : Heap 𝔸)
    (w : Val 𝔸) {x x' : 𝔸} (hx : x ∉ supp (𝔸 := 𝔸) y ∪ (supp H ∪ supp w))
    (hx' : x' ∉ supp (𝔸 := 𝔸) y ∪ (supp H ∪ supp w)) :
    Res.mk {x} (f x y, H.set x w) = Res.mk {x'} (f x' y, H.set x' w) :=
  proof_res_new_cell f hf hfs y H w hx hx'

/-- Two new names of an erased end can be any two names that are new to the rest of it. -/
theorem res_two_cells {Z : Type} [Nominal 𝔸 Z] (f : 𝔸 → 𝔸 → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • f x y = f (π x) (π y))
    (hfs : ∀ x y : 𝔸, supp (𝔸 := 𝔸) (f x y) ⊆ {x, y}) (H : Heap 𝔸) (w w' : Val 𝔸)
    {x y x' y' : 𝔸} (hx : x ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'))
    (hy : y ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'))
    (hx' : x' ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w'))
    (hy' : y' ∉ supp (𝔸 := 𝔸) H ∪ (supp w ∪ supp w')) (hxy : x ≠ y) (h3 : y' ≠ x)
    (hxy' : x' ≠ y') :
    Res.mk ({x} ∪ {y}) (f x y, (H.set x w).set y w') =
      Res.mk ({x'} ∪ {y'}) (f x' y', (H.set x' w).set y' w') :=
  proof_res_two_cells f hf hfs H w w' hx hy hx' hy' hxy h3 hxy'

/-- `alloc` and an action that makes no name, on a part.  Each erased end of `alloc` first is an
erased end of `alloc` second, with the same new name: the step of the other action from the memory
without the new cell shows no name that its argument, the view and the memory have not, and the
names of the argument are known. -/
theorem commute_alloc_sub {Z : Type} [Nominal 𝔸 Z] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) (w : Val 𝔸) {k₂ : (Std.asigD16 𝔸).Kind}
    (hk₂ : k₂ ≠ SEOpD16.alloc) (a₂ : (Std.asigD16 𝔸).Arg k₂) (hDa : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : 𝔸 → (Std.asigD16 𝔸).Ret k₂ → Z) :
    ((alloc w).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m ⊆
      ((act k₂ a₂).bind fun y => (alloc w).map fun x => f x y).erased D V m :=
  proof_commute_alloc_sub hc hp hj w hk₂ a₂ hDa s₂ f

/-- `alloc` and an action that makes no name, on a part.  Each erased end of `alloc` second is an
erased end of `alloc` first, with another new name.  The name that `alloc` takes after the other
action may be a name of the memory before it, which the action has removed: a name of the history
that a `write` or a `free` drops.  From the memory before, `alloc` cannot take it.  It takes a name
that is new to everything, and the two erased ends are one element `νx. _`: the name is not in the
erased memory after the action, nor in the result, nor in the value. -/
theorem commute_alloc_sub' {Z : Type} [Nominal 𝔸 Z] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) (w : Val 𝔸) {k₂ : (Std.asigD16 𝔸).Kind}
    (hk₂ : k₂ ≠ SEOpD16.alloc) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : 𝔸 → (Std.asigD16 𝔸).Ret k₂ → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), π • f x y = f (π x) (π • y))
    (hfs : ∀ (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), supp (𝔸 := 𝔸) (f x y) ⊆ insert x (supp y)) :
    ((act k₂ a₂).bind fun y => (alloc w).map fun x => f x y).erased D V m ⊆
      ((alloc w).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m :=
  proof_commute_alloc_sub' hc hp hj w hk₂ a₂ s₂ f hf hfs

/-- Two `alloc`, with the names of the two values known: each erased end of one order is an erased
end of the other, with two other new names. -/
theorem commute_alloc_alloc_sub {Z : Type} [Nominal 𝔸 Z] (w w' : Val 𝔸)
    (hD : supp (𝔸 := 𝔸) w ⊆ D) (hD' : supp (𝔸 := 𝔸) w' ⊆ D) (f : 𝔸 → 𝔸 → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x y : 𝔸), π • f x y = f (π x) (π y))
    (hfs : ∀ x y : 𝔸, supp (𝔸 := 𝔸) (f x y) ⊆ {x, y}) :
    ((alloc w).bind fun x => (alloc w').map fun y => f x y).erased D V m ⊆
      ((alloc w').bind fun y => (alloc w).map fun x => f x y).erased D V m :=
  proof_commute_alloc_alloc_sub w w' hD hD' f hf hfs

/-- `alloc` beside any action, on a part, with the names of the value and of the argument known:
the two orders have the same erased ends. -/
theorem commute_alloc_erased {Z : Type} [Nominal 𝔸 Z] {p₁ p₂ p g : Mem 𝔸} (hc : Cur V p)
    (hp : Join p₁ p₂ p) (hj : Join p g m) {w : Val 𝔸} (hDw : supp (𝔸 := 𝔸) w ⊆ D)
    (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂) (hDa : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none)
    (f : 𝔸 → (Std.asigD16 𝔸).Ret k₂ → Z)
    (hf : ∀ (π : FinPerm 𝔸) (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), π • f x y = f (π x) (π • y))
    (hfs : ∀ (x : 𝔸) (y : (Std.asigD16 𝔸).Ret k₂), supp (𝔸 := 𝔸) (f x y) ⊆ insert x (supp y)) :
    ((alloc w).bind fun x => (act k₂ a₂).map fun y => f x y).erased D V m =
      ((act k₂ a₂).bind fun y => (alloc w).map fun x => f x y).erased D V m :=
  proof_commute_alloc_erased hc hp hj hDw k₂ a₂ hDa s₂ f hf hfs

/-- (RA-Q), `commute` for `alloc` and any action on a part, with the names of the value and of the
argument known. -/
theorem law_commute_alloc {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p) {w : Val 𝔸}
    (hDw : supp (𝔸 := 𝔸) w ⊆ D) (k₂ : (Std.asigD16 𝔸).Kind) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (hDa : supp (𝔸 := 𝔸) a₂ ⊆ D) (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((alloc w).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (alloc w).map fun x => (x, y)) D V p :=
  proof_law_commute_alloc hc hp hDw k₂ a₂ hDa s₂

/-- (RA-Q), `commute` for any action on a part and `alloc`, with the names of the argument and of
the value known. -/
theorem law_commute_alloc_right {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (hDa : supp (𝔸 := 𝔸) a₁ ⊆ D)
    {w : Val 𝔸} (hDw : supp (𝔸 := 𝔸) w ⊆ D)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none) :
    EqAt ((act k₁ a₁).bind fun x => (alloc w).map fun y => (x, y))
      ((alloc w).bind fun y => (act k₁ a₁).map fun x => (x, y)) D V p :=
  proof_law_commute_alloc_right hc hp k₁ a₁ hDa hDw s₁

/-- (RA-Q), `commute`: two actions of any kinds, whose standard actions do not fault from the
erasures of two separate parts, at a view that is current for the product, with the names of the
two arguments known: the two orders. -/
theorem law_commute_names {p₁ p₂ p : Mem 𝔸} (hc : Cur V p) (hp : Join p₁ p₂ p)
    (k₁ k₂ : (Std.asigD16 𝔸).Kind) (a₁ : (Std.asigD16 𝔸).Arg k₁) (a₂ : (Std.asigD16 𝔸).Arg k₂)
    (hD₁ : supp (𝔸 := 𝔸) a₁ ⊆ D) (hD₂ : supp (𝔸 := 𝔸) a₂ ⊆ D)
    (s₁ : (Std.machD16 𝔸).step ⟨k₁, a₁⟩ (erase p₁) ≠ none)
    (s₂ : (Std.machD16 𝔸).step ⟨k₂, a₂⟩ (erase p₂) ≠ none) :
    EqAt ((act k₁ a₁).bind fun x => (act k₂ a₂).map fun y => (x, y))
      ((act k₂ a₂).bind fun y => (act k₁ a₁).map fun x => (x, y)) D V p :=
  proof_law_commute_names hc hp k₁ k₂ a₁ a₂ hD₁ hD₂ s₁ s₂

/-! ## (RA-X): a write has an outcome for each timestamp -/

/-- "Deterministic: one outcome", (I7), is false of the machine: a `write` that does not fault has
two different outcomes.  All its outcomes have one erasure, the outcome of the standard `write`. -/
theorem write_not_det (w : Val 𝔸) (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    ∃ O, (mach 𝔸).step ⟨SEOpD16.write, ((l, w), V)⟩ m = some O ∧ (∃ o ∈ O, ∃ o' ∈ O, o ≠ o') ∧
      (over 𝔸).eraseOut SEOpD16.write '' O = {Res.mk ∅ (PUnit.unit, (erase m).set l w)} :=
  proof_write_not_det w e hV

omit [Infinite 𝔸] in
theorem cell_val (l : 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) (v : Val 𝔸) :
    (cell l t₀ ht₀ v).val l =
      some ⟨Hist.one t₀ ht₀ (v, (RA.View.zero : RA.View 𝔸).set l t₀)⟩ :=
  proof_cell_val l t₀ ht₀ v

omit [Infinite 𝔸] in
/-- The view `[l ↦ t₀]` is current for that memory. -/
theorem cur_cell (l : 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) (v : Val 𝔸) :
    Cur ((RA.View.zero : RA.View 𝔸).set l t₀) (cell l t₀ ht₀ v) :=
  proof_cur_cell l t₀ ht₀ v

/-- The example of logic.md L6, 1: the memory `l ↦ {(1, v, [l ↦ 1])}` and the view `[l ↦ 1]`, which is
current for it.  `write(l, w)` has two different outcomes, and one after `erase`. -/
theorem write_not_det_example (l : 𝔸) (v w : Val 𝔸) :
    Cur ((RA.View.zero : RA.View 𝔸).set l 1) (cell l 1 Nat.one_pos v) ∧
      ∃ O, (mach 𝔸).step ⟨SEOpD16.write, ((l, w), (RA.View.zero : RA.View 𝔸).set l 1)⟩
          (cell l 1 Nat.one_pos v) = some O ∧ (∃ o ∈ O, ∃ o' ∈ O, o ≠ o') ∧
        (over 𝔸).eraseOut SEOpD16.write '' O =
          {Res.mk ∅ (PUnit.unit, (erase (cell l 1 Nat.one_pos v)).set l w)} :=
  ⟨cur_cell l 1 Nat.one_pos v, write_not_det w (cell_val l 1 Nat.one_pos v) (by
    rw [Hist.firstTs_one, RA.View.set_ts_self])⟩

/-! ## (RA-X): write-write, as states -/

/-- Each end of `write(l, w); write(l, w')` is an end of `write(l, w')`. -/
theorem write_write_sub {x : PUnit} (w w' : Val 𝔸)
    (he : ((write l w).bind fun _ => write l w').ends D V m B x V' m') :
    (write l w').ends D V m B x V' m' :=
  proof_write_write_sub w w' he

/-- A `write(l, w')` that does not fault has an end that `write(l, w); write(l, w')` has not: the one at
the least timestamp.  So, as sets of ends that are not erased, the inclusion is strict. -/
theorem write_write_strict (D : Finset 𝔸) (w w' : Val 𝔸) (e : m.val l = some ⟨h⟩)
    (hV : h.firstTs ≤ V.ts l) :
    ∃ V' m', (write l w').ends D V m ∅ PUnit.unit V' m' ∧
      ¬ ((write l w).bind fun _ => write l w').ends D V m ∅ PUnit.unit V' m' :=
  proof_write_write_strict D w w' e hV

/-- The example of logic.md L5: `l` has the one message at `t₀`, and the view is `[l ↦ t₀]`, current
for it.  `write(l, w')` can end with the message of `l` at `t₀ + 1`; `write(l, w); write(l, w')` cannot. -/
theorem write_write_example (l : 𝔸) (v w w' : Val 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) :
    Cur ((RA.View.zero : RA.View 𝔸).set l t₀) (cell l t₀ ht₀ v) ∧
      (write l w').ends ∅ ((RA.View.zero : RA.View 𝔸).set l t₀) (cell l t₀ ht₀ v) ∅ PUnit.unit
        (((RA.View.zero : RA.View 𝔸).set l t₀).set l (t₀ + 1))
        (wr (cell l t₀ ht₀ v) l (t₀ + 1) (Nat.succ_pos _) w'
          ((RA.View.zero : RA.View 𝔸).set l t₀)) ∧
      ¬ ((write l w).bind fun _ => write l w').ends ∅ ((RA.View.zero : RA.View 𝔸).set l t₀)
        (cell l t₀ ht₀ v) ∅ PUnit.unit (((RA.View.zero : RA.View 𝔸).set l t₀).set l (t₀ + 1))
        (wr (cell l t₀ ht₀ v) l (t₀ + 1) (Nat.succ_pos _) w'
          ((RA.View.zero : RA.View 𝔸).set l t₀)) :=
  proof_write_write_example l v w w' t₀ ht₀

/-! ## (RA-X): commute of two writes, as states -/

/-- Two writes to different cells, in the two orders, never end in the same memory: after
`write(l, v); write(l', v')` the view of the message of `l'` has the timestamp of the message of `l`,
and after `write(l', v'); write(l, v)` it has the timestamp that the thread had at `l` before. -/
theorem commute_writes_ne {l' : 𝔸} (hne : l ≠ l') (v v' : Val 𝔸) {D' B' : Finset 𝔸}
    {x x' : PUnit × PUnit} {V₁ V₂ : RA.View 𝔸} {m₁ m₂ : Mem 𝔸}
    (h₁ : ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends D V m B x V₁ m₁)
    (h₂ : ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends D' V m B' x' V₂ m₂) :
    m₁ ≠ m₂ :=
  proof_commute_writes_ne hne v v' h₁ h₂

/-- Where neither write faults, the two orders have ends with the same erasure, in memories that
are different. -/
theorem commute_writes_ends (D : Finset 𝔸) {l' : 𝔸} {h' : Hist 𝔸} (hne : l ≠ l')
    (e : m.val l = some ⟨h⟩) (e' : m.val l' = some ⟨h'⟩) (hV : h.firstTs ≤ V.ts l)
    (hV' : h'.firstTs ≤ V.ts l') (v v' : Val 𝔸) :
    ∃ (V₁ V₂ : RA.View 𝔸) (m₁ m₂ : Mem 𝔸),
      ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends D V m ∅
        (PUnit.unit, PUnit.unit) V₁ m₁ ∧
      ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends D V m ∅
        (PUnit.unit, PUnit.unit) V₂ m₂ ∧ m₁ ≠ m₂ ∧ erase m₁ = erase m₂ :=
  proof_commute_writes_ends D hne e e' hV hV' v v'

/-- The example of proofs.md (RA-X), commute of two writes as states: the memory with the entry
`(1, v₀, V₀)` at `l` and at `l'`, and the view `V₀ = [l ↦ 1, l' ↦ 1]`, which is current for it.  The two
orders of `write(l, v)` and `write(l', v')` have ends with the same erasure and different memories;
and no end of one order has the memory of an end of the other (`commute_writes_ne`). -/
theorem commute_writes_example {l' : 𝔸} (hne : l ≠ l') (v₀ v v' : Val 𝔸) :
    Cur (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1) (cells2 l l' v₀) ∧
      ∃ (V₁ V₂ : RA.View 𝔸) (m₁ m₂ : Mem 𝔸),
        ((write l v).bind fun x => (write l' v').map fun y => (x, y)).ends ∅
          (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1) (cells2 l l' v₀) ∅
          (PUnit.unit, PUnit.unit) V₁ m₁ ∧
        ((write l' v').bind fun y => (write l v).map fun x => (x, y)).ends ∅
          (((RA.View.zero : RA.View 𝔸).set l 1).set l' 1) (cells2 l l' v₀) ∅
          (PUnit.unit, PUnit.unit) V₂ m₂ ∧ m₁ ≠ m₂ ∧ erase m₁ = erase m₂ :=
  proof_commute_writes_example hne v₀ v v'

/-! ## (RA-X): alloc-write, as states -/

/-- Each end of `alloc(w); write(x, w')` is an end of `alloc(w')`, knowing the names of `w'`. -/
theorem alloc_write_sub {x : 𝔸} {w w' : Val 𝔸} (hD' : supp (𝔸 := 𝔸) w' ⊆ D)
    (he : ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m') :
    (alloc w').ends D V m B x V' m' := by
  obtain ⟨rfl, hm, -, hV, hDx, t, ht, -, rfl, rfl⟩ := (alloc_write_ends w w').1 he
  exact alloc_ends.2 ⟨rfl, hm, fun hx => hDx (hD' hx), hV, hDx, t, ht, rfl, rfl⟩

/-- `alloc(w')` has an end that `alloc(w); write(x, w')` has not: the one at the timestamp `1`. -/
theorem alloc_write_strict (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) (w w' : Val 𝔸) :
    ∃ B x V' m', (alloc w').ends D V m B x V' m' ∧
      ¬ ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m' :=
  proof_alloc_write_strict D V m w w'

/-- The example of logic.md L5, at every memory and view: `alloc(w')` can make its message at the
timestamp `1`, and `alloc(w); write(x, w')` makes it at `2` or later. -/
theorem alloc_write_example (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) (w w' : Val 𝔸) :
    (∃ x V' m', (alloc w').ends D V m {x} x V' m' ∧
        m'.val x = some ⟨Hist.one 1 Nat.one_pos (w', V')⟩) ∧
      ∀ B x V' m', ((alloc w).bind fun x => (write x w').map fun _ => x).ends D V m B x V' m' →
        ∃ t, ∃ ht : 0 < t, 2 ≤ t ∧ m'.val x = some ⟨Hist.one t ht (w', V')⟩ :=
  proof_alloc_write_example D V m w w'

/-- The names known are needed.  If the new name of `alloc(w)` may be a name of `w'`, `alloc-write` is
false: `alloc(w); write(x, name a)` can return `a`, with the cell `a ↦ name a`, and `alloc(name a)` cannot.
Here no name is known, and `a` is new to the memory, to `w` and to the view. -/
theorem alloc_write_names (V : RA.View 𝔸) (m : Mem 𝔸) (w : Val 𝔸) {a : 𝔸}
    (hm : a ∉ supp (𝔸 := 𝔸) m) (hw : a ∉ supp (𝔸 := 𝔸) w) (hV : a ∉ supp (𝔸 := 𝔸) V) :
    ((alloc w).bind fun x => (write x (Val.name a)).map fun _ => x).erased ∅ V m ≠
      (alloc (Val.name a)).erased ∅ V m :=
  proof_alloc_write_names V m w hm hw hV

/-! ## (RA-X): read-only needs the view of the message -/

/-- `read_view_example` as an end of `read`: the memory with the one entry `(1, v, [l ↦ 1, l' ↦ 7])` at
`l`, and the view `[l ↦ 1]`, which has seen the message and is not current for the memory.
`read(l)` does not race, and ends at another view.  At a current view it ends at the view it had:
`read_ends_cur`. -/
theorem read_view_example' {l' : 𝔸} (hne : l' ≠ l) (v : Val 𝔸) :
    ¬ Cur ((RA.View.zero : RA.View 𝔸).set l 1) (FMap.single l ⟨Hist.one 1 Nat.one_pos
        (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) ∧
      ∃ V' : RA.View 𝔸, V' ≠ (RA.View.zero : RA.View 𝔸).set l 1 ∧
        (read l).ends ∅ ((RA.View.zero : RA.View 𝔸).set l 1)
          (FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) ∅ v V'
          (FMap.single l ⟨Hist.one 1 Nat.one_pos
            (v, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 7)⟩) :=
  proof_read_view_example' hne v

end RAV

end SSA
