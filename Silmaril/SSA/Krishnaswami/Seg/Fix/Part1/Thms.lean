module

public import Silmaril.SSA.Krishnaswami.Seg.Fix.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Fix.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Fix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u v v'

namespace SSA

open Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸) {U : Type u} [Nominal 𝔸 U]
  (w : M.T U) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem fixed_wrap (hw : M.bind w (fun _ => w) = w) (z : M.T X) : M.Fixed w (M.wrap w z) :=
  proof_fixed_wrap M w hw z

theorem wrap_eq {z : M.T X} (hz : M.Fixed w z) : M.wrap w z = z := by
  unfold wrap
  rw [hz.1, hz.2]

theorem adm_wrap {f : X → M.T Y} (hf : M.Adm f) : M.Adm fun x => M.wrap w (f x) :=
  M.adm_bind' (M.adm_bind (f := fun _ => w) (g := fun x _ => f x) (M.adm_const w)
    (M.adm_comp hf FsFun.fst)) (M.adm_waitRet w)

/-- After a fixed computation a `w` may be put. -/
theorem bind_wait {m : M.T X} (hm : M.Fixed w m) {k : X → M.T Y} (hk : M.Adm k) :
    M.bind m k = M.bind m fun x => M.bind w fun _ => k x :=
  proof_bind_wait M w hm hk

/-- Before a computation that begins with a fixed one a `w` may be put. -/
theorem wait_bind_fixed {m : M.T X} (hm : M.Fixed w m) {k : X → M.T Y} (hk : M.Adm k) :
    M.bind w (fun _ => M.bind m k) = M.bind m k :=
  proof_wait_bind_fixed M w hm hk

theorem fixed_bind {m : M.T X} (hm : M.Fixed w m) {f : X → M.T Y} (hf : M.Adm f)
    (hfix : ∀ x, M.Fixed w (f x)) : M.Fixed w (M.bind m f) :=
  proof_fixed_bind M w hm hf hfix

theorem fixed_dagger {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) (hfix : ∀ x, M.Fixed w (f x))
    (x : X) : M.Fixed w (M.dagger f x) :=
  proof_fixed_dagger M w hf hfix x

section Monad

variable (hw : M.bind w (fun _ => w) = w)

/-- Sequencing.  For an admissible function it is that of `M` (`fbind_val`). -/
def fbind (m : {m : M.T X // M.Fixed w m}) (f : X → {m : M.T Y // M.Fixed w m}) :
    {m : M.T Y // M.Fixed w m} :=
  ⟨M.wrap w (M.bind m.1 fun x => (f x).1), M.fixed_wrap w hw _⟩

/-- Iteration.  For an admissible body it is that of `M` (`fdagger_val`). -/
def fdagger (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m}) (x : X) : {m : M.T Y // M.Fixed w m} :=
  ⟨M.wrap w (M.dagger (fun x => (f x).1) x), M.fixed_wrap w hw _⟩

theorem fbind_val (m : {m : M.T X // M.Fixed w m}) (f : X → {m : M.T Y // M.Fixed w m})
    (hf : M.Adm fun x => (f x).1) : (M.fbind w hw m f).1 = M.bind m.1 fun x => (f x).1 :=
  M.wrap_eq w (M.fixed_bind w m.2 hf fun x => (f x).2)

theorem fdagger_val (f : X → {m : M.T (Y ⊕ X) // M.Fixed w m}) (x : X)
    (hf : M.Adm fun x => (f x).1) : (M.fdagger w hw f x).1 = M.dagger (fun x => (f x).1) x :=
  M.wrap_eq w (M.fixed_dagger w hf (fun x => (f x).2) x)

theorem adm_fbind {f : X → {m : M.T Y // M.Fixed w m}} {g : X → Y → {m : M.T Z // M.Fixed w m}}
    (hf : M.Adm fun x => (f x).1) (hg : M.Adm fun p : X × Y => (g p.1 p.2).1) :
    M.Adm fun x => (M.fbind w hw (f x) (g x)).1 :=
  M.adm_wrap w (M.adm_bind hf hg)

theorem adm_fdagger {f : X → {m : M.T (Y ⊕ X) // M.Fixed w m}} (hf : M.Adm fun x => (f x).1) :
    M.Adm fun x => (M.fdagger w hw f x).1 :=
  M.adm_wrap w (M.adm_dagger hf)

theorem adm_felim {f : X → {m : M.T Z // M.Fixed w m}} {g : Y → {m : M.T Z // M.Fixed w m}}
    (hf : M.Adm fun x => (f x).1) (hg : M.Adm fun y => (g y).1) :
    M.Adm fun e => (Sum.elim f g e).1 :=
  proof_adm_felim M w hf hg

theorem f_ret_bind (x : X) (f : X → {m : M.T Y // M.Fixed w m}) (hf : M.Adm fun x => (f x).1) :
    M.fbind w hw (M.fret w hw x) f = f x := by
  refine Subtype.ext ?_
  rw [M.fbind_val w hw _ f hf]
  exact (M.waitRet_bind w x hf).trans (f x).2.1

theorem f_bind_ret (m : {m : M.T X // M.Fixed w m}) : M.fbind w hw m (M.fret w hw) = m := by
  refine Subtype.ext ?_
  rw [M.fbind_val w hw m _ (M.adm_waitRet w)]
  exact m.2.2

/-- Sequencing of fixed computations is monotone, for an order for which that of `M` is. -/
theorem f_bind_mono (le : ∀ {X : Type u} [Nominal 𝔸 X], M.T X → M.T X → Prop)
    (hb : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {m m' : M.T X} {f g : X → M.T Y},
      M.Adm f → M.Adm g → le m m' → (∀ x, le (f x) (g x)) → le (M.bind m f) (M.bind m' g))
    {m m' : {m : M.T X // M.Fixed w m}} {f g : X → {m : M.T Y // M.Fixed w m}}
    (hf : M.Adm fun x => (f x).1) (hg : M.Adm fun x => (g x).1) (h : le m.1 m'.1)
    (h' : ∀ x, le (f x).1 (g x).1) : le (M.fbind w hw m f).1 (M.fbind w hw m' g).1 := by
  rw [M.fbind_val w hw m f hf, M.fbind_val w hw m' g hg]
  exact hb hf hg h h'

/-- Iteration of fixed computations is monotone, for an order for which that of `M` is. -/
theorem f_dagger_mono (le : ∀ {X : Type u} [Nominal 𝔸 X], M.T X → M.T X → Prop)
    (hd : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f g : X → M.T (Y ⊕ X)},
      M.Adm f → M.Adm g → (∀ x, le (f x) (g x)) → ∀ x, le (M.dagger f x) (M.dagger g x))
    {f g : X → {m : M.T (Y ⊕ X) // M.Fixed w m}}
    (hf : M.Adm fun x => (f x).1) (hg : M.Adm fun x => (g x).1)
    (h : ∀ x, le (f x).1 (g x).1) (x : X) :
    le (M.fdagger w hw f x).1 (M.fdagger w hw g x).1 := by
  rw [M.fdagger_val w hw f x hf, M.fdagger_val w hw g x hg]
  exact hd hf hg h x

end Monad

end ElgotMonad

end SSA
