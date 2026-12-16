module

public import Silmaril.SSA.QuotientIteration.Typed.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Typed

/-! # Sequencing and iteration at a resource precondition -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Typed

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {s : Finset 𝔸} {P : Finset 𝔸 → Set (X × Part 𝔸 W F)}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W F)} {R : Finset 𝔸 → Set (Z × Part 𝔸 W F)}

variable (H : Hypotheses M sem)

/-- The existing classes at legal entries determine the family class. -/
theorem eval_injective : Function.Injective (eval (M := M) (sem := sem) (s := s) (P := P) (Q := Q)) :=
  Proofs.eval_injective

@[simp] theorem eval_proj (f : Family M sem s P Q) (e : Entry s P) :
    eval f.proj e = f.eval e := rfl

theorem Family.proj_eq_iff {f g : Family M sem s P Q} :
    f.proj = g.proj ↔ ∀ e : Entry s P, f.eval e = g.eval e :=
  ⟨fun h e => congrFun (Quotient.exact h) e, fun h => Quotient.sound (funext h)⟩

include H in
theorem Family.proj_eq_of_toPool {f g : Family M sem s P Q}
    (h : ∀ e : Entry s P, toPool M sem (f.tree e.input) = toPool M sem (g.tree e.input)) :
    f.proj = g.proj :=
  Proofs.proj_eq_of_toPool H h

theorem Family.proj_eq_of_toRes {f g : Family M sem s P Q}
    (h : ∀ e : Entry s P,
      (M.toRes F H.equivariant H.noInvent H.w1).app (f.tree e.input) =
        (M.toRes F H.equivariant H.noInvent H.w1).app (g.tree e.input)) :
    f.proj = g.proj :=
  Proofs.proj_eq_of_toRes H h

include H in
theorem seq_congr (mono : Monotone Q) {f f' : Family M sem s P Q} {g g' : Family M sem s Q R}
    (hf : f.eval = f'.eval) (hg : g.eval = g'.eval) : (f.seq g).eval = (f'.seq g').eval :=
  Proofs.seq_congr H mono hf hg

include H in
theorem dagger_congr (mono : Monotone P) {f g : Family M sem s P (Round Q P)}
    (h : f.eval = g.eval) : f.dagger.eval = g.dagger.eval :=
  Proofs.dagger_congr H mono h

/-- The intermediate assertion must be preserved when more names are known. -/
noncomputable def seq (mono : Monotone Q) :
    Class M sem s P Q → Class M sem s Q R → Class M sem s P R :=
  Quotient.map₂ Family.seq (fun _ _ hf _ _ hg => seq_congr H mono hf hg)

/-- The invariant must grow with the known names. The exit postcondition
is arbitrary and is retained in the result. -/
noncomputable def dagger (mono : Monotone P) :
    Class M sem s P (Round Q P) → Class M sem s P Q :=
  Quotient.map Family.dagger (fun _ _ h => dagger_congr H mono h)

@[simp] theorem seq_proj (mono : Monotone Q) (f : Family M sem s P Q) (g : Family M sem s Q R) :
    seq H mono f.proj g.proj = (f.seq g).proj := rfl

@[simp] theorem dagger_proj (mono : Monotone P) (f : Family M sem s P (Round Q P)) :
    dagger H mono f.proj = f.dagger.proj := rfl

include H in
/-- With every part legal, the typed quotient is exactly pointwise
equality in the all-parts quotient, even with a restricted postcondition. -/
theorem Family.proj_eq_iff_toPool {f g : Family (X := X) M sem s (fun _ => Set.univ) Q} :
    f.proj = g.proj ↔ ∀ x, toPool M sem (f.tree x) = toPool M sem (g.tree x) :=
  ⟨Proofs.toPool_of_proj_eq, fun h => Family.proj_eq_of_toPool H (fun e => h e.input)⟩

theorem Family.proj_eq_of_tree {f g : Family M sem s P Q} (h : ∀ x, f.tree x = g.tree x) :
    f.proj = g.proj := by
  cases f; cases g
  cases funext h
  rfl

theorem resume_congr {f g : Family M sem s P Q} (h : f.eval = g.eval) :
    f.resume.eval = g.resume.eval :=
  Proofs.resume_congr h

def id : Class M sem s P P := Family.id.proj

def resume : Class M sem s P Q → Class M sem s (Round Q P) Q :=
  Quotient.map Family.resume (fun _ _ h => resume_congr h)

theorem id_seq (hp : Monotone P) (a : Class M sem s P Q) : seq H hp id a = a :=
  Quotient.inductionOn a fun f => Family.proj_eq_of_tree (fun x => FsTree.ret_bind x f.adm)

theorem seq_id (hq : Monotone Q) (a : Class M sem s P Q) : seq H hq a id = a :=
  Quotient.inductionOn a fun f => Family.proj_eq_of_tree (fun x => FsTree.bind_ret (f.tree x))

theorem seq_assoc {V : Type u} [Nominal 𝔸 V] {T : Finset 𝔸 → Set (V × Part 𝔸 W F)}
    (hq : Monotone Q) (hr : Monotone R)
    (a : Class M sem s P Q) (b : Class M sem s Q R) (c : Class M sem s R T) :
    seq H hr (seq H hq a b) c = seq H hq a (seq H hr b c) :=
  Quotient.inductionOn₃ a b c fun f g k =>
    Family.proj_eq_of_tree (fun x => FsTree.bind_assoc (f.tree x) g.adm k.adm)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem round_mono (hq : Monotone Q) (hp : Monotone P) : Monotone (Round Q P) := by
  rintro _ _ h ⟨y | x, p⟩ hm
  · exact hq h hm
  · exact hp h hm

/-- Unfold a round inside the typed quotient. Sequencing through a round
also needs the exit postcondition to grow with the known names. -/
theorem dagger_fix (hp : Monotone P) (hq : Monotone Q) (a : Class M sem s P (Round Q P)) :
    dagger H hp a = seq H (round_mono hq hp) a (resume (dagger H hp a)) :=
  Quotient.inductionOn a fun f => Family.proj_eq_of_tree (fun x => FsTree.dagger_fix x f.adm)

variable {t : Finset 𝔸}

/-- An entry with enough names for a larger support also admits the original code. -/
def Entry.restrict (h : s ⊆ t) (e : Entry t P) : Entry s P :=
  ⟨e.names, e.input, e.part, h.trans e.code, e.known, e.legal⟩

def Family.widen (h : s ⊆ t) (f : Family M sem s P Q) : Family M sem t P Q :=
  ⟨f.tree, f.support.mono (Finset.coe_subset.mpr h), fun e => f.safe (e.restrict h)⟩

/-- Bring two classes with different supports to their union before sequencing. -/
def widen (h : s ⊆ t) : Class M sem s P Q → Class M sem t P Q :=
  Quotient.map (Family.widen h) (fun _ _ eq => funext fun e => congrFun eq (e.restrict h))

theorem eval_widen (h : s ⊆ t) (a : Class M sem s P Q) (e : Entry t P) :
    eval (widen h a) e = eval a (e.restrict h) :=
  Quotient.inductionOn a fun _ => rfl

theorem widen_seq (h : s ⊆ t) (hq : Monotone Q) (a : Class M sem s P Q) (b : Class M sem s Q R) :
    widen h (seq H hq a b) = seq H hq (widen h a) (widen h b) :=
  Quotient.inductionOn₂ a b fun _ _ => rfl

theorem widen_dagger (h : s ⊆ t) (hp : Monotone P) (a : Class M sem s P (Round Q P)) :
    widen h (dagger H hp a) = dagger H hp (widen h a) :=
  Quotient.inductionOn a fun _ => rfl

end Silmaril.SSA.QuotientIteration.Typed
