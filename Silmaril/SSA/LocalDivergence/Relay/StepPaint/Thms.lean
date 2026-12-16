module

public import Silmaril.SSA.LocalDivergence.Relay.Painted.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.StepPaint

/-!
# Replaying structural steps with a replacement credential

The steps below use the target continuation and the source's choices of
fresh identities and resource splits. On acquisition the target learns the
names in the replaced part. Allocation and fork must satisfy the target
formula. These are steps of Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg

variable {T T' : Tbl ℤ World Formula} {ℓ a : ℤ} {R Q : Formula} {p p' r : PartR}

/-! ## Actions on the table -/

theorem paint_newlock (y : ℤ) (c : Credit) (ha : TAct sem T p (.newlock ℓ R r) T' p')
    (hr : paint y c r ∈ sem (paintFormula y c ℓ R)) :
    TAct sem (tblPaint y c T) (paint y c p) (.newlock ℓ (paintFormula y c ℓ R) (paint y c r))
      (tblPaint y c T') (paint y c p') :=
  Proofs.StepPaint.paint_newlock y c ha hr

theorem paint_acquire (y : ℤ) (c : Credit) (ha : TAct sem T p (.acquire ℓ r) T' p') :
    TAct sem (tblPaint y c T) (paint y c p) (.acquire ℓ (paint y c r))
      (tblPaint y c T') (paint y c p') :=
  Proofs.StepPaint.paint_acquire y c ha

theorem paint_release (y : ℤ) (c : Credit) (ha : TAct sem T p (.release ℓ r) T' p')
    (hℓ : ℓ ≠ y) (hr : paint y c r = r) :
    TAct sem (tblPaint y c T) (paint y c p) (.release ℓ (paint y c r))
      (tblPaint y c T') (paint y c p') :=
  Proofs.StepPaint.paint_release y c ha hℓ hr

theorem paint_fork (y : ℤ) (c : Credit) (ha : TAct sem T p (.fork a Q) T' p') :
    TAct sem (tblPaint y c T) (paint y c p) (.fork a Q) (tblPaint y c T') (paint y c p') :=
  Proofs.StepPaint.paint_fork y c ha

/-! ## Target steps -/

namespace Painted
variable {X : Type} {σ τ : Config X} {y t : ℤ} {c : Credit} {g : PartR}

theorem step_newLock {f : ℤ → Code X} (h : Painted y c σ τ)
    (ht : τ.pool.val t = some (newLock (paintFormula y c ℓ R) f, paint y c p))
    (ha : TAct sem σ.toTbl p (.newlock ℓ R r) T' p')
    (hr : paint y c r ∈ sem (paintFormula y c ℓ R)) :
    Step engine sem τ g t {ℓ} {ℓ} ((τ.withTbl (tblPaint y c T')).setThr t (f ℓ) (paint y c p')) :=
  Step.newlock ht (h.tbl.symm ▸ paint_newlock y c ha hr)

theorem step_acquire {k : Code X} (h : Painted y c σ τ)
    (ht : τ.pool.val t = some (acquire ℓ k, paint y c p))
    (ha : TAct sem σ.toTbl p (.acquire ℓ r) T' p') :
    Step engine sem τ g t ∅ (supp (paint y c r))
      ((τ.withTbl (tblPaint y c T')).setThr t k (paint y c p')) :=
  Step.acquire ht (h.tbl.symm ▸ paint_acquire y c ha)

theorem step_release {k : Code X} (h : Painted y c σ τ)
    (ht : τ.pool.val t = some (release k, paint y c p))
    (ha : TAct sem σ.toTbl p (.release wire r) T' p')
    (hw : wire ≠ y) (hr : paint y c r = r) :
    Step engine sem τ g t ∅ ∅ ((τ.withTbl (tblPaint y c T')).setThr t k (paint y c p')) :=
  Step.release ht (h.tbl.symm ▸ paint_release y c ha hw hr)

theorem step_spawn {child next : Code X} {pc pp z : PartR}
    (h : Painted y c σ τ) (hg : paint y c g = g)
    (ht : τ.pool.val t = some (spawn R child next, paint y c p))
    (hr : paint y c pc ∈ sem R) (hj : Join pc pp p) (hx : a ∉ σ.pool.dom) (ho : a ∉ σ.out.dom)
    (ha : TAct sem σ.toTbl pp (.fork a .done) T' p')
    (hz : BigJoin (σ.part g) σ.slots z) (hf : a ∉ z.2.2.2.dom) :
    Step engine sem τ g t {a} {a}
      ((((τ.setThr a child (paint y c pc)).withTbl (tblPaint y c T')).setThr t
        next (paint y c p')).setTok a .done) :=
  Proofs.StepPaint.step_spawn h hg ht hr hj hx ho ha hz hf

theorem step_ret {x : X} (h : Painted y c σ τ)
    (ht : τ.pool.val t = some (Tree.ret x, paint y c p)) :
    Step engine sem τ g t ∅ ∅ ((τ.dropThr t).putOut t x (paint y c p)) ∧
      Painted y c ((σ.dropThr t).putOut t x p) ((τ.dropThr t).putOut t x (paint y c p)) :=
  ⟨Step.ret ht, (h.dropThr t).putOut t x p⟩

end Painted
end SSA.LocalDivergence.Relay
