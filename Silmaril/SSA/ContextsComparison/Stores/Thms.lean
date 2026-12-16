module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.ContextsComparison.UpTo.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Stores.Dead
import Silmaril.Proofs.SSA.ContextsComparison.Stores.Rules

/-! # Derived heap equations in Neel Krishnaswami’s concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Stores

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "Der" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "LocT" => Ty.base SBase.loc
local notation "ValT" => Ty.base SBase.val

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ LocT} {w : Tm sig .pure Γ ValT} {b : Bool}

/-- Read forwarding across a primitive. The postcondition and the untouched
frame jointly justify the known value. The suffix may contain thread nodes. -/
theorem forward {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (spec f).G)
    {a : Tm sig .pure (sig.etrg f :: Γ) LocT} {x : Tm sig .pure (sig.etrg f :: Γ) ValT}
    {r : CTm T (ValT :: sig.etrg f :: Γ) k .reg} {ε δ : (eff 𝔸).E (sig.etrg f :: Γ)}
    (cell : ((liftA T ((spec f).postAt v e)).star F.wk).Entails ((liftA T (pt a x)).star .top))
    (hr : Der (.reg .part L.wk (.op SEOp.read a r) ((liftA T ((spec f).postAt v e)).star F.wk) ε))
    (hs : Der (.reg .part L.wk (r.subst₁ x) ((liftA T ((spec f).postAt v e)).star F.wk) δ)) :
    Der (.eqReg b L (.op f v (.op SEOp.read a r)) (.op f v (r.subst₁ x))
      ((liftA T ((spec f).preAt v e)).star F)) :=
  Proofs.forward v e cell hr hs

/-- Read then read and read then write back use the result of the first read. -/
theorem read_cell (v : Tm sig .pure Γ ValT) :
    ((liftA T ((spec SEOp.read).postAt l v)).star F.wk).Entails
      ((liftA T (pt l.wk (.var .z))).star .top) :=
  Proofs.read_cell v

/-- Writing establishes the forwarded value even if the old contents vary. -/
theorem write_cell (e : Tm sig .pure Γ .unit) :
    ((liftA T ((spec SEOp.write).postAt (.pair l w) e)).star F.wk).Entails
      ((liftA T (pt l.wk w.wk)).star .top) :=
  Proofs.write_cell e

/-- Allocation forwards at the returned location, for arbitrary initial values. -/
theorem alloc_cell (e : Tm sig .pure Γ .unit) :
    ((liftA T ((spec SEOp.alloc).postAt w e)).star F.wk).Entails
      ((liftA T (pt (.var .z) w.wk)).star .top) :=
  Proofs.alloc_cell e

/-- A cell held in the untouched frame can be forwarded across any primitive. -/
theorem frame_cell {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (spec f).G)
    (h : F.Entails ((liftA T (pt l w)).star .top)) :
    ((liftA T ((spec f).postAt v e)).star F.wk).Entails
      ((liftA T (pt l.wk w.wk)).star .top) :=
  Proofs.frame_cell v e h

/-- A read followed by writing the value just read. Neither suffix typing
requires the suffix to end. -/
theorem write_back (v : Tm sig .pure Γ ValT)
    {r : CTm T (ValT :: Γ) k .reg} {ε δ : (eff 𝔸).E (ValT :: Γ)}
    (hr : Der (.reg .part L.wk (.op SEOp.write (.pair l.wk (.var .z)) r.wk)
      ((liftA T ((spec SEOp.read).postAt l v)).star F.wk) ε))
    (hs : Der (.reg .part L.wk r ((liftA T ((spec SEOp.read).postAt l v)).star F.wk) δ)) :
    Der (.eqReg b L (.op SEOp.read l (.op SEOp.write (.pair l.wk (.var .z)) r.wk))
      (.op SEOp.read l r) ((liftA T (pt l v)).star F)) :=
  Proofs.write_back v hr hs

/-- A read with unused result can be deleted even for unknown contents.
Open the existential value and use the heap law at that value. -/
theorem dead_read {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ}
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε)) :
    Der (.eqReg b L (.op SEOp.read l r.wk) r ((liftA T (ptAny l)).star F)) :=
  Proofs.dead_read h

/-- Eliminate a dead store when the continuation ignores the cell for
every content. No local, deterministic or total continuation is required. -/
theorem dead_store {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ} (w : Tm sig .pure Γ ValT)
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε))
    (ig : Der (.eqReg b L r (CTm.havoc (ptAny l) r) ((liftA T (ptAny l)).star F))) :
    Der (.eqReg b L (.op SEOp.write (.pair l w) r.wk) r ((liftA T (ptAny l)).star F)) :=
  Proofs.dead_store w h ig

/-- Eliminate a write before an exit protected by havoc. Instantiating
the suffix with a jump gives the expanded form of the up-to law. -/
theorem dead_before_havoc {r : CTm T Γ k .reg} {ε : (eff 𝔸).E Γ} (w : Tm sig .pure Γ ValT)
    (h : Der (.reg .part L r ((liftA T (ptAny l)).star F) ε)) :
    Der (.eqReg b L (.op SEOp.write (.pair l w) (CTm.havoc (ptAny l) r).wk)
      (CTm.havoc (ptAny l) r) ((liftA T (ptAny l)).star F)) :=
  Proofs.dead_before_havoc w h

end SSA.ContextsComparison.Stores
