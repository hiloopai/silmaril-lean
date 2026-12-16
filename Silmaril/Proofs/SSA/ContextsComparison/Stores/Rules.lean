module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.ContextsComparison.UpTo.Thms

/-! # Derived heap equations in Neel Krishnaswami’s concurrent §4.11 -/

public section

namespace SSA.ContextsComparison.Stores.Proofs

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
      ((liftA T ((spec f).preAt v e)).star F)) := by
  exact .congOp v e (CDer.law' (.ax (Std.ax.read a x r cell)) hr hs)

private theorem on_part {A : sig.Ty} {a : Tm sig .pure (A :: Γ) LocT}
    {x : Tm sig .pure (A :: Γ) ValT} {Q : Assn (model 𝔸) (A :: Γ)}
    (h : Q.Entails (pt a x)) :
    ((liftA T Q).star F.wk).Entails ((liftA T (pt a x)).star .top) := by
  intro γ _ ⟨p, u, hp, hu, j⟩
  exact ⟨p, u, ⟨h γ hp.1, hp.2⟩, trivial, j⟩

/-- Read then read and read then write back use the result of the first read. -/
theorem read_cell (v : Tm sig .pure Γ ValT) :
    ((liftA T ((spec SEOp.read).postAt l v)).star F.wk).Entails
      ((liftA T (pt l.wk (.var .z))).star .top) := by
  apply on_part
  intro γ h hh
  obtain ⟨eq, rfl⟩ := hh
  rcases γ with ⟨γ, x⟩
  rw [mem_pt, Model.val_wk', Std.val_var_z]
  exact congrArg (Heap.single _) eq.symm

/-- Writing establishes the forwarded value even if the old contents vary. -/
theorem write_cell (e : Tm sig .pure Γ .unit) :
    ((liftA T ((spec SEOp.write).postAt (.pair l w) e)).star F.wk).Entails
      ((liftA T (pt l.wk w.wk)).star .top) := by
  apply on_part
  rw [write_postAt]
  intro ⟨γ, x⟩ h hh
  rw [mem_pt, Model.val_wk', Model.val_wk']
  exact hh

/-- Allocation forwards at the returned location, for arbitrary initial values. -/
theorem alloc_cell (e : Tm sig .pure Γ .unit) :
    ((liftA T ((spec SEOp.alloc).postAt w e)).star F.wk).Entails
      ((liftA T (pt (.var .z) w.wk)).star .top) := by
  apply on_part
  intro ⟨γ, x⟩ h hh
  rw [mem_pt, Model.val_wk', Std.val_var_z]
  exact hh

/-- A cell held in the untouched frame can be forwarded across any primitive. -/
theorem frame_cell {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (spec f).G)
    (h : F.Entails ((liftA T (pt l w)).star .top)) :
    ((liftA T ((spec f).postAt v e)).star F.wk).Entails
      ((liftA T (pt l.wk w.wk)).star .top) := by
  intro ⟨γ, x⟩ _ ⟨a, u, _, hu, j⟩
  obtain ⟨p, u', hp, _, j'⟩ := h γ hu
  obtain ⟨g, _, jg⟩ := join_assoc j' (join_comm j)
  refine ⟨p, g, ⟨?_, hp.2⟩, trivial, jg⟩
  rw [mem_pt, Model.val_wk', Model.val_wk']
  exact hp.1

/-- A read followed by writing the value just read. Neither suffix typing
requires the suffix to end. -/
theorem write_back (v : Tm sig .pure Γ ValT)
    {r : CTm T (ValT :: Γ) k .reg} {ε δ : (eff 𝔸).E (ValT :: Γ)}
    (hr : Der (.reg .part L.wk (.op SEOp.write (.pair l.wk (.var .z)) r.wk)
      ((liftA T ((spec SEOp.read).postAt l v)).star F.wk) ε))
    (hs : Der (.reg .part L.wk r ((liftA T ((spec SEOp.read).postAt l v)).star F.wk) δ)) :
    Der (.eqReg b L (.op SEOp.read l (.op SEOp.write (.pair l.wk (.var .z)) r.wk))
      (.op SEOp.read l r) ((liftA T (pt l v)).star F)) := by
  have e : Der (.eqReg b L.wk (.op SEOp.write (.pair l.wk (.var .z)) r.wk) r
      ((liftA T ((spec SEOp.read).postAt l v)).star F.wk)) :=
    CDer.law' (.ax (Std.ax.writeSame _ _ r (read_cell v))) hr hs
  simpa only [read_preAt] using CDer.congOp (L := L) (Sg := specs 𝔸) (f := SEOp.read) (F := F) l v e

end SSA.ContextsComparison.Stores.Proofs
