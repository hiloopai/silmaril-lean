module

public import Silmaril.Machine.SQLite.Spec.Vfs.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N N' N'' : Type} {α : Type}

/-! ## Op transport -/

theorem Op.mapName_id (op : Op N) : op.mapName id = op := by
  cases op <;> rfl

theorem Op.mapName_comp (g : N' → N'') (f : N → N') (op : Op N) :
    op.mapName (g ∘ f) = (op.mapName f).mapName g := by
  cases op <;> rfl

theorem Op.vfsName_mapName (f : N → N') (op : Op N) :
    (op.mapName f).vfsName = f op.vfsName := by
  cases op <;> rfl

theorem Op.path_mapName (f : N → N') (op : Op N) :
    (op.mapName f).path = op.path := by
  cases op <;> rfl

/-! ## Free transport

Term-mode proofs matching each `Op` constructor so that response types reduce
and no cast is needed. -/

theorem Free.mapName_id : (p : Free N α) → p.mapName id = p
  | .pure _ => rfl
  | .op (.read n pa off cnt) k =>
    congrArg (Free.op (.read n pa off cnt)) (funext fun r => mapName_id (k r))
  | .op (.write n pa off d) k =>
    congrArg (Free.op (.write n pa off d)) (funext fun r => mapName_id (k r))
  | .op (.fileSize n pa) k =>
    congrArg (Free.op (.fileSize n pa)) (funext fun r => mapName_id (k r))

theorem Free.mapName_comp (g : N' → N'') (f : N → N') :
    (p : Free N α) → p.mapName (g ∘ f) = (p.mapName f).mapName g
  | .pure _ => rfl
  | .op (.read n pa off cnt) k =>
    congrArg (Free.op (.read (g (f n)) pa off cnt))
      (funext fun r => mapName_comp g f (k r))
  | .op (.write n pa off d) k =>
    congrArg (Free.op (.write (g (f n)) pa off d))
      (funext fun r => mapName_comp g f (k r))
  | .op (.fileSize n pa) k =>
    congrArg (Free.op (.fileSize (g (f n)) pa))
      (funext fun r => mapName_comp g f (k r))

/-! ## Fold transport: folding a mapped tree = folding with a mapped handler -/

theorem Free.fold_mapName {m : Type → Type} [Monad m]
    (f : N → N') (handler : (o : Op N') → m o.Resp) :
    (p : Free N α) → (p.mapName f).fold handler = p.fold (liftHandler f handler)
  | .pure _ => rfl
  | .op (.read n pa off cnt) k =>
    congrArg (Bind.bind (handler (.read (f n) pa off cnt)))
      (funext fun r => fold_mapName f handler (k r))
  | .op (.write n pa off d) k =>
    congrArg (Bind.bind (handler (.write (f n) pa off d)))
      (funext fun r => fold_mapName f handler (k r))
  | .op (.fileSize n pa) k =>
    congrArg (Bind.bind (handler (.fileSize (f n) pa)))
      (funext fun r => fold_mapName f handler (k r))

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
