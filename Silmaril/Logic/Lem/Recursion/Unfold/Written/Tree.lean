module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Defs

/-! # Original recursive references, constructor application and successor scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Elaboration Reconstruction.Expression Library.Lists
variable {w : World} {s : Scope} {b : Source.Binding} (h : Header w s b)

abbrev Expr := Tree w.lookup s.visible h.ps (Split h)
variable {ls : List String} {Γ : Ctx 2 ls.length} {u v : Surface.ExprNode} {t : Ty 2}

def relabel (eq : u = v) (z : Expr h ls Γ v t) : Expr h ls Γ u t := eq.symm ▸ z

theorem refers {x e} (ref : Unfoldr.refers x e) : ∃ p, e.val = .ident p ∧ components p = [x] := by
  unfold Unfoldr.refers at ref
  split at ref <;> first | exact ⟨_, rfl, beq_iff_eq.mp ref⟩ | contradiction

noncomputable section

def localRef (i : Fin ls.length) (x : String) (e : Surface.Expr)
    (ref : Unfoldr.refers x e) (pos : ls.finIdxOf? x = some i) : Expr h ls Γ e.val (Γ i) :=
  let path := (refers ref).choose_spec
  relabel h path.1 (.var (List.map_eq_nil_iff.mp (List.cons.inj path.2).2) ((List.cons.inj path.2).1.symm ▸ pos))

def test : Expr h names paramsCtx h.src.tested.val output :=
  relabel h h.src.app (.app
    (localRef h (ls := names) (Γ := paramsCtx) (1 : Fin 3) "f" _ h.src.names.1 (by decide))
    (localRef h (ls := names) (Γ := paramsCtx) (0 : Fin 3) "x" _ h.src.names.2.1 (by decide)))

def recursiveCall : Expr h bound hitCtx h.src.call.val items :=
  relabel h h.src.recur (.app
    (relabel h h.src.apply (.app
      (localRef h (ls := bound) (Γ := hitCtx) (4 : Fin 5) "unfoldr" _ h.src.names.2.2.2.1 (by decide))
      (localRef h (ls := bound) (Γ := hitCtx) (3 : Fin 5) "f" _ h.src.names.2.2.2.2.1 (by decide))))
    (localRef h (ls := bound) (Γ := hitCtx) (0 : Fin 5) "x'" _ h.src.names.2.2.2.2.2 (by decide)))

def consRef : Ref w.frag 2 := ⟨Spine.Cons.scheme, h.sym, fun _ => .param 1⟩

def consTree : Expr h bound hitCtx (.ident ⟨⟨h.src.y.span, "::"⟩, []⟩) (consRef h).type :=
  Tree.global (ps := h.ps) (p := ⟨⟨h.src.y.span, "::"⟩, []⟩) (ls := bound) (Γ := hitCtx) (consRef h) (show bound.finIdxOf? "::" = none by decide) (.value h.visible) h.found

def hit : Expr h bound hitCtx h.src.yes.val items :=
  relabel h h.src.emit (.cons (.app (.app
    (consTree h)
    (localRef h (ls := bound) (Γ := hitCtx) (1 : Fin 5) "y" _ h.src.names.2.2.1 (by decide))) (recursiveCall h)))

def miss : Expr h names paramsCtx h.src.no.val items :=
  relabel h h.src.stop .nil

def context : Reconstruction.Whole.Context := ⟨h.ps, names, paramsCtx, items, Split h⟩

def tree : (context h).Tree w s.visible b.body.val :=
  .form (.rows (h := h)) (Fin.cases (test h) (Fin.cases (hit h) fun _ => miss h))

end
end Silmaril.Logic.Lem.Recursion.Unfold.Written
