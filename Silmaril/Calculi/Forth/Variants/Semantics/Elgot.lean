module

public import Silmaril.Calculi.Forth.Variants.Maps.Thms
public import Silmaril.Calculi.Forth.Variants.Indexed.Thms
public import Silmaril.Calculi.Forth.Denotation.Relational.Thms
public import Silmaril.Semantics.Elgot.Transfer.Thms

/-! # Unbounded semantics under interpreter and storage changes -/

public section

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory Elgot Transport
open scoped Elgot.Nondet

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

namespace Dialect

variable {D E : Dialect m} (f : D ⟶ E)

/-- Apply Elgot transfer to the one-step square, mapping both exits and
recursive states. No least-fixed-point or injectivity hypothesis. -/
theorem denote_map (c : D.Config) :
    Denotation.denote E.rules E.handler (config f.map f.world c) =
      reply f.map.atom f.world <$> Denotation.denote D.rules D.handler c := by
  rw [map_eq_pure_bind]
  exact iter_transfer _ _ _ (Sum.inl ∘ reply f.map.atom f.world)
    (fun x => (stepM_map f x).trans (map_eq_pure_bind _ _)) c

theorem code_map (ws : List D.sig.Word) (st : Effects.Store D.sig.Atom D.World) :
    Denotation.code E.rules E.handler (Alphabet.mapCode f.map ws) (store f.map.atom f.world st) =
      reply f.map.atom f.world <$> Denotation.code D.rules D.handler ws st :=
  denote_map f (.start ws st.stack st.world)

/-- Compare open trees *after* folding the two event languages. -/
theorem fold_tree_map (c : D.Config) :
    ITree.Interpret.fold (Denotation.eventHandler E.handler)
        (Denotation.tree E.rules (config f.map f.world c)) =
      reply f.map.atom f.world <$>
        ITree.Interpret.fold (Denotation.eventHandler D.handler) (Denotation.tree D.rules c) := by
  rw [Denotation.fold_tree, Denotation.fold_tree, denote_map]

end Dialect

namespace Indexed

variable {A N P W : Type} (dict : Table A N P) (rules : Effects.Rules A N P)
  (hd : ∀ n, (dict n).map Array.toList = rules.dict n)

include hd in
/-- Iteration of the indexed interpreter gives the shared denotation. -/
theorem iter_view (h : Effects.HandlerM m A P W) (c : Config A N P W) :
    iter (stepM dict rules.test h) c = Denotation.denote rules h c.view :=
  (iter_uniform _ _ Config.view (fun x =>
    (stepM_view dict rules h hd x).symm.trans (map_eq_pure_bind _ _)) c).symm

include hd in
/-- Storage alone does not change requests or reply types. The open
weak trees therefore agree here without any handler or specification. -/
theorem tree_view (c : Config A N P W) :
    iter (stepM dict rules.test Denotation.request) c = Denotation.tree rules c.view :=
  iter_view dict rules hd Denotation.request c

include hd in
theorem mayDiverge_iff (rel : Effects.PrimSpec A P W) (c : Config A N P W) :
    Denotation.MayDiverge rel (iter (stepM dict rules.test Denotation.request) c) ↔
      Effects.Diverges rules rel c.view := by
  rw [tree_view dict rules hd, Denotation.mayDiverge_iff]

include hd in
theorem mayBlock_iff (rel : Effects.PrimSpec A P W) (c : Config A N P W) :
    Denotation.MayBlock rel (iter (stepM dict rules.test Denotation.request) c) ↔
      ∃ n d, Effects.Runs rules rel n c.view (.inr d) ∧ Effects.Stuck rules rel d := by
  rw [tree_view dict rules hd, Denotation.mayBlock_iff]

include hd in
/-- For arbitrary relational primitives, membership means a finite
operational execution, with faults and final stores retained. -/
theorem mem_iter (rel : Effects.PrimSpec A P W) (c : Config A N P W) (o : Effects.Reply A W) :
    o ∈ₘ iter (stepM dict rules.test (Denotation.relational rel)) c ↔
      Effects.Exec rules rel c.view o := by
  rw [iter_view dict rules hd, Denotation.mem_denote]

theorem compile_iter (p : Program A P) (test : A → Bool) (h : Effects.HandlerM m A P W)
    (st : Effects.Store A W) :
    iter (stepM (compile p).dict test h) ((compile p).start st) =
      Denotation.code ⟨p.dict, test⟩ h p.main st :=
  iter_view _ ⟨p.dict, test⟩ (compile_dict p) h _

end Indexed
end Silmaril.Calculi.Forth.Variants
