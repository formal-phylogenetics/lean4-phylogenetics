module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Basic

/-!
# Relations along which a function increases

A function that increases along a relation increases along its paths, so the relation has no
cycle.

## Main results

* `Relation.TransGen.lt_of_forall_lt`: a function that increases along a relation increases along
  its transitive closure.
* `Relation.not_transGen_self_of_forall_lt`: a relation along which a function increases is
  acyclic.

## Sources

From lean4-gusfield2007 (`Gusfield2007/Basic/Logic/Relation.lean`),
<https://github.com/formal-phylogenetics>.
-/

@[expose] public section

namespace Relation

variable {α β : Type*} [Preorder β] {r : α → α → Prop}

/-- A function that increases along a relation increases along its paths. -/
theorem TransGen.lt_of_forall_lt (f : α → β) (h : ∀ a b, r a b → f a < f b) {a b : α}
    (hab : TransGen r a b) : f a < f b := by
  induction hab with
  | single hb => exact h _ _ hb
  | tail _ hb ih => exact ih.trans (h _ _ hb)

/-- A relation along which a function increases is acyclic. -/
theorem not_transGen_self_of_forall_lt (f : α → β) (h : ∀ a b, r a b → f a < f b) (x : α) :
    ¬ TransGen r x x :=
  fun hx => lt_irrefl _ (TransGen.lt_of_forall_lt f h hx)

end Relation
