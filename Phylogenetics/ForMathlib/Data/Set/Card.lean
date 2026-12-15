module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Card

/-!
# The number of elements with a property

## Main results

* `Set.ncard_setOf_eq_card_filter`: on a finite type, `{a | p a}.ncard` is the number of elements of
  `univ.filter p`.

## Sources

From lean4-phylo-tree-of-blobs (`TreeOfBlobs/Defs.lean`, `Phylogenetics.ncard_setOf_eq_card_filter`)
and lean4-banos2019 (`Banos2019/Basic/Data/Set/Card.lean`, on `Fin n`),
<https://github.com/formal-phylogenetics>.
-/

@[expose] public section

namespace Set

/-- The number of elements with a property, as a `Set.ncard` or as the number of elements of a
filter. -/
theorem ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {a | p a}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

end Set
