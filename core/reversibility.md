open:Reversibility
# `Reversibility`

We say a type is *reversible* if for every element of that type in the
future, there exists an element in the present, that is equal to the
original element in the future.  Roughly speaking, elements belonging
to reversible types can move backward in time.

    reversible : type:reversible
               = def:reversible

    reversible_respects_subpollent : type:reversible_respects_subpollent

A semantic result establishes that all kinds are reversible.  The
squash in the definition of reversibility is essential to this result:
The upstream element is a candidate; therefore, although it can be
computed constructively in the semantics, it cannot be computed
syntactically.

    kind_reversible : type:kind_reversible

A corollary:

    univ_reversible : type:univ_reversible

    unit_reversible : type:unit_reversible

    nat_reversible : type:nat_reversible

    bool_reversible : type:bool_reversible

A much-less-interesting semantic result establishes that native types
are reversible.  This is because native types don't care about the
clock.

    integer_reversible : type:integer_reversible

    symbol_reversible : type:symbol_reversible

    prod_reversible : type:prod_reversible

    exists_reversible : type:exists_reversible

    set_reversible : type:set_reversible

    squash_reversible : type:squash_reversible

    sum_reversible : type:sum_reversible

    future_reversible : type:future_reversible

    forall_squash_reversible : type:forall_squash_reversible

    arrow_squash_reversible : type:arrow_squash_reversible

When a type is reversible, universal quantification over that type in
the future can sometimes (depending on the quantifier) be moved to the
present:

    future_intersect_commute_reverse : type:future_intersect_commute_reverse

    future_parametric_commute_reverse : type:future_parametric_commute_reverse

    future_forall_commute_reverse_sqstable : type:future_forall_commute_reverse_sqstable

The limitation on `forall` is due to the squash in the definition of
reversibility.  The upstream term exists, but it is not available to
be passed into the function.  If the result is squash stable, the
upstream term is not needed.

