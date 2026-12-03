# `Reversibility`

We say a type is *reversible* if for every element of that type in the
future, there exists an element in the present, that is equal to the
original element in the future.  Roughly speaking, elements belonging
to reversible types can move backward in time.

    reversible : intersect (i : level) . U i -> U i
               = fn a . forall (x : future a) . { exists (y : a) . x = next y : future a }

    reversible_respects_subpollent : forall (i : level) (a b : U i) .
                                        Function.subpollent b a -> reversible a -> reversible b

A semantic result establishes that all kinds are reversible.  The
squash in the definition of reversibility is essential to this result:
The upstream element is a candidate; therefore, although it can be
computed constructively in the semantics, it cannot be computed
syntactically.

    kind_reversible : forall (i : level) (k : Kind i) . reversible k

A corollary:

    univ_reversible : forall (i : level) . reversible (U i)

    unit_reversible : reversible unit

    nat_reversible : reversible nat

    bool_reversible : reversible bool

A much-less-interesting semantic result establishes that native types
are reversible.  This is because native types don't care about the
clock.

    integer_reversible : reversible integer

    symbol_reversible : reversible Symbol.symbol

    prod_reversible : forall (i : level) (a b : U i) .
                         reversible a -> reversible b -> reversible (a & b)

    exists_reversible : forall (i : level) (a : U i) (b : a -> U i) .
                           reversible a
                           -> (forall (x : a) . reversible (b x))
                           -> reversible (exists (x : a) . b x)

    set_reversible : forall (i : level) (a : U i) (b : a -> U i) .
                        reversible a
                        -> (forall (x : a) . reversible (b x))
                        -> reversible { x : a | b x }

    squash_reversible : forall (i : level) (a : U i) . reversible a -> reversible { a }

    sum_reversible : forall (i : level) (a b : U i) .
                        reversible a -> reversible b -> reversible (a % b)

    future_reversible : forall (i : level) .
                           forallfut (a : U i) . future (reversible a) -> reversible (future a)

    forall_squash_reversible : forall (i : level) (a : U i) (b : a -> U i) .
                                  (forall (x : a) . reversible (b x))
                                  -> reversible (forall (x : a) . { b x })

    arrow_squash_reversible : forall (i : level) (a b : U i) .
                                 reversible b -> reversible (a -> { b })

When a type is reversible, universal quantification over that type in
the future can sometimes (depending on the quantifier) be moved to the
present:

    future_intersect_commute_reverse : forall (i : level) (a : U i) (b : a -> U i) .
                                          reversible a
                                          -> (intersect (x : a) . future (b x))
                                          -> future (intersect (x : a) . b x)

    future_parametric_commute_reverse : forall (i : level) (a : U i) (b : a -> U i) .
                                           reversible a
                                           -> (parametric (x : a) . future (b x))
                                           -> future (parametric (x : a) . b x)

    future_forall_commute_reverse_sqstable : forall (i : level) (a : U i) (b : a -> U i) .
                                                reversible a
                                                -> (forall (x : a) . Sqstable.sqstable (b x))
                                                -> (forall (x : a) . future (b x))
                                                -> future (forall (x : a) . b x)

The limitation on `forall` is due to the squash in the definition of
reversibility.  The upstream term exists, but it is not available to
be passed into the function.  If the result is squash stable, the
upstream term is not needed.

