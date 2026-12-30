# Atomic commitment

[Pollyaxis research](README.md) · Investigation 50

Moving from four and six places to seven and three preserves ten. Neither isolated edit does. An unsuccessful proposal must leave the original allocation in force.

[Related engine code](../src/lib/pollyaxis/execution.ts) · [Worked example](../examples/collective/places.ts)

Specification sections listing this investigation in Appendix A.1 — [2](../specification/README.md#section-2), [15](../specification/README.md#section-15).

## Sources cited for this investigation

- Lamport, L. (1994), “The Temporal Logic of Actions”, *ACM Transactions on Programming Languages and Systems* 16(3), 872–923. https://doi.org/10.1145/177492.177726
- SQLite, *Transaction*. https://www.sqlite.org/lang_transaction.html
- PostgreSQL, *Transactions*. https://www.postgresql.org/docs/current/tutorial-transactions.html
- Herlihy, M. P. and Wing, J. M. (1990), “Linearizability: A Correctness Condition for Concurrent Objects”, *ACM Transactions on Programming Languages and Systems* 12(3), 463–492. https://doi.org/10.1145/78969.78972
