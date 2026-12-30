# Relationships and identity

[Research index](README.md) · [Relational literature](sources.md#relational-semantics)

## P-REL

A relationship can have its own identity, terms and dimensional structure. In a timetable, a service can keep its identity when its departure time changes. Matching its old and new times alone would be insufficient to establish that it is the same service. See sections 2.4, 5.4 and 6.4 and the [engine’s participation rules](../src/lib/pollyaxis/participation.ts).

## P-RS

A description states what must hold. A query asks what can be established under supplied conditions. A change asks whether one configuration can be replaced by another. The detector’s [three matching images](../examples/scan-results.md) illustrate why satisfying a relation does not by itself identify a unique answer. Compare [the relation runtime](../src/lib/pollyaxis/relation-runtime.ts) with [the change operation](../examples/collective/cover.plyx).

## P-R1R2

The comparison of description algebras and declaration mechanisms considered when contributions can be regrouped or exchanged. Associativity allows regrouping. Commutation requires a separate justification. The proposals called R1-B and R2a-C remain informative. The adopted requirements address identity, participation, preservation and permitted variation. See [composition](investigation-44.md), [contextual equivalence](investigation-45.md) and [the whole-change contract](../src/lib/pollyaxis/whole-change-contract.ts).

## Interpreting a change

A change in representation must preserve the distinctions the application can observe. Compare the [representation map](../src/lib/pollyaxis/representation-correspondence.ts) with the [transition comparison](../src/lib/pollyaxis/transition-correspondence.ts). A mapping between two snapshots alone cannot establish that they allow the same transitions.
