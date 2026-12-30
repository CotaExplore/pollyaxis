# Research references for Pollyaxis 0.32.4

[Technical specification 0.32.4](technical-specification.md) · [Research notes](../research/README.md) · [Academic references](../research/sources.md) · [Integrated grammar](source-profile.ebnf)

The section numbers follow the technical specification. The investigation links preserve the subject mapping in Appendix A.1. Follow a number to see the design question, the relevant engine code and its bibliography.

The [standalone command](../cli.mjs) and [execution engine](../src/lib/pollyaxis/runner.ts) implement the language independently of the laboratory. For the design of independent definitions, see [notation](../research/investigation-06.md) and [pure definitions](../research/investigation-07.md). For local inference, compare [argument inference](../research/investigation-37.md) with [expected types](../research/investigation-38.md).

## Section 1

**Scope**

[06](../research/investigation-06.md), [09](../research/investigation-09.md), [42](../research/investigation-42.md), [43](../research/investigation-43.md), [44](../research/investigation-44.md)

## Section 2

**Language model and execution**

[06](../research/investigation-06.md), [07](../research/investigation-07.md), [47](../research/investigation-47.md), [48](../research/investigation-48.md), [49](../research/investigation-49.md), [50](../research/investigation-50.md), [51](../research/investigation-51.md), [52](../research/investigation-52.md)

## Section 3

**Source text and grammar**

[06](../research/investigation-06.md), [14](../research/investigation-14.md), [19](../research/investigation-19.md), [21](../research/investigation-21.md), [28](../research/investigation-28.md), [29](../research/investigation-29.md), [32](../research/investigation-32.md), [34](../research/investigation-34.md), [35](../research/investigation-35.md), [36](../research/investigation-36.md)

## Section 4

**Declarations and scope**

[06](../research/investigation-06.md), [07](../research/investigation-07.md), [14](../research/investigation-14.md), [19](../research/investigation-19.md), [25](../research/investigation-25.md), [26](../research/investigation-26.md), [28](../research/investigation-28.md)

## Section 5

**Values and dimensions**

[07](../research/investigation-07.md), [09](../research/investigation-09.md), [11](../research/investigation-11.md), [16](../research/investigation-16.md), [36](../research/investigation-36.md)

## Section 6

**Identity and correspondence**

[11](../research/investigation-11.md), [13](../research/investigation-13.md), [14](../research/investigation-14.md), [16](../research/investigation-16.md), [18](../research/investigation-18.md), [25](../research/investigation-25.md)

## Section 7

**Functions and requirements**

[06](../research/investigation-06.md), [07](../research/investigation-07.md), [16](../research/investigation-16.md), [22](../research/investigation-22.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md)

## Section 8

**Operators**

[18](../research/investigation-18.md), [19](../research/investigation-19.md), [21](../research/investigation-21.md), [22](../research/investigation-22.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md), [37](../research/investigation-37.md)

## Section 9

**Predicates and evidence**

[25](../research/investigation-25.md), [26](../research/investigation-26.md), [28](../research/investigation-28.md), [29](../research/investigation-29.md), [33](../research/investigation-33.md)

## Section 10

**Quantification**

[29](../research/investigation-29.md), [30](../research/investigation-30.md), [32](../research/investigation-32.md), [33](../research/investigation-33.md)

## Section 11

**Expression composition**

[19](../research/investigation-19.md), [32](../research/investigation-32.md), [34](../research/investigation-34.md), [35](../research/investigation-35.md)

## Section 12

**Generic kinds**

[35](../research/investigation-35.md), [36](../research/investigation-36.md), [37](../research/investigation-37.md)

## Section 13

**Local inference**

[25](../research/investigation-25.md), [36](../research/investigation-36.md), [37](../research/investigation-37.md), [38](../research/investigation-38.md), [39](../research/investigation-39.md)

## Section 14

**Static semantics and diagnostics**

[07](../research/investigation-07.md), [13](../research/investigation-13.md), [19](../research/investigation-19.md), [21](../research/investigation-21.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md), [33](../research/investigation-33.md), [35](../research/investigation-35.md), [36](../research/investigation-36.md), [37](../research/investigation-37.md), [40](../research/investigation-40.md)

## Section 15

**Evaluation and execution**

[06](../research/investigation-06.md), [07](../research/investigation-07.md), [16](../research/investigation-16.md), [21](../research/investigation-21.md), [23](../research/investigation-23.md), [25](../research/investigation-25.md), [28](../research/investigation-28.md), [42](../research/investigation-42.md), [43](../research/investigation-43.md), [44](../research/investigation-44.md), [45](../research/investigation-45.md), [46](../research/investigation-46.md), [47](../research/investigation-47.md), [48](../research/investigation-48.md), [49](../research/investigation-49.md), [50](../research/investigation-50.md), [51](../research/investigation-51.md), [52](../research/investigation-52.md)

## Section 16

**Conformance**

Use the corresponding rules in sections 4–15 and the [conformance sources](../research/sources.md#language-specifications-and-conformance).

## Additional references

- [P-REL · Relationship identity](../research/relationships.md#p-rel)
- [P-RS · Relational semantics](../research/relationships.md#p-rs)
- [P-R1R2 · Competing definitions](../research/relationships.md#p-r1r2)
- [Structural interpretation](../research/relationships.md#interpreting-a-change)
- [IV-R · Implementation argument](../research/implementation.md#iv-r)
- [IV-T · Verification subjects](../research/implementation.md#iv-t)
- [Functions and recursion](../research/sources.md#functions-and-recursion)
- [Language design and execution](../research/sources.md#language-design-and-execution)
