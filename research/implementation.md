# From the language rules to the engine

[Research index](README.md) · [Run the checks](../README.md#check-the-implementation)

## IV-R

The implementation argument follows a programme from decoding through name resolution and type checking to execution. A callable can depend on conditions supplied by its caller. Evaluating a branch that the result never requires would change those conditions. The [demand calculation](../src/lib/pollyaxis/observation-demand.ts) and [function contracts](../src/lib/pollyaxis/contracts.ts) describe this boundary. Recursive components also require an applicable [interpretation](../src/lib/pollyaxis/source-recursion.ts). The operator selected at a call must retain its identity across those steps.

## IV-T

The following links locate the implementation associated with each verification subject. A link to code identifies where to inspect a rule. The checks exercise particular cases.

| Subject | Implementation |
| --- | --- |
| Source encoding and names | [Source](../src/lib/pollyaxis/source.ts) and [lexer](../src/lib/pollyaxis/lexer.ts) |
| Grammar, grouping and binding | [Grammar](../specification/source-profile.ebnf), [grouping](../src/lib/pollyaxis/grouping.ts) and [bindings](../src/lib/pollyaxis/bindings.ts) |
| Modules and entry interfaces | [Interfaces](../src/lib/pollyaxis/execution-interfaces.ts) |
| Dimensional construction | [Dimensions](../src/lib/pollyaxis/dimensions.ts) |
| Correspondence and collective execution | [Correspondence](../src/lib/pollyaxis/correspondence.ts) and [execution](../src/lib/pollyaxis/source-execution.ts) |
| Source demand | [Observation demand](../src/lib/pollyaxis/observation-demand.ts) |
| Recursive interpretation | [Certificates](../src/lib/pollyaxis/recursion-certificates.ts) |
| Operators, proof and recursion | [Operators](../src/lib/pollyaxis/source-operators.ts) and [proof kernel](../src/lib/pollyaxis/proof-kernel.ts) |

Run `node tools/verify.mjs` from the checkout. For a changed input, run `node examples/collective/night.ts`. When the minimum calibration rises from two hours to three, the same proposed allocation is refused. This local test exercises the model. A real resource provider must separately establish its permissions, effect boundaries and recovery behaviour.
