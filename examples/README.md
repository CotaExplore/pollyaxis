# Working through the handbook from source

Use Node.js 24.24.0. Start in the repository root and run `cd examples`. The source checkout includes a copy of the handbook’s finite query helper adapted to load the engine from this repository.

| What you want to try | Command |
| --- | --- |
| Run the first calculation | `node ../cli.mjs run twice.plyx` |
| Check a proposed exchange | `node ../cli.mjs check exchange.plyx` |
| Diagnose a double booking | `node ../cli.mjs check partial.plyx` |
| Supply typed arguments | `node ../cli.mjs run --args rota.json rota.plyx` |
| Find pairs with sum 5 and product 6 | `node query.mjs both-tests.json` |
| Plan six hours of observations | `node query.mjs night.json` |

The double booking deliberately fails. The two numbers in a query domain are inclusive lower and upper bounds. Each range can contain 1 to 31 consecutive integers. The helper loads the named source and [query.plyx](query.plyx), supplies the bindings and asks Pollyaxis to find complete observations. A complete answer with no rows means that no assignment in those domains satisfies the request. In the handbook, replace `sh query.sh` or `.\query.cmd` with `node query.mjs` for this checkout.

## From a possible answer to an actual change

Return to the repository root with `cd ..`. In the rota example, changing just one night would leave an engineer covering two nights. The test supplies an initial rota and checks the proposal against the availability of the engineers. [The Pollyaxis operation](collective/cover.plyx) combines the contributions and asks for assessment and commitment.

```sh
node examples/collective/rota-demo.ts
node examples/collective/places.ts
node examples/collective/light-demo.ts
node examples/collective/models.ts
node examples/collective/night.ts
```

Each demonstration runs in memory with its own example conditions. In the night exercise, compare the same two-hour allocation for each mode under minimum calibration requirements of two and three hours. The first change succeeds. The second leaves the existing plan in place.

[Further reading](reading.md)
