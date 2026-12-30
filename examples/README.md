# Working through the handbook from source

You can reuse the [original examples under MIT-0](../LICENSE.md#mit-no-attribution), including their inputs and demonstration drivers.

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

## Which number comes first?

In the examples directory, run these queries in turn.

```sh
node query.mjs both-tests.json
node query.mjs ordered.json
node query.mjs equal.json
```

The first query asks for two numbers with sum 5 and product 6. Both (2, 3) and (3, 2) work. [The second programme](ordered.plyx) adds one condition to the relation.

```plyx
condition ascending: match (Integer::compare(x, y)) {
  case Core::Ordering::Less() -> true;
  case Core::Ordering::Equal() -> false;
  case Core::Ordering::Greater() -> false;
};
```

Only (2, 3) remains. The condition tests the values already assigned to x and y. It never swaps them. The last query changes the sum and product to 4. The only possible pair is (2, 2), which fails the strict comparison. The helper prints `complete` with no rows because it has checked the whole requested range.

## Two accessible rooms

Run `node ../cli.mjs run --args rooms-conflict.json rooms.plyx`. The first workshop is in Green and only Blue has step-free access. Now run the same command with [rooms-two.plyx](rooms-two.plyx). Green has gained a step-free entrance, so the same allocation works. Try booking both workshops into Green. The double-booking check still comes first.

## From a possible answer to an actual change

Return to the repository root with `cd ..`. Run `node examples/collective/seats.ts`. The [driver](collective/seats.ts) supplies the original tickets, the seating rule and the proposed changes. The [Pollyaxis operations](collective/cover.plyx) assess and commit them in memory.

| Proposal | Decision | Seats after the decision |
| --- | --- | --- |
| First ticket moves to B | Refused | A, B |
| Second ticket moves to A | Refused | A, B |
| Both exchange seats | Committed once | B, A |

Compare this with `exchange.plyx`, which checks only the proposed seats. The driver also checks that the original tickets remain in place until the whole exchange succeeds.

In the rota example, changing just one night would leave an engineer covering two nights. The test supplies an initial rota and checks the proposal against the availability of the engineers. [The Pollyaxis operation](collective/cover.plyx) combines the contributions and asks for assessment and commitment.

```sh
node examples/collective/rota-demo.ts
node examples/collective/places.ts
node examples/collective/light-demo.ts
node examples/collective/models.ts
node examples/collective/night.ts
```

Each demonstration runs in memory with its own example conditions. In the night exercise, compare the same two-hour allocation for each mode under minimum calibration requirements of two and three hours. The first change succeeds. The second leaves the existing plan in place.

[Further reading](reading.md)
