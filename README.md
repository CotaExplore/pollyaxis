# Pollyaxis

Pollyaxis is an open-source, general-purpose language for nonlinear programming. You describe how the parts of a programme depend on one another. The engine uses those relationships to work out which calculations can proceed and which have to wait.

## Which line has to come first?

Save this programme as `twice.plyx`.

```text
import Core
import Integer

let answer = twice(seed)
fn twice(x: Core::Integer) -> Core::Integer = Integer::add(x, x)
let seed = 21

fn result() -> Core::Integer = answer
entry result
```

With Pollyaxis installed, run `pollyaxis run twice.plyx`. The result is `42`. Although the answer appears first in the file, it depends on the value of `seed`. Move the seed declaration above the answer and run it again. You still get 42. Change the seed to 22 and you get 44.

## When neither change can come first

Suppose two people exchange seats at a sold-out concert. Updating either ticket on its own would give two people the same seat. Pollyaxis lets a programme present both assignments as one proposal. The engine can assess the whole exchange against the seating rule before either ticket changes.

The programmer specifies what belongs together and which rules apply. When a problem really does require a sequence, the programme can express that order too.

## Project status

The example uses Pollyaxis 0.32.4. This introduction accompanies development of the public source distribution. No installer is included here.

[Website source](https://github.com/CotaExplore/pollyaxis_website)
