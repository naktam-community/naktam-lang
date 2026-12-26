# Your first Naktam program

**Coming from Nix?** Start with the [Nix-to-Naktam walkthrough](from-nix-to-naktam.md) to
translate a derivation, check a multi-output package and see which consumers
change when you override zlib. No prior Naktam experience is needed.

Start with a calculation, write a greeting function, then use that function
in a build. You'll see which parts Naktam can evaluate immediately and
which parts have to wait for a file. You don't need to know Nix or have a
Nix store to follow along.

Follow the [setup instructions](../README.md#get-started) first. Once
`naktam --help` works, create an empty directory and stay in it for the
whole tutorial:

```sh
mkdir first-naktam
cd first-naktam
```

Use a text editor to create `main.nk`. **Replace the file** at each step
unless the instructions name another file. Run the shell commands in your
terminal, not in the `.nk` file.

## 1. Evaluate an expression

```haskell
main = 2 + 3 * 4
```

`main` names the expression you want to evaluate. Try these commands:

```sh
naktam check main.nk
naktam types main.nk
naktam eval main.nk
```

- `check` verifies the program. No output means it passed.
- `types` prints `main : Nat`. Naktam inferred that the result is a natural
  number (a whole number starting at zero).
- `eval` prints `14`. Multiplication happens before addition.

Try `main = (2 + 3) * 4` instead. Run `naktam eval main.nk` again to see what changed.

## 2. Read a type error

A line with `:` says what type a definition should have. The line with `=`
gives its value. Try making them disagree:

```haskell
main : Nat
main = "Hello"
```

Run `naktam check main.nk`. Look for `Type mismatch: expected Nat, found Text`.
The quotation marks make `"Hello"` text, not a number. Change `Nat` to `Text`
and run `naktam eval main.nk`. It prints `"Hello"`, including the quotes:
you're looking at a value, not running a program that writes to the terminal.

## 3. Write a function

```haskell
greet : Text -> Text
greet = name => "Hello, ${name}!"

main = greet "Ada"
```

Run `naktam eval main.nk`. You should see `"Hello, Ada!"`.

- `Text -> Text` means the function takes text and returns text.
- `name => ...` names the argument and gives the expression for the result.
- `${name}` inserts the argument into the surrounding text.
- `greet "Ada"` calls the function. A space separates it from its argument.

## 4. Name values and choose a result

What should happen when someone leaves their name blank?

```haskell
greet : Text -> Text
greet = name => {
  blank = name == "";
  who = \{ True => "friend"; False => name; } blank;
  "Hello, ${who}!"
}

main = {
  person = { name = "Ada", visits = 2 };
  greet person.name
}
```

Run `naktam eval main.nk`. You still get `"Hello, Ada!"`. Change `"Ada"`
to `""` in `person` and run it again. Now you get `"Hello, friend!"`.

There are three uses of braces here:

- A **block** names local values with `=` and separates them with `;`.
  Its last expression is the result. For example, `main` returns the greeting.
- A **record** groups fields with commas. `person.name` selects one field.
- A **matching function** starts with `\{`. Here `name == ""` compares
  two texts and gives a `Bool`, either `True` or `False`. Applying the
  function to `blank` chooses the corresponding expression.

## 5. Reuse the function

Create a second file, **`Greeting.nk`**, beside `main.nk`. Move the function
there and add a final record listing the names other files can use:

```haskell
greet : Text -> Text
greet = name => {
  blank = name == "";
  who = \{ True => "friend"; False => name; } blank;
  "Hello, ${who}!"
}

{ greet }
```

`{ greet }` is short for `{ greet = greet }`. Keep this record at the start
of its own line. Now replace **`main.nk`** with:

```haskell
!{ G = "Greeting.nk", L = "Std/List.nk" }

main = L.map G.greet ["Ada", "", "Lin"]
```

The leading `!{ ... }` lists imports. `G` names your module and `L` names a
module bundled with Naktam. A list holds values of the same type. `L.map`
takes a function and a list, applies the function to each item and returns
a new list in the same order.

```sh
naktam eval main.nk
```

```text
["Hello, Ada!", "Hello, friend!", "Hello, Lin!"]
```

Run `naktam std Std.List` to read the bundled source. To count the greetings,
change the last line to `main = L.length (L.map G.greet ["Ada", "", "Lin"])`.
Evaluating it should give `3`.

## 6. Describe a build without running it

Suppose the name will come from a file. You can describe what to build
before the file is available. Start by forwarding the file unchanged:

```haskell
!{ source : Ref Text = "source" }

main = pure source
```

`Ref Text` is a reference to an artifact you can read as text. The quoted
`"source"` is an input key, **not** a local filename. `pure source` returns
that same reference as the result of a computation of type `Build (Ref Text)`.

Give `inspect` a stand-in for the input. Don't create this path:

```sh
naktam inspect main.nk source=store:/nix/store/name
```

Look for `default: Store input source` under `exports`. A build that returns
one reference calls it `default`. There is no work to do: the output is
already the input.

## 7. Give the greeting its own file

Keep `Greeting.nk`. Replace `main.nk` with:

```haskell
!{ G = "Greeting.nk", source : Ref Text = "source" }

main = {
  greeting <- store {
    name <- load source;
    pure (G.greet name)
  };
  pure { default = greeting, original = source }
}
```

Read the inner block first:

1. `load source` describes a read. `name <-` gives the rest of the block
   the resulting `Text` when it becomes available. In contrast,
   `name = load source;` would name the **computation** (`Build Text`),
   which `G.greet` cannot accept.
2. `G.greet name` computes the greeting. `pure` returns it from the block.
3. `store` gives that result a new identity. `greeting` is a `Ref Text`.
4. The last line returns two named outputs: the new greeting and the
   original input.

```sh
naktam check main.nk source=store:/nix/store/name
naktam inspect main.nk source=store:/nix/store/name
```

Compare the `exports` section with step 6:

```text
exports:
  default: Store #0 naktam-text-v1^out
  original: Store input source
```

`#0` identifies the new producer in this plan. `^out` selects its output.
`original` still points directly to the input. Neither command read the
file, registered a producer or ran a build.

### Optional: build with a real input

With [Nix set up for builds](../README.md#build-with-nix), add a file to the
store explicitly. Use `printf` so the name has no trailing newline.

```sh
printf '%s' Ada > name.txt
src=$(nix store add ./name.txt)
naktam build main.nk source=store:"$src"
cat result
```

You should see `Hello, Ada!` without quotes. This time you're reading the
actual file. Now select the other output:

```sh
naktam build main.nk source=store:"$src" --output original
cat result
```

You should see just `Ada`. The `result` link now points to the original
input, exactly as `inspect` predicted.

## Where to go next

- [From Nix to Naktam](from-nix-to-naktam.md): turn the greeting into a two-stage build with GNU Hello from Nixpkgs.
- [Language reference](language.md): explore more patterns, type annotations and proofs.
- [Computation and reuse](computation.md): edit one document without rebuilding every page.
- [CLI guide](usage.md): save input bindings, share modules and inspect dependencies.
- [Writing constructions](../BUILD.md#authoring-a-construction): work with files, commands and multiple outputs.
