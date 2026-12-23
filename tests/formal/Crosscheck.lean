import Naktam
open Naktam Term

-- A closed, data-only protocol shared with kernel/crosscheck.rs. Reject
-- unknown opcodes, stack underflow, and trailing operands, even on negatives.
private def token : String → Option Canonical.Op
  | "Prop" => some (.sort .prop)
  | "Type" => some (.sort .type)
  | "#Kind" => some (.sort .kind)
  | "Nat" => some .nat
  | "#proof" => some .refl
  | "lam" => some .lam
  | "pi" => some (.pi .explicit)
  | "implicit" => some (.pi .implicit)
  | "evidence" => some (.pi .evidence)
  | "ann" => some .ann
  | "app" => some .app
  | "eq" => some .eq
  | "transport" => some .transport
  | raw => if raw.startsWith "v" then Canonical.Op.var <$> (raw.drop 1).toString.toNat?
           else Canonical.Op.lit <$> raw.toNat?

private def parseTerm (raw : String) : Option Term := do
  let ops ← (raw.splitOn " ").mapM token
  let t ← Canonical.decode ops
  guard (Canonical.encode t = ops)
  return t

private def row (raw : String) : Option Rows.Fields := do
  if raw.isEmpty then return []
  (raw.splitOn ",").mapM fun field => do
    let [k, v] := field.splitOn ":" | none
    return (k, .lit (← v.toNat?))

private def agree (r s : Rows.Fields) :=
  (r ++ s).all (fun p => Rows.lookup p.1 r == Rows.lookup p.1 s)

private def digits (raw : String) : Option (List Nat) :=
  raw.toList.mapM fun c => match c with
    | '0' => some 0
    | '1' => some 1
    | '2' => some 2
    | _ => none

-- The source equations, independent of recursor lowering and history slots.
private def stride : List Nat → Nat
  | x :: _ :: _ :: rest => x + 10 * stride rest
  | _ :: y :: _ => y
  | x :: _ => x
  | [] => 0

private def swapPairs : List Nat → List Nat
  | x :: y :: rest => y :: x :: swapPairs rest
  | xs => xs

-- In the selector fixtures v0 is List, v1 is Bool.
private def alternating : Nat → Term
  | 0 => .nat
  | 1 => .var 1
  | n+2 => .app (.var 0) (alternating n)

private def render : Arithmetic.Expr → String
  | .lit n => toString n
  | .var i => s!"v{i}"
  | .plus a b => s!"(+ {render a} {render b})"
  | .times a b => s!"(* {render a} {render b})"
  | .minus a b => s!"(- {render a} {render b})"

private def positions : Nat → Nat
  | 0 => 1
  | n+1 => n + 2 * positions n

private def suffixes : List Nat → Nat
  | [] => 0
  | x :: xs => x + xs.length + 10 * suffixes xs

private def batch (entries : List String) : Option (List Batch.Decl) := do
  guard (!entries.isEmpty)
  entries.mapM fun entry => do
    let [a, t] := entry.splitOn ";" | none
    return Batch.Decl.mk (← parseTerm a) (← parseTerm t)

private def compareCase (fields : List String) : Option Bool := do
  match fields with
  | ["eliminate", input, got] =>
    let xs ← digits input
    return toString [positions xs.length, 2^xs.length, suffixes xs,
      xs.foldr (fun x k => x + 10*k) 0] == got
  | ["check", result, t, a] =>
    return toString (check 8 64 empty (← parseTerm t) (← parseTerm a)) == result
  | "batch" :: result :: entries =>
    return toString (Batch.replay 8 64 empty var (← batch entries)) == result
  | "client" :: result :: t :: a :: entries =>
    let ds ← batch entries
    guard (Batch.replay 8 64 empty var ds)
    return toString (check 8 64 (Batch.context empty ds) (← parseTerm t) (← parseTerm a)) == result
  | ["payload", count, result, t] =>
    return toString (erase (← parseTerm t) == Payload.projection (← count.toNat?)) == result
  | ["export", t, got] =>
    return stripTransport (← parseTerm t) == (← parseTerm got)
  | ["abi", arity, slots, result] =>
    guard (slots.toList.all fun c => "EIP".toList.contains c)
    return toString (slots.toList.count 'E' == (← arity.toNat?)) == result
  | ["host", slots, kept] =>
    let modes ← slots.toList.mapM fun c => match c with
      | 'E' => some Mode.explicit
      | 'I' => some Mode.implicit
      | 'P' => some Mode.evidence
      | _ => none
    let args := Host.arguments (modes.zip (List.range modes.length))
    return String.intercalate "," (args.map toString) == kept
  | ["usage", position, result, t] =>
    return toString (Handler.discards (← position.toNat?) (← parseTerm t)) == result
  | ["subst", body, arg, got] =>
    return instantiate (← parseTerm body) (← parseTerm arg) == (← parseTerm got)
  | ["family", table, ok, signature] =>
    guard (table == "true" || table == "false")
    let tree : Data.Decl := [[(.explicit, .nat)],
      [(.explicit, .var 0), (.explicit, .nat), (.explicit, .var 0)]]
    let expected := Data.familySignature (.var 0) (table == "true") tree
    return toString (expected == (← parseTerm signature)) == ok
  | ["indexed", table, ok, signature] =>
    guard (table == "true" || table == "false")
    let expected := Data.indexedSignature (.var 0) (table == "true")
    return toString (expected == (← parseTerm signature)) == ok
  | ["selector", depth, slot, got] =>
    let n ← depth.toNat?
    let entries := [alternating n, alternating (n-1)]
    return Data.selectType entries (← slot.toNat?) == (← parseTerm got)
  | ["step", op, i, j, got] =>
    let x := Arithmetic.Expr.var 1
    let y := Arithmetic.Expr.var 2
    let p := Arithmetic.Expr.times y x
    let views : List Arithmetic.Expr.View := [.zero, .neutral x, .neutral y, .neutral p,
      .succ x, .succ x, .succ y, .succ p]
    let op : Arithmetic.Expr.Op ← match op with
      | "+" => some .add
      | "-" => some .subtract
      | "*" => some .multiply
      | _ => none
    let a ← views[← i.toNat?]?
    let b ← views[← j.toNat?]?
    return ((Arithmetic.Expr.step op a b).map render).getD "none" == got
  | ["law", op, i, j, got] =>
    let atoms : List Arithmetic.Expr := [.lit 0, .lit 1, .lit 2, .var 0, .var 1]
    let x ← atoms[← i.toNat?]?
    let y ← atoms[← j.toNat?]?
    let t : Arithmetic.Expr ← match op with
      | "+" => some (.plus x y)
      | "-" => some (.minus x y)
      | "*" => some (.times x y)
      | _ => none
    let result ← if got == "none" then some t else atoms[← got.toNat?]?
    return decide (t.rewrite = result)
  | ["dependent", forward, ok, proof] =>
    guard (forward == "true" || forward == "false")
    let ctx := push (push (push empty .nat) (.pi .explicit .nat (.sort .type)))
      (.eq .nat (.var 1) (.lit 0))
    let (src, dst) : Term × Term := if forward == "true" then (.var 2, .lit 0) else (.lit 0, .var 2)
    let ctx := push ctx (.app (.var 1) src)
    return toString (check 32 96 ctx (← parseTerm proof) (.app (.var 2) (shift dst))) == ok
  | ["cert", result, name, goal] =>
    let ctx := push (push empty .nat) (.eq .nat (.var 0) (.lit 0))
    let p : Evidence ← match name with
      | "refl" => some .refl
      | "local" => some (.slot 0)
      | "bad" => some (.slot 1)
      | "left" => some (.subst true (.slot 0) .refl)
      | "right" => some (.subst false (.slot 0) .refl)
      | _ => none
    return toString (Evidence.replay 8 64 ctx (← parseTerm goal) p).isSome == result
  | ["copy", input, src, dst, got] =>
    return agree (Rows.copy (← row input) src dst) (← row got)
  | ["overlay", l, r, got] =>
    return agree (Rows.overlay (← row l) (← row r)) (← row got)
  | ["transfer", l, r, src, dst, got] =>
    let labels := fun (s : String) => s.toList.map String.singleton
    let moves := (labels src).zip (labels dst)
    return agree (Rows.transfer (← row l) (← row r) moves) (← row got)
  | ["mixed-input", manifest, kinds, key, slot, kind] =>
    -- An object is identified by its original slot, not its position in
    -- the sorted product. The kind also distinguishes named selections.
    let keys := manifest.splitOn ","
    let tags := kinds.splitOn ","
    guard (keys.length == tags.length && keys.eraseDups.length == keys.length)
    let i ← slot.toNat?
    return keys[i]? == some key && tags[i]? == some kind
  | ["map-read", patch, key, got] =>
    let m := Rows.overlay (← row "a:0,b:1,c:2") (← row patch)
    let value := Rows.probe m key some (fun _ => Rows.lookup "c" m)
    return value == some (.lit (← got.toNat?))
  | ["covered", result, tags] =>
    let arms ← tags.toList.mapM fun c => match c with
      | '0' => some (some 0)
      | '1' => some (some 1)
      | '_' => some none
      | _ => none
    return toString (Data.covered [[], [(.explicit, .var 0)]] arms) == result
  | ["vector", input, got, tail] =>
    let expected := swapPairs (← digits input)
    return expected == (← digits got) && expected.drop 1 == (← digits tail)
  | ["stride", input, got] => return stride (← digits input) == (← got.toNat?)
  | ["fold", input, got] =>
    return (← digits input).foldr (fun x acc => x + 10 * acc) 0 == (← got.toNat?)
  | ["text-eq", left, right, got] =>
    return got == (if Lists.textEq left.toList right.toList then "True" else "False")
  | ["list-eq", left, right, got] =>
    let same ← Lists.guarded (fun x y => some (x == y)) (← digits left) (← digits right)
    return got == (if same then "True" else "False")
  | ["scan", bits, input, count, got, lengths] =>
    let n ← bits.toNat?
    guard (n < 16)
    let plan : Lists.Plan := ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3⟩
    let xs ← digits input
    let ys := List.replicate (← count.toNat?) 0
    let cmp : Nat → Nat → Option Bool := fun x _ => if x == 2 then none else some (x == 1)
    let r := Lists.scan plan cmp xs ys
    let pass := Lists.scan plan (fun _ _ => some true) xs ys
    return (r.map toString).getD "none" == got && pass.map toString == some lengths
  | ["pairs", mode, input, count, got] =>
    let cmp : Nat → Nat → Option Bool := fun x _ => if x == 2 then none else some (x == 1)
    let xs ← digits input
    let ys := List.replicate (← count.toNat?) 0
    let r ← match mode with
      | "constant" => some (Lists.pairs (fun _ _ => some true) xs ys)
      | "length" => some (Lists.sameLength xs ys)
      | "worker" => some (Lists.pairs cmp xs ys)
      | "guarded" => some (Lists.guarded cmp xs ys)
      | _ => none
    return (r.map toString).getD "none" == got
  | ["conversion", x, y, v, answer, ok] =>
    let sum := Arithmetic.add (← x.toNat?) (← y.toNat?)
    let same ← Lists.guarded (fun a b => some (a == b)) [sum] [← v.toNat?]
    let goal := Term.eq .nat (.lit (if same then 1 else 0)) (.lit (← answer.toNat?))
    return toString (check 8 64 empty .refl goal) == ok
  | ["integer", name, count, hole, got] =>
    let op : Arithmetic.Operation ← match name with
      | "+" => some .add
      | "-" => some .subtract
      | "*" => some .multiply
      | "#nat.quotient" => some .quotient
      | _ => none
    let neutral ← hole.toNat?
    let args := (List.range (← count.toNat?)).map fun i =>
      if i == neutral then none else some (7-i)
    return ((Arithmetic.literal op args).map toString).getD "none" == got
  | ["arith", op, a, b, got] =>
    let x ← a.toNat?
    let y ← b.toNat?
    let z ← match op with
      | "+" => some (x+y)
      | "-" => some (x-y)
      | "*" => some (x*y)
      | _ => none
    return z == (← got.toNat?)
  | ["quot", a, b, c, got] =>
    let n := Arithmetic.compact (← a.toNat?) (← b.toNat?) (← c.toNat?)
    return (n.map toString).getD "none" == got
  | _ => none

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one Rust fixture file")
  let lines ← IO.FS.lines file
  if lines.isEmpty then throw (IO.userError "no Rust cases")
  for i in [:lines.size] do
    let row := lines[i]!
    match compareCase (row.splitOn "\t") with
    | some true => pure ()
    | some false => throw (IO.userError s!"Rust/Lean mismatch at {i+1}: {row}")
    | none => throw (IO.userError s!"bad fixture at {i+1}: {row}")
  IO.println s!"Rust/Lean: {lines.size} cases agree"
