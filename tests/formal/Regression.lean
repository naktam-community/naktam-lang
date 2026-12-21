import Naktam
open Naktam Term

private def accepts := check 8 64 empty
private def idTy := pi .implicit (.sort .type) (.pi .explicit (.var 0) (.var 1))
private def idTerm := lam (.lam (.var 0))
#guard accepts idTerm idTy
#guard accepts (.app (.app (.ann idTerm idTy) .nat) (.lit 3)) .nat
#guard !accepts (.app (.app (.ann idTerm idTy) .nat) .nat) .nat
#guard !accepts (.lam (.lam (.var 1))) idTy
#guard !accepts (.lam (.var 1)) (.pi .explicit .nat .nat)
#guard !accepts (.sort .type) (.sort .type)
#guard !accepts (.sort .kind) (.sort .kind)
#guard !accepts (.pi .evidence .nat .nat) (.sort .type)
#guard accepts idTy (.sort .kind)
#guard !accepts idTy (.sort .type)
#guard accepts (.pi .explicit (.sort .type) (.eq (.sort .type) (.var 0) (.var 0))) (.sort .prop)
#guard accepts .refl (.eq .nat (.app (.lam (.var 0)) (.lit 7)) (.lit 7))
#guard !accepts .refl (.eq .nat (.lit 7) (.lit 8))
#guard !accepts .refl (.eq .nat .nat .nat)
#guard !convertible 0 (.app (.lam (.var 0)) .nat) .nat
#guard instantiate (.lam (.var 1)) (.var 0) == .lam (.var 1)

private def ctx := push (push empty .nat) (.eq .nat (.var 0) (.lit 0))
private def reverseEq := Term.eq .nat (.lit 0) (.var 1)
private def symm := Evidence.subst true (.slot 0) .refl
#guard (Evidence.replay 8 64 ctx reverseEq symm).isSome
#guard (Evidence.replay 8 64 ctx reverseEq (.slot 0)).isNone
#guard (Evidence.replay 8 64 ctx reverseEq (.subst false (.slot 0) .refl)).isNone
#guard (Evidence.replay 8 64 ctx reverseEq (.subst true (.slot 1) .refl)).isNone
#guard (Evidence.replay 8 64 ctx .nat (.term (.lit 0))).isNone

open Naktam.Data
private def lists : Decl := [[], [(.explicit,.nat), (.explicit,.var 0)]]
#guard formed 8 64 lists
#guard !formed 8 64 [[(.explicit, .pi .explicit (.var 0) .nat)]]
#guard !formed 8 64 [[(.implicit,.var 0)]]
#guard !formed 8 64 [[(.explicit,.sort .type)]]
#guard covered lists [some 0, some 1]
#guard covered lists [none]
#guard !covered lists [some 0, some 0, some 2]
private def one : Value := .node 1 (.plain (.lit 9) (.child (.node 0 .nil) .nil))
#guard (descend one [0]).isNone
#guard (descend one [1]).isSome
#guard (descend one [1,1]).isNone
#guard (follow one [0]).isSome
#guard (follow one [1]).isNone
#guard pack [[], [0]] 4 (fun _ _ => some 7) [0] == some 7
#guard pack [[], [0]] 4 (fun _ _ => none) [0] == some 4
#guard pack [[], [0]] 4 (fun _ _ => some 7) [1] == none
#guard Data.accepts 8 64 lists one
#guard !Data.accepts 8 64 lists (.node 1 (.child (.node 0 .nil) .nil))
#guard !Data.accepts 8 64 lists (.node 1 (.plain .nat (.child (.node 0 .nil) .nil)))
#guard !Data.accepts 8 64 lists (.node 1 (.plain (.lit 9) (.child (.node 2 .nil) .nil)))
#guard Data.accepts 8 64 (Lists.decl .nat) (Lists.expand [.lit 1, .lit 2])

private def predicateDef : Batch.Decl :=
  ⟨.pi .explicit .nat (.sort .prop), .lam (.eq .nat (.var 0) (.lit 5))⟩
private def witnessDef : Batch.Decl := ⟨.app (.var 0) (.lit 5), .refl⟩
private def sealedDefs := [predicateDef, witnessDef]
#guard Batch.replay 8 64 empty var sealedDefs
#guard !Batch.replay 8 64 empty var [witnessDef, predicateDef]
#guard !Batch.replay 8 64 empty var [predicateDef, ⟨.app (.var 0) (.lit 6), .refl⟩]
#guard !Batch.replay 8 64 empty var [⟨.nat, .lit 3⟩]
-- The opaque interface exposes the witness, not definitional equality.
#guard check 8 64 (Batch.context empty sealedDefs) (.var 0) (.app (.var 1) (.lit 5))
#guard !check 8 64 (Batch.context empty sealedDefs) .refl (.app (.var 1) (.lit 5))
