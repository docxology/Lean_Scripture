import Scripture.Core.Corpus.Blob

/-!
# `scripture-lookup` — runtime reader for packed corpus blobs

```
lake exe scripture-lookup verify ../data/corpus/sample.bin
lake exe scripture-lookup get    ../data/corpus/sample.bin 0x<uid-hex>
lake exe scripture-lookup list   ../data/corpus/sample.bin
```

`verify` re-hashes every payload with the pure-Lean SHA-256 and checks it
against the index, so the Python ingester and the Lean reader cross-validate.
-/

open Scripture.Core.Corpus

private def parseHex (s : String) : Option UInt64 :=
  let s := if s.startsWith "0x" then s.drop 2 else s
  s.foldl (fun acc c => acc.bind fun a =>
    if '0' ≤ c ∧ c ≤ '9' then some (a * 16 + (c.toNat - '0'.toNat).toUInt64)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (a * 16 + (c.toNat - 'a'.toNat + 10).toUInt64)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (a * 16 + (c.toNat - 'A'.toNat + 10).toUInt64)
    else none) (some 0)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["verify", path] =>
    let b ← IO.FS.readBinFile path
    match Blob.header? b with
    | none => IO.eprintln "bad header"; return 2
    | some n =>
      if Blob.verify b then
        IO.println s!"ok {n} units verified (SHA-256 uid64, strict order)"
        return 0
      else
        IO.eprintln "verification FAILED"; return 1
  | ["get", path, uid] =>
    let b ← IO.FS.readBinFile path
    match parseHex uid with
    | none => IO.eprintln "bad uid"; return 2
    | some u =>
      match Blob.lookup b u with
      | some t => IO.println t; return 0
      | none => IO.eprintln "not found"; return 1
  | ["list", path] =>
    let b ← IO.FS.readBinFile path
    match Blob.header? b with
    | none => IO.eprintln "bad header"; return 2
    | some n =>
      for i in [0:n] do
        let (u, _, len) := Blob.row b i
        IO.println s!"{u} {len}"
      return 0
  | _ =>
    IO.eprintln "usage: scripture-lookup (verify|list) <blob> | get <blob> <uid-hex>"
    return 2
