import Agree.Decode.Translate
import Agree.Decode.Instances
/-! Decode every instruction of a binary's code sections with both decoders and compare.
Untrusted: this runs in Lean's evaluator, and proves nothing. -/
open X86 Agree.Decode

def cpuOf (v : Vendor) (features : Feature → Bool) : CpuModel :=
  { vendor := v, cpuid := fun _ _ => ⟨0#32, 0#32, 0#32, 0#32⟩, result := fun _ n _ => 0#n,
    lacksMsr := fun _ => true, features, vmx := .absent }

def dialects : List (String × Decode.Dialect) :=
  [("intel", Vendor.intel), ("amd", .amd)].flatMap fun (s, v) =>
    [("all features", fun _ => true), ("only CMOV", fun f => f == Feature.cmov),
      ("all but CMOV", fun f => f != Feature.cmov)].flatMap fun (t, fs) =>
      [false, true].map fun apx => (s!"{s}, {t}, apx={apx}", ⟨cpuOf v fs, .long64, apx, false⟩)

def hex (b : List Nat) : String :=
  " ".intercalate (b.map fun n => let s := String.ofList (Nat.toDigits 16 n); if s.length < 2 then "0" ++ s else s)

/-- name, file offset, size, address -/
def sections := [(".text", 0x1000, 0x37a, 0x401000), (".hand.text", 0x3000, 0x3db2e, 0x20000000)]

def main (args : List String) : IO Unit := do
  let file ← IO.FS.readBinFile args.head!
  let list : Option IO.FS.Handle ← match args with
    | [_, f] => some <$> IO.FS.Handle.mk f .write
    | _ => pure none
  let mut total := 0
  let mut bad := 0
  let mut control := 0
  let mut per : Std.TreeMap String Nat := {}
  let mut seen : Std.HashSet String := {}
  for (name, start, len, addr) in sections do
    let mut o := 0
    let mut n := 0
    while o < len do
      let bs := (List.range (min 15 (len - o))).map fun i => file[start + o + i]!.toNat
      match Doppio.Bytes.decode bs with
      | none => IO.println s!"{name} {hex [addr + o]}: Doppio reads nothing from {hex bs}"; bad := bad + 1; o := len
      | some (d, k) =>
        let own := bs.take k
        if let some h := list then h.putStrLn s!"{hex [addr + o]}\t{hex own}"
        unless seen.contains (hex own) do
          seen := seen.insert (hex own)
          match translate d with
          | none => IO.println s!"{hex [addr + o]}: {hex own}: no translation of {repr d}"; bad := bad + 1
          | some i =>
            -- A planted error: the last bit of the last byte is flipped. It must be noticed.
            let wrong := own.dropLast ++ [own.getLast! ^^^ 1]
            if decodeBytes ⟨cpuOf .intel fun _ => true, .long64, false, false⟩ (wrong.map (BitVec.ofNat 8)) == some i then
              control := control + 1
              IO.println s!"{hex [addr + o]}: {hex own}: planted error not noticed"
            for (s, dia) in dialects do
              let r := decodeBytes dia (own.map (BitVec.ofNat 8))
              unless r == some i do
                bad := bad + 1
                per := per.insert s (per.getD s 0 + 1)
                IO.println s!"{hex [addr + o]}: {hex own}: {s}\n  Rattle {repr r}\n  Doppio {repr d}\n  as     {repr i}"
        o := o + k
        n := n + 1
    IO.println s!"{name}: {n} instructions, {o} of {len} bytes"
    total := total + n
  IO.println s!"{total} instructions, {seen.size} different byte strings, {dialects.length} dialects, {bad} mismatches"
  for (s, n) in per do IO.println s!"  {s}: {n} mismatches"
  IO.println s!"{control} planted errors were not noticed"
