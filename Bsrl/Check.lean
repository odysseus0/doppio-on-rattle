module

public import Doppio.Headline.Process
public import Doppio.Bytes.Binary.Data
public import Bsrl.Data

open Kraken.X64 Doppio Doppio.Bytes

@[expose] public section

namespace Bsrl

/-- The six addresses of each guard: `andl`, `je`, `testb`, `je`, `bswapl`, `bsrl`. -/
structure Window where
  and : Nat
  je1 : Nat
  test : Nat
  je2 : Nat
  bswap : Nat
  bsr : Nat
  after : Nat

def windows : List Window := [
  ⟨0x2001fa2a, 0x2001fa30, 0x2001fa36, 0x2001fa38, 0x2001fa3e, 0x2001fa40, 0x2001fa43⟩,
  ⟨0x2001faa4, 0x2001faaa, 0x2001fab0, 0x2001fab2, 0x2001fab8, 0x2001faba, 0x2001fabd⟩,
  ⟨0x2001fbb2, 0x2001fbb8, 0x2001fbbe, 0x2001fbc0, 0x2001fbc6, 0x2001fbc8, 0x2001fbcb⟩,
  ⟨0x2001fc2c, 0x2001fc32, 0x2001fc34, 0x2001fc36, 0x2001fc38, 0x2001fc3a, 0x2001fc3d⟩]

/-- The bitmap for the offset `o` of `.hand.text`, and the offset of its first bit. -/
def half (o : Nat) : Nat × Nat := bif Nat.blt o middle then (startsLow, 0) else (startsHigh, middle)

/-- An instruction starts at the offset `o` of `.hand.text`, and it is none of the 24 of the four guards. -/
def starts1 (o : Nat) : Bool :=
  bif Nat.blt o middle then Nat.testBit startsLow o else Nat.testBit startsHigh (Nat.sub o middle)

/-- An instruction of the binary starts here, and it is none of the 24 of the four guards. -/
def startN (a : Nat) : Bool :=
  bif Nat.ble 0x20000000 a then Nat.blt a 0x2003db2e && starts1 (Nat.sub a 0x20000000)
  else Nat.ble 0x401000 a && (Nat.blt a 0x40137a && Nat.testBit starts0 (a - 0x401000))

/-- **The addresses at which a transfer of control may arrive**: an instruction of the binary starts there, and it is
none of the `je`, `testb`, `je`, `bswapl`, `bsrl` that follow the `andl` of one of the four guards. -/
def arriveN (a : Nat) : Bool :=
  startN a || (Nat.beq a 0x2001fa2a || (Nat.beq a 0x2001faa4 || (Nat.beq a 0x2001fbb2 || Nat.beq a 0x2001fc2c)))

def Arrive (pc : Int64) : Prop := arriveN pc.toBitVec.toNat = true

/-- The operations of the decoder's table after which the process goes on at the next instruction. -/
def plain {w : Width} : Operation w → Bool
  | .mov .. | .movzx .. | .movsx .. | .push .. | .pop .. | .setcc .. | .cmovcc .. | .lea .. | .add .. | .adc ..
  | .sub .. | .sbb .. | .cmp .. | .test .. | .and .. | .or .. | .xor .. | .inc .. | .dec .. | .neg .. | .not ..
  | .mul .. | .div .. | .imul .. | .shl .. | .shr .. | .sar .. | .bswap .. | .bsr .. | .xchg .. | .prefetch .. => true
  | _ => false

def plus (a : Nat) (d : Int64) : Nat := Nat.mod (Nat.add a d.toBitVec.toNat) 18446744073709551616

/-- Every place where the instruction `d` can send the process, other than by `ret`, is in `arriveN`; so is the address
after a `call`. `a` is the address after the instruction. -/
def okAt (d : Decoded) (a : Nat) : Bool :=
  match d with
  | .syscall => arriveN a
  | .jcc _ c => arriveN a && arriveN (plus a c)
  | .instr (.regular _ _ (.jmp (.rel (.int64 c)))) => arriveN (plus a c)
  | .instr (.regular _ _ (.call (.rel (.int64 c)))) => arriveN a && arriveN (plus a c)
  | .instr (.regular _ _ .ret) => true
  | .instr (.regular _ _ op) => plain op && arriveN a
  | .instr (.avx ..) => false

def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

/-- From the offset `o` of a section at the address `addr`, one instruction after the other: `N` holds the bytes from
`o` on, `T` the bitmap from `o` on. The bitmap has no bit inside an instruction, and where it has one `okAt` holds. -/
def sweep (addr stop : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, N, T, o =>
    bif Nat.beq o stop then true else
    force (Nat.mod N 1329227995784915872903807060280344576) fun M =>
    match decode (leBytes 15 M) with
    | none => false
    | some (d, n) =>
      force n fun n =>
      force (Nat.add o n) fun o' =>
      force (Nat.mod T (Nat.pow 2 n)) fun b =>
      Nat.ble o' stop && ((Nat.beq b 0 || (Nat.beq b 1 && okAt d (Nat.add addr o'))) &&
        force (Nat.shiftRight N (Nat.mul 8 n)) fun N' => force (Nat.shiftRight T n) fun T' =>
          sweep addr stop fuel N' T' o')

/-- The sweep of the offsets from `o` to `stop`. The first bit of `bits` is for the offset `base`. -/
def part (s : Section) (bits base o stop : Nat) : Bool :=
  Nat.ble (s.offset + stop + 15) s.file.size &&
  sweep s.addr stop (Nat.sub stop o + 1) (s.window o (Nat.sub (Nat.add stop 15) o)) (Nat.shiftRight bits (Nat.sub o base)) o

end Bsrl
