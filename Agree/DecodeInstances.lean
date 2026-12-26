module

public import X86.Syntax.Instr

/-!
# Rattle's instructions can be printed and compared

Only `harness/Check.lean` needs this: it lists the strings of bytes on which the two decoders differ. No proof uses it. It is
a copy of the instances in Rattle's `X86/Proofs/Instances.lean`.
-/


@[expose] public section
namespace X86
open Insn

deriving instance Repr for Size, Size16Up, Size32Up, Size16To32, RoundMode, TReg, Gpr, KReg, Seg,
  Lock, Rep, Encoding, Length, Alignment, Tracking, SaveOp, RestoreOp

deriving instance Repr, DecidableEq for Size32Down, Size16Down, StackPos, MReg

deriving instance Repr, DecidableEq for Scale, Index, AddrOrigin, Address, Vsib, HighByte, Reg,
  RegMem, RegImm, RegMemImm, TwoOperands, RmwDest, RmwOperands, Ndd, ShiftCount, LoadableSeg,
  ControlReg, Cond, VexLength, Writemask, Masking, VecForm, VecMem, VecSource, Rounding,
  FloatSource, FloatScalar, Unary, Packed, Unmasked, Scalar, ScalarSource, VecDest, MaskOperands,
  ScalarForm, Merged, GprMem, MmxMem, OrMmx, Half

deriving instance Repr, DecidableEq for Direction, Sign, FlagEffect, CfcmovOperands, EnqcmdOp, Move,
  RaoOp, Exchange, StackInstr, AluOp, CarryOp, AdxOp, UnaryOp, SourceCond, Guard, Adjusted,
  Arithmetic, ShiftOp, PlainShift, Shift, BtOp, BlsOp, BitOps, LoopOp, Branch, FarPointer, FarInstr,
  Times, StringOp, StringInstr, PortInstr, FlagInstr, BaseSeg, RegMem16, SegmentInstr, PrefetchHint,
  CacheInstr

deriving instance Repr, DecidableEq for StateInstr, RandomOp, SystemInstr, Privileged, WaitInstr,
  TsxInstr, CetInstr, UintrInstr, VmxOp, SvmOp, SnpOp, KeyLockerOp, Confidential

deriving instance Repr, DecidableEq for Lane, Lane32Up, Domain, SsePrecision, Widths, Narrowing,
  SimdMove, MmxMove, PackedOp, LogicOp, PackedUnaryOp, PairwiseOp, PmaddOp, SlidingSumOp, Overflow,
  BitSum, Shifted, SimdInt, IntPredicate, StrLength, Aggregation, Polarity, StrOutput, StrCompare,
  SimdCompare, ShuffleOp, VpermOp, PackSize, SignBlend, SimdShuffle, MaskMove, MaskOp, Opmask,
  FloatOp, Precision, IeeePrecision, Format16, CompareKind, FloatPredicate, FmaOp, AlternatingOp,
  FmaOrder, ComplexOp, HorizontalOp, SimdFloat, Inexact, RoundGrid, Interval, SignKept, Negatives,
  FloatUnaryOp, RangeOp, RangeSign, NanRule, FloatBinaryOp, EstimateOp, SimdMath, Fraction,
  Conversion, Format8, TooLarge, Elements, SimdConvert, AesRound, ScheduleStep, Sha1Stage, ShaOp,
  Sm3Op, Sm4Op, AffineInput, Crypto, TileAddress, TileProduct, RowConversion, TileHint, Amx

deriving instance Repr, DecidableEq for ShortFormat, X87Format, StMem, Pop, X87Op, X87Constant,
  FpremOp, X87Cond, Trigonometric, X87Numeric, X87Layout, X87Instr

deriving instance Repr, DecidableEq for Instr

end X86
