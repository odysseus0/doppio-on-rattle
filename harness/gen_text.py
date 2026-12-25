"""Writes Agree/DecodeText0.lean .. and Agree/DecodeBinary.lean: the code sections, stretch after stretch."""
D='Agree/'
L=[(int(a,16),len(b.split())) for a,b in (l.rstrip('\n').split('\t') for l in open('.lake/instructions.tsv'))]
big=[x for x in L if x[0]>=0x20000000]; small=[x for x in L if x[0]<0x20000000]
n,P=400,40
st=[(len(g),g[0][0]-0x20000000,g[-1][0]+g[-1][1]-0x20000000) for g in (big[i:i+n] for i in range(0,len(big),n))]
def join(xs):
    if len(xs)==1: return xs[0]
    m=len(xs)//2; return f"({join(xs[:m])}.append {join(xs[m:])})"
parts=[st[i:i+P] for i in range(0,len(st),P)]
ranges=[]
for q,part in enumerate(parts):
    c=sum(x[0] for x in part); ranges.append(c)
    body="".join(f"theorem run{j} : Run text {k} {o} {e} := .of_stretch binary_wf table_agree (by decide +kernel)\n" for j,(k,o,e) in enumerate(part))
    open(D+f"DecodeText{q}.lean","w").write(f"""module

public import Agree.DecodeTable
public import Doppio.Bytes.Binary.Data

/-!
The section `.hand.text` of `checker/bin/doppio` from the offset {part[0][1]} to {part[-1][2]}: the kernel cuts it into
instructions with Doppio's decoder and finds each of them in the table. Written by `harness/gen_text.py`.
-/

@[expose] public section
namespace Agree.Decode.Text{q}
open Doppio.Bytes.Binary

{body}
theorem run : Run text {c} {part[0][1]} {part[-1][2]} :=
  {join([f"run{j}" for j in range(len(part))])}

end Agree.Decode.Text{q}
""")
open(D+"DecodeBinary.lean","w").write("module\n\n"+"".join(f"public import Agree.DecodeText{q}\n" for q in range(len(parts)))+f"""
/-!
# Both decoders read `checker/bin/doppio` alike

`Doppio.binary` holds the bytes of the checker's binary. It has two sections of code, and in both, every
instruction that Doppio's decoder finds is read by Rattle's decoder as the translation of it.
-/

@[expose] public section
namespace Agree.Decode
open Doppio.Bytes.Binary

/-- The start code and the system calls: {len(small)} instructions. -/
theorem startText_run : Run startText {len(small)} 0 startText.size :=
  .of_stretch binary_wf table_agree (by decide +kernel)

/-- The checker: {len(big)} instructions. -/
theorem text_run : Run text {len(big)} 0 text.size :=
  {join([f"Text{q}.run" for q in range(len(parts))])}

/-- **At every instruction of the start code, Rattle's decoder reads what Doppio's decoder reads.** -/
theorem startText_agrees {{o : Nat}} (b : Boundary startText o) (lt : o < startText.size) :
    AgreeAt startText o := startText_run.all b lt

/-- **At every instruction of the checker, Rattle's decoder reads what Doppio's decoder reads.** -/
theorem text_agrees {{o : Nat}} (b : Boundary text o) (lt : o < text.size) : AgreeAt text o :=
  text_run.all b lt

/-- The same in the words of Rattle's demonstration project: `Decodes cpu bytes i` is what its proofs
about programs ask of the bytes of an instruction. -/
theorem AgreeAt.decodes {{s : Doppio.Bytes.Section}} {{o : Nat}} (h : AgreeAt s o) :
    ∃ d n i, Doppio.Bytes.decode (s.bytes o 15) = some (d, n) ∧ translate d = some i ∧
      ∀ cpu : X86.CpuModel, cpu.has .cmov = true →
        X86.User.Decodes cpu ((s.bytes o n).map (BitVec.ofNat 8)) i :=
  let ⟨d, n, i, read, same, all⟩ := h
  ⟨d, n, i, read, same, fun cpu has apx => all cpu apx has⟩

end Agree.Decode
""")
print(len(parts),"files",len(st),"stretches")
