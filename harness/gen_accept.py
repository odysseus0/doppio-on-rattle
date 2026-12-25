"""Writes Agree/AcceptBinary.lean: the check of the code sections, stretch after stretch."""
L=[(int(a,16)-0x20000000,len(b.split())) for a,b in (l.rstrip('\n').split('\t') for l in open('.lake/instructions.tsv'))]
start=sum(1 for x in L if x[0]<0); big=L[start:]
n=2000
st=[(len(g),g[0][0],g[-1][0]+g[-1][1]) for g in (big[i:i+n] for i in range(0,len(big),n))]
def join(xs):
    if len(xs)==1: return xs[0]
    m=len(xs)//2; return f"({join(xs[:m])}.append {join(xs[m:])})"
body="".join(f"theorem accepted{j} : Accepted text {o} {e} := .of_stretch binary_wf {k} (by decide +kernel)\n" for j,(k,o,e) in enumerate(st))
open("Agree/AcceptBinary.lean","w").write(f"""module

public import Agree.AcceptSweep
public import Doppio.Bytes.Binary.Data

/-!
# Every instruction of `checker/bin/doppio` is accepted

The kernel evaluates `accepts` for each instruction of the two sections of code. So the instruction files
treat the form of its operands, and each jump, conditional jump and call goes to an address below 2^47.
Written by `harness/gen_accept.py`.
-/

@[expose] public section
namespace Agree.Decode
open Doppio.Bytes.Binary

/-- The start code and the system calls: {start} instructions. -/
theorem startText_accepted : Accepted startText 0 startText.size :=
  .of_stretch binary_wf {start} (by decide +kernel)

{body}
/-- The checker: {len(big)} instructions. -/
theorem text_accepted : Accepted text 0 text.size :=
  {join([f"accepted{j}" for j in range(len(st))])}

end Agree.Decode
""")
