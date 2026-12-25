module

public import Agree.AlongSweep

/-!
# Every call of the binary, checked

The sweep of `AlongSweep.lean` over the two executable sections, part by part, evaluated by Lean's kernel. The cuts are
those of `Bsrl/Parts.lean`.
-/

@[expose] public section
namespace Agree.Along
open Doppio Doppio.Bytes Doppio.Bytes.Binary

theorem start_calls : callPart startText 0 890 = true := by decide +kernel
theorem calls_0 : callPart text 0 4101 = true := by decide +kernel
theorem calls_4101 : callPart text 4101 8199 = true := by decide +kernel
theorem calls_8199 : callPart text 8199 12295 = true := by decide +kernel
theorem calls_12295 : callPart text 12295 16393 = true := by decide +kernel
theorem calls_16393 : callPart text 16393 20489 = true := by decide +kernel
theorem calls_20489 : callPart text 20489 24585 = true := by decide +kernel
theorem calls_24585 : callPart text 24585 28683 = true := by decide +kernel
theorem calls_28683 : callPart text 28683 32781 = true := by decide +kernel
theorem calls_32781 : callPart text 32781 36877 = true := by decide +kernel
theorem calls_36877 : callPart text 36877 40974 = true := by decide +kernel
theorem calls_40974 : callPart text 40974 45071 = true := by decide +kernel
theorem calls_45071 : callPart text 45071 49170 = true := by decide +kernel
theorem calls_49170 : callPart text 49170 53269 = true := by decide +kernel
theorem calls_53269 : callPart text 53269 57366 = true := by decide +kernel
theorem calls_57366 : callPart text 57366 61466 = true := by decide +kernel
theorem calls_61466 : callPart text 61466 65565 = true := by decide +kernel
theorem calls_65565 : callPart text 65565 69661 = true := by decide +kernel
theorem calls_69661 : callPart text 69661 73759 = true := by decide +kernel
theorem calls_73759 : callPart text 73759 77858 = true := by decide +kernel
theorem calls_77858 : callPart text 77858 81957 = true := by decide +kernel
theorem calls_81957 : callPart text 81957 86054 = true := by decide +kernel
theorem calls_86054 : callPart text 86054 90153 = true := by decide +kernel
theorem calls_90153 : callPart text 90153 94250 = true := by decide +kernel
theorem calls_94250 : callPart text 94250 98348 = true := by decide +kernel
theorem calls_98348 : callPart text 98348 102447 = true := by decide +kernel
theorem calls_102447 : callPart text 102447 106547 = true := by decide +kernel
theorem calls_106547 : callPart text 106547 110643 = true := by decide +kernel
theorem calls_110643 : callPart text 110643 114743 = true := by decide +kernel
theorem calls_114743 : callPart text 114743 118842 = true := by decide +kernel
theorem calls_118842 : callPart text 118842 122939 = true := by decide +kernel
theorem calls_122939 : callPart text 122939 127036 = true := by decide +kernel
theorem calls_127036 : callPart text 127036 131134 = true := by decide +kernel
theorem calls_131134 : callPart text 131134 135234 = true := by decide +kernel
theorem calls_135234 : callPart text 135234 139330 = true := by decide +kernel
theorem calls_139330 : callPart text 139330 143426 = true := by decide +kernel
theorem calls_143426 : callPart text 143426 147530 = true := by decide +kernel
theorem calls_147530 : callPart text 147530 151627 = true := by decide +kernel
theorem calls_151627 : callPart text 151627 155725 = true := by decide +kernel
theorem calls_155725 : callPart text 155725 159824 = true := by decide +kernel
theorem calls_159824 : callPart text 159824 163921 = true := by decide +kernel
theorem calls_163921 : callPart text 163921 168020 = true := by decide +kernel
theorem calls_168020 : callPart text 168020 172117 = true := by decide +kernel
theorem calls_172117 : callPart text 172117 176214 = true := by decide +kernel
theorem calls_176214 : callPart text 176214 180311 = true := by decide +kernel
theorem calls_180311 : callPart text 180311 184408 = true := by decide +kernel
theorem calls_184408 : callPart text 184408 188505 = true := by decide +kernel
theorem calls_188505 : callPart text 188505 192602 = true := by decide +kernel
theorem calls_192602 : callPart text 192602 196699 = true := by decide +kernel
theorem calls_196699 : callPart text 196699 200796 = true := by decide +kernel
theorem calls_200796 : callPart text 200796 204894 = true := by decide +kernel
theorem calls_204894 : callPart text 204894 208990 = true := by decide +kernel
theorem calls_208990 : callPart text 208990 213089 = true := by decide +kernel
theorem calls_213089 : callPart text 213089 217185 = true := by decide +kernel
theorem calls_217185 : callPart text 217185 221282 = true := by decide +kernel
theorem calls_221282 : callPart text 221282 225381 = true := by decide +kernel
theorem calls_225381 : callPart text 225381 229477 = true := by decide +kernel
theorem calls_229477 : callPart text 229477 233575 = true := by decide +kernel
theorem calls_233575 : callPart text 233575 237677 = true := by decide +kernel
theorem calls_237677 : callPart text 237677 241778 = true := by decide +kernel
theorem calls_241778 : callPart text 241778 245874 = true := by decide +kernel
theorem calls_245874 : callPart text 245874 249973 = true := by decide +kernel
theorem calls_249973 : callPart text 249973 252718 = true := by decide +kernel

theorem start_steps : Steps startText 0 startText.size := callPart_sound binary_wf (by decide) start_calls

theorem text_steps : Steps text 0 text.size := by
  have part := fun {o stop : Nat} (le : o ≤ stop) (h : callPart text o stop = true) =>
    callPart_sound (s := text) binary_wf le h
  refine (part (by decide) calls_0).trans <|
    (part (by decide) calls_4101).trans <|
    (part (by decide) calls_8199).trans <|
    (part (by decide) calls_12295).trans <|
    (part (by decide) calls_16393).trans <|
    (part (by decide) calls_20489).trans <|
    (part (by decide) calls_24585).trans <|
    (part (by decide) calls_28683).trans <|
    (part (by decide) calls_32781).trans <|
    (part (by decide) calls_36877).trans <|
    (part (by decide) calls_40974).trans <|
    (part (by decide) calls_45071).trans <|
    (part (by decide) calls_49170).trans <|
    (part (by decide) calls_53269).trans <|
    (part (by decide) calls_57366).trans <|
    (part (by decide) calls_61466).trans <|
    (part (by decide) calls_65565).trans <|
    (part (by decide) calls_69661).trans <|
    (part (by decide) calls_73759).trans <|
    (part (by decide) calls_77858).trans <|
    (part (by decide) calls_81957).trans <|
    (part (by decide) calls_86054).trans <|
    (part (by decide) calls_90153).trans <|
    (part (by decide) calls_94250).trans <|
    (part (by decide) calls_98348).trans <|
    (part (by decide) calls_102447).trans <|
    (part (by decide) calls_106547).trans <|
    (part (by decide) calls_110643).trans <|
    (part (by decide) calls_114743).trans <|
    (part (by decide) calls_118842).trans <|
    (part (by decide) calls_122939).trans <|
    (part (by decide) calls_127036).trans <|
    (part (by decide) calls_131134).trans <|
    (part (by decide) calls_135234).trans <|
    (part (by decide) calls_139330).trans <|
    (part (by decide) calls_143426).trans <|
    (part (by decide) calls_147530).trans <|
    (part (by decide) calls_151627).trans <|
    (part (by decide) calls_155725).trans <|
    (part (by decide) calls_159824).trans <|
    (part (by decide) calls_163921).trans <|
    (part (by decide) calls_168020).trans <|
    (part (by decide) calls_172117).trans <|
    (part (by decide) calls_176214).trans <|
    (part (by decide) calls_180311).trans <|
    (part (by decide) calls_184408).trans <|
    (part (by decide) calls_188505).trans <|
    (part (by decide) calls_192602).trans <|
    (part (by decide) calls_196699).trans <|
    (part (by decide) calls_200796).trans <|
    (part (by decide) calls_204894).trans <|
    (part (by decide) calls_208990).trans <|
    (part (by decide) calls_213089).trans <|
    (part (by decide) calls_217185).trans <|
    (part (by decide) calls_221282).trans <|
    (part (by decide) calls_225381).trans <|
    (part (by decide) calls_229477).trans <|
    (part (by decide) calls_233575).trans <|
    (part (by decide) calls_237677).trans <|
    (part (by decide) calls_241778).trans <|
    (part (by decide) calls_245874).trans <|
    part (by decide) calls_249973

end Agree.Along
