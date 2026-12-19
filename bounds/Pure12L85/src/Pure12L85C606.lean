import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210744 : CertTree := (.conflictDup 4 6 8 11)
theorem t210744_ok : checkTreeNode 12 85 17 [1,8,4,10,15,6,11,7,16,3,2] [] [] t210744 = true := by
  decide +kernel
def t210743 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210743_ok : checkTreeNode 12 85 17 [1,8,4,10,15,6,11,7,0,3,2] [16] [] t210743 = true := by
  decide +kernel
def t209800 : CertTree := (.conflictDup 4 7 7 10)
theorem t209800_ok : checkTreeNode 12 85 16 [1,0,4,9,11,6,8,15,7,3,2] [] [] t209800 = true := by
  decide +kernel
def t209799 : CertTree := (.conflictDup 0 3 3 5)
theorem t209799_ok : checkTreeNode 12 85 16 [1,15,4,9,11,6,8,0,7,3,2] [] [] t209799 = true := by
  decide +kernel
def t209798 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209798_ok : checkTreeNode 12 85 16 [1,0,4,9,11,6,8,0,7,3,2] [15] [] t209798 = true := by
  decide +kernel
def t209797 : CertTree := (.conflictDup 6 8 8 10)
theorem t209797_ok : checkTreeNode 12 85 16 [1,9,4,8,0,6,11,7,15,3,2] [] [] t209797 = true := by
  decide +kernel
def t209796 : CertTree := (.conflictDup 1 4 4 6)
theorem t209796_ok : checkTreeNode 12 85 16 [1,9,4,8,15,6,11,7,0,3,2] [] [] t209796 = true := by
  decide +kernel
def t209795 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209795_ok : checkTreeNode 12 85 16 [1,9,4,8,0,6,11,7,0,3,2] [15] [] t209795 = true := by
  decide +kernel
def t209794 : CertTree := (.conflictDup 6 8 8 10)
theorem t209794_ok : checkTreeNode 12 85 16 [1,8,4,10,0,6,11,7,15,3,2] [] [] t209794 = true := by
  decide +kernel
def t209793 : CertTree := (.branch false t210743 [(8,t210744)])
theorem t209793_ok : checkTreeNode 12 85 16 [1,8,4,10,15,6,11,7,0,3,2] [] [] t209793 = true := by
  dsimp only [t209793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210743_ok,t210744_ok]
  decide +kernel
def t209792 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209792_ok : checkTreeNode 12 85 16 [1,8,4,10,0,6,11,7,0,3,2] [15] [] t209792 = true := by
  decide +kernel
def t209791 : CertTree := (.conflictDup 3 6 7 11)
theorem t209791_ok : checkTreeNode 12 85 16 [1,8,4,10,11,6,0,7,15,3,2] [] [] t209791 = true := by
  decide +kernel
def t209790 : CertTree := (.conflictDup 1 4 6 8)
theorem t209790_ok : checkTreeNode 12 85 16 [1,8,4,10,11,6,15,7,0,3,2] [] [] t209790 = true := by
  decide +kernel
def t209789 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t209789_ok : checkTreeNode 12 85 16 [1,8,4,10,11,6,0,7,0,3,2] [15] [] t209789 = true := by
  decide +kernel
def t206438 : CertTree := (.branch false t209798 [(1,t209799),(7,t209800)])
theorem t206438_ok : checkTreeNode 12 85 15 [1,0,4,9,11,6,8,0,7,3,2] [] [] t206438 = true := by
  dsimp only [t206438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209798_ok,t209799_ok,t209800_ok]
  decide +kernel
def t206437 : CertTree := (.branch false t209795 [(4,t209796),(8,t209797)])
theorem t206437_ok : checkTreeNode 12 85 15 [1,9,4,8,0,6,11,7,0,3,2] [] [] t206437 = true := by
  dsimp only [t206437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209795_ok,t209796_ok,t209797_ok]
  decide +kernel
def t206436 : CertTree := (.conflictDup 5 7 8 10)
theorem t206436_ok : checkTreeNode 12 85 15 [1,8,4,0,10,6,11,7,14,3,2] [] [] t206436 = true := by
  decide +kernel
def t206435 : CertTree := (.conflictDup 2 4 6 8)
theorem t206435_ok : checkTreeNode 12 85 15 [1,8,4,14,10,6,11,7,0,3,2] [] [] t206435 = true := by
  decide +kernel
def t206434 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206434_ok : checkTreeNode 12 85 15 [1,8,4,0,10,6,11,7,0,3,2] [14] [] t206434 = true := by
  decide +kernel
def t206433 : CertTree := (.conflictDup 0 4 7 10)
theorem t206433_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,0,7,14,3,2] [] [] t206433 = true := by
  decide +kernel
def t206432 : CertTree := (.conflictDup 3 5 6 8)
theorem t206432_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,14,7,0,3,2] [] [] t206432 = true := by
  decide +kernel
def t206431 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206431_ok : checkTreeNode 12 85 15 [1,8,4,11,10,6,0,7,0,3,2] [14] [] t206431 = true := by
  decide +kernel
def t206430 : CertTree := (.branch false t209792 [(4,t209793),(8,t209794)])
theorem t206430_ok : checkTreeNode 12 85 15 [1,8,4,10,0,6,11,7,0,3,2] [] [] t206430 = true := by
  dsimp only [t206430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209792_ok,t209793_ok,t209794_ok]
  decide +kernel
def t206429 : CertTree := (.branch false t209789 [(6,t209790),(8,t209791)])
theorem t206429_ok : checkTreeNode 12 85 15 [1,8,4,10,11,6,0,7,0,3,2] [] [] t206429 = true := by
  dsimp only [t206429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209789_ok,t209790_ok,t209791_ok]
  decide +kernel
def t206428 : CertTree := (.conflictDup 5 7 8 11)
theorem t206428_ok : checkTreeNode 12 85 15 [1,7,4,0,10,6,13,9,14,3,2] [] [] t206428 = true := by
  decide +kernel
def t206427 : CertTree := (.conflictDup 2 5 5 8)
theorem t206427_ok : checkTreeNode 12 85 15 [1,7,4,14,10,6,13,9,0,3,2] [] [] t206427 = true := by
  decide +kernel
def t206426 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206426_ok : checkTreeNode 12 85 15 [1,7,4,0,10,6,13,9,0,3,2] [14] [] t206426 = true := by
  decide +kernel
def t206425 : CertTree := (.conflictDup 2 4 8 10)
theorem t206425_ok : checkTreeNode 12 85 15 [1,7,4,13,10,6,0,9,14,3,2] [] [] t206425 = true := by
  decide +kernel
def t206424 : CertTree := (.conflictDup 3 5 6 8)
theorem t206424_ok : checkTreeNode 12 85 15 [1,7,4,13,10,6,14,9,0,3,2] [] [] t206424 = true := by
  decide +kernel
def t206423 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206423_ok : checkTreeNode 12 85 15 [1,7,4,13,10,6,0,9,0,3,2] [14] [] t206423 = true := by
  decide +kernel
def t196996 : CertTree := (.advance 5 7 t206438)
theorem t196996_ok : checkTreeNode 12 85 14 [1,0,4,9,11,6,8,0,7,3,2] [] [] t196996 = true := by
  dsimp only [t196996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206438_ok]
  decide +kernel
def t196995 : CertTree := (.advance 0 3 t206437)
theorem t196995_ok : checkTreeNode 12 85 14 [1,9,4,8,0,6,11,7,0,3,2] [] [] t196995 = true := by
  dsimp only [t196995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206437_ok]
  decide +kernel
def t196994 : CertTree := (.branch false t206434 [(3,t206435),(8,t206436)])
theorem t196994_ok : checkTreeNode 12 85 14 [1,8,4,0,10,6,11,7,0,3,2] [] [] t196994 = true := by
  dsimp only [t196994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206434_ok,t206435_ok,t206436_ok]
  decide +kernel
def t196993 : CertTree := (.branch false t206431 [(6,t206432),(8,t206433)])
theorem t196993_ok : checkTreeNode 12 85 14 [1,8,4,11,10,6,0,7,0,3,2] [] [] t196993 = true := by
  dsimp only [t196993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206431_ok,t206432_ok,t206433_ok]
  decide +kernel
def t196992 : CertTree := (.advance 2 4 t206430)
theorem t196992_ok : checkTreeNode 12 85 14 [1,8,4,10,0,6,11,7,0,3,2] [] [] t196992 = true := by
  dsimp only [t196992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206430_ok]
  decide +kernel
def t196991 : CertTree := (.advance 2 4 t206429)
theorem t196991_ok : checkTreeNode 12 85 14 [1,8,4,10,11,6,0,7,0,3,2] [] [] t196991 = true := by
  dsimp only [t196991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206429_ok]
  decide +kernel
def t196990 : CertTree := (.conflictDup 4 6 8 10)
theorem t196990_ok : checkTreeNode 12 85 14 [1,7,4,0,10,6,0,9,13,3,2] [] [] t196990 = true := by
  decide +kernel
def t196989 : CertTree := (.branch false t206426 [(3,t206427),(8,t206428)])
theorem t196989_ok : checkTreeNode 12 85 14 [1,7,4,0,10,6,13,9,0,3,2] [] [] t196989 = true := by
  dsimp only [t196989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206426_ok,t206427_ok,t206428_ok]
  decide +kernel
def t196988 : CertTree := (.branch false t206423 [(6,t206424),(8,t206425)])
theorem t196988_ok : checkTreeNode 12 85 14 [1,7,4,13,10,6,0,9,0,3,2] [] [] t196988 = true := by
  dsimp only [t196988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206423_ok,t206424_ok,t206425_ok]
  decide +kernel
def t196987 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t196987_ok : checkTreeNode 12 85 14 [1,7,4,0,10,6,0,9,0,3,2] [13] [] t196987 = true := by
  decide +kernel
def t177038 : CertTree := (.advance 2 4 t196996)
theorem t177038_ok : checkTreeNode 12 85 13 [1,0,4,9,11,6,8,0,7,3,2] [] [] t177038 = true := by
  dsimp only [t177038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196996_ok]
  decide +kernel
def t177037 : CertTree := (.advance 1 3 t196995)
theorem t177037_ok : checkTreeNode 12 85 13 [1,9,4,8,0,6,11,7,0,3,2] [] [] t177037 = true := by
  dsimp only [t177037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196995_ok]
  decide +kernel
def t177036 : CertTree := (.advance 0 3 t196994)
theorem t177036_ok : checkTreeNode 12 85 13 [1,8,4,0,10,6,11,7,0,3,2] [] [] t177036 = true := by
  dsimp only [t177036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196994_ok]
  decide +kernel
def t177035 : CertTree := (.advance 0 3 t196993)
theorem t177035_ok : checkTreeNode 12 85 13 [1,8,4,11,10,6,0,7,0,3,2] [] [] t177035 = true := by
  dsimp only [t177035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196993_ok]
  decide +kernel
def t177034 : CertTree := (.advance 0 3 t196992)
theorem t177034_ok : checkTreeNode 12 85 13 [1,8,4,10,0,6,11,7,0,3,2] [] [] t177034 = true := by
  dsimp only [t177034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196992_ok]
  decide +kernel
def t177033 : CertTree := (.advance 0 3 t196991)
theorem t177033_ok : checkTreeNode 12 85 13 [1,8,4,10,11,6,0,7,0,3,2] [] [] t177033 = true := by
  dsimp only [t177033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196991_ok]
  decide +kernel
def t177032 : CertTree := (.branch false t196987 [(3,t196988),(6,t196989),(8,t196990)])
theorem t177032_ok : checkTreeNode 12 85 13 [1,7,4,0,10,6,0,9,0,3,2] [] [] t177032 = true := by
  dsimp only [t177032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196987_ok,t196988_ok,t196989_ok,t196990_ok]
  decide +kernel
def t143957 : CertTree := (.conflictDup 4 7 7 11)
theorem t143957_ok : checkTreeNode 12 85 12 [1,0,4,0,9,6,8,11,7,3,2] [] [] t143957 = true := by
  decide +kernel
def t143956 : CertTree := (.conflictDup 2 4 4 6)
theorem t143956_ok : checkTreeNode 12 85 12 [1,0,4,11,9,6,8,0,7,3,2] [] [] t143956 = true := by
  decide +kernel
def t143955 : CertTree := (.conflictDup 0 2 8 11)
theorem t143955_ok : checkTreeNode 12 85 12 [1,11,4,0,9,6,8,0,7,3,2] [] [] t143955 = true := by
  decide +kernel
def t143954 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t143954_ok : checkTreeNode 12 85 12 [1,0,4,0,9,6,8,0,7,3,2] [11] [] t143954 = true := by
  decide +kernel
def t143953 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143953_ok : checkTreeNode 12 85 12 [1,0,4,9,0,6,8,11,7,3,2] [] [] t143953 = true := by
  decide +kernel
def t143952 : CertTree := (.advance 8 11 t177038)
theorem t143952_ok : checkTreeNode 12 85 12 [1,0,4,9,11,6,8,0,7,3,2] [] [] t143952 = true := by
  dsimp only [t143952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177038_ok]
  decide +kernel
def t143951 : CertTree := (.conflictDup 0 2 8 11)
theorem t143951_ok : checkTreeNode 12 85 12 [1,11,4,9,0,6,8,0,7,3,2] [] [] t143951 = true := by
  decide +kernel
def t143950 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t143950_ok : checkTreeNode 12 85 12 [1,0,4,9,0,6,8,0,7,3,2] [11] [] t143950 = true := by
  decide +kernel
def t143949 : CertTree := (.conflictDup 4 7 7 11)
theorem t143949_ok : checkTreeNode 12 85 12 [1,0,4,0,8,6,9,11,7,3,2] [] [] t143949 = true := by
  decide +kernel
def t143948 : CertTree := (.conflictDup 2 4 5 7)
theorem t143948_ok : checkTreeNode 12 85 12 [1,0,4,11,8,6,9,0,7,3,2] [] [] t143948 = true := by
  decide +kernel
def t143947 : CertTree := (.conflictDup 0 2 8 11)
theorem t143947_ok : checkTreeNode 12 85 12 [1,11,4,0,8,6,9,0,7,3,2] [] [] t143947 = true := by
  decide +kernel
def t143946 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t143946_ok : checkTreeNode 12 85 12 [1,0,4,0,8,6,9,0,7,3,2] [11] [] t143946 = true := by
  decide +kernel
def t143945 : CertTree := (.conflictDup 0 3 8 10)
theorem t143945_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,0,7,11,3,2] [] [] t143945 = true := by
  decide +kernel
def t143944 : CertTree := (.advance 2 4 t177037)
theorem t143944_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,11,7,0,3,2] [] [] t143944 = true := by
  dsimp only [t143944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177037_ok]
  decide +kernel
def t143943 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t143943_ok : checkTreeNode 12 85 12 [1,9,4,8,11,6,0,7,0,3,2] [] [] t143943 = true := by
  decide +kernel
def t143942 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143942_ok : checkTreeNode 12 85 12 [1,9,4,8,0,6,0,7,0,3,2] [11] [] t143942 = true := by
  decide +kernel
def t143941 : CertTree := (.conflictDup 5 7 8 11)
theorem t143941_ok : checkTreeNode 12 85 12 [1,8,4,0,0,6,10,7,11,3,2] [] [] t143941 = true := by
  decide +kernel
def t143940 : CertTree := (.conflictDup 4 6 6 8)
theorem t143940_ok : checkTreeNode 12 85 12 [1,8,4,0,11,6,10,7,0,3,2] [] [] t143940 = true := by
  decide +kernel
def t143939 : CertTree := (.conflictDup 1 4 5 8)
theorem t143939_ok : checkTreeNode 12 85 12 [1,8,4,11,0,6,10,7,0,3,2] [] [] t143939 = true := by
  decide +kernel
def t143938 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t143938_ok : checkTreeNode 12 85 12 [1,8,4,0,0,6,10,7,0,3,2] [11] [] t143938 = true := by
  decide +kernel
def t143937 : CertTree := (.conflictDup 4 6 8 11)
theorem t143937_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,7,11,3,2] [] [] t143937 = true := by
  decide +kernel
def t143936 : CertTree := (.advance 1 3 t177036)
theorem t143936_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,11,7,0,3,2] [] [] t143936 = true := by
  dsimp only [t143936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177036_ok]
  decide +kernel
def t143935 : CertTree := (.advance 1 3 t177035)
theorem t143935_ok : checkTreeNode 12 85 12 [1,8,4,11,10,6,0,7,0,3,2] [] [] t143935 = true := by
  dsimp only [t143935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177035_ok]
  decide +kernel
def t143934 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143934_ok : checkTreeNode 12 85 12 [1,8,4,0,10,6,0,7,0,3,2] [11] [] t143934 = true := by
  decide +kernel
def t143933 : CertTree := (.conflictDup 2 4 8 10)
theorem t143933_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,0,7,11,3,2] [] [] t143933 = true := by
  decide +kernel
def t143932 : CertTree := (.advance 1 3 t177034)
theorem t143932_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,11,7,0,3,2] [] [] t143932 = true := by
  dsimp only [t143932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177034_ok]
  decide +kernel
def t143931 : CertTree := (.advance 1 3 t177033)
theorem t143931_ok : checkTreeNode 12 85 12 [1,8,4,10,11,6,0,7,0,3,2] [] [] t143931 = true := by
  dsimp only [t143931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177033_ok]
  decide +kernel
def t143930 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143930_ok : checkTreeNode 12 85 12 [1,8,4,10,0,6,0,7,0,3,2] [11] [] t143930 = true := by
  decide +kernel
def t143929 : CertTree := (.advance 0 3 t177032)
theorem t143929_ok : checkTreeNode 12 85 12 [1,7,4,0,10,6,0,9,0,3,2] [] [] t143929 = true := by
  dsimp only [t143929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177032_ok]
  decide +kernel
def t104962 : CertTree := (.branch false t143954 [(1,t143955),(3,t143956),(7,t143957)])
theorem t104962_ok : checkTreeNode 12 85 11 [1,0,4,0,9,6,8,0,7,3,2] [] [] t104962 = true := by
  dsimp only [t104962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143954_ok,t143955_ok,t143956_ok,t143957_ok]
  decide +kernel
def t104961 : CertTree := (.branch false t143950 [(1,t143951),(4,t143952),(7,t143953)])
theorem t104961_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,0,7,3,2] [] [] t104961 = true := by
  dsimp only [t104961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143950_ok,t143951_ok,t143952_ok,t143953_ok]
  decide +kernel
def t104960 : CertTree := (.branch false t143946 [(1,t143947),(3,t143948),(7,t143949)])
theorem t104960_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,0,7,3,2] [] [] t104960 = true := by
  dsimp only [t104960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143946_ok,t143947_ok,t143948_ok,t143949_ok]
  decide +kernel
def t104959 : CertTree := (.conflictDup 6 8 8 11)
theorem t104959_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,7,10,3,2] [] [] t104959 = true := by
  decide +kernel
def t104958 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t104958_ok : checkTreeNode 12 85 11 [1,0,4,9,10,6,8,7,0,3,2] [] [] t104958 = true := by
  decide +kernel
def t104957 : CertTree := (.conflictDup 0 3 6 8)
theorem t104957_ok : checkTreeNode 12 85 11 [1,10,4,9,0,6,8,7,0,3,2] [] [] t104957 = true := by
  decide +kernel
def t104956 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104956_ok : checkTreeNode 12 85 11 [1,0,4,9,0,6,8,7,0,3,2] [10] [] t104956 = true := by
  decide +kernel
def t104955 : CertTree := (.conflictDup 5 7 8 11)
theorem t104955_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,7,10,3,2] [] [] t104955 = true := by
  decide +kernel
def t104954 : CertTree := (.conflictDup 2 5 5 8)
theorem t104954_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,9,7,0,3,2] [] [] t104954 = true := by
  decide +kernel
def t104953 : CertTree := (.conflictDup 0 3 5 7)
theorem t104953_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,9,7,0,3,2] [] [] t104953 = true := by
  decide +kernel
def t104952 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104952_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,9,7,0,3,2] [10] [] t104952 = true := by
  decide +kernel
def t104951 : CertTree := (.conflictDup 5 7 8 11)
theorem t104951_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,9,7,10,3,2] [] [] t104951 = true := by
  decide +kernel
def t104950 : CertTree := (.conflictDup 4 6 6 8)
theorem t104950_ok : checkTreeNode 12 85 11 [1,0,4,8,10,6,9,7,0,3,2] [] [] t104950 = true := by
  decide +kernel
def t104949 : CertTree := (.conflictDup 1 4 5 8)
theorem t104949_ok : checkTreeNode 12 85 11 [1,10,4,8,0,6,9,7,0,3,2] [] [] t104949 = true := by
  decide +kernel
def t104948 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104948_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,9,7,0,3,2] [10] [] t104948 = true := by
  decide +kernel
def t104947 : CertTree := (.branch false t143942 [(4,t143943),(6,t143944),(8,t143945)])
theorem t104947_ok : checkTreeNode 12 85 11 [1,9,4,8,0,6,0,7,0,3,2] [] [] t104947 = true := by
  dsimp only [t104947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143942_ok,t143943_ok,t143944_ok,t143945_ok]
  decide +kernel
def t104946 : CertTree := (.conflictDup 0 3 8 10)
theorem t104946_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,7,10,3,2] [] [] t104946 = true := by
  decide +kernel
def t104945 : CertTree := (.branch false t143938 [(3,t143939),(4,t143940),(8,t143941)])
theorem t104945_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,10,7,0,3,2] [] [] t104945 = true := by
  dsimp only [t104945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143938_ok,t143939_ok,t143940_ok,t143941_ok]
  decide +kernel
def t104944 : CertTree := (.branch false t143934 [(3,t143935),(6,t143936),(8,t143937)])
theorem t104944_ok : checkTreeNode 12 85 11 [1,8,4,0,10,6,0,7,0,3,2] [] [] t104944 = true := by
  dsimp only [t104944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143934_ok,t143935_ok,t143936_ok,t143937_ok]
  decide +kernel
def t104943 : CertTree := (.branch false t143930 [(4,t143931),(6,t143932),(8,t143933)])
theorem t104943_ok : checkTreeNode 12 85 11 [1,8,4,10,0,6,0,7,0,3,2] [] [] t104943 = true := by
  dsimp only [t104943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143930_ok,t143931_ok,t143932_ok,t143933_ok]
  decide +kernel
def t104942 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t104942_ok : checkTreeNode 12 85 11 [1,8,4,0,0,6,0,7,0,3,2] [10] [] t104942 = true := by
  decide +kernel
def t104941 : CertTree := (.conflictDup 5 7 8 10)
theorem t104941_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,7,9,10,3,2] [] [] t104941 = true := by
  decide +kernel
def t104940 : CertTree := (.conflictDup 2 5 5 8)
theorem t104940_ok : checkTreeNode 12 85 11 [1,0,4,10,8,6,7,9,0,3,2] [] [] t104940 = true := by
  decide +kernel
def t104939 : CertTree := (.conflictDup 1 3 4 6)
theorem t104939_ok : checkTreeNode 12 85 11 [1,10,4,0,8,6,7,9,0,3,2] [] [] t104939 = true := by
  decide +kernel
def t104938 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104938_ok : checkTreeNode 12 85 11 [1,0,4,0,8,6,7,9,0,3,2] [10] [] t104938 = true := by
  decide +kernel
def t104937 : CertTree := (.conflictDup 5 7 8 10)
theorem t104937_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,7,9,10,3,2] [] [] t104937 = true := by
  decide +kernel
def t104936 : CertTree := (.conflictDup 4 6 6 8)
theorem t104936_ok : checkTreeNode 12 85 11 [1,0,4,8,10,6,7,9,0,3,2] [] [] t104936 = true := by
  decide +kernel
def t104935 : CertTree := (.conflictDup 1 4 5 8)
theorem t104935_ok : checkTreeNode 12 85 11 [1,10,4,8,0,6,7,9,0,3,2] [] [] t104935 = true := by
  decide +kernel
def t104934 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104934_ok : checkTreeNode 12 85 11 [1,0,4,8,0,6,7,9,0,3,2] [10] [] t104934 = true := by
  decide +kernel
def t104933 : CertTree := (.conflictDup 5 7 8 11)
theorem t104933_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,9,8,10,3,2] [] [] t104933 = true := by
  decide +kernel
def t104932 : CertTree := (.conflictDup 3 5 6 8)
theorem t104932_ok : checkTreeNode 12 85 11 [1,0,4,10,7,6,9,8,0,3,2] [] [] t104932 = true := by
  decide +kernel
def t104931 : CertTree := (.conflictDup 0 3 5 7)
theorem t104931_ok : checkTreeNode 12 85 11 [1,10,4,0,7,6,9,8,0,3,2] [] [] t104931 = true := by
  decide +kernel
def t104930 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104930_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,9,8,0,3,2] [10] [] t104930 = true := by
  decide +kernel
def t104929 : CertTree := (.conflictDup 4 6 8 10)
theorem t104929_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,8,9,10,3,2] [] [] t104929 = true := by
  decide +kernel
def t104928 : CertTree := (.conflictDup 3 5 6 8)
theorem t104928_ok : checkTreeNode 12 85 11 [1,0,4,10,7,6,8,9,0,3,2] [] [] t104928 = true := by
  decide +kernel
def t104927 : CertTree := (.conflictDup 1 3 5 7)
theorem t104927_ok : checkTreeNode 12 85 11 [1,10,4,0,7,6,8,9,0,3,2] [] [] t104927 = true := by
  decide +kernel
def t104926 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104926_ok : checkTreeNode 12 85 11 [1,0,4,0,7,6,8,9,0,3,2] [10] [] t104926 = true := by
  decide +kernel
def t104925 : CertTree := (.conflictDup 5 7 8 11)
theorem t104925_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,9,8,10,3,2] [] [] t104925 = true := by
  decide +kernel
def t104924 : CertTree := (.conflictDup 3 5 6 8)
theorem t104924_ok : checkTreeNode 12 85 11 [1,0,4,7,10,6,9,8,0,3,2] [] [] t104924 = true := by
  decide +kernel
def t104923 : CertTree := (.conflictDup 0 3 5 7)
theorem t104923_ok : checkTreeNode 12 85 11 [1,10,4,7,0,6,9,8,0,3,2] [] [] t104923 = true := by
  decide +kernel
def t104922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104922_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,9,8,0,3,2] [10] [] t104922 = true := by
  decide +kernel
def t104921 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t104921_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,8,9,10,3,2] [] [] t104921 = true := by
  decide +kernel
def t104920 : CertTree := (.conflictDup 3 5 6 8)
theorem t104920_ok : checkTreeNode 12 85 11 [1,0,4,7,10,6,8,9,0,3,2] [] [] t104920 = true := by
  decide +kernel
def t104919 : CertTree := (.conflictDup 1 3 5 7)
theorem t104919_ok : checkTreeNode 12 85 11 [1,10,4,7,0,6,8,9,0,3,2] [] [] t104919 = true := by
  decide +kernel
def t104918 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t104918_ok : checkTreeNode 12 85 11 [1,0,4,7,0,6,8,9,0,3,2] [10] [] t104918 = true := by
  decide +kernel
def t104917 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t104917_ok : checkTreeNode 12 85 11 [1,7,4,0,0,6,0,9,10,3,2] [] [] t104917 = true := by
  decide +kernel
def t104916 : CertTree := (.dual 10000 [(3333,p 0xb4a46922106),(3334,p 0x162108)] [])
theorem t104916_ok : checkTreeNode 12 85 11 [1,7,4,0,0,6,10,9,0,3,2] [] [] t104916 = true := by
  decide +kernel
def t104915 : CertTree := (.advance 1 3 t143929)
theorem t104915_ok : checkTreeNode 12 85 11 [1,7,4,0,10,6,0,9,0,3,2] [] [] t104915 = true := by
  dsimp only [t104915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143929_ok]
  decide +kernel
def t104914 : CertTree := (.dual 1 [(1,p 0x12948739c294a)] [])
theorem t104914_ok : checkTreeNode 12 85 11 [1,7,4,10,0,6,0,9,0,3,2] [] [] t104914 = true := by
  decide +kernel
def t104913 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t104913_ok : checkTreeNode 12 85 11 [1,7,4,0,0,6,0,9,0,3,2] [10] [] t104913 = true := by
  decide +kernel
def t67197 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t67197_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,9,7,3,2] [] [] t67197 = true := by
  decide +kernel
def t67196 : CertTree := (.advance 8 10 t104962)
theorem t67196_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,8,0,7,3,2] [] [] t67196 = true := by
  dsimp only [t67196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104962_ok]
  decide +kernel
def t67195 : CertTree := (.advance 8 10 t104961)
theorem t67195_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,8,0,7,3,2] [] [] t67195 = true := by
  dsimp only [t67195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104961_ok]
  decide +kernel
def t67194 : CertTree := (.conflictDup 0 2 8 10)
theorem t67194_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,8,0,7,3,2] [] [] t67194 = true := by
  decide +kernel
def t67193 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t67193_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,0,7,3,2] [9] [] t67193 = true := by
  decide +kernel
def t67192 : CertTree := (.dual 16 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728b14830e1882),(1,p 0x88e730b14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t67192_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,9,7,3,2] [] [] t67192 = true := by
  decide +kernel
def t67191 : CertTree := (.advance 8 10 t104960)
theorem t67191_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,9,0,7,3,2] [] [] t67191 = true := by
  dsimp only [t67191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104960_ok]
  decide +kernel
def t67190 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(833,p 0x99e39cc1ce50e1882),(833,p 0x39ce)] [])
theorem t67190_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,0,0,7,3,2] [] [] t67190 = true := by
  decide +kernel
def t67189 : CertTree := (.conflictDup 0 2 8 10)
theorem t67189_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,0,0,7,3,2] [] [] t67189 = true := by
  decide +kernel
def t67188 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t67188_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,0,7,3,2] [9] [] t67188 = true := by
  decide +kernel
def t67187 : CertTree := (.conflictDup 5 7 8 11)
theorem t67187_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,7,9,3,2] [] [] t67187 = true := by
  decide +kernel
def t67186 : CertTree := (.conflictDup 4 6 6 8)
theorem t67186_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,8,7,0,3,2] [] [] t67186 = true := by
  decide +kernel
def t67185 : CertTree := (.branch false t104956 [(1,t104957),(4,t104958),(8,t104959)])
theorem t67185_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,8,7,0,3,2] [] [] t67185 = true := by
  dsimp only [t67185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104956_ok,t104957_ok,t104958_ok,t104959_ok]
  decide +kernel
def t67184 : CertTree := (.conflictDup 0 3 5 7)
theorem t67184_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,8,7,0,3,2] [] [] t67184 = true := by
  decide +kernel
def t67183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t67183_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,8,7,0,3,2] [9] [] t67183 = true := by
  decide +kernel
def t67182 : CertTree := (.conflictDup 4 6 8 11)
theorem t67182_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,7,9,3,2] [] [] t67182 = true := by
  decide +kernel
def t67181 : CertTree := (.branch false t104952 [(1,t104953),(3,t104954),(8,t104955)])
theorem t67181_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,9,7,0,3,2] [] [] t67181 = true := by
  dsimp only [t67181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104952_ok,t104953_ok,t104954_ok,t104955_ok]
  decide +kernel
def t67180 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67180_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,0,7,0,3,2] [] [] t67180 = true := by
  decide +kernel
def t67179 : CertTree := (.conflictDup 0 3 4 6)
theorem t67179_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,0,7,0,3,2] [] [] t67179 = true := by
  decide +kernel
def t67178 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67178_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,0,7,0,3,2] [9] [] t67178 = true := by
  decide +kernel
def t67177 : CertTree := (.conflictDup 2 4 8 10)
theorem t67177_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,0,7,9,3,2] [] [] t67177 = true := by
  decide +kernel
def t67176 : CertTree := (.branch false t104948 [(1,t104949),(4,t104950),(8,t104951)])
theorem t67176_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,9,7,0,3,2] [] [] t67176 = true := by
  dsimp only [t67176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104948_ok,t104949_ok,t104950_ok,t104951_ok]
  decide +kernel
def t67175 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67175_ok : checkTreeNode 12 85 10 [1,0,4,8,9,6,0,7,0,3,2] [] [] t67175 = true := by
  decide +kernel
def t67174 : CertTree := (.advance 0 2 t104947)
theorem t67174_ok : checkTreeNode 12 85 10 [1,9,4,8,0,6,0,7,0,3,2] [] [] t67174 = true := by
  dsimp only [t67174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104947_ok]
  decide +kernel
def t67173 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67173_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,0,7,0,3,2] [9] [] t67173 = true := by
  decide +kernel
def t67172 : CertTree := (.branch false t104942 [(3,t104943),(4,t104944),(6,t104945),(8,t104946)])
theorem t67172_ok : checkTreeNode 12 85 10 [1,8,4,0,0,6,0,7,0,3,2] [] [] t67172 = true := by
  dsimp only [t67172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104942_ok,t104943_ok,t104944_ok,t104945_ok,t104946_ok]
  decide +kernel
def t67171 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t67171_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,7,8,9,3,2] [] [] t67171 = true := by
  decide +kernel
def t67170 : CertTree := (.conflictDup 4 6 6 8)
theorem t67170_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,7,8,0,3,2] [] [] t67170 = true := by
  decide +kernel
def t67169 : CertTree := (.conflictDup 2 4 5 7)
theorem t67169_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,7,8,0,3,2] [] [] t67169 = true := by
  decide +kernel
def t67168 : CertTree := (.conflictDup 1 3 5 7)
theorem t67168_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,7,8,0,3,2] [] [] t67168 = true := by
  decide +kernel
def t67167 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t67167_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,7,8,0,3,2] [9] [] t67167 = true := by
  decide +kernel
def t67166 : CertTree := (.conflictDup 4 6 8 11)
theorem t67166_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,7,0,9,3,2] [] [] t67166 = true := by
  decide +kernel
def t67165 : CertTree := (.branch false t104938 [(1,t104939),(3,t104940),(8,t104941)])
theorem t67165_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,7,9,0,3,2] [] [] t67165 = true := by
  dsimp only [t67165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104938_ok,t104939_ok,t104940_ok,t104941_ok]
  decide +kernel
def t67164 : CertTree := (.conflictDup 2 4 5 7)
theorem t67164_ok : checkTreeNode 12 85 10 [1,0,4,9,8,6,7,0,0,3,2] [] [] t67164 = true := by
  decide +kernel
def t67163 : CertTree := (.conflictDup 1 3 5 7)
theorem t67163_ok : checkTreeNode 12 85 10 [1,9,4,0,8,6,7,0,0,3,2] [] [] t67163 = true := by
  decide +kernel
def t67162 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67162_ok : checkTreeNode 12 85 10 [1,0,4,0,8,6,7,0,0,3,2] [9] [] t67162 = true := by
  decide +kernel
def t67161 : CertTree := (.conflictDup 2 4 8 10)
theorem t67161_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,7,0,9,3,2] [] [] t67161 = true := by
  decide +kernel
def t67160 : CertTree := (.branch false t104934 [(1,t104935),(4,t104936),(8,t104937)])
theorem t67160_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,7,9,0,3,2] [] [] t67160 = true := by
  dsimp only [t67160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104934_ok,t104935_ok,t104936_ok,t104937_ok]
  decide +kernel
def t67159 : CertTree := (.dual 6 [(1,p 0xbae420e2106122082)] [])
theorem t67159_ok : checkTreeNode 12 85 10 [1,0,4,8,9,6,7,0,0,3,2] [] [] t67159 = true := by
  decide +kernel
def t67158 : CertTree := (.conflictDup 1 3 5 7)
theorem t67158_ok : checkTreeNode 12 85 10 [1,9,4,8,0,6,7,0,0,3,2] [] [] t67158 = true := by
  decide +kernel
def t67157 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67157_ok : checkTreeNode 12 85 10 [1,0,4,8,0,6,7,0,0,3,2] [9] [] t67157 = true := by
  decide +kernel
def t67156 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t67156_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,0,8,9,3,2] [] [] t67156 = true := by
  decide +kernel
def t67155 : CertTree := (.branch false t104930 [(1,t104931),(3,t104932),(8,t104933)])
theorem t67155_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,9,8,0,3,2] [] [] t67155 = true := by
  dsimp only [t67155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104930_ok,t104931_ok,t104932_ok,t104933_ok]
  decide +kernel
def t67154 : CertTree := (.conflictDup 2 4 4 6)
theorem t67154_ok : checkTreeNode 12 85 10 [1,0,4,9,7,6,0,8,0,3,2] [] [] t67154 = true := by
  decide +kernel
def t67153 : CertTree := (.conflictDup 1 3 4 6)
theorem t67153_ok : checkTreeNode 12 85 10 [1,9,4,0,7,6,0,8,0,3,2] [] [] t67153 = true := by
  decide +kernel
def t67152 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67152_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,0,8,0,3,2] [9] [] t67152 = true := by
  decide +kernel
def t67151 : CertTree := (.conflictDup 5 7 8 11)
theorem t67151_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,8,0,9,3,2] [] [] t67151 = true := by
  decide +kernel
def t67150 : CertTree := (.branch false t104926 [(1,t104927),(3,t104928),(8,t104929)])
theorem t67150_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,8,9,0,3,2] [] [] t67150 = true := by
  dsimp only [t67150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104926_ok,t104927_ok,t104928_ok,t104929_ok]
  decide +kernel
def t67149 : CertTree := (.conflictDup 2 4 4 6)
theorem t67149_ok : checkTreeNode 12 85 10 [1,0,4,9,7,6,8,0,0,3,2] [] [] t67149 = true := by
  decide +kernel
def t67148 : CertTree := (.conflictDup 0 3 5 7)
theorem t67148_ok : checkTreeNode 12 85 10 [1,9,4,0,7,6,8,0,0,3,2] [] [] t67148 = true := by
  decide +kernel
def t67147 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67147_ok : checkTreeNode 12 85 10 [1,0,4,0,7,6,8,0,0,3,2] [9] [] t67147 = true := by
  decide +kernel
def t67146 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t67146_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,8,9,3,2] [] [] t67146 = true := by
  decide +kernel
def t67145 : CertTree := (.branch false t104922 [(1,t104923),(4,t104924),(8,t104925)])
theorem t67145_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,9,8,0,3,2] [] [] t67145 = true := by
  dsimp only [t67145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104922_ok,t104923_ok,t104924_ok,t104925_ok]
  decide +kernel
def t67144 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67144_ok : checkTreeNode 12 85 10 [1,0,4,7,9,6,0,8,0,3,2] [] [] t67144 = true := by
  decide +kernel
def t67143 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t67143_ok : checkTreeNode 12 85 10 [1,9,4,7,0,6,0,8,0,3,2] [] [] t67143 = true := by
  decide +kernel
def t67142 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67142_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,0,8,0,3,2] [9] [] t67142 = true := by
  decide +kernel
def t67141 : CertTree := (.conflictDup 5 7 8 11)
theorem t67141_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,8,0,9,3,2] [] [] t67141 = true := by
  decide +kernel
def t67140 : CertTree := (.branch false t104918 [(1,t104919),(4,t104920),(8,t104921)])
theorem t67140_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,8,9,0,3,2] [] [] t67140 = true := by
  dsimp only [t67140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104918_ok,t104919_ok,t104920_ok,t104921_ok]
  decide +kernel
def t67139 : CertTree := (.dual 10002 [(357,p 0x175c841c420c2105122082),(1072,p 0xbae420e2106122082),(357,p 0x5d321070e1882)] [])
theorem t67139_ok : checkTreeNode 12 85 10 [1,0,4,7,9,6,8,0,0,3,2] [] [] t67139 = true := by
  decide +kernel
def t67138 : CertTree := (.conflictDup 0 3 5 7)
theorem t67138_ok : checkTreeNode 12 85 10 [1,9,4,7,0,6,8,0,0,3,2] [] [] t67138 = true := by
  decide +kernel
def t67137 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t67137_ok : checkTreeNode 12 85 10 [1,0,4,7,0,6,8,0,0,3,2] [9] [] t67137 = true := by
  decide +kernel
def t67136 : CertTree := (.conflictDup 0 3 8 10)
theorem t67136_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,0,0,9,3,2] [] [] t67136 = true := by
  decide +kernel
def t67135 : CertTree := (.branch false t104913 [(3,t104914),(4,t104915),(6,t104916),(8,t104917)])
theorem t67135_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,0,9,0,3,2] [] [] t67135 = true := by
  dsimp only [t67135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104913_ok,t104914_ok,t104915_ok,t104916_ok,t104917_ok]
  decide +kernel
def t67134 : CertTree := (.dual 10000 [(3333,p 0x1744841c6922106),(3334,p 0x2108162108)] [])
theorem t67134_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,9,0,0,3,2] [] [] t67134 = true := by
  decide +kernel
def t67133 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t67133_ok : checkTreeNode 12 85 10 [1,7,4,0,9,6,0,0,0,3,2] [] [] t67133 = true := by
  decide +kernel
def t67132 : CertTree := (.dual 5 [(1,p 0x174d11ce61a2948),(1,p 0x4d13c7398314a)] [])
theorem t67132_ok : checkTreeNode 12 85 10 [1,7,4,9,0,6,0,0,0,3,2] [] [] t67132 = true := by
  decide +kernel
def t67131 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t67131_ok : checkTreeNode 12 85 10 [1,7,4,0,0,6,0,0,0,3,2] [9] [] t67131 = true := by
  decide +kernel
def t36170 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36170_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,8,7,3,2] [] [] t36170 = true := by
  decide +kernel
def t36169 : CertTree := (.branch false t67193 [(1,t67194),(3,t67195),(4,t67196),(7,t67197)])
theorem t36169_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,8,0,7,3,2] [] [] t36169 = true := by
  dsimp only [t36169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67193_ok,t67194_ok,t67195_ok,t67196_ok,t67197_ok]
  decide +kernel
def t36168 : CertTree := (.branch false t67188 [(1,t67189),(3,t67190),(6,t67191),(7,t67192)])
theorem t36168_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,0,0,7,3,2] [] [] t36168 = true := by
  dsimp only [t36168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67188_ok,t67189_ok,t67190_ok,t67191_ok,t67192_ok]
  decide +kernel
def t36167 : CertTree := (.conflictDup 2 4 8 11)
theorem t36167_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,0,0,7,3,2] [] [] t36167 = true := by
  decide +kernel
def t36166 : CertTree := (.conflictDup 1 3 8 11)
theorem t36166_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,0,0,7,3,2] [] [] t36166 = true := by
  decide +kernel
def t36165 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t36165_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,0,7,3,2] [8] [] t36165 = true := by
  decide +kernel
def t36164 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36164_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,7,8,3,2] [] [] t36164 = true := by
  decide +kernel
def t36163 : CertTree := (.branch false t67183 [(1,t67184),(3,t67185),(4,t67186),(8,t67187)])
theorem t36163_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,8,7,0,3,2] [] [] t36163 = true := by
  dsimp only [t36163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67183_ok,t67184_ok,t67185_ok,t67186_ok,t67187_ok]
  decide +kernel
def t36162 : CertTree := (.branch false t67178 [(1,t67179),(3,t67180),(6,t67181),(8,t67182)])
theorem t36162_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,0,7,0,3,2] [] [] t36162 = true := by
  dsimp only [t36162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67178_ok,t67179_ok,t67180_ok,t67181_ok,t67182_ok]
  decide +kernel
def t36161 : CertTree := (.branch false t67173 [(1,t67174),(4,t67175),(6,t67176),(8,t67177)])
theorem t36161_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,0,7,0,3,2] [] [] t36161 = true := by
  dsimp only [t36161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67173_ok,t67174_ok,t67175_ok,t67176_ok,t67177_ok]
  decide +kernel
def t36160 : CertTree := (.advance 0 2 t67172)
theorem t36160_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,0,7,0,3,2] [] [] t36160 = true := by
  dsimp only [t36160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67172_ok]
  decide +kernel
def t36159 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t36159_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,0,7,0,3,2] [8] [] t36159 = true := by
  decide +kernel
def t36158 : CertTree := (.conflictDup 5 7 8 11)
theorem t36158_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,7,0,8,3,2] [] [] t36158 = true := by
  decide +kernel
def t36157 : CertTree := (.branch false t67167 [(1,t67168),(3,t67169),(4,t67170),(8,t67171)])
theorem t36157_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,7,8,0,3,2] [] [] t36157 = true := by
  dsimp only [t36157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67167_ok,t67168_ok,t67169_ok,t67170_ok,t67171_ok]
  decide +kernel
def t36156 : CertTree := (.branch false t67162 [(1,t67163),(3,t67164),(7,t67165),(8,t67166)])
theorem t36156_ok : checkTreeNode 12 85 9 [1,0,4,0,8,6,7,0,0,3,2] [] [] t36156 = true := by
  dsimp only [t36156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67162_ok,t67163_ok,t67164_ok,t67165_ok,t67166_ok]
  decide +kernel
def t36155 : CertTree := (.branch false t67157 [(1,t67158),(4,t67159),(7,t67160),(8,t67161)])
theorem t36155_ok : checkTreeNode 12 85 9 [1,0,4,8,0,6,7,0,0,3,2] [] [] t36155 = true := by
  dsimp only [t36155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67157_ok,t67158_ok,t67159_ok,t67160_ok,t67161_ok]
  decide +kernel
def t36154 : CertTree := (.conflictDup 0 3 5 7)
theorem t36154_ok : checkTreeNode 12 85 9 [1,8,4,0,0,6,7,0,0,3,2] [] [] t36154 = true := by
  decide +kernel
def t36153 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t36153_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,7,0,0,3,2] [8] [] t36153 = true := by
  decide +kernel
def t36152 : CertTree := (.conflictDup 4 6 8 11)
theorem t36152_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,0,8,3,2] [] [] t36152 = true := by
  decide +kernel
def t36151 : CertTree := (.branch false t67152 [(1,t67153),(3,t67154),(6,t67155),(8,t67156)])
theorem t36151_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,8,0,3,2] [] [] t36151 = true := by
  dsimp only [t36151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67152_ok,t67153_ok,t67154_ok,t67155_ok,t67156_ok]
  decide +kernel
def t36150 : CertTree := (.branch false t67147 [(1,t67148),(3,t67149),(7,t67150),(8,t67151)])
theorem t36150_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,8,0,0,3,2] [] [] t36150 = true := by
  dsimp only [t36150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67147_ok,t67148_ok,t67149_ok,t67150_ok,t67151_ok]
  decide +kernel
def t36149 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t36149_ok : checkTreeNode 12 85 9 [1,0,4,8,7,6,0,0,0,3,2] [] [] t36149 = true := by
  decide +kernel
def t36148 : CertTree := (.conflictDup 0 3 4 6)
theorem t36148_ok : checkTreeNode 12 85 9 [1,8,4,0,7,6,0,0,0,3,2] [] [] t36148 = true := by
  decide +kernel
def t36147 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t36147_ok : checkTreeNode 12 85 9 [1,0,4,0,7,6,0,0,0,3,2] [8] [] t36147 = true := by
  decide +kernel
def t36146 : CertTree := (.conflictDup 2 4 8 10)
theorem t36146_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,0,8,3,2] [] [] t36146 = true := by
  decide +kernel
def t36145 : CertTree := (.branch false t67142 [(1,t67143),(4,t67144),(6,t67145),(8,t67146)])
theorem t36145_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,8,0,3,2] [] [] t36145 = true := by
  dsimp only [t36145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67142_ok,t67143_ok,t67144_ok,t67145_ok,t67146_ok]
  decide +kernel
def t36144 : CertTree := (.branch false t67137 [(1,t67138),(4,t67139),(7,t67140),(8,t67141)])
theorem t36144_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,8,0,0,3,2] [] [] t36144 = true := by
  dsimp only [t36144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67137_ok,t67138_ok,t67139_ok,t67140_ok,t67141_ok]
  decide +kernel
def t36143 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t36143_ok : checkTreeNode 12 85 9 [1,0,4,7,8,6,0,0,0,3,2] [] [] t36143 = true := by
  decide +kernel
def t36142 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t36142_ok : checkTreeNode 12 85 9 [1,8,4,7,0,6,0,0,0,3,2] [] [] t36142 = true := by
  decide +kernel
def t36141 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36141_ok : checkTreeNode 12 85 9 [1,0,4,7,0,6,0,0,0,3,2] [8] [] t36141 = true := by
  decide +kernel
def t36140 : CertTree := (.branch false t67131 [(3,t67132),(4,t67133),(6,t67134),(7,t67135),(8,t67136)])
theorem t36140_ok : checkTreeNode 12 85 9 [1,7,4,0,0,6,0,0,0,3,2] [] [] t36140 = true := by
  dsimp only [t36140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67131_ok,t67132_ok,t67133_ok,t67134_ok,t67135_ok,t67136_ok]
  decide +kernel
def t18386 : CertTree := (.branch false t36165 [(1,t36166),(3,t36167),(4,t36168),(6,t36169),(7,t36170)])
theorem t18386_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,0,7,3,2] [] [] t18386 = true := by
  dsimp only [t18386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36165_ok,t36166_ok,t36167_ok,t36168_ok,t36169_ok,t36170_ok]
  decide +kernel
def t18385 : CertTree := (.branch false t36159 [(1,t36160),(3,t36161),(4,t36162),(6,t36163),(8,t36164)])
theorem t18385_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,7,0,3,2] [] [] t18385 = true := by
  dsimp only [t18385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36159_ok,t36160_ok,t36161_ok,t36162_ok,t36163_ok,t36164_ok]
  decide +kernel
def t18384 : CertTree := (.branch false t36153 [(1,t36154),(3,t36155),(4,t36156),(7,t36157),(8,t36158)])
theorem t18384_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,7,0,0,3,2] [] [] t18384 = true := by
  dsimp only [t18384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36153_ok,t36154_ok,t36155_ok,t36156_ok,t36157_ok,t36158_ok]
  decide +kernel
def t18383 : CertTree := (.branch false t36147 [(1,t36148),(3,t36149),(6,t36150),(7,t36151),(8,t36152)])
theorem t18383_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,0,0,0,3,2] [] [] t18383 = true := by
  dsimp only [t18383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36147_ok,t36148_ok,t36149_ok,t36150_ok,t36151_ok,t36152_ok]
  decide +kernel
def t18382 : CertTree := (.branch false t36141 [(1,t36142),(4,t36143),(6,t36144),(7,t36145),(8,t36146)])
theorem t18382_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,0,0,0,3,2] [] [] t18382 = true := by
  dsimp only [t18382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36141_ok,t36142_ok,t36143_ok,t36144_ok,t36145_ok,t36146_ok]
  decide +kernel
def t18381 : CertTree := (.advance 0 2 t36140)
theorem t18381_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,0,0,0,3,2] [] [] t18381 = true := by
  dsimp only [t18381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36140_ok]
  decide +kernel
def t18380 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t18380_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,0,0,0,3,2] [7] [] t18380 = true := by
  decide +kernel
def t8608 : CertTree := (.branch false t18380 [(1,t18381),(3,t18382),(4,t18383),(6,t18384),(7,t18385),(8,t18386)])
theorem t8608_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,0,0,0,3,2] [] [] t8608 = true := by
  dsimp only [t8608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18380_ok,t18381_ok,t18382_ok,t18383_ok,t18384_ok,t18385_ok,t18386_ok]
  decide +kernel
end Pure12L85
