import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230273 : CertTree := (.conflictDup 3 5 6 8)
theorem t230273_ok : checkTreeNode 11 72 18 [2,11,3,17,1,7,12,6,4,5] [] [] t230273 = true := by
  decide +kernel
def t230272 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230272_ok : checkTreeNode 11 72 18 [2,11,3,0,1,7,12,6,4,5] [17] [] t230272 = true := by
  decide +kernel
def t229727 : CertTree := (.branch false t230272 [(3,t230273)])
theorem t229727_ok : checkTreeNode 11 72 17 [2,11,3,0,1,7,12,6,4,5] [] [] t229727 = true := by
  dsimp only [t229727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230272_ok,t230273_ok]
  decide +kernel
def t228281 : CertTree := (.advance 0 3 t229727)
theorem t228281_ok : checkTreeNode 11 72 16 [2,11,3,0,1,7,12,6,4,5] [] [] t228281 = true := by
  dsimp only [t228281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229727_ok]
  decide +kernel
def t225354 : CertTree := (.advance 7 10 t228281)
theorem t225354_ok : checkTreeNode 11 72 15 [2,11,3,0,1,7,12,6,4,5] [] [] t225354 = true := by
  dsimp only [t225354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228281_ok]
  decide +kernel
def t225353 : CertTree := (.conflictDup 4 7 7 10)
theorem t225353_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,14,12,4,5] [] [] t225353 = true := by
  decide +kernel
def t225352 : CertTree := (.conflictDup 3 6 7 10)
theorem t225352_ok : checkTreeNode 11 72 15 [2,8,3,14,1,6,0,12,4,5] [] [] t225352 = true := by
  decide +kernel
def t225351 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t225351_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,0,12,4,5] [14] [] t225351 = true := by
  decide +kernel
def t225350 : CertTree := (.conflictDup 5 7 7 9)
theorem t225350_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,12,14,4,5] [] [] t225350 = true := by
  decide +kernel
def t225349 : CertTree := (.conflictDup 2 5 5 7)
theorem t225349_ok : checkTreeNode 11 72 15 [2,8,3,14,1,6,12,0,4,5] [] [] t225349 = true := by
  decide +kernel
def t225348 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225348_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,12,0,4,5] [14] [] t225348 = true := by
  decide +kernel
def t219284 : CertTree := (.advance 1 3 t225354)
theorem t219284_ok : checkTreeNode 11 72 14 [2,11,3,0,1,7,12,6,4,5] [] [] t219284 = true := by
  dsimp only [t219284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225354_ok]
  decide +kernel
def t219283 : CertTree := (.branch false t225351 [(3,t225352),(6,t225353)])
theorem t219283_ok : checkTreeNode 11 72 14 [2,8,3,0,1,6,0,12,4,5] [] [] t219283 = true := by
  dsimp only [t219283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225351_ok,t225352_ok,t225353_ok]
  decide +kernel
def t219282 : CertTree := (.branch false t225348 [(3,t225349),(7,t225350)])
theorem t219282_ok : checkTreeNode 11 72 14 [2,8,3,0,1,6,12,0,4,5] [] [] t219282 = true := by
  dsimp only [t219282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225348_ok,t225349_ok,t225350_ok]
  decide +kernel
def t205908 : CertTree := (.advance 0 2 t219284)
theorem t205908_ok : checkTreeNode 11 72 13 [2,11,3,0,1,7,12,6,4,5] [] [] t205908 = true := by
  dsimp only [t205908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219284_ok]
  decide +kernel
def t205907 : CertTree := (.conflictDup 2 4 7 10)
theorem t205907_ok : checkTreeNode 11 72 13 [2,11,3,12,1,7,0,6,4,5] [] [] t205907 = true := by
  decide +kernel
def t205906 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t205906_ok : checkTreeNode 11 72 13 [2,11,3,0,1,7,0,6,4,5] [12] [] t205906 = true := by
  decide +kernel
def t205905 : CertTree := (.advance 0 3 t219283)
theorem t205905_ok : checkTreeNode 11 72 13 [2,8,3,0,1,6,0,12,4,5] [] [] t205905 = true := by
  dsimp only [t205905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219283_ok]
  decide +kernel
def t205904 : CertTree := (.advance 0 3 t219282)
theorem t205904_ok : checkTreeNode 11 72 13 [2,8,3,0,1,6,12,0,4,5] [] [] t205904 = true := by
  dsimp only [t205904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219282_ok]
  decide +kernel
def t205903 : CertTree := (.conflictDup 0 3 3 5)
theorem t205903_ok : checkTreeNode 11 72 13 [2,8,3,12,1,6,0,0,4,5] [] [] t205903 = true := by
  decide +kernel
def t205902 : CertTree := (.dual 10000 [(667,p 0x2aa90730839468a41852082902),(666,p 0x154c739839ca2c520c2904),(1334,p 0x2239ce)] [])
theorem t205902_ok : checkTreeNode 11 72 13 [2,8,3,0,1,6,0,0,4,5] [12] [] t205902 = true := by
  decide +kernel
def t205901 : CertTree := (.dual 9 [(1,p 0x1a2906),(2,p 0x2908)] [])
theorem t205901_ok : checkTreeNode 11 72 13 [2,11,3,0,1,7,12,5,4,6] [] [] t205901 = true := by
  decide +kernel
def t205900 : CertTree := (.conflictDup 2 4 7 10)
theorem t205900_ok : checkTreeNode 11 72 13 [2,11,3,12,1,7,0,5,4,6] [] [] t205900 = true := by
  decide +kernel
def t205899 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t205899_ok : checkTreeNode 11 72 13 [2,11,3,0,1,7,0,5,4,6] [12] [] t205899 = true := by
  decide +kernel
def t181094 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t181094_ok : checkTreeNode 11 72 12 [2,0,3,0,1,7,11,6,4,5] [] [] t181094 = true := by
  decide +kernel
def t181093 : CertTree := (.conflictDup 2 5 7 10)
theorem t181093_ok : checkTreeNode 11 72 12 [2,0,3,11,1,7,0,6,4,5] [] [] t181093 = true := by
  decide +kernel
def t181092 : CertTree := (.branch false t205906 [(3,t205907),(6,t205908)])
theorem t181092_ok : checkTreeNode 11 72 12 [2,11,3,0,1,7,0,6,4,5] [] [] t181092 = true := by
  dsimp only [t181092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205906_ok,t205907_ok,t205908_ok]
  decide +kernel
def t181091 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181091_ok : checkTreeNode 11 72 12 [2,0,3,0,1,7,0,6,4,5] [11] [] t181091 = true := by
  decide +kernel
def t181090 : CertTree := (.branch false t205902 [(3,t205903),(6,t205904),(7,t205905)])
theorem t181090_ok : checkTreeNode 11 72 12 [2,8,3,0,1,6,0,0,4,5] [] [] t181090 = true := by
  dsimp only [t181090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205902_ok,t205903_ok,t205904_ok,t205905_ok]
  decide +kernel
def t181089 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t181089_ok : checkTreeNode 11 72 12 [2,0,3,0,1,7,11,5,4,6] [] [] t181089 = true := by
  decide +kernel
def t181088 : CertTree := (.conflictDup 2 5 7 10)
theorem t181088_ok : checkTreeNode 11 72 12 [2,0,3,11,1,7,0,5,4,6] [] [] t181088 = true := by
  decide +kernel
def t181087 : CertTree := (.branch false t205899 [(3,t205900),(6,t205901)])
theorem t181087_ok : checkTreeNode 11 72 12 [2,11,3,0,1,7,0,5,4,6] [] [] t181087 = true := by
  dsimp only [t181087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205899_ok,t205900_ok,t205901_ok]
  decide +kernel
def t181086 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181086_ok : checkTreeNode 11 72 12 [2,0,3,0,1,7,0,5,4,6] [11] [] t181086 = true := by
  decide +kernel
def t181085 : CertTree := (.conflictDup 6 8 8 10)
theorem t181085_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,11,4,9,6] [] [] t181085 = true := by
  decide +kernel
def t181084 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t181084_ok : checkTreeNode 11 72 12 [2,5,3,0,1,11,0,4,9,6] [] [] t181084 = true := by
  decide +kernel
def t181083 : CertTree := (.conflictDup 2 5 8 10)
theorem t181083_ok : checkTreeNode 11 72 12 [2,5,3,11,1,0,0,4,9,6] [] [] t181083 = true := by
  decide +kernel
def t181082 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t181082_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,0,4,9,6] [11] [] t181082 = true := by
  decide +kernel
def t147466 : CertTree := (.branch false t181091 [(1,t181092),(3,t181093),(6,t181094)])
theorem t147466_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,0,6,4,5] [] [] t147466 = true := by
  dsimp only [t147466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181091_ok,t181092_ok,t181093_ok,t181094_ok]
  decide +kernel
def t147465 : CertTree := (.conflictDup 4 7 7 9)
theorem t147465_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,6,10,4,5] [] [] t147465 = true := by
  decide +kernel
def t147464 : CertTree := (.conflictDup 2 4 5 7)
theorem t147464_ok : checkTreeNode 11 72 11 [2,0,3,10,1,7,6,0,4,5] [] [] t147464 = true := by
  decide +kernel
def t147463 : CertTree := (.conflictDup 1 3 5 7)
theorem t147463_ok : checkTreeNode 11 72 11 [2,10,3,0,1,7,6,0,4,5] [] [] t147463 = true := by
  decide +kernel
def t147462 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147462_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,6,0,4,5] [10] [] t147462 = true := by
  decide +kernel
def t147461 : CertTree := (.conflictDup 4 7 7 10)
theorem t147461_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,10,8,4,5] [] [] t147461 = true := by
  decide +kernel
def t147460 : CertTree := (.conflictDup 3 6 7 10)
theorem t147460_ok : checkTreeNode 11 72 11 [2,0,3,10,1,6,0,8,4,5] [] [] t147460 = true := by
  decide +kernel
def t147459 : CertTree := (.conflictDup 0 2 7 9)
theorem t147459_ok : checkTreeNode 11 72 11 [2,10,3,0,1,6,0,8,4,5] [] [] t147459 = true := by
  decide +kernel
def t147458 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147458_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,0,8,4,5] [10] [] t147458 = true := by
  decide +kernel
def t147457 : CertTree := (.conflictDup 5 7 7 9)
theorem t147457_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,8,10,4,5] [] [] t147457 = true := by
  decide +kernel
def t147456 : CertTree := (.conflictDup 2 5 5 7)
theorem t147456_ok : checkTreeNode 11 72 11 [2,0,3,10,1,6,8,0,4,5] [] [] t147456 = true := by
  decide +kernel
def t147455 : CertTree := (.conflictDup 0 3 4 7)
theorem t147455_ok : checkTreeNode 11 72 11 [2,10,3,0,1,6,8,0,4,5] [] [] t147455 = true := by
  decide +kernel
def t147454 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147454_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,8,0,4,5] [10] [] t147454 = true := by
  decide +kernel
def t147453 : CertTree := (.advance 1 3 t181090)
theorem t147453_ok : checkTreeNode 11 72 11 [2,8,3,0,1,6,0,0,4,5] [] [] t147453 = true := by
  dsimp only [t147453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181090_ok]
  decide +kernel
def t147452 : CertTree := (.branch false t181086 [(1,t181087),(3,t181088),(6,t181089)])
theorem t147452_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,0,5,4,6] [] [] t147452 = true := by
  dsimp only [t147452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181086_ok,t181087_ok,t181088_ok,t181089_ok]
  decide +kernel
def t147451 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t147451_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,10,4,5,6] [] [] t147451 = true := by
  decide +kernel
def t147450 : CertTree := (.conflictDup 3 5 8 10)
theorem t147450_ok : checkTreeNode 11 72 11 [2,0,3,10,1,7,0,4,5,6] [] [] t147450 = true := by
  decide +kernel
def t147449 : CertTree := (.conflictDup 0 3 7 10)
theorem t147449_ok : checkTreeNode 11 72 11 [2,10,3,0,1,7,0,4,5,6] [] [] t147449 = true := by
  decide +kernel
def t147448 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147448_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,0,4,5,6] [10] [] t147448 = true := by
  decide +kernel
def t147447 : CertTree := (.branch false t181082 [(3,t181083),(5,t181084),(6,t181085)])
theorem t147447_ok : checkTreeNode 11 72 11 [2,5,3,0,1,0,0,4,9,6] [] [] t147447 = true := by
  dsimp only [t147447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181082_ok,t181083_ok,t181084_ok,t181085_ok]
  decide +kernel
def t108171 : CertTree := (.advance 7 9 t147466)
theorem t108171_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,0,6,4,5] [] [] t108171 = true := by
  dsimp only [t108171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147466_ok]
  decide +kernel
def t108170 : CertTree := (.branch false t147462 [(1,t147463),(3,t147464),(7,t147465)])
theorem t108170_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,6,0,4,5] [] [] t108170 = true := by
  dsimp only [t108170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147462_ok,t147463_ok,t147464_ok,t147465_ok]
  decide +kernel
def t108169 : CertTree := (.branch false t147458 [(1,t147459),(3,t147460),(6,t147461)])
theorem t108169_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,0,8,4,5] [] [] t108169 = true := by
  dsimp only [t108169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147458_ok,t147459_ok,t147460_ok,t147461_ok]
  decide +kernel
def t108168 : CertTree := (.branch false t147454 [(1,t147455),(3,t147456),(7,t147457)])
theorem t108168_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,8,0,4,5] [] [] t108168 = true := by
  dsimp only [t108168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147454_ok,t147455_ok,t147456_ok,t147457_ok]
  decide +kernel
def t108167 : CertTree := (.advance 0 2 t147453)
theorem t108167_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,0,0,4,5] [] [] t108167 = true := by
  dsimp only [t108167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147453_ok]
  decide +kernel
def t108166 : CertTree := (.advance 8 10 t147452)
theorem t108166_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,0,5,4,6] [] [] t108166 = true := by
  dsimp only [t108166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147452_ok]
  decide +kernel
def t108165 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108165_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,9,8,4,7] [] [] t108165 = true := by
  decide +kernel
def t108164 : CertTree := (.conflictDup 2 4 7 9)
theorem t108164_ok : checkTreeNode 11 72 10 [2,0,3,9,1,5,0,8,4,7] [] [] t108164 = true := by
  decide +kernel
def t108163 : CertTree := (.conflictDup 0 2 8 10)
theorem t108163_ok : checkTreeNode 11 72 10 [2,9,3,0,1,5,0,8,4,7] [] [] t108163 = true := by
  decide +kernel
def t108162 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108162_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,0,8,4,7] [9] [] t108162 = true := by
  decide +kernel
def t108161 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108161_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,9,4,6,5] [] [] t108161 = true := by
  decide +kernel
def t108160 : CertTree := (.conflictDup 3 5 7 9)
theorem t108160_ok : checkTreeNode 11 72 10 [2,0,3,9,1,7,0,4,6,5] [] [] t108160 = true := by
  decide +kernel
def t108159 : CertTree := (.conflictDup 0 2 8 10)
theorem t108159_ok : checkTreeNode 11 72 10 [2,9,3,0,1,7,0,4,6,5] [] [] t108159 = true := by
  decide +kernel
def t108158 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108158_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,0,4,6,5] [9] [] t108158 = true := by
  decide +kernel
def t108157 : CertTree := (.conflictDup 6 8 8 10)
theorem t108157_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,9,4,8,5] [] [] t108157 = true := by
  decide +kernel
def t108156 : CertTree := (.conflictDup 2 5 8 10)
theorem t108156_ok : checkTreeNode 11 72 10 [2,0,3,9,1,6,0,4,8,5] [] [] t108156 = true := by
  decide +kernel
def t108155 : CertTree := (.conflictDup 1 3 7 9)
theorem t108155_ok : checkTreeNode 11 72 10 [2,9,3,0,1,6,0,4,8,5] [] [] t108155 = true := by
  decide +kernel
def t108154 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108154_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,0,4,8,5] [9] [] t108154 = true := by
  decide +kernel
def t108153 : CertTree := (.conflictDup 0 3 7 9)
theorem t108153_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,0,4,9,5] [] [] t108153 = true := by
  decide +kernel
def t108152 : CertTree := (.conflictDup 0 3 6 8)
theorem t108152_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,9,4,0,5] [] [] t108152 = true := by
  decide +kernel
def t108151 : CertTree := (.conflictDup 0 2 3 5)
theorem t108151_ok : checkTreeNode 11 72 10 [2,8,3,9,1,6,0,4,0,5] [] [] t108151 = true := by
  decide +kernel
def t108150 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108150_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,0,4,0,5] [9] [] t108150 = true := by
  decide +kernel
def t108149 : CertTree := (.branch false t147448 [(1,t147449),(3,t147450),(6,t147451)])
theorem t108149_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,0,4,5,6] [] [] t108149 = true := by
  dsimp only [t108149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147448_ok,t147449_ok,t147450_ok,t147451_ok]
  decide +kernel
def t108148 : CertTree := (.advance 0 3 t147447)
theorem t108148_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,0,4,9,6] [] [] t108148 = true := by
  dsimp only [t108148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147447_ok]
  decide +kernel
def t108147 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x1325281a318a),(1,p 0x4a52)] [])
theorem t108147_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,9,4,0,6] [] [] t108147 = true := by
  decide +kernel
def t108146 : CertTree := (.conflictDup 0 3 4 6)
theorem t108146_ok : checkTreeNode 11 72 10 [2,5,3,0,1,9,0,4,0,6] [] [] t108146 = true := by
  decide +kernel
def t108145 : CertTree := (.conflictDup 0 3 3 5)
theorem t108145_ok : checkTreeNode 11 72 10 [2,5,3,9,1,0,0,4,0,6] [] [] t108145 = true := by
  decide +kernel
def t108144 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t108144_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,0,4,0,6] [9] [] t108144 = true := by
  decide +kernel
def t68669 : CertTree := (.advance 8 10 t108171)
theorem t68669_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,0,6,4,5] [] [] t68669 = true := by
  dsimp only [t68669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108171_ok]
  decide +kernel
def t68668 : CertTree := (.advance 8 10 t108170)
theorem t68668_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,6,0,4,5] [] [] t68668 = true := by
  dsimp only [t68668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108170_ok]
  decide +kernel
def t68667 : CertTree := (.advance 8 10 t108169)
theorem t68667_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,8,4,5] [] [] t68667 = true := by
  dsimp only [t68667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108169_ok]
  decide +kernel
def t68666 : CertTree := (.advance 8 10 t108168)
theorem t68666_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,8,0,4,5] [] [] t68666 = true := by
  dsimp only [t68666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108168_ok]
  decide +kernel
def t68665 : CertTree := (.conflictDup 3 5 8 10)
theorem t68665_ok : checkTreeNode 11 72 9 [2,0,3,8,1,6,0,0,4,5] [] [] t68665 = true := by
  decide +kernel
def t68664 : CertTree := (.advance 8 10 t108167)
theorem t68664_ok : checkTreeNode 11 72 9 [2,8,3,0,1,6,0,0,4,5] [] [] t68664 = true := by
  dsimp only [t68664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108167_ok]
  decide +kernel
def t68663 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68663_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,0,4,5] [8] [] t68663 = true := by
  decide +kernel
def t68662 : CertTree := (.advance 7 9 t108166)
theorem t68662_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,0,5,4,6] [] [] t68662 = true := by
  dsimp only [t68662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108166_ok]
  decide +kernel
def t68661 : CertTree := (.branch false t108162 [(1,t108163),(3,t108164),(6,t108165)])
theorem t68661_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,0,8,4,7] [] [] t68661 = true := by
  dsimp only [t68661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108162_ok,t108163_ok,t108164_ok,t108165_ok]
  decide +kernel
def t68660 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c831a2882),(333,p 0xa94838b14830e1882)] [])
theorem t68660_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,8,0,4,7] [] [] t68660 = true := by
  decide +kernel
def t68659 : CertTree := (.conflictDup 2 4 8 10)
theorem t68659_ok : checkTreeNode 11 72 9 [2,0,3,8,1,5,0,0,4,7] [] [] t68659 = true := by
  decide +kernel
def t68658 : CertTree := (.conflictDup 1 3 8 10)
theorem t68658_ok : checkTreeNode 11 72 9 [2,8,3,0,1,5,0,0,4,7] [] [] t68658 = true := by
  decide +kernel
def t68657 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68657_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,0,0,4,7] [8] [] t68657 = true := by
  decide +kernel
def t68656 : CertTree := (.branch false t108158 [(1,t108159),(3,t108160),(6,t108161)])
theorem t68656_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,0,4,6,5] [] [] t68656 = true := by
  dsimp only [t68656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108158_ok,t108159_ok,t108160_ok,t108161_ok]
  decide +kernel
def t68655 : CertTree := (.branch false t108154 [(1,t108155),(3,t108156),(6,t108157)])
theorem t68655_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,4,8,5] [] [] t68655 = true := by
  dsimp only [t68655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108154_ok,t108155_ok,t108156_ok,t108157_ok]
  decide +kernel
def t68654 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t68654_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,8,4,0,5] [] [] t68654 = true := by
  decide +kernel
def t68653 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t68653_ok : checkTreeNode 11 72 9 [2,0,3,8,1,6,0,4,0,5] [] [] t68653 = true := by
  decide +kernel
def t68652 : CertTree := (.branch false t108150 [(3,t108151),(6,t108152),(8,t108153)])
theorem t68652_ok : checkTreeNode 11 72 9 [2,8,3,0,1,6,0,4,0,5] [] [] t68652 = true := by
  dsimp only [t68652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108150_ok,t108151_ok,t108152_ok,t108153_ok]
  decide +kernel
def t68651 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t68651_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,4,0,5] [8] [] t68651 = true := by
  decide +kernel
def t68650 : CertTree := (.advance 7 9 t108149)
theorem t68650_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,0,4,5,6] [] [] t68650 = true := by
  dsimp only [t68650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108149_ok]
  decide +kernel
def t68649 : CertTree := (.branch false t108144 [(3,t108145),(5,t108146),(6,t108147),(8,t108148)])
theorem t68649_ok : checkTreeNode 11 72 9 [2,5,3,0,1,0,0,4,0,6] [] [] t68649 = true := by
  dsimp only [t68649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108144_ok,t108145_ok,t108146_ok,t108147_ok,t108148_ok]
  decide +kernel
def t36993 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t36993_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,7,6,4,5] [] [] t36993 = true := by
  decide +kernel
def t36992 : CertTree := (.advance 4 6 t68669)
theorem t36992_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,0,6,4,5] [] [] t36992 = true := by
  dsimp only [t36992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68669_ok]
  decide +kernel
def t36991 : CertTree := (.conflictDup 2 4 7 9)
theorem t36991_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,0,6,4,5] [] [] t36991 = true := by
  decide +kernel
def t36990 : CertTree := (.conflictDup 0 2 8 10)
theorem t36990_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,0,6,4,5] [] [] t36990 = true := by
  decide +kernel
def t36989 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36989_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,0,6,4,5] [7] [] t36989 = true := by
  decide +kernel
def t36988 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t36988_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,6,7,4,5] [] [] t36988 = true := by
  decide +kernel
def t36987 : CertTree := (.advance 4 6 t68668)
theorem t36987_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,6,0,4,5] [] [] t36987 = true := by
  dsimp only [t36987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68668_ok]
  decide +kernel
def t36986 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t36986_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,6,0,4,5] [] [] t36986 = true := by
  decide +kernel
def t36985 : CertTree := (.conflictDup 0 2 8 10)
theorem t36985_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,6,0,4,5] [] [] t36985 = true := by
  decide +kernel
def t36984 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t36984_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,6,0,4,5] [7] [] t36984 = true := by
  decide +kernel
def t36983 : CertTree := (.branch false t68663 [(1,t68664),(3,t68665),(6,t68666),(7,t68667)])
theorem t36983_ok : checkTreeNode 11 72 8 [2,0,3,0,1,6,0,0,4,5] [] [] t36983 = true := by
  dsimp only [t36983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68663_ok,t68664_ok,t68665_ok,t68666_ok,t68667_ok]
  decide +kernel
def t36982 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t36982_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,7,5,4,6] [] [] t36982 = true := by
  decide +kernel
def t36981 : CertTree := (.advance 4 6 t68662)
theorem t36981_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,0,5,4,6] [] [] t36981 = true := by
  dsimp only [t36981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68662_ok]
  decide +kernel
def t36980 : CertTree := (.conflictDup 2 4 8 10)
theorem t36980_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,0,5,4,6] [] [] t36980 = true := by
  decide +kernel
def t36979 : CertTree := (.conflictDup 1 3 8 10)
theorem t36979_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,0,5,4,6] [] [] t36979 = true := by
  decide +kernel
def t36978 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36978_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,0,5,4,6] [7] [] t36978 = true := by
  decide +kernel
def t36977 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t36977_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,5,7,4,6] [] [] t36977 = true := by
  decide +kernel
def t36976 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x21080e1882)] [])
theorem t36976_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,5,0,4,6] [] [] t36976 = true := by
  decide +kernel
def t36975 : CertTree := (.conflictDup 2 4 8 10)
theorem t36975_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,5,0,4,6] [] [] t36975 = true := by
  decide +kernel
def t36974 : CertTree := (.conflictDup 1 3 8 10)
theorem t36974_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,5,0,4,6] [] [] t36974 = true := by
  decide +kernel
def t36973 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t36973_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,5,0,4,6] [7] [] t36973 = true := by
  decide +kernel
def t36972 : CertTree := (.conflictDup 0 3 8 10)
theorem t36972_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,5,0,4,7] [] [] t36972 = true := by
  decide +kernel
def t36971 : CertTree := (.conflictDup 0 3 7 9)
theorem t36971_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,5,7,4,0] [] [] t36971 = true := by
  decide +kernel
def t36970 : CertTree := (.conflictDup 0 2 4 6)
theorem t36970_ok : checkTreeNode 11 72 8 [2,6,3,0,1,7,5,0,4,0] [] [] t36970 = true := by
  decide +kernel
def t36969 : CertTree := (.conflictDup 0 2 3 5)
theorem t36969_ok : checkTreeNode 11 72 8 [2,6,3,7,1,0,5,0,4,0] [] [] t36969 = true := by
  decide +kernel
def t36968 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t36968_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,5,0,4,0] [7] [] t36968 = true := by
  decide +kernel
def t36967 : CertTree := (.branch false t68657 [(1,t68658),(3,t68659),(6,t68660),(7,t68661)])
theorem t36967_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,0,0,4,7] [] [] t36967 = true := by
  dsimp only [t36967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68657_ok,t68658_ok,t68659_ok,t68660_ok,t68661_ok]
  decide +kernel
def t36966 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t36966_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,0,7,4,0] [] [] t36966 = true := by
  decide +kernel
def t36965 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t36965_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,7,0,4,0] [] [] t36965 = true := by
  decide +kernel
def t36964 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t36964_ok : checkTreeNode 11 72 8 [2,0,3,7,1,5,0,0,4,0] [] [] t36964 = true := by
  decide +kernel
def t36963 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t36963_ok : checkTreeNode 11 72 8 [2,7,3,0,1,5,0,0,4,0] [] [] t36963 = true := by
  decide +kernel
def t36962 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t36962_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,0,0,4,0] [7] [] t36962 = true := by
  decide +kernel
def t36961 : CertTree := (.conflictDup 6 8 8 10)
theorem t36961_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,7,4,6,5] [] [] t36961 = true := by
  decide +kernel
def t36960 : CertTree := (.advance 4 6 t68656)
theorem t36960_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,0,4,6,5] [] [] t36960 = true := by
  dsimp only [t36960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68656_ok]
  decide +kernel
def t36959 : CertTree := (.conflictDup 2 5 8 10)
theorem t36959_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,0,4,6,5] [] [] t36959 = true := by
  decide +kernel
def t36958 : CertTree := (.conflictDup 1 3 7 9)
theorem t36958_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,0,4,6,5] [] [] t36958 = true := by
  decide +kernel
def t36957 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36957_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,0,4,6,5] [7] [] t36957 = true := by
  decide +kernel
def t36956 : CertTree := (.branch false t68651 [(1,t68652),(3,t68653),(6,t68654),(8,t68655)])
theorem t36956_ok : checkTreeNode 11 72 8 [2,0,3,0,1,6,0,4,0,5] [] [] t36956 = true := by
  dsimp only [t36956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68651_ok,t68652_ok,t68653_ok,t68654_ok,t68655_ok]
  decide +kernel
def t36955 : CertTree := (.conflictDup 0 3 7 9)
theorem t36955_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,0,4,7,5] [] [] t36955 = true := by
  decide +kernel
def t36954 : CertTree := (.conflictDup 0 3 6 8)
theorem t36954_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,7,4,0,5] [] [] t36954 = true := by
  decide +kernel
def t36953 : CertTree := (.conflictDup 0 2 4 6)
theorem t36953_ok : checkTreeNode 11 72 8 [2,6,3,0,1,7,0,4,0,5] [] [] t36953 = true := by
  decide +kernel
def t36952 : CertTree := (.conflictDup 0 2 3 5)
theorem t36952_ok : checkTreeNode 11 72 8 [2,6,3,7,1,0,0,4,0,5] [] [] t36952 = true := by
  decide +kernel
def t36951 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t36951_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,0,4,0,5] [7] [] t36951 = true := by
  decide +kernel
def t36950 : CertTree := (.conflictDup 6 8 8 10)
theorem t36950_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,7,4,5,6] [] [] t36950 = true := by
  decide +kernel
def t36949 : CertTree := (.advance 4 6 t68650)
theorem t36949_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,0,4,5,6] [] [] t36949 = true := by
  dsimp only [t36949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68650_ok]
  decide +kernel
def t36948 : CertTree := (.conflictDup 2 5 8 10)
theorem t36948_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,0,4,5,6] [] [] t36948 = true := by
  decide +kernel
def t36947 : CertTree := (.conflictDup 0 2 7 9)
theorem t36947_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,0,4,5,6] [] [] t36947 = true := by
  decide +kernel
def t36946 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36946_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,0,4,5,6] [7] [] t36946 = true := by
  decide +kernel
def t36945 : CertTree := (.advance 1 3 t68649)
theorem t36945_ok : checkTreeNode 11 72 8 [2,5,3,0,1,0,0,4,0,6] [] [] t36945 = true := by
  dsimp only [t36945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68649_ok]
  decide +kernel
def t17246 : CertTree := (.branch false t36989 [(1,t36990),(3,t36991),(5,t36992),(6,t36993)])
theorem t17246_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,6,4,5] [] [] t17246 = true := by
  dsimp only [t17246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36989_ok,t36990_ok,t36991_ok,t36992_ok,t36993_ok]
  decide +kernel
def t17245 : CertTree := (.branch false t36984 [(1,t36985),(3,t36986),(5,t36987),(7,t36988)])
theorem t17245_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,6,0,4,5] [] [] t17245 = true := by
  dsimp only [t17245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36984_ok,t36985_ok,t36986_ok,t36987_ok,t36988_ok]
  decide +kernel
def t17244 : CertTree := (.advance 4 6 t36983)
theorem t17244_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,0,0,4,5] [] [] t17244 = true := by
  dsimp only [t17244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36983_ok]
  decide +kernel
def t17243 : CertTree := (.conflictDup 2 4 8 10)
theorem t17243_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,0,0,4,5] [] [] t17243 = true := by
  decide +kernel
def t17242 : CertTree := (.conflictDup 1 3 8 10)
theorem t17242_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,0,0,4,5] [] [] t17242 = true := by
  decide +kernel
def t17241 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17241_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,0,4,5] [6] [] t17241 = true := by
  decide +kernel
def t17240 : CertTree := (.branch false t36978 [(1,t36979),(3,t36980),(5,t36981),(6,t36982)])
theorem t17240_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,5,4,6] [] [] t17240 = true := by
  dsimp only [t17240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36978_ok,t36979_ok,t36980_ok,t36981_ok,t36982_ok]
  decide +kernel
def t17239 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17239_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,6,5,4,0] [] [] t17239 = true := by
  decide +kernel
def t17238 : CertTree := (.dual 10000 [(238,p 0x15294914a41524e612728d18831a3082),(714,p 0x15294914a41524e612728d1883162882),(477,p 0x2a52921ce70e1882),(5238,p 0x5294)] [])
theorem t17238_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,0,5,4,0] [] [] t17238 = true := by
  decide +kernel
def t17237 : CertTree := (.conflictDup 2 4 7 9)
theorem t17237_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,0,5,4,0] [] [] t17237 = true := by
  decide +kernel
def t17236 : CertTree := (.conflictDup 1 3 7 9)
theorem t17236_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,0,5,4,0] [] [] t17236 = true := by
  decide +kernel
def t17235 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17235_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,5,4,0] [6] [] t17235 = true := by
  decide +kernel
def t17234 : CertTree := (.branch false t36973 [(1,t36974),(3,t36975),(5,t36976),(7,t36977)])
theorem t17234_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,5,0,4,6] [] [] t17234 = true := by
  dsimp only [t17234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36973_ok,t36974_ok,t36975_ok,t36976_ok,t36977_ok]
  decide +kernel
def t17233 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17233_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,5,6,4,0] [] [] t17233 = true := by
  decide +kernel
def t17232 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t17232_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,5,0,4,0] [] [] t17232 = true := by
  decide +kernel
def t17231 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17231_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,5,0,4,0] [] [] t17231 = true := by
  decide +kernel
def t17230 : CertTree := (.branch false t36968 [(3,t36969),(5,t36970),(7,t36971),(9,t36972)])
theorem t17230_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,5,0,4,0] [] [] t17230 = true := by
  dsimp only [t17230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36968_ok,t36969_ok,t36970_ok,t36971_ok,t36972_ok]
  decide +kernel
def t17229 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17229_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,5,0,4,0] [6] [] t17229 = true := by
  decide +kernel
def t17228 : CertTree := (.branch false t36962 [(1,t36963),(3,t36964),(6,t36965),(7,t36966),(9,t36967)])
theorem t17228_ok : checkTreeNode 11 72 7 [2,0,3,0,1,5,0,0,4,0] [] [] t17228 = true := by
  dsimp only [t17228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36962_ok,t36963_ok,t36964_ok,t36965_ok,t36966_ok,t36967_ok]
  decide +kernel
def t17227 : CertTree := (.conflictDup 0 3 8 10)
theorem t17227_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,0,4,6] [] [] t17227 = true := by
  decide +kernel
def t17226 : CertTree := (.conflictDup 0 3 7 9)
theorem t17226_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,6,4,0] [] [] t17226 = true := by
  decide +kernel
def t17225 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t17225_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,6,0,4,0] [] [] t17225 = true := by
  decide +kernel
def t17224 : CertTree := (.conflictDup 0 2 4 6)
theorem t17224_ok : checkTreeNode 11 72 7 [2,5,3,0,1,6,0,0,4,0] [] [] t17224 = true := by
  decide +kernel
def t17223 : CertTree := (.conflictDup 0 2 3 5)
theorem t17223_ok : checkTreeNode 11 72 7 [2,5,3,6,1,0,0,0,4,0] [] [] t17223 = true := by
  decide +kernel
def t17222 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t17222_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,0,4,0] [6] [] t17222 = true := by
  decide +kernel
def t17221 : CertTree := (.branch false t36957 [(1,t36958),(3,t36959),(5,t36960),(6,t36961)])
theorem t17221_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,4,6,5] [] [] t17221 = true := by
  dsimp only [t17221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36957_ok,t36958_ok,t36959_ok,t36960_ok,t36961_ok]
  decide +kernel
def t17220 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t17220_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,6,4,0,5] [] [] t17220 = true := by
  decide +kernel
def t17219 : CertTree := (.advance 4 6 t36956)
theorem t17219_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,0,4,0,5] [] [] t17219 = true := by
  dsimp only [t17219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36956_ok]
  decide +kernel
def t17218 : CertTree := (.dual 10001 [(667,p 0xa9494154c8314418818c3162882),(333,p 0xa949415447314398818c3162882),(2000,p 0x94a41084)] [])
theorem t17218_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,0,4,0,5] [] [] t17218 = true := by
  decide +kernel
def t17217 : CertTree := (.branch false t36951 [(3,t36952),(5,t36953),(6,t36954),(8,t36955)])
theorem t17217_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,0,4,0,5] [] [] t17217 = true := by
  dsimp only [t17217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36951_ok,t36952_ok,t36953_ok,t36954_ok,t36955_ok]
  decide +kernel
def t17216 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17216_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,4,0,5] [6] [] t17216 = true := by
  decide +kernel
def t17215 : CertTree := (.branch false t36946 [(1,t36947),(3,t36948),(5,t36949),(6,t36950)])
theorem t17215_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,4,5,6] [] [] t17215 = true := by
  dsimp only [t17215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36946_ok,t36947_ok,t36948_ok,t36949_ok,t36950_ok]
  decide +kernel
def t17214 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17214_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,6,4,5,0] [] [] t17214 = true := by
  decide +kernel
def t17213 : CertTree := (.dual 20 [(2,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490e1882)] [])
theorem t17213_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,0,4,5,0] [] [] t17213 = true := by
  decide +kernel
def t17212 : CertTree := (.conflictDup 2 4 7 9)
theorem t17212_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,0,4,5,0] [] [] t17212 = true := by
  decide +kernel
def t17211 : CertTree := (.conflictDup 1 3 7 9)
theorem t17211_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,0,4,5,0] [] [] t17211 = true := by
  decide +kernel
def t17210 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17210_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,4,5,0] [6] [] t17210 = true := by
  decide +kernel
def t17209 : CertTree := (.advance 0 2 t36945)
theorem t17209_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,4,0,6] [] [] t17209 = true := by
  dsimp only [t17209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36945_ok]
  decide +kernel
def t17208 : CertTree := (.conflictDup 0 3 7 9)
theorem t17208_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,4,6,0] [] [] t17208 = true := by
  decide +kernel
def t17207 : CertTree := (.conflictDup 0 3 6 8)
theorem t17207_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,6,4,0,0] [] [] t17207 = true := by
  decide +kernel
def t17206 : CertTree := (.conflictDup 0 2 4 6)
theorem t17206_ok : checkTreeNode 11 72 7 [2,5,3,0,1,6,0,4,0,0] [] [] t17206 = true := by
  decide +kernel
def t17205 : CertTree := (.conflictDup 0 2 3 5)
theorem t17205_ok : checkTreeNode 11 72 7 [2,5,3,6,1,0,0,4,0,0] [] [] t17205 = true := by
  decide +kernel
def t17204 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t17204_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,4,0,0] [6] [] t17204 = true := by
  decide +kernel
def t6086 : CertTree := (.branch false t17241 [(1,t17242),(3,t17243),(5,t17244),(6,t17245),(7,t17246)])
theorem t6086_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,0,4,5] [] [] t6086 = true := by
  dsimp only [t6086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17241_ok,t17242_ok,t17243_ok,t17244_ok,t17245_ok,t17246_ok]
  decide +kernel
def t6085 : CertTree := (.branch false t17235 [(1,t17236),(3,t17237),(5,t17238),(6,t17239),(9,t17240)])
theorem t6085_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,5,4,0] [] [] t6085 = true := by
  dsimp only [t6085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17235_ok,t17236_ok,t17237_ok,t17238_ok,t17239_ok,t17240_ok]
  decide +kernel
def t6084 : CertTree := (.branch false t17229 [(1,t17230),(3,t17231),(5,t17232),(7,t17233),(9,t17234)])
theorem t6084_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,5,0,4,0] [] [] t6084 = true := by
  dsimp only [t6084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17229_ok,t17230_ok,t17231_ok,t17232_ok,t17233_ok,t17234_ok]
  decide +kernel
def t6083 : CertTree := (.advance 4 6 t17228)
theorem t6083_ok : checkTreeNode 11 72 6 [2,0,3,0,1,5,0,0,4,0] [] [] t6083 = true := by
  dsimp only [t6083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17228_ok]
  decide +kernel
def t6082 : CertTree := (.dual 10000 [(385,p 0x2a52925554c731439881cc3162882),(1153,p 0x1529492a9a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t6082_ok : checkTreeNode 11 72 6 [2,0,3,5,1,0,0,0,4,0] [] [] t6082 = true := by
  decide +kernel
def t6081 : CertTree := (.branch false t17222 [(3,t17223),(5,t17224),(6,t17225),(7,t17226),(9,t17227)])
theorem t6081_ok : checkTreeNode 11 72 6 [2,5,3,0,1,0,0,0,4,0] [] [] t6081 = true := by
  dsimp only [t6081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17222_ok,t17223_ok,t17224_ok,t17225_ok,t17226_ok,t17227_ok]
  decide +kernel
def t6080 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6080_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,0,4,0] [5] [] t6080 = true := by
  decide +kernel
def t6079 : CertTree := (.branch false t17216 [(1,t17217),(3,t17218),(5,t17219),(6,t17220),(8,t17221)])
theorem t6079_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,4,0,5] [] [] t6079 = true := by
  dsimp only [t6079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17216_ok,t17217_ok,t17218_ok,t17219_ok,t17220_ok,t17221_ok]
  decide +kernel
def t6078 : CertTree := (.branch false t17210 [(1,t17211),(3,t17212),(5,t17213),(6,t17214),(9,t17215)])
theorem t6078_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,4,5,0] [] [] t6078 = true := by
  dsimp only [t6078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17210_ok,t17211_ok,t17212_ok,t17213_ok,t17214_ok,t17215_ok]
  decide +kernel
def t6077 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6077_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,5,4,0,0] [] [] t6077 = true := by
  decide +kernel
def t6076 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472911c831a3082),(3333,p 0x5494a41084),(2667,p 0x5294)] [])
theorem t6076_ok : checkTreeNode 11 72 6 [2,0,3,0,1,5,0,4,0,0] [] [] t6076 = true := by
  decide +kernel
def t6075 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t6075_ok : checkTreeNode 11 72 6 [2,0,3,5,1,0,0,4,0,0] [] [] t6075 = true := by
  decide +kernel
def t6074 : CertTree := (.branch false t17204 [(3,t17205),(5,t17206),(6,t17207),(8,t17208),(9,t17209)])
theorem t6074_ok : checkTreeNode 11 72 6 [2,5,3,0,1,0,0,4,0,0] [] [] t6074 = true := by
  dsimp only [t6074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17204_ok,t17205_ok,t17206_ok,t17207_ok,t17208_ok,t17209_ok]
  decide +kernel
def t6073 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t6073_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,4,0,0] [5] [] t6073 = true := by
  decide +kernel
def t1697 : CertTree := (.branch false t6080 [(1,t6081),(3,t6082),(5,t6083),(6,t6084),(7,t6085),(9,t6086)])
theorem t1697_ok : checkTreeNode 11 72 5 [2,0,3,0,1,0,0,0,4,0] [] [] t1697 = true := by
  dsimp only [t1697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6080_ok,t6081_ok,t6082_ok,t6083_ok,t6084_ok,t6085_ok,t6086_ok]
  decide +kernel
def t1696 : CertTree := (.branch false t6073 [(1,t6074),(3,t6075),(5,t6076),(6,t6077),(8,t6078),(9,t6079)])
theorem t1696_ok : checkTreeNode 11 72 5 [2,0,3,0,1,0,0,4,0,0] [] [] t1696 = true := by
  dsimp only [t1696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6073_ok,t6074_ok,t6075_ok,t6076_ok,t6077_ok,t6078_ok,t6079_ok]
  decide +kernel
end Pure11L72
