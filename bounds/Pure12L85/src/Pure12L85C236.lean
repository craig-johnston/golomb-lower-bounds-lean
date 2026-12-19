import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210971 : CertTree := (.conflictDup 2 5 8 11)
theorem t210971_ok : checkTreeNode 12 85 18 [1,8,3,13,7,14,5,10,17,2,4] [] [] t210971 = true := by
  decide +kernel
def t210970 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210970_ok : checkTreeNode 12 85 18 [1,8,3,13,7,14,5,10,0,2,4] [17] [] t210970 = true := by
  decide +kernel
def t210369 : CertTree := (.branch false t210970 [(8,t210971)])
theorem t210369_ok : checkTreeNode 12 85 17 [1,8,3,13,7,14,5,10,0,2,4] [] [] t210369 = true := by
  dsimp only [t210369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210970_ok,t210971_ok]
  decide +kernel
def t208752 : CertTree := (.advance 2 4 t210369)
theorem t208752_ok : checkTreeNode 12 85 16 [1,8,3,13,7,14,5,10,0,2,4] [] [] t208752 = true := by
  dsimp only [t208752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210369_ok]
  decide +kernel
def t203276 : CertTree := (.conflictDup 4 6 8 11)
theorem t203276_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,5,10,14,2,4] [] [] t203276 = true := by
  decide +kernel
def t203275 : CertTree := (.conflictDup 1 4 4 7)
theorem t203275_ok : checkTreeNode 12 85 15 [1,8,3,14,7,13,5,10,0,2,4] [] [] t203275 = true := by
  decide +kernel
def t203274 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203274_ok : checkTreeNode 12 85 15 [1,8,3,0,7,13,5,10,0,2,4] [14] [] t203274 = true := by
  decide +kernel
def t203273 : CertTree := (.conflictDup 3 5 8 11)
theorem t203273_ok : checkTreeNode 12 85 15 [1,8,3,13,7,0,5,10,14,2,4] [] [] t203273 = true := by
  decide +kernel
def t203272 : CertTree := (.advance 6 8 t208752)
theorem t203272_ok : checkTreeNode 12 85 15 [1,8,3,13,7,14,5,10,0,2,4] [] [] t203272 = true := by
  dsimp only [t203272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208752_ok]
  decide +kernel
def t203271 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203271_ok : checkTreeNode 12 85 15 [1,8,3,13,7,0,5,10,0,2,4] [14] [] t203271 = true := by
  decide +kernel
def t190499 : CertTree := (.conflictDup 6 8 8 10)
theorem t190499_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,5,10,13,2,4] [] [] t190499 = true := by
  decide +kernel
def t190498 : CertTree := (.branch false t203274 [(3,t203275),(8,t203276)])
theorem t190498_ok : checkTreeNode 12 85 14 [1,8,3,0,7,13,5,10,0,2,4] [] [] t190498 = true := by
  dsimp only [t190498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203274_ok,t203275_ok,t203276_ok]
  decide +kernel
def t190497 : CertTree := (.branch false t203271 [(5,t203272),(8,t203273)])
theorem t190497_ok : checkTreeNode 12 85 14 [1,8,3,13,7,0,5,10,0,2,4] [] [] t190497 = true := by
  dsimp only [t190497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203271_ok,t203272_ok,t203273_ok]
  decide +kernel
def t190496 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t190496_ok : checkTreeNode 12 85 14 [1,8,3,0,7,0,5,10,0,2,4] [13] [] t190496 = true := by
  decide +kernel
def t165169 : CertTree := (.branch false t190496 [(3,t190497),(5,t190498),(8,t190499)])
theorem t165169_ok : checkTreeNode 12 85 13 [1,8,3,0,7,0,5,10,0,2,4] [] [] t165169 = true := by
  dsimp only [t165169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190496_ok,t190497_ok,t190498_ok,t190499_ok]
  decide +kernel
def t128382 : CertTree := (.conflictDup 4 6 7 9)
theorem t128382_ok : checkTreeNode 12 85 12 [1,0,3,0,8,10,5,11,7,2,4] [] [] t128382 = true := by
  decide +kernel
def t128381 : CertTree := (.dual 16 [(1,p 0x2e5a0e2506162882),(2,p 0x1321070e1882)] [])
theorem t128381_ok : checkTreeNode 12 85 12 [1,0,3,11,8,10,5,0,7,2,4] [] [] t128381 = true := by
  decide +kernel
def t128380 : CertTree := (.conflictDup 0 3 5 7)
theorem t128380_ok : checkTreeNode 12 85 12 [1,11,3,0,8,10,5,0,7,2,4] [] [] t128380 = true := by
  decide +kernel
def t128379 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t128379_ok : checkTreeNode 12 85 12 [1,0,3,0,8,10,5,0,7,2,4] [11] [] t128379 = true := by
  decide +kernel
def t128378 : CertTree := (.advance 0 3 t165169)
theorem t128378_ok : checkTreeNode 12 85 12 [1,8,3,0,7,0,5,10,0,2,4] [] [] t128378 = true := by
  dsimp only [t128378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165169_ok]
  decide +kernel
def t128377 : CertTree := (.conflictDup 6 8 8 10)
theorem t128377_ok : checkTreeNode 12 85 12 [1,0,3,7,0,9,5,8,11,2,4] [] [] t128377 = true := by
  decide +kernel
def t128376 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t128376_ok : checkTreeNode 12 85 12 [1,0,3,7,11,9,5,8,0,2,4] [] [] t128376 = true := by
  decide +kernel
def t128375 : CertTree := (.conflictDup 0 4 5 8)
theorem t128375_ok : checkTreeNode 12 85 12 [1,11,3,7,0,9,5,8,0,2,4] [] [] t128375 = true := by
  decide +kernel
def t128374 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128374_ok : checkTreeNode 12 85 12 [1,0,3,7,0,9,5,8,0,2,4] [11] [] t128374 = true := by
  decide +kernel
def t128373 : CertTree := (.conflictDup 5 7 8 10)
theorem t128373_ok : checkTreeNode 12 85 12 [1,0,3,7,0,8,5,9,11,2,4] [] [] t128373 = true := by
  decide +kernel
def t128372 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t128372_ok : checkTreeNode 12 85 12 [1,0,3,7,11,8,5,9,0,2,4] [] [] t128372 = true := by
  decide +kernel
def t128371 : CertTree := (.conflictDup 1 3 6 8)
theorem t128371_ok : checkTreeNode 12 85 12 [1,11,3,7,0,8,5,9,0,2,4] [] [] t128371 = true := by
  decide +kernel
def t128370 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t128370_ok : checkTreeNode 12 85 12 [1,0,3,7,0,8,5,9,0,2,4] [11] [] t128370 = true := by
  decide +kernel
def t91063 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91063_ok : checkTreeNode 12 85 11 [1,0,3,0,8,0,5,10,7,2,4] [] [] t91063 = true := by
  decide +kernel
def t91062 : CertTree := (.branch false t128379 [(1,t128380),(3,t128381),(7,t128382)])
theorem t91062_ok : checkTreeNode 12 85 11 [1,0,3,0,8,10,5,0,7,2,4] [] [] t91062 = true := by
  dsimp only [t91062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128379_ok,t128380_ok,t128381_ok,t128382_ok]
  decide +kernel
def t91061 : CertTree := (.conflictDup 2 4 8 11)
theorem t91061_ok : checkTreeNode 12 85 11 [1,0,3,10,8,0,5,0,7,2,4] [] [] t91061 = true := by
  decide +kernel
def t91060 : CertTree := (.conflictDup 1 3 8 11)
theorem t91060_ok : checkTreeNode 12 85 11 [1,10,3,0,8,0,5,0,7,2,4] [] [] t91060 = true := by
  decide +kernel
def t91059 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t91059_ok : checkTreeNode 12 85 11 [1,0,3,0,8,0,5,0,7,2,4] [10] [] t91059 = true := by
  decide +kernel
def t91058 : CertTree := (.conflictDup 6 8 8 10)
theorem t91058_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,5,7,10,2,4] [] [] t91058 = true := by
  decide +kernel
def t91057 : CertTree := (.conflictDup 2 4 5 7)
theorem t91057_ok : checkTreeNode 12 85 11 [1,0,3,10,9,8,5,7,0,2,4] [] [] t91057 = true := by
  decide +kernel
def t91056 : CertTree := (.conflictDup 1 3 5 7)
theorem t91056_ok : checkTreeNode 12 85 11 [1,10,3,0,9,8,5,7,0,2,4] [] [] t91056 = true := by
  decide +kernel
def t91055 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91055_ok : checkTreeNode 12 85 11 [1,0,3,0,9,8,5,7,0,2,4] [10] [] t91055 = true := by
  decide +kernel
def t91054 : CertTree := (.conflictDup 6 8 8 10)
theorem t91054_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,5,7,10,2,4] [] [] t91054 = true := by
  decide +kernel
def t91053 : CertTree := (.conflictDup 2 5 5 8)
theorem t91053_ok : checkTreeNode 12 85 11 [1,0,3,10,8,9,5,7,0,2,4] [] [] t91053 = true := by
  decide +kernel
def t91052 : CertTree := (.conflictDup 0 3 5 7)
theorem t91052_ok : checkTreeNode 12 85 11 [1,10,3,0,8,9,5,7,0,2,4] [] [] t91052 = true := by
  decide +kernel
def t91051 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91051_ok : checkTreeNode 12 85 11 [1,0,3,0,8,9,5,7,0,2,4] [10] [] t91051 = true := by
  decide +kernel
def t91050 : CertTree := (.conflictDup 6 8 8 10)
theorem t91050_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,5,7,10,2,4] [] [] t91050 = true := by
  decide +kernel
def t91049 : CertTree := (.conflictDup 2 5 5 8)
theorem t91049_ok : checkTreeNode 12 85 11 [1,0,3,8,10,9,5,7,0,2,4] [] [] t91049 = true := by
  decide +kernel
def t91048 : CertTree := (.conflictDup 1 4 5 8)
theorem t91048_ok : checkTreeNode 12 85 11 [1,10,3,8,0,9,5,7,0,2,4] [] [] t91048 = true := by
  decide +kernel
def t91047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91047_ok : checkTreeNode 12 85 11 [1,0,3,8,0,9,5,7,0,2,4] [10] [] t91047 = true := by
  decide +kernel
def t91046 : CertTree := (.conflictDup 4 6 8 11)
theorem t91046_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,5,8,10,2,4] [] [] t91046 = true := by
  decide +kernel
def t91045 : CertTree := (.conflictDup 2 4 6 8)
theorem t91045_ok : checkTreeNode 12 85 11 [1,0,3,10,9,7,5,8,0,2,4] [] [] t91045 = true := by
  decide +kernel
def t91044 : CertTree := (.conflictDup 1 3 6 8)
theorem t91044_ok : checkTreeNode 12 85 11 [1,10,3,0,9,7,5,8,0,2,4] [] [] t91044 = true := by
  decide +kernel
def t91043 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91043_ok : checkTreeNode 12 85 11 [1,0,3,0,9,7,5,8,0,2,4] [10] [] t91043 = true := by
  decide +kernel
def t91042 : CertTree := (.conflictDup 5 7 8 10)
theorem t91042_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,5,9,10,2,4] [] [] t91042 = true := by
  decide +kernel
def t91041 : CertTree := (.conflictDup 2 5 5 8)
theorem t91041_ok : checkTreeNode 12 85 11 [1,0,3,10,8,7,5,9,0,2,4] [] [] t91041 = true := by
  decide +kernel
def t91040 : CertTree := (.conflictDup 0 3 6 8)
theorem t91040_ok : checkTreeNode 12 85 11 [1,10,3,0,8,7,5,9,0,2,4] [] [] t91040 = true := by
  decide +kernel
def t91039 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91039_ok : checkTreeNode 12 85 11 [1,0,3,0,8,7,5,9,0,2,4] [10] [] t91039 = true := by
  decide +kernel
def t91038 : CertTree := (.conflictDup 5 7 8 10)
theorem t91038_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,5,9,10,2,4] [] [] t91038 = true := by
  decide +kernel
def t91037 : CertTree := (.conflictDup 2 5 5 8)
theorem t91037_ok : checkTreeNode 12 85 11 [1,0,3,8,10,7,5,9,0,2,4] [] [] t91037 = true := by
  decide +kernel
def t91036 : CertTree := (.conflictDup 0 3 6 8)
theorem t91036_ok : checkTreeNode 12 85 11 [1,10,3,8,0,7,5,9,0,2,4] [] [] t91036 = true := by
  decide +kernel
def t91035 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91035_ok : checkTreeNode 12 85 11 [1,0,3,8,0,7,5,9,0,2,4] [10] [] t91035 = true := by
  decide +kernel
def t91034 : CertTree := (.conflictDup 4 6 8 11)
theorem t91034_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,5,8,10,2,4] [] [] t91034 = true := by
  decide +kernel
def t91033 : CertTree := (.conflictDup 2 4 6 8)
theorem t91033_ok : checkTreeNode 12 85 11 [1,0,3,10,7,9,5,8,0,2,4] [] [] t91033 = true := by
  decide +kernel
def t91032 : CertTree := (.conflictDup 1 3 6 8)
theorem t91032_ok : checkTreeNode 12 85 11 [1,10,3,0,7,9,5,8,0,2,4] [] [] t91032 = true := by
  decide +kernel
def t91031 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91031_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,5,8,0,2,4] [10] [] t91031 = true := by
  decide +kernel
def t91030 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t91030_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,5,9,10,2,4] [] [] t91030 = true := by
  decide +kernel
def t91029 : CertTree := (.conflictDup 2 4 5 7)
theorem t91029_ok : checkTreeNode 12 85 11 [1,0,3,10,7,8,5,9,0,2,4] [] [] t91029 = true := by
  decide +kernel
def t91028 : CertTree := (.conflictDup 0 3 6 8)
theorem t91028_ok : checkTreeNode 12 85 11 [1,10,3,0,7,8,5,9,0,2,4] [] [] t91028 = true := by
  decide +kernel
def t91027 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91027_ok : checkTreeNode 12 85 11 [1,0,3,0,7,8,5,9,0,2,4] [10] [] t91027 = true := by
  decide +kernel
def t91026 : CertTree := (.conflictDup 0 3 8 10)
theorem t91026_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,5,0,10,2,4] [] [] t91026 = true := by
  decide +kernel
def t91025 : CertTree := (.advance 1 3 t128378)
theorem t91025_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,5,10,0,2,4] [] [] t91025 = true := by
  dsimp only [t91025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128378_ok]
  decide +kernel
def t91024 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t91024_ok : checkTreeNode 12 85 11 [1,8,3,0,7,10,5,0,0,2,4] [] [] t91024 = true := by
  decide +kernel
def t91023 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t91023_ok : checkTreeNode 12 85 11 [1,8,3,10,7,0,5,0,0,2,4] [] [] t91023 = true := by
  decide +kernel
def t91022 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91022_ok : checkTreeNode 12 85 11 [1,8,3,0,7,0,5,0,0,2,4] [10] [] t91022 = true := by
  decide +kernel
def t91021 : CertTree := (.branch false t128374 [(1,t128375),(4,t128376),(8,t128377)])
theorem t91021_ok : checkTreeNode 12 85 11 [1,0,3,7,0,9,5,8,0,2,4] [] [] t91021 = true := by
  dsimp only [t91021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128374_ok,t128375_ok,t128376_ok,t128377_ok]
  decide +kernel
def t91020 : CertTree := (.branch false t128370 [(1,t128371),(4,t128372),(8,t128373)])
theorem t91020_ok : checkTreeNode 12 85 11 [1,0,3,7,0,8,5,9,0,2,4] [] [] t91020 = true := by
  dsimp only [t91020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128370_ok,t128371_ok,t128372_ok,t128373_ok]
  decide +kernel
def t54775 : CertTree := (.branch false t91059 [(1,t91060),(3,t91061),(5,t91062),(7,t91063)])
theorem t54775_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,0,7,2,4] [] [] t54775 = true := by
  dsimp only [t54775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91059_ok,t91060_ok,t91061_ok,t91062_ok,t91063_ok]
  decide +kernel
def t54774 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t54774_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,5,7,9,2,4] [] [] t54774 = true := by
  decide +kernel
def t54773 : CertTree := (.branch false t91055 [(1,t91056),(3,t91057),(8,t91058)])
theorem t54773_ok : checkTreeNode 12 85 10 [1,0,3,0,9,8,5,7,0,2,4] [] [] t54773 = true := by
  dsimp only [t54773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91055_ok,t91056_ok,t91057_ok,t91058_ok]
  decide +kernel
def t54772 : CertTree := (.conflictDup 2 4 6 8)
theorem t54772_ok : checkTreeNode 12 85 10 [1,0,3,9,0,8,5,7,0,2,4] [] [] t54772 = true := by
  decide +kernel
def t54771 : CertTree := (.conflictDup 1 3 6 8)
theorem t54771_ok : checkTreeNode 12 85 10 [1,9,3,0,0,8,5,7,0,2,4] [] [] t54771 = true := by
  decide +kernel
def t54770 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t54770_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,5,7,0,2,4] [9] [] t54770 = true := by
  decide +kernel
def t54769 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54769_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,7,9,2,4] [] [] t54769 = true := by
  decide +kernel
def t54768 : CertTree := (.branch false t91051 [(1,t91052),(3,t91053),(8,t91054)])
theorem t54768_ok : checkTreeNode 12 85 10 [1,0,3,0,8,9,5,7,0,2,4] [] [] t54768 = true := by
  dsimp only [t54768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91051_ok,t91052_ok,t91053_ok,t91054_ok]
  decide +kernel
def t54767 : CertTree := (.conflictDup 2 4 6 8)
theorem t54767_ok : checkTreeNode 12 85 10 [1,0,3,9,8,0,5,7,0,2,4] [] [] t54767 = true := by
  decide +kernel
def t54766 : CertTree := (.conflictDup 1 3 6 8)
theorem t54766_ok : checkTreeNode 12 85 10 [1,9,3,0,8,0,5,7,0,2,4] [] [] t54766 = true := by
  decide +kernel
def t54765 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54765_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,5,7,0,2,4] [9] [] t54765 = true := by
  decide +kernel
def t54764 : CertTree := (.conflictDup 2 4 8 10)
theorem t54764_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,5,7,9,2,4] [] [] t54764 = true := by
  decide +kernel
def t54763 : CertTree := (.branch false t91047 [(1,t91048),(4,t91049),(8,t91050)])
theorem t54763_ok : checkTreeNode 12 85 10 [1,0,3,8,0,9,5,7,0,2,4] [] [] t54763 = true := by
  dsimp only [t54763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91047_ok,t91048_ok,t91049_ok,t91050_ok]
  decide +kernel
def t54762 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t54762_ok : checkTreeNode 12 85 10 [1,0,3,8,9,0,5,7,0,2,4] [] [] t54762 = true := by
  decide +kernel
def t54761 : CertTree := (.conflictDup 1 3 6 8)
theorem t54761_ok : checkTreeNode 12 85 10 [1,9,3,8,0,0,5,7,0,2,4] [] [] t54761 = true := by
  decide +kernel
def t54760 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54760_ok : checkTreeNode 12 85 10 [1,0,3,8,0,0,5,7,0,2,4] [9] [] t54760 = true := by
  decide +kernel
def t54759 : CertTree := (.conflictDup 6 8 8 11)
theorem t54759_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,5,9,8,2,4] [] [] t54759 = true := by
  decide +kernel
def t54758 : CertTree := (.dual 10004 [(556,p 0x2e5a0e2d0610828f1c83162882),(555,p 0x890838b10830e1882),(833,p 0x890838910830e1882)] [])
theorem t54758_ok : checkTreeNode 12 85 10 [1,0,3,0,9,7,5,0,8,2,4] [] [] t54758 = true := by
  decide +kernel
def t54757 : CertTree := (.conflictDup 2 4 5 7)
theorem t54757_ok : checkTreeNode 12 85 10 [1,0,3,9,0,7,5,0,8,2,4] [] [] t54757 = true := by
  decide +kernel
def t54756 : CertTree := (.conflictDup 0 2 8 10)
theorem t54756_ok : checkTreeNode 12 85 10 [1,9,3,0,0,7,5,0,8,2,4] [] [] t54756 = true := by
  decide +kernel
def t54755 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t54755_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,5,0,8,2,4] [9] [] t54755 = true := by
  decide +kernel
def t54754 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t54754_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,5,8,9,2,4] [] [] t54754 = true := by
  decide +kernel
def t54753 : CertTree := (.branch false t91043 [(1,t91044),(3,t91045),(8,t91046)])
theorem t54753_ok : checkTreeNode 12 85 10 [1,0,3,0,9,7,5,8,0,2,4] [] [] t54753 = true := by
  dsimp only [t54753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91043_ok,t91044_ok,t91045_ok,t91046_ok]
  decide +kernel
def t54752 : CertTree := (.conflictDup 2 4 5 7)
theorem t54752_ok : checkTreeNode 12 85 10 [1,0,3,9,0,7,5,8,0,2,4] [] [] t54752 = true := by
  decide +kernel
def t54751 : CertTree := (.conflictDup 0 3 6 8)
theorem t54751_ok : checkTreeNode 12 85 10 [1,9,3,0,0,7,5,8,0,2,4] [] [] t54751 = true := by
  decide +kernel
def t54750 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t54750_ok : checkTreeNode 12 85 10 [1,0,3,0,0,7,5,8,0,2,4] [9] [] t54750 = true := by
  decide +kernel
def t54749 : CertTree := (.conflictDup 4 6 8 11)
theorem t54749_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,5,0,9,2,4] [] [] t54749 = true := by
  decide +kernel
def t54748 : CertTree := (.branch false t91039 [(1,t91040),(3,t91041),(8,t91042)])
theorem t54748_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,5,9,0,2,4] [] [] t54748 = true := by
  dsimp only [t54748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91039_ok,t91040_ok,t91041_ok,t91042_ok]
  decide +kernel
def t54747 : CertTree := (.conflictDup 2 4 5 7)
theorem t54747_ok : checkTreeNode 12 85 10 [1,0,3,9,8,7,5,0,0,2,4] [] [] t54747 = true := by
  decide +kernel
def t54746 : CertTree := (.conflictDup 1 3 5 7)
theorem t54746_ok : checkTreeNode 12 85 10 [1,9,3,0,8,7,5,0,0,2,4] [] [] t54746 = true := by
  decide +kernel
def t54745 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t54745_ok : checkTreeNode 12 85 10 [1,0,3,0,8,7,5,0,0,2,4] [9] [] t54745 = true := by
  decide +kernel
def t54744 : CertTree := (.conflictDup 2 4 8 10)
theorem t54744_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,5,0,9,2,4] [] [] t54744 = true := by
  decide +kernel
def t54743 : CertTree := (.branch false t91035 [(1,t91036),(4,t91037),(8,t91038)])
theorem t54743_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,5,9,0,2,4] [] [] t54743 = true := by
  dsimp only [t54743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91035_ok,t91036_ok,t91037_ok,t91038_ok]
  decide +kernel
def t54742 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54742_ok : checkTreeNode 12 85 10 [1,0,3,8,9,7,5,0,0,2,4] [] [] t54742 = true := by
  decide +kernel
def t54741 : CertTree := (.conflictDup 1 3 5 7)
theorem t54741_ok : checkTreeNode 12 85 10 [1,9,3,8,0,7,5,0,0,2,4] [] [] t54741 = true := by
  decide +kernel
def t54740 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54740_ok : checkTreeNode 12 85 10 [1,0,3,8,0,7,5,0,0,2,4] [9] [] t54740 = true := by
  decide +kernel
def t54739 : CertTree := (.conflictDup 6 8 8 11)
theorem t54739_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,9,8,2,4] [] [] t54739 = true := by
  decide +kernel
def t54738 : CertTree := (.conflictDup 5 7 8 11)
theorem t54738_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,5,0,8,2,4] [] [] t54738 = true := by
  decide +kernel
def t54737 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t54737_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,5,0,8,2,4] [] [] t54737 = true := by
  decide +kernel
def t54736 : CertTree := (.conflictDup 0 2 8 10)
theorem t54736_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,5,0,8,2,4] [] [] t54736 = true := by
  decide +kernel
def t54735 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t54735_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,0,8,2,4] [9] [] t54735 = true := by
  decide +kernel
def t54734 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54734_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,8,9,2,4] [] [] t54734 = true := by
  decide +kernel
def t54733 : CertTree := (.branch false t91031 [(1,t91032),(3,t91033),(8,t91034)])
theorem t54733_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,5,8,0,2,4] [] [] t54733 = true := by
  dsimp only [t54733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91031_ok,t91032_ok,t91033_ok,t91034_ok]
  decide +kernel
def t54732 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t54732_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,5,8,0,2,4] [] [] t54732 = true := by
  decide +kernel
def t54731 : CertTree := (.conflictDup 0 3 6 8)
theorem t54731_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,5,8,0,2,4] [] [] t54731 = true := by
  decide +kernel
def t54730 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54730_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,8,0,2,4] [9] [] t54730 = true := by
  decide +kernel
def t54729 : CertTree := (.conflictDup 4 6 8 11)
theorem t54729_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,5,0,9,2,4] [] [] t54729 = true := by
  decide +kernel
def t54728 : CertTree := (.branch false t91027 [(1,t91028),(3,t91029),(8,t91030)])
theorem t54728_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,5,9,0,2,4] [] [] t54728 = true := by
  dsimp only [t54728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91027_ok,t91028_ok,t91029_ok,t91030_ok]
  decide +kernel
def t54727 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54727_ok : checkTreeNode 12 85 10 [1,0,3,9,7,8,5,0,0,2,4] [] [] t54727 = true := by
  decide +kernel
def t54726 : CertTree := (.conflictDup 0 3 5 7)
theorem t54726_ok : checkTreeNode 12 85 10 [1,9,3,0,7,8,5,0,0,2,4] [] [] t54726 = true := by
  decide +kernel
def t54725 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t54725_ok : checkTreeNode 12 85 10 [1,0,3,0,7,8,5,0,0,2,4] [9] [] t54725 = true := by
  decide +kernel
def t54724 : CertTree := (.branch false t91022 [(3,t91023),(5,t91024),(7,t91025),(8,t91026)])
theorem t54724_ok : checkTreeNode 12 85 10 [1,8,3,0,7,0,5,0,0,2,4] [] [] t54724 = true := by
  dsimp only [t54724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91022_ok,t91023_ok,t91024_ok,t91025_ok,t91026_ok]
  decide +kernel
def t54723 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54723_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,8,9,2,4] [] [] t54723 = true := by
  decide +kernel
def t54722 : CertTree := (.advance 2 4 t91021)
theorem t54722_ok : checkTreeNode 12 85 10 [1,0,3,7,0,9,5,8,0,2,4] [] [] t54722 = true := by
  dsimp only [t54722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91021_ok]
  decide +kernel
def t54721 : CertTree := (.dual 9998 [(882,p 0x5cb4a05a4e4c8314398818c3162882),(294,p 0x2e4a501cc6122082),(589,p 0x18c60a1082)] [])
theorem t54721_ok : checkTreeNode 12 85 10 [1,0,3,7,9,0,5,8,0,2,4] [] [] t54721 = true := by
  decide +kernel
def t54720 : CertTree := (.conflictDup 0 3 6 8)
theorem t54720_ok : checkTreeNode 12 85 10 [1,9,3,7,0,0,5,8,0,2,4] [] [] t54720 = true := by
  decide +kernel
def t54719 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t54719_ok : checkTreeNode 12 85 10 [1,0,3,7,0,0,5,8,0,2,4] [9] [] t54719 = true := by
  decide +kernel
def t54718 : CertTree := (.dual 10000 [(833,p 0x2e5a0e29061e39481ca3162882),(834,p 0x421014a50e1882)] [])
theorem t54718_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,5,0,9,2,4] [] [] t54718 = true := by
  decide +kernel
def t54717 : CertTree := (.advance 2 4 t91020)
theorem t54717_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,5,9,0,2,4] [] [] t54717 = true := by
  dsimp only [t54717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91020_ok]
  decide +kernel
def t54716 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t54716_ok : checkTreeNode 12 85 10 [1,0,3,7,9,8,5,0,0,2,4] [] [] t54716 = true := by
  decide +kernel
def t54715 : CertTree := (.conflictDup 0 3 5 7)
theorem t54715_ok : checkTreeNode 12 85 10 [1,9,3,7,0,8,5,0,0,2,4] [] [] t54715 = true := by
  decide +kernel
def t54714 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t54714_ok : checkTreeNode 12 85 10 [1,0,3,7,0,8,5,0,0,2,4] [9] [] t54714 = true := by
  decide +kernel
def t29213 : CertTree := (.conflictDup 6 8 8 11)
theorem t29213_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,8,7,2,4] [] [] t29213 = true := by
  decide +kernel
def t29212 : CertTree := (.conflictDup 5 7 8 11)
theorem t29212_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,5,0,7,2,4] [] [] t29212 = true := by
  decide +kernel
def t29211 : CertTree := (.advance 8 10 t54775)
theorem t29211_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,5,0,7,2,4] [] [] t29211 = true := by
  dsimp only [t29211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54775_ok]
  decide +kernel
def t29210 : CertTree := (.dual 10002 [(667,p 0x5cb41c99e39481ca3162882),(333,p 0x5ca41c89e314814a3122082),(667,p 0x10840f14a50e1882)] [])
theorem t29210_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,5,0,7,2,4] [] [] t29210 = true := by
  decide +kernel
def t29209 : CertTree := (.conflictDup 0 2 8 10)
theorem t29209_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,5,0,7,2,4] [] [] t29209 = true := by
  decide +kernel
def t29208 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t29208_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,0,7,2,4] [8] [] t29208 = true := by
  decide +kernel
def t29207 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29207_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,7,8,2,4] [] [] t29207 = true := by
  decide +kernel
def t29206 : CertTree := (.branch false t54770 [(1,t54771),(3,t54772),(4,t54773),(8,t54774)])
theorem t29206_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,5,7,0,2,4] [] [] t29206 = true := by
  dsimp only [t29206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54770_ok,t54771_ok,t54772_ok,t54773_ok,t54774_ok]
  decide +kernel
def t29205 : CertTree := (.branch false t54765 [(1,t54766),(3,t54767),(5,t54768),(8,t54769)])
theorem t29205_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,5,7,0,2,4] [] [] t29205 = true := by
  dsimp only [t29205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54765_ok,t54766_ok,t54767_ok,t54768_ok,t54769_ok]
  decide +kernel
def t29204 : CertTree := (.branch false t54760 [(1,t54761),(4,t54762),(5,t54763),(8,t54764)])
theorem t29204_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,5,7,0,2,4] [] [] t29204 = true := by
  dsimp only [t29204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54760_ok,t54761_ok,t54762_ok,t54763_ok,t54764_ok]
  decide +kernel
def t29203 : CertTree := (.conflictDup 0 3 6 8)
theorem t29203_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,5,7,0,2,4] [] [] t29203 = true := by
  decide +kernel
def t29202 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t29202_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,5,7,0,2,4] [8] [] t29202 = true := by
  decide +kernel
def t29201 : CertTree := (.branch false t54755 [(1,t54756),(3,t54757),(4,t54758),(7,t54759)])
theorem t29201_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,5,0,8,2,4] [] [] t29201 = true := by
  dsimp only [t29201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54755_ok,t54756_ok,t54757_ok,t54758_ok,t54759_ok]
  decide +kernel
def t29200 : CertTree := (.branch false t54750 [(1,t54751),(3,t54752),(4,t54753),(8,t54754)])
theorem t29200_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,5,8,0,2,4] [] [] t29200 = true := by
  dsimp only [t29200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54750_ok,t54751_ok,t54752_ok,t54753_ok,t54754_ok]
  decide +kernel
def t29199 : CertTree := (.branch false t54745 [(1,t54746),(3,t54747),(7,t54748),(8,t54749)])
theorem t29199_ok : checkTreeNode 12 85 9 [1,0,3,0,8,7,5,0,0,2,4] [] [] t29199 = true := by
  dsimp only [t29199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54745_ok,t54746_ok,t54747_ok,t54748_ok,t54749_ok]
  decide +kernel
def t29198 : CertTree := (.branch false t54740 [(1,t54741),(4,t54742),(7,t54743),(8,t54744)])
theorem t29198_ok : checkTreeNode 12 85 9 [1,0,3,8,0,7,5,0,0,2,4] [] [] t29198 = true := by
  dsimp only [t29198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54740_ok,t54741_ok,t54742_ok,t54743_ok,t54744_ok]
  decide +kernel
def t29197 : CertTree := (.conflictDup 0 3 5 7)
theorem t29197_ok : checkTreeNode 12 85 9 [1,8,3,0,0,7,5,0,0,2,4] [] [] t29197 = true := by
  decide +kernel
def t29196 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29196_ok : checkTreeNode 12 85 9 [1,0,3,0,0,7,5,0,0,2,4] [8] [] t29196 = true := by
  decide +kernel
def t29195 : CertTree := (.branch false t54735 [(1,t54736),(3,t54737),(5,t54738),(7,t54739)])
theorem t29195_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,0,8,2,4] [] [] t29195 = true := by
  dsimp only [t29195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54735_ok,t54736_ok,t54737_ok,t54738_ok,t54739_ok]
  decide +kernel
def t29194 : CertTree := (.branch false t54730 [(1,t54731),(3,t54732),(5,t54733),(8,t54734)])
theorem t29194_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,8,0,2,4] [] [] t29194 = true := by
  dsimp only [t29194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54730_ok,t54731_ok,t54732_ok,t54733_ok,t54734_ok]
  decide +kernel
def t29193 : CertTree := (.branch false t54725 [(1,t54726),(3,t54727),(7,t54728),(8,t54729)])
theorem t29193_ok : checkTreeNode 12 85 9 [1,0,3,0,7,8,5,0,0,2,4] [] [] t29193 = true := by
  dsimp only [t29193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54725_ok,t54726_ok,t54727_ok,t54728_ok,t54729_ok]
  decide +kernel
def t29192 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t29192_ok : checkTreeNode 12 85 9 [1,0,3,8,7,0,5,0,0,2,4] [] [] t29192 = true := by
  decide +kernel
def t29191 : CertTree := (.advance 0 2 t54724)
theorem t29191_ok : checkTreeNode 12 85 9 [1,8,3,0,7,0,5,0,0,2,4] [] [] t29191 = true := by
  dsimp only [t29191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54724_ok]
  decide +kernel
def t29190 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29190_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,0,0,2,4] [8] [] t29190 = true := by
  decide +kernel
def t29189 : CertTree := (.conflictDup 2 4 8 10)
theorem t29189_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,0,8,2,4] [] [] t29189 = true := by
  decide +kernel
def t29188 : CertTree := (.branch false t54719 [(1,t54720),(4,t54721),(5,t54722),(8,t54723)])
theorem t29188_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,8,0,2,4] [] [] t29188 = true := by
  dsimp only [t29188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54719_ok,t54720_ok,t54721_ok,t54722_ok,t54723_ok]
  decide +kernel
def t29187 : CertTree := (.branch false t54714 [(1,t54715),(4,t54716),(7,t54717),(8,t54718)])
theorem t29187_ok : checkTreeNode 12 85 9 [1,0,3,7,0,8,5,0,0,2,4] [] [] t29187 = true := by
  dsimp only [t29187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54714_ok,t54715_ok,t54716_ok,t54717_ok,t54718_ok]
  decide +kernel
def t29186 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t29186_ok : checkTreeNode 12 85 9 [1,0,3,7,8,0,5,0,0,2,4] [] [] t29186 = true := by
  decide +kernel
def t29185 : CertTree := (.dual 2 [(1,p 0x1521081a294a),(1,p 0x21081a294a)] [])
theorem t29185_ok : checkTreeNode 12 85 9 [1,8,3,7,0,0,5,0,0,2,4] [] [] t29185 = true := by
  decide +kernel
def t29184 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29184_ok : checkTreeNode 12 85 9 [1,0,3,7,0,0,5,0,0,2,4] [8] [] t29184 = true := by
  decide +kernel
def t14846 : CertTree := (.branch false t29208 [(1,t29209),(3,t29210),(4,t29211),(5,t29212),(7,t29213)])
theorem t14846_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,0,7,2,4] [] [] t14846 = true := by
  dsimp only [t14846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29208_ok,t29209_ok,t29210_ok,t29211_ok,t29212_ok,t29213_ok]
  decide +kernel
def t14845 : CertTree := (.branch false t29202 [(1,t29203),(3,t29204),(4,t29205),(5,t29206),(8,t29207)])
theorem t14845_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,7,0,2,4] [] [] t14845 = true := by
  dsimp only [t14845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29202_ok,t29203_ok,t29204_ok,t29205_ok,t29206_ok,t29207_ok]
  decide +kernel
def t14844 : CertTree := (.branch false t29196 [(1,t29197),(3,t29198),(4,t29199),(7,t29200),(8,t29201)])
theorem t14844_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,5,0,0,2,4] [] [] t14844 = true := by
  dsimp only [t14844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29196_ok,t29197_ok,t29198_ok,t29199_ok,t29200_ok,t29201_ok]
  decide +kernel
def t14843 : CertTree := (.branch false t29190 [(1,t29191),(3,t29192),(5,t29193),(7,t29194),(8,t29195)])
theorem t14843_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,5,0,0,2,4] [] [] t14843 = true := by
  dsimp only [t14843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29190_ok,t29191_ok,t29192_ok,t29193_ok,t29194_ok,t29195_ok]
  decide +kernel
def t14842 : CertTree := (.branch false t29184 [(1,t29185),(4,t29186),(5,t29187),(7,t29188),(8,t29189)])
theorem t14842_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,5,0,0,2,4] [] [] t14842 = true := by
  dsimp only [t14842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29184_ok,t29185_ok,t29186_ok,t29187_ok,t29188_ok,t29189_ok]
  decide +kernel
def t14841 : CertTree := (.dual 10000 [(3333,p 0x5d121071e5922106),(3334,p 0x84206962108)] [])
theorem t14841_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,5,0,0,2,4] [] [] t14841 = true := by
  decide +kernel
def t14840 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t14840_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,0,0,2,4] [7] [] t14840 = true := by
  decide +kernel
def t6936 : CertTree := (.branch false t14840 [(1,t14841),(3,t14842),(4,t14843),(5,t14844),(7,t14845),(8,t14846)])
theorem t6936_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,0,0,2,4] [] [] t6936 = true := by
  dsimp only [t6936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14840_ok,t14841_ok,t14842_ok,t14843_ok,t14844_ok,t14845_ok,t14846_ok]
  decide +kernel
def t2617 : CertTree := (.advance 9 11 t6936)
theorem t2617_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,0,0,2,4] [] [] t2617 = true := by
  dsimp only [t2617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6936_ok]
  decide +kernel
end Pure12L85
