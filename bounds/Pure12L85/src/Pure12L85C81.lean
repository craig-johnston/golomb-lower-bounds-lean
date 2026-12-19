import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210365 : CertTree := (.dual 9998 [(714,p 0x68c41842082102),(2143,p 0x122106)] [])
theorem t210365_ok : checkTreeNode 12 85 17 [1,9,3,0,8,6,11,4,16,2,5] [] [] t210365 = true := by
  decide +kernel
def t210364 : CertTree := (.conflictDup 0 4 4 8)
theorem t210364_ok : checkTreeNode 12 85 17 [1,9,3,16,8,6,11,4,0,2,5] [] [] t210364 = true := by
  decide +kernel
def t210363 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210363_ok : checkTreeNode 12 85 17 [1,9,3,0,8,6,11,4,0,2,5] [16] [] t210363 = true := by
  decide +kernel
def t210362 : CertTree := (.conflictDup 4 7 8 11)
theorem t210362_ok : checkTreeNode 12 85 17 [1,10,3,0,6,9,8,4,16,2,5] [] [] t210362 = true := by
  decide +kernel
def t210361 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e)] [])
theorem t210361_ok : checkTreeNode 12 85 17 [1,10,3,16,6,9,8,4,0,2,5] [] [] t210361 = true := by
  decide +kernel
def t210360 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210360_ok : checkTreeNode 12 85 17 [1,10,3,0,6,9,8,4,0,2,5] [16] [] t210360 = true := by
  decide +kernel
def t210359 : CertTree := (.conflictDup 5 8 8 11)
theorem t210359_ok : checkTreeNode 12 85 17 [1,9,3,0,6,8,11,4,16,2,5] [] [] t210359 = true := by
  decide +kernel
def t210358 : CertTree := (.conflictDup 2 4 5 7)
theorem t210358_ok : checkTreeNode 12 85 17 [1,9,3,16,6,8,11,4,0,2,5] [] [] t210358 = true := by
  decide +kernel
def t210357 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210357_ok : checkTreeNode 12 85 17 [1,9,3,0,6,8,11,4,0,2,5] [16] [] t210357 = true := by
  decide +kernel
def t208747 : CertTree := (.branch false t210363 [(3,t210364),(8,t210365)])
theorem t208747_ok : checkTreeNode 12 85 16 [1,9,3,0,8,6,11,4,0,2,5] [] [] t208747 = true := by
  dsimp only [t208747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210363_ok,t210364_ok,t210365_ok]
  decide +kernel
def t208746 : CertTree := (.branch false t210360 [(3,t210361),(8,t210362)])
theorem t208746_ok : checkTreeNode 12 85 16 [1,10,3,0,6,9,8,4,0,2,5] [] [] t208746 = true := by
  dsimp only [t208746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210360_ok,t210361_ok,t210362_ok]
  decide +kernel
def t208745 : CertTree := (.branch false t210357 [(3,t210358),(8,t210359)])
theorem t208745_ok : checkTreeNode 12 85 16 [1,9,3,0,6,8,11,4,0,2,5] [] [] t208745 = true := by
  dsimp only [t208745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210357_ok,t210358_ok,t210359_ok]
  decide +kernel
def t203241 : CertTree := (.advance 6 8 t208747)
theorem t203241_ok : checkTreeNode 12 85 15 [1,9,3,0,8,6,11,4,0,2,5] [] [] t203241 = true := by
  dsimp only [t203241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208747_ok]
  decide +kernel
def t203240 : CertTree := (.conflictDup 4 6 8 10)
theorem t203240_ok : checkTreeNode 12 85 15 [1,8,3,0,10,6,13,4,14,2,5] [] [] t203240 = true := by
  decide +kernel
def t203239 : CertTree := (.conflictDup 2 4 6 8)
theorem t203239_ok : checkTreeNode 12 85 15 [1,8,3,14,10,6,13,4,0,2,5] [] [] t203239 = true := by
  decide +kernel
def t203238 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203238_ok : checkTreeNode 12 85 15 [1,8,3,0,10,6,13,4,0,2,5] [14] [] t203238 = true := by
  decide +kernel
def t203237 : CertTree := (.advance 4 6 t208746)
theorem t203237_ok : checkTreeNode 12 85 15 [1,10,3,0,6,9,8,4,0,2,5] [] [] t203237 = true := by
  dsimp only [t203237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208746_ok]
  decide +kernel
def t203236 : CertTree := (.advance 6 8 t208745)
theorem t203236_ok : checkTreeNode 12 85 15 [1,9,3,0,6,8,11,4,0,2,5] [] [] t203236 = true := by
  dsimp only [t203236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208745_ok]
  decide +kernel
def t203235 : CertTree := (.conflictDup 4 6 8 10)
theorem t203235_ok : checkTreeNode 12 85 15 [1,8,3,0,6,10,13,4,14,2,5] [] [] t203235 = true := by
  decide +kernel
def t203234 : CertTree := (.conflictDup 2 4 6 8)
theorem t203234_ok : checkTreeNode 12 85 15 [1,8,3,14,6,10,13,4,0,2,5] [] [] t203234 = true := by
  decide +kernel
def t203233 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203233_ok : checkTreeNode 12 85 15 [1,8,3,0,6,10,13,4,0,2,5] [14] [] t203233 = true := by
  decide +kernel
def t190475 : CertTree := (.advance 4 6 t203241)
theorem t190475_ok : checkTreeNode 12 85 14 [1,9,3,0,8,6,11,4,0,2,5] [] [] t190475 = true := by
  dsimp only [t190475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203241_ok]
  decide +kernel
def t190474 : CertTree := (.dual 10001 [(1667,p 0x44839858841842082102),(1666,p 0x839c2108)] [])
theorem t190474_ok : checkTreeNode 12 85 14 [1,8,3,0,10,6,0,4,13,2,5] [] [] t190474 = true := by
  decide +kernel
def t190473 : CertTree := (.branch false t203238 [(3,t203239),(8,t203240)])
theorem t190473_ok : checkTreeNode 12 85 14 [1,8,3,0,10,6,13,4,0,2,5] [] [] t190473 = true := by
  dsimp only [t190473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203238_ok,t203239_ok,t203240_ok]
  decide +kernel
def t190472 : CertTree := (.conflictDup 2 4 4 6)
theorem t190472_ok : checkTreeNode 12 85 14 [1,8,3,13,10,6,0,4,0,2,5] [] [] t190472 = true := by
  decide +kernel
def t190471 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190471_ok : checkTreeNode 12 85 14 [1,8,3,0,10,6,0,4,0,2,5] [13] [] t190471 = true := by
  decide +kernel
def t190470 : CertTree := (.advance 0 3 t203237)
theorem t190470_ok : checkTreeNode 12 85 14 [1,10,3,0,6,9,8,4,0,2,5] [] [] t190470 = true := by
  dsimp only [t190470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203237_ok]
  decide +kernel
def t190469 : CertTree := (.advance 4 6 t203236)
theorem t190469_ok : checkTreeNode 12 85 14 [1,9,3,0,6,8,11,4,0,2,5] [] [] t190469 = true := by
  dsimp only [t190469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203236_ok]
  decide +kernel
def t190468 : CertTree := (.dual 10001 [(1667,p 0x44839858841842082102),(1666,p 0x839c2108)] [])
theorem t190468_ok : checkTreeNode 12 85 14 [1,8,3,0,6,10,0,4,13,2,5] [] [] t190468 = true := by
  decide +kernel
def t190467 : CertTree := (.branch false t203233 [(3,t203234),(8,t203235)])
theorem t190467_ok : checkTreeNode 12 85 14 [1,8,3,0,6,10,13,4,0,2,5] [] [] t190467 = true := by
  dsimp only [t190467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203233_ok,t203234_ok,t203235_ok]
  decide +kernel
def t190466 : CertTree := (.conflictDup 2 4 4 6)
theorem t190466_ok : checkTreeNode 12 85 14 [1,8,3,13,6,10,0,4,0,2,5] [] [] t190466 = true := by
  decide +kernel
def t190465 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t190465_ok : checkTreeNode 12 85 14 [1,8,3,0,6,10,0,4,0,2,5] [13] [] t190465 = true := by
  decide +kernel
def t165160 : CertTree := (.advance 0 3 t190475)
theorem t165160_ok : checkTreeNode 12 85 13 [1,9,3,0,8,6,11,4,0,2,5] [] [] t165160 = true := by
  dsimp only [t165160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190475_ok]
  decide +kernel
def t165159 : CertTree := (.branch false t190471 [(3,t190472),(6,t190473),(8,t190474)])
theorem t165159_ok : checkTreeNode 12 85 13 [1,8,3,0,10,6,0,4,0,2,5] [] [] t165159 = true := by
  dsimp only [t165159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190471_ok,t190472_ok,t190473_ok,t190474_ok]
  decide +kernel
def t165158 : CertTree := (.advance 1 3 t190470)
theorem t165158_ok : checkTreeNode 12 85 13 [1,10,3,0,6,9,8,4,0,2,5] [] [] t165158 = true := by
  dsimp only [t165158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190470_ok]
  decide +kernel
def t165157 : CertTree := (.advance 0 3 t190469)
theorem t165157_ok : checkTreeNode 12 85 13 [1,9,3,0,6,8,11,4,0,2,5] [] [] t165157 = true := by
  dsimp only [t165157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190469_ok]
  decide +kernel
def t165156 : CertTree := (.branch false t190465 [(3,t190466),(6,t190467),(8,t190468)])
theorem t165156_ok : checkTreeNode 12 85 13 [1,8,3,0,6,10,0,4,0,2,5] [] [] t165156 = true := by
  dsimp only [t165156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190465_ok,t190466_ok,t190467_ok,t190468_ok]
  decide +kernel
def t128351 : CertTree := (.conflictDup 0 3 8 10)
theorem t128351_ok : checkTreeNode 12 85 12 [1,9,3,0,8,6,0,4,11,2,5] [] [] t128351 = true := by
  decide +kernel
def t128350 : CertTree := (.advance 1 3 t165160)
theorem t128350_ok : checkTreeNode 12 85 12 [1,9,3,0,8,6,11,4,0,2,5] [] [] t128350 = true := by
  dsimp only [t128350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165160_ok]
  decide +kernel
def t128349 : CertTree := (.conflictDup 2 4 4 6)
theorem t128349_ok : checkTreeNode 12 85 12 [1,9,3,11,8,6,0,4,0,2,5] [] [] t128349 = true := by
  decide +kernel
def t128348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128348_ok : checkTreeNode 12 85 12 [1,9,3,0,8,6,0,4,0,2,5] [11] [] t128348 = true := by
  decide +kernel
def t128347 : CertTree := (.advance 0 3 t165159)
theorem t128347_ok : checkTreeNode 12 85 12 [1,8,3,0,10,6,0,4,0,2,5] [] [] t128347 = true := by
  dsimp only [t128347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165159_ok]
  decide +kernel
def t128346 : CertTree := (.advance 6 8 t165158)
theorem t128346_ok : checkTreeNode 12 85 12 [1,10,3,0,6,9,8,4,0,2,5] [] [] t128346 = true := by
  dsimp only [t128346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165158_ok]
  decide +kernel
def t128345 : CertTree := (.conflictDup 0 3 8 10)
theorem t128345_ok : checkTreeNode 12 85 12 [1,9,3,0,6,8,0,4,11,2,5] [] [] t128345 = true := by
  decide +kernel
def t128344 : CertTree := (.advance 1 3 t165157)
theorem t128344_ok : checkTreeNode 12 85 12 [1,9,3,0,6,8,11,4,0,2,5] [] [] t128344 = true := by
  dsimp only [t128344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165157_ok]
  decide +kernel
def t128343 : CertTree := (.conflictDup 2 4 4 6)
theorem t128343_ok : checkTreeNode 12 85 12 [1,9,3,11,6,8,0,4,0,2,5] [] [] t128343 = true := by
  decide +kernel
def t128342 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128342_ok : checkTreeNode 12 85 12 [1,9,3,0,6,8,0,4,0,2,5] [11] [] t128342 = true := by
  decide +kernel
def t128341 : CertTree := (.advance 0 3 t165156)
theorem t128341_ok : checkTreeNode 12 85 12 [1,8,3,0,6,10,0,4,0,2,5] [] [] t128341 = true := by
  dsimp only [t128341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165156_ok]
  decide +kernel
def t90933 : CertTree := (.branch false t128348 [(3,t128349),(6,t128350),(8,t128351)])
theorem t90933_ok : checkTreeNode 12 85 11 [1,9,3,0,8,6,0,4,0,2,5] [] [] t90933 = true := by
  dsimp only [t90933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128348_ok,t128349_ok,t128350_ok,t128351_ok]
  decide +kernel
def t90932 : CertTree := (.conflictDup 0 3 8 10)
theorem t90932_ok : checkTreeNode 12 85 11 [1,8,3,0,0,6,0,4,10,2,5] [] [] t90932 = true := by
  decide +kernel
def t90931 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t90931_ok : checkTreeNode 12 85 11 [1,8,3,0,0,6,10,4,0,2,5] [] [] t90931 = true := by
  decide +kernel
def t90930 : CertTree := (.advance 1 3 t128347)
theorem t90930_ok : checkTreeNode 12 85 11 [1,8,3,0,10,6,0,4,0,2,5] [] [] t90930 = true := by
  dsimp only [t90930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128347_ok]
  decide +kernel
def t90929 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t90929_ok : checkTreeNode 12 85 11 [1,8,3,10,0,6,0,4,0,2,5] [] [] t90929 = true := by
  decide +kernel
def t90928 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90928_ok : checkTreeNode 12 85 11 [1,8,3,0,0,6,0,4,0,2,5] [10] [] t90928 = true := by
  decide +kernel
def t90927 : CertTree := (.conflictDup 5 7 8 11)
theorem t90927_ok : checkTreeNode 12 85 11 [1,0,3,0,6,9,8,4,10,2,5] [] [] t90927 = true := by
  decide +kernel
def t90926 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t90926_ok : checkTreeNode 12 85 11 [1,0,3,10,6,9,8,4,0,2,5] [] [] t90926 = true := by
  decide +kernel
def t90925 : CertTree := (.advance 0 2 t128346)
theorem t90925_ok : checkTreeNode 12 85 11 [1,10,3,0,6,9,8,4,0,2,5] [] [] t90925 = true := by
  dsimp only [t90925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128346_ok]
  decide +kernel
def t90924 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90924_ok : checkTreeNode 12 85 11 [1,0,3,0,6,9,8,4,0,2,5] [10] [] t90924 = true := by
  decide +kernel
def t90923 : CertTree := (.conflictDup 5 7 8 11)
theorem t90923_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,9,4,10,2,5] [] [] t90923 = true := by
  decide +kernel
def t90922 : CertTree := (.conflictDup 2 4 6 8)
theorem t90922_ok : checkTreeNode 12 85 11 [1,0,3,10,6,8,9,4,0,2,5] [] [] t90922 = true := by
  decide +kernel
def t90921 : CertTree := (.conflictDup 1 3 6 8)
theorem t90921_ok : checkTreeNode 12 85 11 [1,10,3,0,6,8,9,4,0,2,5] [] [] t90921 = true := by
  decide +kernel
def t90920 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t90920_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,9,4,0,2,5] [10] [] t90920 = true := by
  decide +kernel
def t90919 : CertTree := (.branch false t128342 [(3,t128343),(6,t128344),(8,t128345)])
theorem t90919_ok : checkTreeNode 12 85 11 [1,9,3,0,6,8,0,4,0,2,5] [] [] t90919 = true := by
  dsimp only [t90919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128342_ok,t128343_ok,t128344_ok,t128345_ok]
  decide +kernel
def t90918 : CertTree := (.conflictDup 0 3 8 10)
theorem t90918_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,0,4,10,2,5] [] [] t90918 = true := by
  decide +kernel
def t90917 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e44831468a41852082902),(417,p 0x5cb4a0524e44831458a41842082102),(1667,p 0x318c)] [])
theorem t90917_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,10,4,0,2,5] [] [] t90917 = true := by
  decide +kernel
def t90916 : CertTree := (.advance 1 3 t128341)
theorem t90916_ok : checkTreeNode 12 85 11 [1,8,3,0,6,10,0,4,0,2,5] [] [] t90916 = true := by
  dsimp only [t90916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128341_ok]
  decide +kernel
def t90915 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t90915_ok : checkTreeNode 12 85 11 [1,8,3,10,6,0,0,4,0,2,5] [] [] t90915 = true := by
  decide +kernel
def t90914 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t90914_ok : checkTreeNode 12 85 11 [1,8,3,0,6,0,0,4,0,2,5] [10] [] t90914 = true := by
  decide +kernel
def t54625 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54625_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,0,4,9,2,5] [] [] t54625 = true := by
  decide +kernel
def t54624 : CertTree := (.dual 16 [(2,p 0x172d2814938d1883122082),(1,p 0xe1882)] [])
theorem t54624_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,9,4,0,2,5] [] [] t54624 = true := by
  decide +kernel
def t54623 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54623_ok : checkTreeNode 12 85 10 [1,0,3,9,8,6,0,4,0,2,5] [] [] t54623 = true := by
  decide +kernel
def t54622 : CertTree := (.advance 0 2 t90933)
theorem t54622_ok : checkTreeNode 12 85 10 [1,9,3,0,8,6,0,4,0,2,5] [] [] t54622 = true := by
  dsimp only [t54622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90933_ok]
  decide +kernel
def t54621 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54621_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,0,4,0,2,5] [9] [] t54621 = true := by
  decide +kernel
def t54620 : CertTree := (.branch false t90928 [(3,t90929),(4,t90930),(6,t90931),(8,t90932)])
theorem t54620_ok : checkTreeNode 12 85 10 [1,8,3,0,0,6,0,4,0,2,5] [] [] t54620 = true := by
  dsimp only [t54620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90928_ok,t90929_ok,t90930_ok,t90931_ok,t90932_ok]
  decide +kernel
def t54619 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54619_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,8,4,9,2,5] [] [] t54619 = true := by
  decide +kernel
def t54618 : CertTree := (.branch false t90924 [(1,t90925),(3,t90926),(8,t90927)])
theorem t54618_ok : checkTreeNode 12 85 10 [1,0,3,0,6,9,8,4,0,2,5] [] [] t54618 = true := by
  dsimp only [t54618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90924_ok,t90925_ok,t90926_ok,t90927_ok]
  decide +kernel
def t54617 : CertTree := (.conflictDup 2 4 6 8)
theorem t54617_ok : checkTreeNode 12 85 10 [1,0,3,9,6,0,8,4,0,2,5] [] [] t54617 = true := by
  decide +kernel
def t54616 : CertTree := (.conflictDup 1 3 6 8)
theorem t54616_ok : checkTreeNode 12 85 10 [1,9,3,0,6,0,8,4,0,2,5] [] [] t54616 = true := by
  decide +kernel
def t54615 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54615_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,8,4,0,2,5] [9] [] t54615 = true := by
  decide +kernel
def t54614 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54614_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,0,4,9,2,5] [] [] t54614 = true := by
  decide +kernel
def t54613 : CertTree := (.branch false t90920 [(1,t90921),(3,t90922),(8,t90923)])
theorem t54613_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,9,4,0,2,5] [] [] t54613 = true := by
  dsimp only [t54613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90920_ok,t90921_ok,t90922_ok,t90923_ok]
  decide +kernel
def t54612 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54612_ok : checkTreeNode 12 85 10 [1,0,3,9,6,8,0,4,0,2,5] [] [] t54612 = true := by
  decide +kernel
def t54611 : CertTree := (.advance 0 2 t90919)
theorem t54611_ok : checkTreeNode 12 85 10 [1,9,3,0,6,8,0,4,0,2,5] [] [] t54611 = true := by
  dsimp only [t54611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90919_ok]
  decide +kernel
def t54610 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54610_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,0,4,0,2,5] [9] [] t54610 = true := by
  decide +kernel
def t54609 : CertTree := (.branch false t90914 [(3,t90915),(5,t90916),(6,t90917),(8,t90918)])
theorem t54609_ok : checkTreeNode 12 85 10 [1,8,3,0,6,0,0,4,0,2,5] [] [] t54609 = true := by
  dsimp only [t54609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90914_ok,t90915_ok,t90916_ok,t90917_ok,t90918_ok]
  decide +kernel
def t29135 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29135_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,0,4,8,2,5] [] [] t29135 = true := by
  decide +kernel
def t29134 : CertTree := (.dual 10001 [(208,p 0xb96940b49c5a4c4511883162882),(834,p 0x5cb4a0524e44d1483122082),(833,p 0x4a5234910830e1882)] [])
theorem t29134_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,8,4,0,2,5] [] [] t29134 = true := by
  decide +kernel
def t29133 : CertTree := (.branch false t54621 [(1,t54622),(3,t54623),(6,t54624),(8,t54625)])
theorem t29133_ok : checkTreeNode 12 85 9 [1,0,3,0,8,6,0,4,0,2,5] [] [] t29133 = true := by
  dsimp only [t29133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54621_ok,t54622_ok,t54623_ok,t54624_ok,t54625_ok]
  decide +kernel
def t29132 : CertTree := (.dual 10000 [(104,p 0xb96941728e622414820a31a3082),(1042,p 0xb96941320e61e314814a3122082),(312,p 0xb94941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t29132_ok : checkTreeNode 12 85 9 [1,0,3,8,0,6,0,4,0,2,5] [] [] t29132 = true := by
  decide +kernel
def t29131 : CertTree := (.advance 0 2 t54620)
theorem t29131_ok : checkTreeNode 12 85 9 [1,8,3,0,0,6,0,4,0,2,5] [] [] t29131 = true := by
  dsimp only [t29131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54620_ok]
  decide +kernel
def t29130 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29130_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,0,4,0,2,5] [8] [] t29130 = true := by
  decide +kernel
def t29129 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29129_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,0,4,8,2,5] [] [] t29129 = true := by
  decide +kernel
def t29128 : CertTree := (.branch false t54615 [(1,t54616),(3,t54617),(5,t54618),(8,t54619)])
theorem t29128_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,8,4,0,2,5] [] [] t29128 = true := by
  dsimp only [t29128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54615_ok,t54616_ok,t54617_ok,t54618_ok,t54619_ok]
  decide +kernel
def t29127 : CertTree := (.branch false t54610 [(1,t54611),(3,t54612),(6,t54613),(8,t54614)])
theorem t29127_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,0,4,0,2,5] [] [] t29127 = true := by
  dsimp only [t29127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54610_ok,t54611_ok,t54612_ok,t54613_ok,t54614_ok]
  decide +kernel
def t29126 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t29126_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,0,4,0,2,5] [] [] t29126 = true := by
  decide +kernel
def t29125 : CertTree := (.advance 0 2 t54609)
theorem t29125_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,0,4,0,2,5] [] [] t29125 = true := by
  dsimp only [t29125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54609_ok]
  decide +kernel
def t29124 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29124_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,0,4,0,2,5] [8] [] t29124 = true := by
  decide +kernel
def t14825 : CertTree := (.branch false t29130 [(1,t29131),(3,t29132),(4,t29133),(6,t29134),(8,t29135)])
theorem t14825_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,0,4,0,2,5] [] [] t14825 = true := by
  dsimp only [t14825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29130_ok,t29131_ok,t29132_ok,t29133_ok,t29134_ok,t29135_ok]
  decide +kernel
def t14824 : CertTree := (.branch false t29124 [(1,t29125),(3,t29126),(5,t29127),(6,t29128),(8,t29129)])
theorem t14824_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,0,4,0,2,5] [] [] t14824 = true := by
  dsimp only [t14824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29124_ok,t29125_ok,t29126_ok,t29127_ok,t29128_ok,t29129_ok]
  decide +kernel
def t6933 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6933_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,4,6,2,5] [] [] t6933 = true := by
  decide +kernel
def t6932 : CertTree := (.dual 10002 [(556,p 0x172d2816939344f1883162882),(555,p 0x172d2814939144b1483122082),(556,p 0x3cb10840e1882)] [])
theorem t6932_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,6,4,0,2,5] [] [] t6932 = true := by
  decide +kernel
def t6931 : CertTree := (.advance 9 11 t14825)
theorem t6931_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,0,4,0,2,5] [] [] t6931 = true := by
  dsimp only [t6931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14825_ok]
  decide +kernel
def t6930 : CertTree := (.advance 9 11 t14824)
theorem t6930_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,0,4,0,2,5] [] [] t6930 = true := by
  dsimp only [t6930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14824_ok]
  decide +kernel
def t6929 : CertTree := (.dual 10005 [(455,p 0x172d282e9a2414818a3162882),(909,p 0x172d282289a314814a3122082),(454,p 0x1118c60a1082)] [])
theorem t6929_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,0,4,0,2,5] [] [] t6929 = true := by
  decide +kernel
def t6928 : CertTree := (.conflictDup 0 2 9 11)
theorem t6928_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,0,4,0,2,5] [] [] t6928 = true := by
  decide +kernel
def t6927 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6927_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,4,0,2,5] [6] [] t6927 = true := by
  decide +kernel
def t2611 : CertTree := (.branch false t6927 [(1,t6928),(3,t6929),(4,t6930),(5,t6931),(6,t6932),(8,t6933)])
theorem t2611_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,4,0,2,5] [] [] t2611 = true := by
  dsimp only [t2611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6927_ok,t6928_ok,t6929_ok,t6930_ok,t6931_ok,t6932_ok,t6933_ok]
  decide +kernel
def t2610 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f1883162882),(1,p 0xb96b50b5a45ad04d13cd1483122082),(2,p 0xb96b50b5a45ad04513cd1083122082),(3,p 0x172d6a16b4913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t2610_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,4,5,2,0] [] [] t2610 = true := by
  decide +kernel
def t2609 : CertTree := (.dual 9998 [(526,p 0xb96b5172d2816939344f1883162882),(181,p 0xb96b5172d2816939344b1483162882),(115,p 0xb96b5172d2816939344b1483122082),(181,p 0xb96b5172d2816939144b1483122082),(148,p 0x172d6a1294912c910830e1882),(148,p 0x2e5ad444b10840e1882),(543,p 0x2e5ad434b10840a1082),(148,p 0xb96b50d14a50a1082)] [])
theorem t2609_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,4,0,2,0] [] [] t2609 = true := by
  decide +kernel
def t2608 : CertTree := (.dual 16 [(2,p 0xb96b5172d282241cc44d1483122082),(1,p 0xb96b51529282241cc34910830e1882)] [])
theorem t2608_ok : checkTreeNode 12 85 6 [1,0,3,0,0,5,0,4,0,2,0] [] [] t2608 = true := by
  decide +kernel
def t2607 : CertTree := (.dual 10002 [(759,p 0xb96b5172d282a890628d1883162882),(103,p 0xb96b5172d282a88e628b1483122082),(586,p 0xb96b51729282288e628b10830e1882),(35,p 0x2e5ad45ca4a089a318a10840e1882),(207,p 0x2e5ad43cd18c50e1882)] [])
theorem t2607_ok : checkTreeNode 12 85 6 [1,0,3,0,5,0,0,4,0,2,0] [] [] t2607 = true := by
  decide +kernel
def t2606 : CertTree := (.dual 10001 [(60,p 0xb96b5172d282689e39481ca3162882),(181,p 0xb96b5172d282689e39481ca3122082),(964,p 0xb96b5172d282689e314814a3122082),(60,p 0xb96b51729282689e314814a3122082),(181,p 0xb96b51725282289e314814a3122082),(120,p 0x172d6a1694913cd14a4122082),(121,p 0x5cb5a84a5244f14a50e1882)] [])
theorem t2606_ok : checkTreeNode 12 85 6 [1,0,3,5,0,0,0,4,0,2,0] [] [] t2606 = true := by
  decide +kernel
def t2605 : CertTree := (.dual 10000 [(806,p 0xb96b5172d282689e68a41842082102),(162,p 0xb96b51729282279a58841842082102),(80,p 0x2e5ad45ca4a089e6962106),(162,p 0xb96b50b4a489e6962106),(484,p 0x2e5ad42d292279a2908),(241,p 0x2e5ad42d292279a2108),(162,p 0x2e5ad42d291e7962108),(1451,p 0x172d6a1e6962108)] [])
theorem t2605_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,4,0,2,0] [] [] t2605 = true := by
  decide +kernel
def t2604 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f1883162882),(1,p 0x172d6a2e5a504d13cd1483122082),(2,p 0x172d6a2e5a504513cd1083122082),(3,p 0x172d6a1694913cd14840e1882),(1,p 0xb96b50f34b10840a1082),(15,p 0x5ad6)] [])
theorem t2604_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,4,0,2,0] [5] [] t2604 = true := by
  decide +kernel
def t802 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d34472906962882),(1,p 0x2e5ad45d74d13c62905922082),(2,p 0x2e5ad45d74513c62904922082),(3,p 0x2e5ad45d144f34529038e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t802_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,0,2,0] [4] [] t802 = true := by
  decide +kernel
def t800 : CertTree := (.dual 10001 [(59,p 0x172d6a16b4975d344f1c83162882),(353,p 0x172d6a16b4975d33cf1883162882),(117,p 0x172d6a16b4975533cf1883122082),(59,p 0x172d6a16b4974cf3cd1883122082),(530,p 0x172d6a16b4954cf3cb14830e1882),(882,p 0x172d6a16b4933cf34910830e1882)] [])
theorem t800_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,0,4,2,0] [] [] t800 = true := by
  decide +kernel
def t799 : CertTree := (.branch false t2604 [(1,t2605),(3,t2606),(4,t2607),(5,t2608),(6,t2609),(8,t2610),(10,t2611)])
theorem t799_ok : checkTreeNode 12 85 5 [1,0,3,0,0,0,0,4,0,2,0] [] [] t799 = true := by
  dsimp only [t799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2604_ok,t2605_ok,t2606_ok,t2607_ok,t2608_ok,t2609_ok,t2610_ok,t2611_ok]
  decide +kernel
end Pure12L85
