import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208777 : CertTree := (.conflictDup 4 7 7 10)
theorem t208777_ok : checkTreeNode 12 85 16 [1,9,4,0,3,8,12,6,15,2,5] [] [] t208777 = true := by
  decide +kernel
def t208776 : CertTree := (.conflictDup 3 5 6 8)
theorem t208776_ok : checkTreeNode 12 85 16 [1,9,4,15,3,8,12,6,0,2,5] [] [] t208776 = true := by
  decide +kernel
def t208775 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208775_ok : checkTreeNode 12 85 16 [1,9,4,0,3,8,12,6,0,2,5] [15] [] t208775 = true := by
  decide +kernel
def t208774 : CertTree := (.conflictDup 5 7 7 9)
theorem t208774_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,10,6,15,2,5] [] [] t208774 = true := by
  decide +kernel
def t208773 : CertTree := (.conflictDup 1 4 5 8)
theorem t208773_ok : checkTreeNode 12 85 16 [1,8,4,15,3,11,10,6,0,2,5] [] [] t208773 = true := by
  decide +kernel
def t208772 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208772_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,10,6,0,2,5] [15] [] t208772 = true := by
  decide +kernel
def t208771 : CertTree := (.conflictDup 5 7 8 10)
theorem t208771_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,6,10,15,2,5] [] [] t208771 = true := by
  decide +kernel
def t208770 : CertTree := (.conflictDup 1 4 5 8)
theorem t208770_ok : checkTreeNode 12 85 16 [1,8,4,15,3,11,6,10,0,2,5] [] [] t208770 = true := by
  decide +kernel
def t208769 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208769_ok : checkTreeNode 12 85 16 [1,8,4,0,3,11,6,10,0,2,5] [15] [] t208769 = true := by
  decide +kernel
def t203334 : CertTree := (.branch false t208775 [(3,t208776),(8,t208777)])
theorem t203334_ok : checkTreeNode 12 85 15 [1,9,4,0,3,8,12,6,0,2,5] [] [] t203334 = true := by
  dsimp only [t203334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208775_ok,t208776_ok,t208777_ok]
  decide +kernel
def t203333 : CertTree := (.branch false t208772 [(3,t208773),(8,t208774)])
theorem t203333_ok : checkTreeNode 12 85 15 [1,8,4,0,3,11,10,6,0,2,5] [] [] t203333 = true := by
  dsimp only [t203333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208772_ok,t208773_ok,t208774_ok]
  decide +kernel
def t203332 : CertTree := (.branch false t208769 [(3,t208770),(8,t208771)])
theorem t203332_ok : checkTreeNode 12 85 15 [1,8,4,0,3,11,6,10,0,2,5] [] [] t203332 = true := by
  dsimp only [t203332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208769_ok,t208770_ok,t208771_ok]
  decide +kernel
def t190609 : CertTree := (.advance 0 3 t203334)
theorem t190609_ok : checkTreeNode 12 85 14 [1,9,4,0,3,8,12,6,0,2,5] [] [] t190609 = true := by
  dsimp only [t190609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203334_ok]
  decide +kernel
def t190608 : CertTree := (.advance 4 6 t203333)
theorem t190608_ok : checkTreeNode 12 85 14 [1,8,4,0,3,11,10,6,0,2,5] [] [] t190608 = true := by
  dsimp only [t190608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203333_ok]
  decide +kernel
def t190607 : CertTree := (.advance 4 6 t203332)
theorem t190607_ok : checkTreeNode 12 85 14 [1,8,4,0,3,11,6,10,0,2,5] [] [] t190607 = true := by
  dsimp only [t190607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203332_ok]
  decide +kernel
def t190606 : CertTree := (.conflictDup 6 8 8 11)
theorem t190606_ok : checkTreeNode 12 85 14 [1,10,4,0,3,6,12,8,13,2,5] [] [] t190606 = true := by
  decide +kernel
def t190605 : CertTree := (.conflictDup 2 5 6 8)
theorem t190605_ok : checkTreeNode 12 85 14 [1,10,4,13,3,6,12,8,0,2,5] [] [] t190605 = true := by
  decide +kernel
def t190604 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190604_ok : checkTreeNode 12 85 14 [1,10,4,0,3,6,12,8,0,2,5] [13] [] t190604 = true := by
  decide +kernel
def t165360 : CertTree := (.conflictDup 0 3 8 10)
theorem t165360_ok : checkTreeNode 12 85 13 [1,9,4,0,3,8,0,6,12,2,5] [] [] t165360 = true := by
  decide +kernel
def t165359 : CertTree := (.advance 1 3 t190609)
theorem t165359_ok : checkTreeNode 12 85 13 [1,9,4,0,3,8,12,6,0,2,5] [] [] t165359 = true := by
  dsimp only [t165359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190609_ok]
  decide +kernel
def t165358 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165358_ok : checkTreeNode 12 85 13 [1,9,4,12,3,8,0,6,0,2,5] [] [] t165358 = true := by
  decide +kernel
def t165357 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165357_ok : checkTreeNode 12 85 13 [1,9,4,0,3,8,0,6,0,2,5] [12] [] t165357 = true := by
  decide +kernel
def t165356 : CertTree := (.advance 0 3 t190608)
theorem t165356_ok : checkTreeNode 12 85 13 [1,8,4,0,3,11,10,6,0,2,5] [] [] t165356 = true := by
  dsimp only [t165356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190608_ok]
  decide +kernel
def t165355 : CertTree := (.advance 0 3 t190607)
theorem t165355_ok : checkTreeNode 12 85 13 [1,8,4,0,3,11,6,10,0,2,5] [] [] t165355 = true := by
  dsimp only [t165355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190607_ok]
  decide +kernel
def t165354 : CertTree := (.conflictDup 1 3 8 10)
theorem t165354_ok : checkTreeNode 12 85 13 [1,10,4,0,3,6,0,8,12,2,5] [] [] t165354 = true := by
  decide +kernel
def t165353 : CertTree := (.branch false t190604 [(3,t190605),(8,t190606)])
theorem t165353_ok : checkTreeNode 12 85 13 [1,10,4,0,3,6,12,8,0,2,5] [] [] t165353 = true := by
  dsimp only [t165353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190604_ok,t190605_ok,t190606_ok]
  decide +kernel
def t165352 : CertTree := (.conflictDup 0 3 3 5)
theorem t165352_ok : checkTreeNode 12 85 13 [1,10,4,12,3,6,0,8,0,2,5] [] [] t165352 = true := by
  decide +kernel
def t165351 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165351_ok : checkTreeNode 12 85 13 [1,10,4,0,3,6,0,8,0,2,5] [12] [] t165351 = true := by
  decide +kernel
def t128768 : CertTree := (.branch false t165357 [(3,t165358),(6,t165359),(8,t165360)])
theorem t128768_ok : checkTreeNode 12 85 12 [1,9,4,0,3,8,0,6,0,2,5] [] [] t128768 = true := by
  dsimp only [t128768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165357_ok,t165358_ok,t165359_ok,t165360_ok]
  decide +kernel
def t128767 : CertTree := (.conflictDup 0 3 8 10)
theorem t128767_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,10,6,11,2,5] [] [] t128767 = true := by
  decide +kernel
def t128766 : CertTree := (.advance 1 3 t165356)
theorem t128766_ok : checkTreeNode 12 85 12 [1,8,4,0,3,11,10,6,0,2,5] [] [] t128766 = true := by
  dsimp only [t128766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165356_ok]
  decide +kernel
def t128765 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t128765_ok : checkTreeNode 12 85 12 [1,8,4,11,3,0,10,6,0,2,5] [] [] t128765 = true := by
  decide +kernel
def t128764 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128764_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,10,6,0,2,5] [11] [] t128764 = true := by
  decide +kernel
def t128763 : CertTree := (.conflictDup 0 3 8 10)
theorem t128763_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,6,10,11,2,5] [] [] t128763 = true := by
  decide +kernel
def t128762 : CertTree := (.advance 1 3 t165355)
theorem t128762_ok : checkTreeNode 12 85 12 [1,8,4,0,3,11,6,10,0,2,5] [] [] t128762 = true := by
  dsimp only [t128762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165355_ok]
  decide +kernel
def t128761 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t128761_ok : checkTreeNode 12 85 12 [1,8,4,11,3,0,6,10,0,2,5] [] [] t128761 = true := by
  decide +kernel
def t128760 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128760_ok : checkTreeNode 12 85 12 [1,8,4,0,3,0,6,10,0,2,5] [11] [] t128760 = true := by
  decide +kernel
def t128759 : CertTree := (.branch false t165351 [(3,t165352),(6,t165353),(8,t165354)])
theorem t128759_ok : checkTreeNode 12 85 12 [1,10,4,0,3,6,0,8,0,2,5] [] [] t128759 = true := by
  dsimp only [t128759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165351_ok,t165352_ok,t165353_ok,t165354_ok]
  decide +kernel
def t91365 : CertTree := (.conflictDup 5 7 8 11)
theorem t91365_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,8,6,10,2,5] [] [] t91365 = true := by
  decide +kernel
def t91364 : CertTree := (.conflictDup 2 4 6 8)
theorem t91364_ok : checkTreeNode 12 85 11 [1,0,4,10,3,9,8,6,0,2,5] [] [] t91364 = true := by
  decide +kernel
def t91363 : CertTree := (.conflictDup 1 3 6 8)
theorem t91363_ok : checkTreeNode 12 85 11 [1,10,4,0,3,9,8,6,0,2,5] [] [] t91363 = true := by
  decide +kernel
def t91362 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91362_ok : checkTreeNode 12 85 11 [1,0,4,0,3,9,8,6,0,2,5] [10] [] t91362 = true := by
  decide +kernel
def t91361 : CertTree := (.advance 4 6 t128768)
theorem t91361_ok : checkTreeNode 12 85 11 [1,9,4,0,3,8,0,6,0,2,5] [] [] t91361 = true := by
  dsimp only [t91361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128768_ok]
  decide +kernel
def t91360 : CertTree := (.conflictDup 1 3 8 10)
theorem t91360_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,0,6,10,2,5] [] [] t91360 = true := by
  decide +kernel
def t91359 : CertTree := (.branch false t128764 [(3,t128765),(5,t128766),(8,t128767)])
theorem t91359_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,10,6,0,2,5] [] [] t91359 = true := by
  dsimp only [t91359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128764_ok,t128765_ok,t128766_ok,t128767_ok]
  decide +kernel
def t91358 : CertTree := (.conflictDup 0 3 4 6)
theorem t91358_ok : checkTreeNode 12 85 11 [1,8,4,0,3,10,0,6,0,2,5] [] [] t91358 = true := by
  decide +kernel
def t91357 : CertTree := (.conflictDup 0 3 3 5)
theorem t91357_ok : checkTreeNode 12 85 11 [1,8,4,10,3,0,0,6,0,2,5] [] [] t91357 = true := by
  decide +kernel
def t91356 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91356_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,0,6,0,2,5] [10] [] t91356 = true := by
  decide +kernel
def t91355 : CertTree := (.conflictDup 1 3 8 10)
theorem t91355_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,6,0,10,2,5] [] [] t91355 = true := by
  decide +kernel
def t91354 : CertTree := (.branch false t128760 [(3,t128761),(5,t128762),(8,t128763)])
theorem t91354_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,6,10,0,2,5] [] [] t91354 = true := by
  dsimp only [t91354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128760_ok,t128761_ok,t128762_ok,t128763_ok]
  decide +kernel
def t91353 : CertTree := (.conflictDup 0 3 4 6)
theorem t91353_ok : checkTreeNode 12 85 11 [1,8,4,0,3,10,6,0,0,2,5] [] [] t91353 = true := by
  decide +kernel
def t91352 : CertTree := (.conflictDup 0 3 3 5)
theorem t91352_ok : checkTreeNode 12 85 11 [1,8,4,10,3,0,6,0,0,2,5] [] [] t91352 = true := by
  decide +kernel
def t91351 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91351_ok : checkTreeNode 12 85 11 [1,8,4,0,3,0,6,0,0,2,5] [10] [] t91351 = true := by
  decide +kernel
def t91350 : CertTree := (.dual 10000 [(122,p 0x172ce614728f1c831a3082),(1219,p 0x1120e60e728d18830e1882),(976,p 0x1e39cc10840e1882)] [])
theorem t91350_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,0,8,10,2,5] [] [] t91350 = true := by
  decide +kernel
def t91349 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692911c831a3082)] [])
theorem t91349_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,10,8,0,2,5] [] [] t91349 = true := by
  decide +kernel
def t91348 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t91348_ok : checkTreeNode 12 85 11 [1,0,4,10,3,6,0,8,0,2,5] [] [] t91348 = true := by
  decide +kernel
def t91347 : CertTree := (.advance 0 2 t128759)
theorem t91347_ok : checkTreeNode 12 85 11 [1,10,4,0,3,6,0,8,0,2,5] [] [] t91347 = true := by
  dsimp only [t91347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128759_ok]
  decide +kernel
def t91346 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t91346_ok : checkTreeNode 12 85 11 [1,0,4,0,3,6,0,8,0,2,5] [10] [] t91346 = true := by
  decide +kernel
def t54994 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54994_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,8,6,9,2,5] [] [] t54994 = true := by
  decide +kernel
def t54993 : CertTree := (.branch false t91362 [(1,t91363),(3,t91364),(8,t91365)])
theorem t54993_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,8,6,0,2,5] [] [] t54993 = true := by
  dsimp only [t54993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91362_ok,t91363_ok,t91364_ok,t91365_ok]
  decide +kernel
def t54992 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t54992_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,8,6,0,2,5] [] [] t54992 = true := by
  decide +kernel
def t54991 : CertTree := (.conflictDup 0 3 6 8)
theorem t54991_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,8,6,0,2,5] [] [] t54991 = true := by
  decide +kernel
def t54990 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54990_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,8,6,0,2,5] [9] [] t54990 = true := by
  decide +kernel
def t54989 : CertTree := (.conflictDup 4 6 8 10)
theorem t54989_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,0,6,9,2,5] [] [] t54989 = true := by
  decide +kernel
def t54988 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t54988_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,9,6,0,2,5] [] [] t54988 = true := by
  decide +kernel
def t54987 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t54987_ok : checkTreeNode 12 85 10 [1,0,4,9,3,8,0,6,0,2,5] [] [] t54987 = true := by
  decide +kernel
def t54986 : CertTree := (.advance 0 2 t91361)
theorem t54986_ok : checkTreeNode 12 85 10 [1,9,4,0,3,8,0,6,0,2,5] [] [] t54986 = true := by
  dsimp only [t54986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91361_ok]
  decide +kernel
def t54985 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t54985_ok : checkTreeNode 12 85 10 [1,0,4,0,3,8,0,6,0,2,5] [9] [] t54985 = true := by
  decide +kernel
def t54984 : CertTree := (.branch false t91356 [(3,t91357),(5,t91358),(6,t91359),(8,t91360)])
theorem t54984_ok : checkTreeNode 12 85 10 [1,8,4,0,3,0,0,6,0,2,5] [] [] t54984 = true := by
  dsimp only [t54984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91356_ok,t91357_ok,t91358_ok,t91359_ok,t91360_ok]
  decide +kernel
def t54983 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54983_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,6,8,9,2,5] [] [] t54983 = true := by
  decide +kernel
def t54982 : CertTree := (.dual 9995 [(333,p 0x5cb4a05a4e2d2616929120831e3882),(1000,p 0xb94940b14830e1882)] [])
theorem t54982_ok : checkTreeNode 12 85 10 [1,0,4,0,3,9,6,8,0,2,5] [] [] t54982 = true := by
  decide +kernel
def t54981 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t54981_ok : checkTreeNode 12 85 10 [1,0,4,9,3,0,6,8,0,2,5] [] [] t54981 = true := by
  decide +kernel
def t54980 : CertTree := (.conflictDup 0 3 6 8)
theorem t54980_ok : checkTreeNode 12 85 10 [1,9,4,0,3,0,6,8,0,2,5] [] [] t54980 = true := by
  decide +kernel
def t54979 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54979_ok : checkTreeNode 12 85 10 [1,0,4,0,3,0,6,8,0,2,5] [9] [] t54979 = true := by
  decide +kernel
def t54978 : CertTree := (.branch false t91351 [(3,t91352),(5,t91353),(7,t91354),(8,t91355)])
theorem t54978_ok : checkTreeNode 12 85 10 [1,8,4,0,3,0,6,0,0,2,5] [] [] t54978 = true := by
  dsimp only [t54978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91351_ok,t91352_ok,t91353_ok,t91354_ok,t91355_ok]
  decide +kernel
def t54977 : CertTree := (.branch false t91346 [(1,t91347),(3,t91348),(6,t91349),(8,t91350)])
theorem t54977_ok : checkTreeNode 12 85 10 [1,0,4,0,3,6,0,8,0,2,5] [] [] t54977 = true := by
  dsimp only [t54977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91346_ok,t91347_ok,t91348_ok,t91349_ok,t91350_ok]
  decide +kernel
def t29355 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29355_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,0,6,8,2,5] [] [] t29355 = true := by
  decide +kernel
def t29354 : CertTree := (.branch false t54990 [(1,t54991),(3,t54992),(5,t54993),(8,t54994)])
theorem t29354_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,8,6,0,2,5] [] [] t29354 = true := by
  dsimp only [t29354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54990_ok,t54991_ok,t54992_ok,t54993_ok,t54994_ok]
  decide +kernel
def t29353 : CertTree := (.branch false t54985 [(1,t54986),(3,t54987),(6,t54988),(8,t54989)])
theorem t29353_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,0,6,0,2,5] [] [] t29353 = true := by
  dsimp only [t29353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54985_ok,t54986_ok,t54987_ok,t54988_ok,t54989_ok]
  decide +kernel
def t29352 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t29352_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,0,6,0,2,5] [] [] t29352 = true := by
  decide +kernel
def t29351 : CertTree := (.advance 0 2 t54984)
theorem t29351_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,0,6,0,2,5] [] [] t29351 = true := by
  dsimp only [t29351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54984_ok]
  decide +kernel
def t29350 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29350_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,0,6,0,2,5] [8] [] t29350 = true := by
  decide +kernel
def t29349 : CertTree := (.dual 10000 [(103,p 0x5cb41c88e628d1483162882),(309,p 0x5cb41c88e628b14830e1882),(103,p 0x5ca41c78e628b14830e1882),(1856,p 0x4c841c78e628b14830e1882),(52,p 0xa1082)] [])
theorem t29349_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,0,8,2,5] [] [] t29349 = true := by
  decide +kernel
def t29348 : CertTree := (.branch false t54979 [(1,t54980),(3,t54981),(5,t54982),(8,t54983)])
theorem t29348_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,8,0,2,5] [] [] t29348 = true := by
  dsimp only [t29348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54979_ok,t54980_ok,t54981_ok,t54982_ok,t54983_ok]
  decide +kernel
def t29347 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29347_ok : checkTreeNode 12 85 9 [1,0,4,0,3,8,6,0,0,2,5] [] [] t29347 = true := by
  decide +kernel
def t29346 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t29346_ok : checkTreeNode 12 85 9 [1,0,4,8,3,0,6,0,0,2,5] [] [] t29346 = true := by
  decide +kernel
def t29345 : CertTree := (.advance 0 2 t54978)
theorem t29345_ok : checkTreeNode 12 85 9 [1,8,4,0,3,0,6,0,0,2,5] [] [] t29345 = true := by
  dsimp only [t29345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54978_ok]
  decide +kernel
def t29344 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29344_ok : checkTreeNode 12 85 9 [1,0,4,0,3,0,6,0,0,2,5] [8] [] t29344 = true := by
  decide +kernel
def t29343 : CertTree := (.dual 10 [(2,p 0x5d11ce60e728d14830e1882),(1,p 0x1ce70a1082)] [])
theorem t29343_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,0,8,2,5] [] [] t29343 = true := by
  decide +kernel
def t29342 : CertTree := (.advance 4 6 t54977)
theorem t29342_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,8,0,2,5] [] [] t29342 = true := by
  dsimp only [t29342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54977_ok]
  decide +kernel
def t29341 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482911c831a3082),(909,p 0x2e890838b10830e1882),(454,p 0xaa2420e10840e1882)] [])
theorem t29341_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,8,0,0,2,5] [] [] t29341 = true := by
  decide +kernel
def t29340 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29340_ok : checkTreeNode 12 85 9 [1,0,4,8,3,6,0,0,0,2,5] [] [] t29340 = true := by
  decide +kernel
def t29339 : CertTree := (.conflictDup 0 2 4 6)
theorem t29339_ok : checkTreeNode 12 85 9 [1,8,4,0,3,6,0,0,0,2,5] [] [] t29339 = true := by
  decide +kernel
def t29338 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29338_ok : checkTreeNode 12 85 9 [1,0,4,0,3,6,0,0,0,2,5] [8] [] t29338 = true := by
  decide +kernel
def t14929 : CertTree := (.branch false t29350 [(1,t29351),(3,t29352),(5,t29353),(6,t29354),(8,t29355)])
theorem t14929_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,0,6,0,2,5] [] [] t14929 = true := by
  dsimp only [t14929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29350_ok,t29351_ok,t29352_ok,t29353_ok,t29354_ok,t29355_ok]
  decide +kernel
def t14928 : CertTree := (.branch false t29344 [(1,t29345),(3,t29346),(5,t29347),(7,t29348),(8,t29349)])
theorem t14928_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,6,0,0,2,5] [] [] t14928 = true := by
  dsimp only [t14928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29344_ok,t29345_ok,t29346_ok,t29347_ok,t29348_ok,t29349_ok]
  decide +kernel
def t14927 : CertTree := (.branch false t29338 [(1,t29339),(3,t29340),(6,t29341),(7,t29342),(8,t29343)])
theorem t14927_ok : checkTreeNode 12 85 8 [1,0,4,0,3,6,0,0,0,2,5] [] [] t14927 = true := by
  dsimp only [t14927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29338_ok,t29339_ok,t29340_ok,t29341_ok,t29342_ok,t29343_ok]
  decide +kernel
def t14926 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14926_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,0,7,2,6] [] [] t14926 = true := by
  decide +kernel
def t14925 : CertTree := (.dual 10001 [(811,p 0xb96940b49c990628f1883162882),(270,p 0xb96940949c890628b14830e1882),(135,p 0xd18c50a1082),(1081,p 0xa1082)] [])
theorem t14925_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,7,0,2,6] [] [] t14925 = true := by
  decide +kernel
def t14924 : CertTree := (.dual 10006 [(385,p 0xbae5a0e2d061682951c831e3882),(1153,p 0xba2420e14840e1882),(385,p 0x421010840a1082)] [])
theorem t14924_ok : checkTreeNode 12 85 8 [1,0,4,0,3,7,5,0,0,2,6] [] [] t14924 = true := by
  decide +kernel
def t14923 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t14923_ok : checkTreeNode 12 85 8 [1,0,4,7,3,0,5,0,0,2,6] [] [] t14923 = true := by
  decide +kernel
def t14922 : CertTree := (.conflictDup 0 2 9 11)
theorem t14922_ok : checkTreeNode 12 85 8 [1,7,4,0,3,0,5,0,0,2,6] [] [] t14922 = true := by
  decide +kernel
def t14921 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14921_ok : checkTreeNode 12 85 8 [1,0,4,0,3,0,5,0,0,2,6] [7] [] t14921 = true := by
  decide +kernel
def t6991 : CertTree := (.dual 10000 [(526,p 0xba678e628d14830e1882),(658,p 0xba678e628b14830e1882),(263,p 0xa9e78e628b14830e1882),(527,p 0x99e78e628b14830e1882),(263,p 0x99e78c628b14830e1882),(263,p 0x2679e318a14840e1882)] [])
theorem t6991_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,0,6,2,5] [] [] t6991 = true := by
  decide +kernel
def t6990 : CertTree := (.advance 9 11 t14929)
theorem t6990_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,6,0,2,5] [] [] t6990 = true := by
  dsimp only [t6990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14929_ok]
  decide +kernel
def t6989 : CertTree := (.advance 9 11 t14928)
theorem t6989_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,6,0,0,2,5] [] [] t6989 = true := by
  dsimp only [t6989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14928_ok]
  decide +kernel
def t6988 : CertTree := (.advance 9 11 t14927)
theorem t6988_ok : checkTreeNode 12 85 7 [1,0,4,0,3,6,0,0,0,2,5] [] [] t6988 = true := by
  dsimp only [t6988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14927_ok]
  decide +kernel
def t6987 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t6987_ok : checkTreeNode 12 85 7 [1,0,4,6,3,0,0,0,0,2,5] [] [] t6987 = true := by
  decide +kernel
def t6986 : CertTree := (.conflictDup 0 2 9 11)
theorem t6986_ok : checkTreeNode 12 85 7 [1,6,4,0,3,0,0,0,0,2,5] [] [] t6986 = true := by
  decide +kernel
def t6985 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t6985_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,0,0,0,2,5] [6] [] t6985 = true := by
  decide +kernel
def t6984 : CertTree := (.branch false t14921 [(1,t14922),(3,t14923),(5,t14924),(7,t14925),(8,t14926)])
theorem t6984_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,0,0,2,6] [] [] t6984 = true := by
  dsimp only [t6984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14921_ok,t14922_ok,t14923_ok,t14924_ok,t14925_ok,t14926_ok]
  decide +kernel
def t6983 : CertTree := (.dual 10000 [(588,p 0x5cb5a85ad25cb41c990628f1883162882),(294,p 0x5cb5a85ad25ca41c890628d1883162882),(147,p 0x5cb5a85ad244841c78e628b14830e1882),(368,p 0x2e5ad42d6910840d18c50e1882),(221,p 0x172d6a10840d18c50e1882),(3382,p 0x5ad6)] [])
theorem t6983_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,0,6,2,0] [] [] t6983 = true := by
  decide +kernel
def t6982 : CertTree := (.dual 10000 [(345,p 0x5cb5a8b96940b49c890628d1883162882),(345,p 0x5cb5a8b96940a49c890628d1483162882),(689,p 0x2e5ad45cb4a0890628d14830e1882),(1724,p 0xb5ac1084),(2414,p 0x5ad6)] [])
theorem t6982_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,6,0,2,0] [] [] t6982 = true := by
  decide +kernel
def t6981 : CertTree := (.dual 9998 [(294,p 0x5cb5a8bae5a0e29061482911c831a3082),(294,p 0x5cb5a8bae520e250612828f18831a3082),(294,p 0x5cb5a8ba6420e18840e1882),(294,p 0x172d6a2e4a1018840e1882),(883,p 0xb96b51321080a1082),(882,p 0x5ad6)] [])
theorem t6981_ok : checkTreeNode 12 85 7 [1,0,4,0,3,6,5,0,0,2,0] [] [] t6981 = true := by
  decide +kernel
def t6980 : CertTree := (.dual 48 [(2,p 0x5cb5a8bae5a0e4c8314398818c3162882),(1,p 0x2e5ad45d7250722398a18c4122082),(2,p 0x2e5ad45d7210722398a18c4122082),(3,p 0x172d6a2e890838f18c50e1882),(1,p 0x5cb5a8421018c60a1082),(15,p 0x5ad6)] [])
theorem t6980_ok : checkTreeNode 12 85 7 [1,0,4,6,3,0,5,0,0,2,0] [] [] t6980 = true := by
  decide +kernel
def t6979 : CertTree := (.dual 10000 [(833,p 0x5cb5a8bae5a0e44831478a41852082902),(834,p 0x5cb5a8ba2420e3c73142908)] [])
theorem t6979_ok : checkTreeNode 12 85 7 [1,6,4,0,3,0,5,0,0,2,0] [] [] t6979 = true := by
  decide +kernel
def t6978 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f1883162882),(1,p 0xb96b5175c941c88e628d1483122082),(2,p 0xb96b5175c841c88e628d1083122082),(3,p 0x2e5ad45d121071e318a14840e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t6978_ok : checkTreeNode 12 85 7 [1,0,4,0,3,0,5,0,0,2,0] [6] [] t6978 = true := by
  decide +kernel
def t2669 : CertTree := (.conflictDup 4 6 9 11)
theorem t2669_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,0,0,2,5] [] [] t2669 = true := by
  decide +kernel
def t2668 : CertTree := (.conflictDup 4 6 8 10)
theorem t2668_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,0,5,2,0] [] [] t2668 = true := by
  decide +kernel
def t2667 : CertTree := (.dual 9998 [(408,p 0xb96b5172d282e59cc2ce52269a3082),(306,p 0xb96b5172d282a41cc20e52269a3082),(1429,p 0xb96b5094a438a1082)] [])
theorem t2667_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,5,0,2,0] [] [] t2667 = true := by
  decide +kernel
def t2666 : CertTree := (.dual 9998 [(294,p 0xb96b5175cb41c520c29052279a3082),(294,p 0xb96b5175ca41c4a0c25051e69a3082),(294,p 0x2e5ad45d321071a38e1882),(294,p 0xb96b51725081a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2666_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,5,0,0,2,0] [] [] t2666 = true := by
  decide +kernel
def t2665 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e614728839079a3082),(294,p 0xb96b5175d524e612728739069a3082),(294,p 0x5cb5a8ba688e730739438e1882),(294,p 0x5cb5a8ba678e730739438e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t2665_ok : checkTreeNode 12 85 6 [1,0,0,5,3,4,0,0,0,2,0] [] [] t2665 = true := by
  decide +kernel
def t2664 : CertTree := (.dual 9999 [(387,p 0xb96b5175d728e614728f1c831a3082),(458,p 0xb96b5175d120e610728d1883122082),(176,p 0xb96b5175511ce60e728b14830e1882),(71,p 0x5cb5a8aa278e730b10830e1882),(598,p 0x2e5ad45511ce70e1882)] [])
theorem t2664_ok : checkTreeNode 12 85 6 [1,0,5,0,3,4,0,0,0,2,0] [] [] t2664 = true := by
  decide +kernel
def t2663 : CertTree := (.dual 10003 [(578,p 0xb96b5175d728e614728f34618830c2),(116,p 0xb96b5175d120e610728d34618830c2),(135,p 0xb96b5175511ce60e728d1c318818c2),(134,p 0x5cb5a8ba288e730b1c318818c2),(135,p 0x5cb5a8ba278e730b1c318818c2),(154,p 0x5cb5a8a9084091c318818c2),(5126,p 0x5ad6)] [])
theorem t2663_ok : checkTreeNode 12 85 6 [1,5,0,0,3,4,0,0,0,2,0] [] [] t2663 = true := by
  decide +kernel
def t2662 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc20e51e6962882),(1,p 0x172d6a2eba641cc1ce51a5922082),(2,p 0x172d6a2eba241cc1ce51a4922082),(3,p 0xb96b5174511ce61638e1882),(1,p 0x172d6a2239ce10840a1082),(15,p 0x5ad6)] [])
theorem t2662_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,0,0,2,0] [5] [] t2662 = true := by
  decide +kernel
def t2661 : CertTree := (.branch false t6985 [(1,t6986),(3,t6987),(5,t6988),(6,t6989),(7,t6990),(8,t6991)])
theorem t2661_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,0,0,2,5] [] [] t2661 = true := by
  dsimp only [t2661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6985_ok,t6986_ok,t6987_ok,t6988_ok,t6989_ok,t6990_ok,t6991_ok]
  decide +kernel
def t2660 : CertTree := (.dual 4 [(1,p 0xb96b50b5a4aa278e628b14830e1882)] [])
theorem t2660_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,0,5,2,0] [] [] t2660 = true := by
  decide +kernel
def t2659 : CertTree := (.dual 10002 [(759,p 0xb96b5172d282a890628d1883162882),(103,p 0xb96b5172d282a88e628b1483122082),(586,p 0xb96b51729282288e628b10830e1882),(35,p 0x2e5ad45ca4a089a318a10840e1882),(207,p 0x2e5ad43cd18c50e1882)] [])
theorem t2659_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,5,0,2,0] [] [] t2659 = true := by
  decide +kernel
def t2658 : CertTree := (.branch false t6978 [(1,t6979),(3,t6980),(5,t6981),(7,t6982),(8,t6983),(10,t6984)])
theorem t2658_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,5,0,0,2,0] [] [] t2658 = true := by
  dsimp only [t2658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6978_ok,t6979_ok,t6980_ok,t6981_ok,t6982_ok,t6983_ok,t6984_ok]
  decide +kernel
def t2657 : CertTree := (.dual 9999 [(387,p 0xb96b5175d728e614728f1c831a3082),(458,p 0xb96b5175d120e610728d1883122082),(176,p 0xb96b5175511ce60e728b14830e1882),(71,p 0x5cb5a8aa278e730b10830e1882),(598,p 0x2e5ad45511ce70e1882)] [])
theorem t2657_ok : checkTreeNode 12 85 6 [1,0,4,0,3,5,0,0,0,2,0] [] [] t2657 = true := by
  decide +kernel
def t2656 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c8314398818c3162882),(1,p 0x5cb5a8bae9a2398a18c4122082),(2,p 0x5cb5a8bae8a2398a18c4122082),(3,p 0x2e5ad45d144f18c50e1882),(1,p 0x2e5ad444f18c60a1082),(15,p 0x5ad6)] [])
theorem t2656_ok : checkTreeNode 12 85 6 [1,0,4,5,3,0,0,0,0,2,0] [] [] t2656 = true := by
  decide +kernel
def t2655 : CertTree := (.dual 10000 [(296,p 0xb96b5175d74c831478c41862083102),(18,p 0xb96b5175d74c831478c41852082902),(191,p 0xb96b5175d544731468c41852082902),(105,p 0xb96b5175d144731468c41852082902),(191,p 0xb96b5175d144731458a41852082902),(1464,p 0x2e5ad45513c63182108),(313,p 0x172d6a2a89e318c),(1464,p 0x5cb5a889e318c)] [])
theorem t2655_ok : checkTreeNode 12 85 6 [1,5,4,0,3,0,0,0,0,2,0] [] [] t2655 = true := by
  decide +kernel
def t2654 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f1883162882),(1,p 0x172d6a2eba688e628d1483122082),(2,p 0x172d6a2eba288e628d1083122082),(3,p 0x5cb5a8ba289e318a14840e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2654_ok : checkTreeNode 12 85 6 [1,0,4,0,3,0,0,0,0,2,0] [5] [] t2654 = true := by
  decide +kernel
def t815 : CertTree := (.branch false t2662 [(1,t2663),(2,t2664),(3,t2665),(6,t2666),(7,t2667),(8,t2668),(10,t2669)])
theorem t815_ok : checkTreeNode 12 85 5 [1,0,0,0,3,4,0,0,0,2,0] [] [] t815 = true := by
  dsimp only [t815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2662_ok,t2663_ok,t2664_ok,t2665_ok,t2666_ok,t2667_ok,t2668_ok,t2669_ok]
  decide +kernel
def t814 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t814_ok : checkTreeNode 12 85 5 [1,0,0,4,3,0,0,0,0,2,0] [] [] t814 = true := by
  decide +kernel
def t813 : CertTree := (.branch false t2654 [(1,t2655),(3,t2656),(5,t2657),(6,t2658),(7,t2659),(8,t2660),(10,t2661)])
theorem t813_ok : checkTreeNode 12 85 5 [1,0,4,0,3,0,0,0,0,2,0] [] [] t813 = true := by
  dsimp only [t813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2654_ok,t2655_ok,t2656_ok,t2657_ok,t2658_ok,t2659_ok,t2660_ok,t2661_ok]
  decide +kernel
end Pure12L85
