import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209347 : CertTree := (.conflictDup 5 8 8 10)
theorem t209347_ok : checkTreeNode 12 85 16 [1,7,5,0,3,14,6,4,15,9,2] [] [] t209347 = true := by
  decide +kernel
def t209346 : CertTree := (.conflictDup 2 4 5 7)
theorem t209346_ok : checkTreeNode 12 85 16 [1,7,5,15,3,14,6,4,0,9,2] [] [] t209346 = true := by
  decide +kernel
def t209345 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209345_ok : checkTreeNode 12 85 16 [1,7,5,0,3,14,6,4,0,9,2] [15] [] t209345 = true := by
  decide +kernel
def t209344 : CertTree := (.conflictDup 5 7 8 11)
theorem t209344_ok : checkTreeNode 12 85 16 [1,6,5,0,3,15,9,4,14,8,2] [] [] t209344 = true := by
  decide +kernel
def t209343 : CertTree := (.conflictDup 1 4 7 10)
theorem t209343_ok : checkTreeNode 12 85 16 [1,6,5,15,3,0,9,4,14,8,2] [] [] t209343 = true := by
  decide +kernel
def t209342 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209342_ok : checkTreeNode 12 85 16 [1,6,5,0,3,0,9,4,14,8,2] [15] [] t209342 = true := by
  decide +kernel
def t209341 : CertTree := (.conflictDup 5 7 8 10)
theorem t209341_ok : checkTreeNode 12 85 16 [1,6,5,0,3,14,9,4,15,8,2] [] [] t209341 = true := by
  decide +kernel
def t209340 : CertTree := (.conflictDup 0 4 5 8)
theorem t209340_ok : checkTreeNode 12 85 16 [1,6,5,15,3,14,9,4,0,8,2] [] [] t209340 = true := by
  decide +kernel
def t209339 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209339_ok : checkTreeNode 12 85 16 [1,6,5,0,3,14,9,4,0,8,2] [15] [] t209339 = true := by
  decide +kernel
def t205318 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902)] [])
theorem t205318_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,6,4,14,9,2] [] [] t205318 = true := by
  decide +kernel
def t205317 : CertTree := (.branch false t209345 [(3,t209346),(8,t209347)])
theorem t205317_ok : checkTreeNode 12 85 15 [1,7,5,0,3,14,6,4,0,9,2] [] [] t205317 = true := by
  dsimp only [t205317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209345_ok,t209346_ok,t209347_ok]
  decide +kernel
def t205316 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t205316_ok : checkTreeNode 12 85 15 [1,7,5,14,3,0,6,4,0,9,2] [] [] t205316 = true := by
  decide +kernel
def t205315 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t205315_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,6,4,0,9,2] [14] [] t205315 = true := by
  decide +kernel
def t205314 : CertTree := (.branch false t209342 [(3,t209343),(5,t209344)])
theorem t205314_ok : checkTreeNode 12 85 15 [1,6,5,0,3,0,9,4,14,8,2] [] [] t205314 = true := by
  dsimp only [t205314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209342_ok,t209343_ok,t209344_ok]
  decide +kernel
def t205313 : CertTree := (.branch false t209339 [(3,t209340),(8,t209341)])
theorem t205313_ok : checkTreeNode 12 85 15 [1,6,5,0,3,14,9,4,0,8,2] [] [] t205313 = true := by
  dsimp only [t205313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209339_ok,t209340_ok,t209341_ok]
  decide +kernel
def t205312 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t205312_ok : checkTreeNode 12 85 15 [1,6,5,14,3,0,9,4,0,8,2] [] [] t205312 = true := by
  decide +kernel
def t205311 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t205311_ok : checkTreeNode 12 85 15 [1,6,5,0,3,0,9,4,0,8,2] [14] [] t205311 = true := by
  decide +kernel
def t194738 : CertTree := (.conflictDup 5 7 7 11)
theorem t194738_ok : checkTreeNode 12 85 14 [1,6,0,5,3,12,13,4,10,9,2] [] [] t194738 = true := by
  decide +kernel
def t194737 : CertTree := (.conflictDup 2 5 8 11)
theorem t194737_ok : checkTreeNode 12 85 14 [1,6,13,5,3,12,0,4,10,9,2] [] [] t194737 = true := by
  decide +kernel
def t194736 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194736_ok : checkTreeNode 12 85 14 [1,6,0,5,3,12,0,4,10,9,2] [13] [] t194736 = true := by
  decide +kernel
def t194735 : CertTree := (.branch false t205315 [(3,t205316),(5,t205317),(8,t205318)])
theorem t194735_ok : checkTreeNode 12 85 14 [1,7,5,0,3,0,6,4,0,9,2] [] [] t194735 = true := by
  dsimp only [t194735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205315_ok,t205316_ok,t205317_ok,t205318_ok]
  decide +kernel
def t194734 : CertTree := (.branch false t205311 [(3,t205312),(5,t205313),(8,t205314)])
theorem t194734_ok : checkTreeNode 12 85 14 [1,6,5,0,3,0,9,4,0,8,2] [] [] t194734 = true := by
  dsimp only [t194734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205311_ok,t205312_ok,t205313_ok,t205314_ok]
  decide +kernel
def t173300 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t173300_ok : checkTreeNode 12 85 13 [1,6,0,5,3,0,12,4,10,9,2] [] [] t173300 = true := by
  decide +kernel
def t173299 : CertTree := (.branch false t194736 [(2,t194737),(6,t194738)])
theorem t173299_ok : checkTreeNode 12 85 13 [1,6,0,5,3,12,0,4,10,9,2] [] [] t173299 = true := by
  dsimp only [t173299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194736_ok,t194737_ok,t194738_ok]
  decide +kernel
def t173298 : CertTree := (.conflictDup 0 3 8 10)
theorem t173298_ok : checkTreeNode 12 85 13 [1,6,12,5,3,0,0,4,10,9,2] [] [] t173298 = true := by
  decide +kernel
def t173297 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t173297_ok : checkTreeNode 12 85 13 [1,6,0,5,3,0,0,4,10,9,2] [12] [] t173297 = true := by
  decide +kernel
def t173296 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t173296_ok : checkTreeNode 12 85 13 [1,9,5,0,3,0,7,4,12,6,2] [] [] t173296 = true := by
  decide +kernel
def t173295 : CertTree := (.conflictDup 0 3 4 6)
theorem t173295_ok : checkTreeNode 12 85 13 [1,9,5,0,3,12,7,4,0,6,2] [] [] t173295 = true := by
  decide +kernel
def t173294 : CertTree := (.conflictDup 0 3 3 5)
theorem t173294_ok : checkTreeNode 12 85 13 [1,9,5,12,3,0,7,4,0,6,2] [] [] t173294 = true := by
  decide +kernel
def t173293 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173293_ok : checkTreeNode 12 85 13 [1,9,5,0,3,0,7,4,0,6,2] [12] [] t173293 = true := by
  decide +kernel
def t173292 : CertTree := (.advance 0 3 t194735)
theorem t173292_ok : checkTreeNode 12 85 13 [1,7,5,0,3,0,6,4,0,9,2] [] [] t173292 = true := by
  dsimp only [t173292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194735_ok]
  decide +kernel
def t173291 : CertTree := (.advance 6 8 t194734)
theorem t173291_ok : checkTreeNode 12 85 13 [1,6,5,0,3,0,9,4,0,8,2] [] [] t173291 = true := by
  dsimp only [t173291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194734_ok]
  decide +kernel
def t139082 : CertTree := (.branch false t173297 [(2,t173298),(5,t173299),(6,t173300)])
theorem t139082_ok : checkTreeNode 12 85 12 [1,6,0,5,3,0,0,4,10,9,2] [] [] t139082 = true := by
  dsimp only [t139082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173297_ok,t173298_ok,t173299_ok,t173300_ok]
  decide +kernel
def t139081 : CertTree := (.branch false t173293 [(3,t173294),(5,t173295),(8,t173296)])
theorem t139081_ok : checkTreeNode 12 85 12 [1,9,5,0,3,0,7,4,0,6,2] [] [] t139081 = true := by
  dsimp only [t139081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173293_ok,t173294_ok,t173295_ok,t173296_ok]
  decide +kernel
def t139080 : CertTree := (.advance 1 3 t173292)
theorem t139080_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,6,4,0,9,2] [] [] t139080 = true := by
  dsimp only [t139080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173292_ok]
  decide +kernel
def t139079 : CertTree := (.advance 0 3 t173291)
theorem t139079_ok : checkTreeNode 12 85 12 [1,6,5,0,3,0,9,4,0,8,2] [] [] t139079 = true := by
  dsimp only [t139079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173291_ok]
  decide +kernel
def t100338 : CertTree := (.advance 9 11 t139082)
theorem t100338_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,0,4,10,9,2] [] [] t100338 = true := by
  dsimp only [t100338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139082_ok]
  decide +kernel
def t100337 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t100337_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,10,4,0,9,2] [] [] t100337 = true := by
  decide +kernel
def t100336 : CertTree := (.dual 20 [(1,p 0x5cb4a0b92730839441c834518828c2),(1,p 0x5cb4a0990730839439c834518828c2),(3,p 0x4a52)] [])
theorem t100336_ok : checkTreeNode 12 85 11 [1,6,0,5,3,10,0,4,0,9,2] [] [] t100336 = true := by
  decide +kernel
def t100335 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t100335_ok : checkTreeNode 12 85 11 [1,6,10,5,3,0,0,4,0,9,2] [] [] t100335 = true := by
  decide +kernel
def t100334 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t100334_ok : checkTreeNode 12 85 11 [1,6,0,5,3,0,0,4,0,9,2] [10] [] t100334 = true := by
  decide +kernel
def t100333 : CertTree := (.advance 6 8 t139081)
theorem t100333_ok : checkTreeNode 12 85 11 [1,9,5,0,3,0,7,4,0,6,2] [] [] t100333 = true := by
  dsimp only [t100333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139081_ok]
  decide +kernel
def t100332 : CertTree := (.advance 9 11 t139080)
theorem t100332_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,6,4,0,9,2] [] [] t100332 = true := by
  dsimp only [t100332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139080_ok]
  decide +kernel
def t100331 : CertTree := (.conflictDup 1 3 9 11)
theorem t100331_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,0,4,0,10,2] [] [] t100331 = true := by
  decide +kernel
def t100330 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730939468c41862083102),(2500,p 0xb52839ce)] [])
theorem t100330_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,0,4,10,0,2] [] [] t100330 = true := by
  decide +kernel
def t100329 : CertTree := (.dual 10002 [(345,p 0xbae5a50292712930949488e41862083102),(1034,p 0x174c94a02908),(1724,p 0x174c94a02108),(1035,p 0x5c94a42108)] [])
theorem t100329_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,10,4,0,0,2] [] [] t100329 = true := by
  decide +kernel
def t100328 : CertTree := (.conflictDup 0 3 3 5)
theorem t100328_ok : checkTreeNode 12 85 11 [1,7,5,10,3,6,0,4,0,0,2] [] [] t100328 = true := by
  decide +kernel
def t100327 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t100327_ok : checkTreeNode 12 85 11 [1,7,5,0,3,6,0,4,0,0,2] [10] [] t100327 = true := by
  decide +kernel
def t100326 : CertTree := (.advance 1 3 t139079)
theorem t100326_ok : checkTreeNode 12 85 11 [1,6,5,0,3,0,9,4,0,8,2] [] [] t100326 = true := by
  dsimp only [t100326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139079_ok]
  decide +kernel
def t62477 : CertTree := (.branch false t100334 [(2,t100335),(5,t100336),(6,t100337),(8,t100338)])
theorem t62477_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,0,4,0,9,2] [] [] t62477 = true := by
  dsimp only [t62477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100334_ok,t100335_ok,t100336_ok,t100337_ok,t100338_ok]
  decide +kernel
def t62476 : CertTree := (.dual 42 [(1,p 0x172d4916a4174c8314418834618830c2),(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a413448314398834518828c2)] [])
theorem t62476_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,0,4,9,0,2] [] [] t62476 = true := by
  decide +kernel
def t62475 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t62475_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,9,4,0,0,2] [] [] t62475 = true := by
  decide +kernel
def t62474 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2)] [])
theorem t62474_ok : checkTreeNode 12 85 10 [1,6,0,5,3,9,0,4,0,0,2] [] [] t62474 = true := by
  decide +kernel
def t62473 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t62473_ok : checkTreeNode 12 85 10 [1,6,9,5,3,0,0,4,0,0,2] [] [] t62473 = true := by
  decide +kernel
def t62472 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t62472_ok : checkTreeNode 12 85 10 [1,6,0,5,3,0,0,4,0,0,2] [9] [] t62472 = true := by
  decide +kernel
def t62471 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62471_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,4,9,6,2] [] [] t62471 = true := by
  decide +kernel
def t62470 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t62470_ok : checkTreeNode 12 85 10 [1,0,5,0,3,9,7,4,0,6,2] [] [] t62470 = true := by
  decide +kernel
def t62469 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162882)] [])
theorem t62469_ok : checkTreeNode 12 85 10 [1,0,5,9,3,0,7,4,0,6,2] [] [] t62469 = true := by
  decide +kernel
def t62468 : CertTree := (.advance 0 2 t100333)
theorem t62468_ok : checkTreeNode 12 85 10 [1,9,5,0,3,0,7,4,0,6,2] [] [] t62468 = true := by
  dsimp only [t62468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100333_ok]
  decide +kernel
def t62467 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62467_ok : checkTreeNode 12 85 10 [1,0,5,0,3,0,7,4,0,6,2] [9] [] t62467 = true := by
  decide +kernel
def t62466 : CertTree := (.dual 10 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728d14830e1882),(1,p 0xa1082)] [])
theorem t62466_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,4,9,6,2] [] [] t62466 = true := by
  decide +kernel
def t62465 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t62465_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,9,4,0,6,2] [] [] t62465 = true := by
  decide +kernel
def t62464 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t62464_ok : checkTreeNode 12 85 10 [1,0,5,9,3,7,0,4,0,6,2] [] [] t62464 = true := by
  decide +kernel
def t62463 : CertTree := (.conflictDup 0 2 4 6)
theorem t62463_ok : checkTreeNode 12 85 10 [1,9,5,0,3,7,0,4,0,6,2] [] [] t62463 = true := by
  decide +kernel
def t62462 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t62462_ok : checkTreeNode 12 85 10 [1,0,5,0,3,7,0,4,0,6,2] [9] [] t62462 = true := by
  decide +kernel
def t62461 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t62461_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,4,6,9,2] [] [] t62461 = true := by
  decide +kernel
def t62460 : CertTree := (.conflictDup 0 3 6 8)
theorem t62460_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,9,4,6,0,2] [] [] t62460 = true := by
  decide +kernel
def t62459 : CertTree := (.conflictDup 1 3 4 6)
theorem t62459_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,0,4,6,0,2] [] [] t62459 = true := by
  decide +kernel
def t62458 : CertTree := (.conflictDup 1 3 3 5)
theorem t62458_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,0,4,6,0,2] [] [] t62458 = true := by
  decide +kernel
def t62457 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t62457_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,0,4,6,0,2] [9] [] t62457 = true := by
  decide +kernel
def t62456 : CertTree := (.advance 6 8 t100332)
theorem t62456_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,6,4,0,9,2] [] [] t62456 = true := by
  dsimp only [t62456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100332_ok]
  decide +kernel
def t62455 : CertTree := (.conflictDup 0 3 7 9)
theorem t62455_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,6,4,9,0,2] [] [] t62455 = true := by
  decide +kernel
def t62454 : CertTree := (.conflictDup 1 3 4 6)
theorem t62454_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,6,4,0,0,2] [] [] t62454 = true := by
  decide +kernel
def t62453 : CertTree := (.conflictDup 1 3 3 5)
theorem t62453_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,6,4,0,0,2] [] [] t62453 = true := by
  decide +kernel
def t62452 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t62452_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,6,4,0,0,2] [9] [] t62452 = true := by
  decide +kernel
def t62451 : CertTree := (.branch false t100327 [(3,t100328),(6,t100329),(8,t100330),(9,t100331)])
theorem t62451_ok : checkTreeNode 12 85 10 [1,7,5,0,3,6,0,4,0,0,2] [] [] t62451 = true := by
  dsimp only [t62451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100327_ok,t100328_ok,t100329_ok,t100330_ok,t100331_ok]
  decide +kernel
def t62450 : CertTree := (.dual 4 [(1,p 0x44d18c5162106),(1,p 0x113463142108)] [])
theorem t62450_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,0,4,9,8,2] [] [] t62450 = true := by
  decide +kernel
def t62449 : CertTree := (.advance 9 11 t100326)
theorem t62449_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,9,4,0,8,2] [] [] t62449 = true := by
  dsimp only [t62449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100326_ok]
  decide +kernel
def t62448 : CertTree := (.conflictDup 0 3 4 6)
theorem t62448_ok : checkTreeNode 12 85 10 [1,6,5,0,3,9,0,4,0,8,2] [] [] t62448 = true := by
  decide +kernel
def t62447 : CertTree := (.conflictDup 0 3 3 5)
theorem t62447_ok : checkTreeNode 12 85 10 [1,6,5,9,3,0,0,4,0,8,2] [] [] t62447 = true := by
  decide +kernel
def t62446 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t62446_ok : checkTreeNode 12 85 10 [1,6,5,0,3,0,0,4,0,8,2] [9] [] t62446 = true := by
  decide +kernel
def t33266 : CertTree := (.branch false t62472 [(2,t62473),(5,t62474),(6,t62475),(8,t62476),(9,t62477)])
theorem t33266_ok : checkTreeNode 12 85 9 [1,6,0,5,3,0,0,4,0,0,2] [] [] t33266 = true := by
  dsimp only [t33266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62472_ok,t62473_ok,t62474_ok,t62475_ok,t62476_ok,t62477_ok]
  decide +kernel
def t33265 : CertTree := (.branch false t62467 [(1,t62468),(3,t62469),(5,t62470),(8,t62471)])
theorem t33265_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,7,4,0,6,2] [] [] t33265 = true := by
  dsimp only [t33265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62467_ok,t62468_ok,t62469_ok,t62470_ok,t62471_ok]
  decide +kernel
def t33264 : CertTree := (.branch false t62462 [(1,t62463),(3,t62464),(6,t62465),(8,t62466)])
theorem t33264_ok : checkTreeNode 12 85 9 [1,0,5,0,3,7,0,4,0,6,2] [] [] t33264 = true := by
  dsimp only [t33264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62462_ok,t62463_ok,t62464_ok,t62465_ok,t62466_ok]
  decide +kernel
def t33263 : CertTree := (.branch false t62457 [(3,t62458),(5,t62459),(6,t62460),(9,t62461)])
theorem t33263_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,0,4,6,0,2] [] [] t33263 = true := by
  dsimp only [t33263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62457_ok,t62458_ok,t62459_ok,t62460_ok,t62461_ok]
  decide +kernel
def t33262 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33262_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,6,4,8,7,2] [] [] t33262 = true := by
  decide +kernel
def t33261 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2616929120831a3082),(277,p 0x17292812938b14830e1882),(834,p 0xe1882)] [])
theorem t33261_ok : checkTreeNode 12 85 9 [1,0,5,0,3,8,6,4,0,7,2] [] [] t33261 = true := by
  decide +kernel
def t33260 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e448314318818c3162882),(1,p 0x5cb4a04a4e448314318818c3162882)] [])
theorem t33260_ok : checkTreeNode 12 85 9 [1,0,5,8,3,0,6,4,0,7,2] [] [] t33260 = true := by
  decide +kernel
def t33259 : CertTree := (.conflictDup 0 2 9 11)
theorem t33259_ok : checkTreeNode 12 85 9 [1,8,5,0,3,0,6,4,0,7,2] [] [] t33259 = true := by
  decide +kernel
def t33258 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33258_ok : checkTreeNode 12 85 9 [1,0,5,0,3,0,6,4,0,7,2] [8] [] t33258 = true := by
  decide +kernel
def t33257 : CertTree := (.branch false t62452 [(3,t62453),(5,t62454),(8,t62455),(9,t62456)])
theorem t33257_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,6,4,0,0,2] [] [] t33257 = true := by
  dsimp only [t33257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62452_ok,t62453_ok,t62454_ok,t62455_ok,t62456_ok]
  decide +kernel
def t33256 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t33256_ok : checkTreeNode 12 85 9 [1,0,5,0,3,6,0,4,7,8,2] [] [] t33256 = true := by
  decide +kernel
def t33255 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t33255_ok : checkTreeNode 12 85 9 [1,0,5,0,3,6,8,4,7,0,2] [] [] t33255 = true := by
  decide +kernel
def t33254 : CertTree := (.conflictDup 3 5 7 9)
theorem t33254_ok : checkTreeNode 12 85 9 [1,0,5,8,3,6,0,4,7,0,2] [] [] t33254 = true := by
  decide +kernel
def t33253 : CertTree := (.conflictDup 0 2 4 6)
theorem t33253_ok : checkTreeNode 12 85 9 [1,8,5,0,3,6,0,4,7,0,2] [] [] t33253 = true := by
  decide +kernel
def t33252 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33252_ok : checkTreeNode 12 85 9 [1,0,5,0,3,6,0,4,7,0,2] [8] [] t33252 = true := by
  decide +kernel
def t33251 : CertTree := (.advance 4 6 t62451)
theorem t33251_ok : checkTreeNode 12 85 9 [1,7,5,0,3,6,0,4,0,0,2] [] [] t33251 = true := by
  dsimp only [t33251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62451_ok]
  decide +kernel
def t33250 : CertTree := (.branch false t62446 [(3,t62447),(5,t62448),(6,t62449),(8,t62450)])
theorem t33250_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,4,0,8,2] [] [] t33250 = true := by
  dsimp only [t33250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62446_ok,t62447_ok,t62448_ok,t62449_ok,t62450_ok]
  decide +kernel
def t33249 : CertTree := (.conflictDup 0 3 7 9)
theorem t33249_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,4,8,0,2] [] [] t33249 = true := by
  decide +kernel
def t33248 : CertTree := (.conflictDup 0 3 6 8)
theorem t33248_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,8,4,0,0,2] [] [] t33248 = true := by
  decide +kernel
def t33247 : CertTree := (.conflictDup 1 3 4 6)
theorem t33247_ok : checkTreeNode 12 85 9 [1,6,5,0,3,8,0,4,0,0,2] [] [] t33247 = true := by
  decide +kernel
def t33246 : CertTree := (.conflictDup 1 3 3 5)
theorem t33246_ok : checkTreeNode 12 85 9 [1,6,5,8,3,0,0,4,0,0,2] [] [] t33246 = true := by
  decide +kernel
def t33245 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t33245_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,0,4,0,0,2] [8] [] t33245 = true := by
  decide +kernel
def t16689 : CertTree := (.advance 3 5 t33266)
theorem t16689_ok : checkTreeNode 12 85 8 [1,6,0,5,3,0,0,4,0,0,2] [] [] t16689 = true := by
  dsimp only [t16689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33266_ok]
  decide +kernel
def t16688 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16688_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,4,7,6,2] [] [] t16688 = true := by
  decide +kernel
def t16687 : CertTree := (.advance 9 11 t33265)
theorem t16687_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,4,0,6,2] [] [] t16687 = true := by
  dsimp only [t16687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33265_ok]
  decide +kernel
def t16686 : CertTree := (.advance 9 11 t33264)
theorem t16686_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,4,0,6,2] [] [] t16686 = true := by
  dsimp only [t16686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33264_ok]
  decide +kernel
def t16685 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t16685_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,4,0,6,2] [] [] t16685 = true := by
  decide +kernel
def t16684 : CertTree := (.conflictDup 0 2 9 11)
theorem t16684_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,4,0,6,2] [] [] t16684 = true := by
  decide +kernel
def t16683 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t16683_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,4,0,6,2] [7] [] t16683 = true := by
  decide +kernel
def t16682 : CertTree := (.dual 10000 [(833,p 0x2688e628d14830e1882),(1250,p 0x2278c628b14830e1882),(417,p 0x89e318a14840e1882)] [])
theorem t16682_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,4,6,7,2] [] [] t16682 = true := by
  decide +kernel
def t16681 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16681_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,7,4,6,0,2] [] [] t16681 = true := by
  decide +kernel
def t16680 : CertTree := (.conflictDup 4 6 7 9)
theorem t16680_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,0,4,6,0,2] [] [] t16680 = true := by
  decide +kernel
def t16679 : CertTree := (.conflictDup 3 5 7 9)
theorem t16679_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,0,4,6,0,2] [] [] t16679 = true := by
  decide +kernel
def t16678 : CertTree := (.advance 0 2 t33263)
theorem t16678_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,0,4,6,0,2] [] [] t16678 = true := by
  dsimp only [t16678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33263_ok]
  decide +kernel
def t16677 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f1883162882),(1,p 0x2e5a922d482688e628d1483122082),(2,p 0x2e5a922d482288e628d1083122082),(3,p 0x5cb52489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t16677_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,0,4,6,0,2] [7] [] t16677 = true := by
  decide +kernel
def t16676 : CertTree := (.branch false t33258 [(1,t33259),(3,t33260),(5,t33261),(8,t33262)])
theorem t16676_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,6,4,0,7,2] [] [] t16676 = true := by
  dsimp only [t16676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33258_ok,t33259_ok,t33260_ok,t33261_ok,t33262_ok]
  decide +kernel
def t16675 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16675_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,6,4,7,0,2] [] [] t16675 = true := by
  decide +kernel
def t16674 : CertTree := (.conflictDup 4 6 6 8)
theorem t16674_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,6,4,0,0,2] [] [] t16674 = true := by
  decide +kernel
def t16673 : CertTree := (.conflictDup 3 5 6 8)
theorem t16673_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,6,4,0,0,2] [] [] t16673 = true := by
  decide +kernel
def t16672 : CertTree := (.advance 0 2 t33257)
theorem t16672_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,6,4,0,0,2] [] [] t16672 = true := by
  dsimp only [t16672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33257_ok]
  decide +kernel
def t16671 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t16671_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,6,4,0,0,2] [7] [] t16671 = true := by
  decide +kernel
def t16670 : CertTree := (.conflictDup 4 6 9 11)
theorem t16670_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,0,4,0,7,2] [] [] t16670 = true := by
  decide +kernel
def t16669 : CertTree := (.branch false t33252 [(1,t33253),(3,t33254),(6,t33255),(9,t33256)])
theorem t16669_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,0,4,7,0,2] [] [] t16669 = true := by
  dsimp only [t16669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33252_ok,t33253_ok,t33254_ok,t33255_ok,t33256_ok]
  decide +kernel
def t16668 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t16668_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,7,4,0,0,2] [] [] t16668 = true := by
  decide +kernel
def t16667 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t16667_ok : checkTreeNode 12 85 8 [1,0,5,7,3,6,0,4,0,0,2] [] [] t16667 = true := by
  decide +kernel
def t16666 : CertTree := (.advance 0 2 t33251)
theorem t16666_ok : checkTreeNode 12 85 8 [1,7,5,0,3,6,0,4,0,0,2] [] [] t16666 = true := by
  dsimp only [t16666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33251_ok]
  decide +kernel
def t16665 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t16665_ok : checkTreeNode 12 85 8 [1,0,5,0,3,6,0,4,0,0,2] [7] [] t16665 = true := by
  decide +kernel
def t16664 : CertTree := (.branch false t33245 [(3,t33246),(5,t33247),(6,t33248),(8,t33249),(9,t33250)])
theorem t16664_ok : checkTreeNode 12 85 8 [1,6,5,0,3,0,0,4,0,0,2] [] [] t16664 = true := by
  dsimp only [t16664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33245_ok,t33246_ok,t33247_ok,t33248_ok,t33249_ok,t33250_ok]
  decide +kernel
def t7741 : CertTree := (.conflictDup 3 5 9 11)
theorem t7741_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,4,0,6,2] [] [] t7741 = true := by
  decide +kernel
def t7740 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t7740_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,4,6,0,2] [] [] t7740 = true := by
  decide +kernel
def t7739 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t7739_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,6,4,0,0,2] [] [] t7739 = true := by
  decide +kernel
def t7738 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7738_ok : checkTreeNode 12 85 7 [1,0,0,5,3,6,0,4,0,0,2] [] [] t7738 = true := by
  decide +kernel
def t7737 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7737_ok : checkTreeNode 12 85 7 [1,0,6,5,3,0,0,4,0,0,2] [] [] t7737 = true := by
  decide +kernel
def t7736 : CertTree := (.advance 0 2 t16689)
theorem t7736_ok : checkTreeNode 12 85 7 [1,6,0,5,3,0,0,4,0,0,2] [] [] t7736 = true := by
  dsimp only [t7736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16689_ok]
  decide +kernel
def t7735 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873106962882),(1,p 0x5d72d282688e62863105922082),(2,p 0x5d72d282288e62863104922082),(3,p 0xb9694913c631438e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t7735_ok : checkTreeNode 12 85 7 [1,0,0,5,3,0,0,4,0,0,2] [6] [] t7735 = true := by
  decide +kernel
def t7734 : CertTree := (.branch false t16683 [(1,t16684),(3,t16685),(5,t16686),(6,t16687),(8,t16688)])
theorem t7734_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,4,0,6,2] [] [] t7734 = true := by
  dsimp only [t7734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16683_ok,t16684_ok,t16685_ok,t16686_ok,t16687_ok,t16688_ok]
  decide +kernel
def t7733 : CertTree := (.branch false t16677 [(1,t16678),(3,t16679),(5,t16680),(6,t16681),(9,t16682)])
theorem t7733_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,4,6,0,2] [] [] t7733 = true := by
  dsimp only [t7733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16677_ok,t16678_ok,t16679_ok,t16680_ok,t16681_ok,t16682_ok]
  decide +kernel
def t7732 : CertTree := (.branch false t16671 [(1,t16672),(3,t16673),(5,t16674),(8,t16675),(9,t16676)])
theorem t7732_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,6,4,0,0,2] [] [] t7732 = true := by
  dsimp only [t7732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16671_ok,t16672_ok,t16673_ok,t16674_ok,t16675_ok,t16676_ok]
  decide +kernel
def t7731 : CertTree := (.branch false t16665 [(1,t16666),(3,t16667),(6,t16668),(8,t16669),(9,t16670)])
theorem t7731_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,0,4,0,0,2] [] [] t7731 = true := by
  dsimp only [t7731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16665_ok,t16666_ok,t16667_ok,t16668_ok,t16669_ok,t16670_ok]
  decide +kernel
def t7730 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7730_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,0,4,0,0,2] [] [] t7730 = true := by
  decide +kernel
def t7729 : CertTree := (.advance 0 2 t16664)
theorem t7729_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,0,4,0,0,2] [] [] t7729 = true := by
  dsimp only [t7729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16664_ok]
  decide +kernel
def t7728 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t7728_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,0,4,0,0,2] [6] [] t7728 = true := by
  decide +kernel
def t2989 : CertTree := (.branch false t7735 [(1,t7736),(2,t7737),(5,t7738),(6,t7739),(8,t7740),(9,t7741)])
theorem t2989_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,4,0,0,2] [] [] t2989 = true := by
  dsimp only [t2989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7735_ok,t7736_ok,t7737_ok,t7738_ok,t7739_ok,t7740_ok,t7741_ok]
  decide +kernel
def t2988 : CertTree := (.branch false t7728 [(1,t7729),(3,t7730),(5,t7731),(6,t7732),(8,t7733),(9,t7734)])
theorem t2988_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,4,0,0,2] [] [] t2988 = true := by
  dsimp only [t2988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7728_ok,t7729_ok,t7730_ok,t7731_ok,t7732_ok,t7733_ok,t7734_ok]
  decide +kernel
end Pure12L85
