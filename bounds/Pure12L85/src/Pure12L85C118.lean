import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207810 : CertTree := (.conflictDup 4 7 8 11)
theorem t207810_ok : checkTreeNode 12 85 15 [2,4,9,0,1,11,10,7,14,3,5] [] [] t207810 = true := by
  decide +kernel
def t207809 : CertTree := (.conflictDup 1 5 5 8)
theorem t207809_ok : checkTreeNode 12 85 15 [2,4,9,14,1,11,10,7,0,3,5] [] [] t207809 = true := by
  decide +kernel
def t207808 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207808_ok : checkTreeNode 12 85 15 [2,4,9,0,1,11,10,7,0,3,5] [14] [] t207808 = true := by
  decide +kernel
def t207807 : CertTree := (.conflictDup 5 7 8 11)
theorem t207807_ok : checkTreeNode 12 85 15 [2,4,9,0,1,10,12,7,14,3,5] [] [] t207807 = true := by
  decide +kernel
def t207806 : CertTree := (.conflictDup 0 4 5 8)
theorem t207806_ok : checkTreeNode 12 85 15 [2,4,9,14,1,10,12,7,0,3,5] [] [] t207806 = true := by
  decide +kernel
def t207805 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207805_ok : checkTreeNode 12 85 15 [2,4,9,0,1,10,12,7,0,3,5] [14] [] t207805 = true := by
  decide +kernel
def t201157 : CertTree := (.conflictDup 5 7 8 11)
theorem t201157_ok : checkTreeNode 12 85 14 [2,4,11,0,1,9,12,7,13,3,5] [] [] t201157 = true := by
  decide +kernel
def t201156 : CertTree := (.conflictDup 1 4 5 8)
theorem t201156_ok : checkTreeNode 12 85 14 [2,4,11,13,1,9,12,7,0,3,5] [] [] t201156 = true := by
  decide +kernel
def t201155 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201155_ok : checkTreeNode 12 85 14 [2,4,11,0,1,9,12,7,0,3,5] [13] [] t201155 = true := by
  decide +kernel
def t201154 : CertTree := (.branch false t207808 [(3,t207809),(8,t207810)])
theorem t201154_ok : checkTreeNode 12 85 14 [2,4,9,0,1,11,10,7,0,3,5] [] [] t201154 = true := by
  dsimp only [t201154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207808_ok,t207809_ok,t207810_ok]
  decide +kernel
def t201153 : CertTree := (.branch false t207805 [(3,t207806),(8,t207807)])
theorem t201153_ok : checkTreeNode 12 85 14 [2,4,9,0,1,10,12,7,0,3,5] [] [] t201153 = true := by
  dsimp only [t201153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207805_ok,t207806_ok,t207807_ok]
  decide +kernel
def t185518 : CertTree := (.conflictDup 4 7 8 11)
theorem t185518_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,9,7,12,3,5] [] [] t185518 = true := by
  decide +kernel
def t185517 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185517_ok : checkTreeNode 12 85 13 [2,4,0,12,1,10,9,7,0,3,5] [] [] t185517 = true := by
  decide +kernel
def t185516 : CertTree := (.conflictDup 1 3 6 8)
theorem t185516_ok : checkTreeNode 12 85 13 [2,4,12,0,1,10,9,7,0,3,5] [] [] t185516 = true := by
  decide +kernel
def t185515 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185515_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,9,7,0,3,5] [12] [] t185515 = true := by
  decide +kernel
def t185514 : CertTree := (.conflictDup 6 8 8 11)
theorem t185514_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,12,7,11,3,5] [] [] t185514 = true := by
  decide +kernel
def t185513 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t185513_ok : checkTreeNode 12 85 13 [2,4,0,12,1,9,0,7,11,3,5] [] [] t185513 = true := by
  decide +kernel
def t185512 : CertTree := (.conflictDup 0 3 7 9)
theorem t185512_ok : checkTreeNode 12 85 13 [2,4,12,0,1,9,0,7,11,3,5] [] [] t185512 = true := by
  decide +kernel
def t185511 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185511_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,0,7,11,3,5] [12] [] t185511 = true := by
  decide +kernel
def t185510 : CertTree := (.conflictDup 5 7 8 11)
theorem t185510_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,11,7,12,3,5] [] [] t185510 = true := by
  decide +kernel
def t185509 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t185509_ok : checkTreeNode 12 85 13 [2,4,0,12,1,9,11,7,0,3,5] [] [] t185509 = true := by
  decide +kernel
def t185508 : CertTree := (.conflictDup 0 3 6 8)
theorem t185508_ok : checkTreeNode 12 85 13 [2,4,12,0,1,9,11,7,0,3,5] [] [] t185508 = true := by
  decide +kernel
def t185507 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185507_ok : checkTreeNode 12 85 13 [2,4,0,0,1,9,11,7,0,3,5] [12] [] t185507 = true := by
  decide +kernel
def t185506 : CertTree := (.conflictDup 1 3 8 10)
theorem t185506_ok : checkTreeNode 12 85 13 [2,4,11,0,1,9,0,7,12,3,5] [] [] t185506 = true := by
  decide +kernel
def t185505 : CertTree := (.branch false t201155 [(3,t201156),(8,t201157)])
theorem t185505_ok : checkTreeNode 12 85 13 [2,4,11,0,1,9,12,7,0,3,5] [] [] t185505 = true := by
  dsimp only [t185505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201155_ok,t201156_ok,t201157_ok]
  decide +kernel
def t185504 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185504_ok : checkTreeNode 12 85 13 [2,4,11,12,1,9,0,7,0,3,5] [] [] t185504 = true := by
  decide +kernel
def t185503 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185503_ok : checkTreeNode 12 85 13 [2,4,11,0,1,9,0,7,0,3,5] [12] [] t185503 = true := by
  decide +kernel
def t185502 : CertTree := (.advance 1 3 t201154)
theorem t185502_ok : checkTreeNode 12 85 13 [2,4,9,0,1,11,10,7,0,3,5] [] [] t185502 = true := by
  dsimp only [t185502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201154_ok]
  decide +kernel
def t185501 : CertTree := (.conflictDup 0 3 8 10)
theorem t185501_ok : checkTreeNode 12 85 13 [2,4,9,0,1,10,0,7,12,3,5] [] [] t185501 = true := by
  decide +kernel
def t185500 : CertTree := (.advance 1 3 t201153)
theorem t185500_ok : checkTreeNode 12 85 13 [2,4,9,0,1,10,12,7,0,3,5] [] [] t185500 = true := by
  dsimp only [t185500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201153_ok]
  decide +kernel
def t185499 : CertTree := (.conflictDup 1 3 3 5)
theorem t185499_ok : checkTreeNode 12 85 13 [2,4,9,12,1,10,0,7,0,3,5] [] [] t185499 = true := by
  decide +kernel
def t185498 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185498_ok : checkTreeNode 12 85 13 [2,4,9,0,1,10,0,7,0,3,5] [12] [] t185498 = true := by
  decide +kernel
def t185497 : CertTree := (.dual 10002 [(654,p 0xf34518828c2),(94,p 0xf2c518828c2),(841,p 0xb1c318818c2),(93,p 0x1618c6)] [])
theorem t185497_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,7,9,12,3,5] [] [] t185497 = true := by
  decide +kernel
def t185496 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185496_ok : checkTreeNode 12 85 13 [2,4,0,12,1,10,7,9,0,3,5] [] [] t185496 = true := by
  decide +kernel
def t185495 : CertTree := (.conflictDup 1 3 6 8)
theorem t185495_ok : checkTreeNode 12 85 13 [2,4,12,0,1,10,7,9,0,3,5] [] [] t185495 = true := by
  decide +kernel
def t185494 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185494_ok : checkTreeNode 12 85 13 [2,4,0,0,1,10,7,9,0,3,5] [12] [] t185494 = true := by
  decide +kernel
def t156730 : CertTree := (.branch false t185515 [(2,t185516),(3,t185517),(8,t185518)])
theorem t156730_ok : checkTreeNode 12 85 12 [2,4,0,0,1,10,9,7,0,3,5] [] [] t156730 = true := by
  dsimp only [t156730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185515_ok,t185516_ok,t185517_ok,t185518_ok]
  decide +kernel
def t156729 : CertTree := (.branch false t185511 [(2,t185512),(3,t185513),(6,t185514)])
theorem t156729_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,0,7,11,3,5] [] [] t156729 = true := by
  dsimp only [t156729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185511_ok,t185512_ok,t185513_ok,t185514_ok]
  decide +kernel
def t156728 : CertTree := (.branch false t185507 [(2,t185508),(3,t185509),(8,t185510)])
theorem t156728_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,11,7,0,3,5] [] [] t156728 = true := by
  dsimp only [t156728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185507_ok,t185508_ok,t185509_ok,t185510_ok]
  decide +kernel
def t156727 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839439c834518828c2),(1,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t156727_ok : checkTreeNode 12 85 12 [2,4,0,11,1,9,0,7,0,3,5] [] [] t156727 = true := by
  decide +kernel
def t156726 : CertTree := (.branch false t185503 [(3,t185504),(6,t185505),(8,t185506)])
theorem t156726_ok : checkTreeNode 12 85 12 [2,4,11,0,1,9,0,7,0,3,5] [] [] t156726 = true := by
  dsimp only [t156726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185503_ok,t185504_ok,t185505_ok,t185506_ok]
  decide +kernel
def t156725 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156725_ok : checkTreeNode 12 85 12 [2,4,0,0,1,9,0,7,0,3,5] [11] [] t156725 = true := by
  decide +kernel
def t156724 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t156724_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,10,7,11,3,5] [] [] t156724 = true := by
  decide +kernel
def t156723 : CertTree := (.advance 4 6 t185502)
theorem t156723_ok : checkTreeNode 12 85 12 [2,4,9,0,1,11,10,7,0,3,5] [] [] t156723 = true := by
  dsimp only [t156723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185502_ok]
  decide +kernel
def t156722 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t156722_ok : checkTreeNode 12 85 12 [2,4,9,11,1,0,10,7,0,3,5] [] [] t156722 = true := by
  decide +kernel
def t156721 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156721_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,10,7,0,3,5] [11] [] t156721 = true := by
  decide +kernel
def t156720 : CertTree := (.branch false t185498 [(3,t185499),(6,t185500),(8,t185501)])
theorem t156720_ok : checkTreeNode 12 85 12 [2,4,9,0,1,10,0,7,0,3,5] [] [] t156720 = true := by
  dsimp only [t156720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185498_ok,t185499_ok,t185500_ok,t185501_ok]
  decide +kernel
def t156719 : CertTree := (.branch false t185494 [(2,t185495),(3,t185496),(8,t185497)])
theorem t156719_ok : checkTreeNode 12 85 12 [2,4,0,0,1,10,7,9,0,3,5] [] [] t156719 = true := by
  dsimp only [t156719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185494_ok,t185495_ok,t185496_ok,t185497_ok]
  decide +kernel
def t156718 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t156718_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,7,10,11,3,5] [] [] t156718 = true := by
  decide +kernel
def t156717 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t156717_ok : checkTreeNode 12 85 12 [2,4,9,0,1,11,7,10,0,3,5] [] [] t156717 = true := by
  decide +kernel
def t156716 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t156716_ok : checkTreeNode 12 85 12 [2,4,9,11,1,0,7,10,0,3,5] [] [] t156716 = true := by
  decide +kernel
def t156715 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156715_ok : checkTreeNode 12 85 12 [2,4,9,0,1,0,7,10,0,3,5] [11] [] t156715 = true := by
  decide +kernel
def t116715 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t116715_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,9,7,10,3,5] [] [] t116715 = true := by
  decide +kernel
def t116714 : CertTree := (.advance 4 6 t156730)
theorem t116714_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,9,7,0,3,5] [] [] t116714 = true := by
  dsimp only [t116714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156730_ok]
  decide +kernel
def t116713 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t116713_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,9,7,0,3,5] [] [] t116713 = true := by
  decide +kernel
def t116712 : CertTree := (.conflictDup 0 3 6 8)
theorem t116712_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,9,7,0,3,5] [] [] t116712 = true := by
  decide +kernel
def t116711 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116711_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,9,7,0,3,5] [10] [] t116711 = true := by
  decide +kernel
def t116710 : CertTree := (.branch false t156725 [(2,t156726),(3,t156727),(6,t156728),(8,t156729)])
theorem t116710_ok : checkTreeNode 12 85 11 [2,4,0,0,1,9,0,7,0,3,5] [] [] t116710 = true := by
  dsimp only [t116710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156725_ok,t156726_ok,t156727_ok,t156728_ok,t156729_ok]
  decide +kernel
def t116709 : CertTree := (.conflictDup 1 3 8 10)
theorem t116709_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,0,7,10,3,5] [] [] t116709 = true := by
  decide +kernel
def t116708 : CertTree := (.branch false t156721 [(3,t156722),(5,t156723),(8,t156724)])
theorem t116708_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,10,7,0,3,5] [] [] t116708 = true := by
  dsimp only [t116708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156721_ok,t156722_ok,t156723_ok,t156724_ok]
  decide +kernel
def t116707 : CertTree := (.advance 4 6 t156720)
theorem t116707_ok : checkTreeNode 12 85 11 [2,4,9,0,1,10,0,7,0,3,5] [] [] t116707 = true := by
  dsimp only [t116707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156720_ok]
  decide +kernel
def t116706 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t116706_ok : checkTreeNode 12 85 11 [2,4,9,10,1,0,0,7,0,3,5] [] [] t116706 = true := by
  decide +kernel
def t116705 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116705_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,0,7,0,3,5] [10] [] t116705 = true := by
  decide +kernel
def t116704 : CertTree := (.conflictDup 6 8 8 11)
theorem t116704_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,10,9,3,5] [] [] t116704 = true := by
  decide +kernel
def t116703 : CertTree := (.conflictDup 5 7 8 11)
theorem t116703_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,7,0,9,3,5] [] [] t116703 = true := by
  decide +kernel
def t116702 : CertTree := (.dual 10 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t116702_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,7,0,9,3,5] [] [] t116702 = true := by
  decide +kernel
def t116701 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t116701_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,7,0,9,3,5] [] [] t116701 = true := by
  decide +kernel
def t116700 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116700_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,0,9,3,5] [10] [] t116700 = true := by
  decide +kernel
def t116699 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t116699_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,9,10,3,5] [] [] t116699 = true := by
  decide +kernel
def t116698 : CertTree := (.advance 4 6 t156719)
theorem t116698_ok : checkTreeNode 12 85 11 [2,4,0,0,1,10,7,9,0,3,5] [] [] t116698 = true := by
  dsimp only [t116698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156719_ok]
  decide +kernel
def t116697 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t116697_ok : checkTreeNode 12 85 11 [2,4,0,10,1,0,7,9,0,3,5] [] [] t116697 = true := by
  decide +kernel
def t116696 : CertTree := (.conflictDup 0 3 6 8)
theorem t116696_ok : checkTreeNode 12 85 11 [2,4,10,0,1,0,7,9,0,3,5] [] [] t116696 = true := by
  decide +kernel
def t116695 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116695_ok : checkTreeNode 12 85 11 [2,4,0,0,1,0,7,9,0,3,5] [10] [] t116695 = true := by
  decide +kernel
def t116694 : CertTree := (.conflictDup 1 3 8 10)
theorem t116694_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,0,10,3,5] [] [] t116694 = true := by
  decide +kernel
def t116693 : CertTree := (.branch false t156715 [(3,t156716),(5,t156717),(8,t156718)])
theorem t116693_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,10,0,3,5] [] [] t116693 = true := by
  dsimp only [t116693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156715_ok,t156716_ok,t156717_ok,t156718_ok]
  decide +kernel
def t116692 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t116692_ok : checkTreeNode 12 85 11 [2,4,9,0,1,10,7,0,0,3,5] [] [] t116692 = true := by
  decide +kernel
def t116691 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t116691_ok : checkTreeNode 12 85 11 [2,4,9,10,1,0,7,0,0,3,5] [] [] t116691 = true := by
  decide +kernel
def t116690 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116690_ok : checkTreeNode 12 85 11 [2,4,9,0,1,0,7,0,0,3,5] [10] [] t116690 = true := by
  decide +kernel
def t77622 : CertTree := (.dual 10000 [(625,p 0x2a890628f2c518828c2),(1250,p 0x2278c628b1c318818c2),(208,p 0x1e68c628b1c318818c2),(417,p 0xf3463142908)] [])
theorem t77622_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,7,9,3,5] [] [] t77622 = true := by
  decide +kernel
def t77621 : CertTree := (.branch false t116711 [(2,t116712),(3,t116713),(5,t116714),(8,t116715)])
theorem t77621_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,9,7,0,3,5] [] [] t77621 = true := by
  dsimp only [t77621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116711_ok,t116712_ok,t116713_ok,t116714_ok,t116715_ok]
  decide +kernel
def t77620 : CertTree := (.advance 4 6 t116710)
theorem t77620_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,0,7,0,3,5] [] [] t77620 = true := by
  dsimp only [t77620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116710_ok]
  decide +kernel
def t77619 : CertTree := (.dual 10004 [(488,p 0xb9694174c8314398834518828c2),(488,p 0xb969415448314398834518828c2),(244,p 0xb92940f34631418c6),(121,p 0x29291a318a)] [])
theorem t77619_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,0,7,0,3,5] [] [] t77619 = true := by
  decide +kernel
def t77618 : CertTree := (.branch false t116705 [(3,t116706),(5,t116707),(6,t116708),(8,t116709)])
theorem t77618_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,0,7,0,3,5] [] [] t77618 = true := by
  dsimp only [t77618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116705_ok,t116706_ok,t116707_ok,t116708_ok,t116709_ok]
  decide +kernel
def t77617 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77617_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,0,7,0,3,5] [9] [] t77617 = true := by
  decide +kernel
def t77616 : CertTree := (.branch false t116700 [(2,t116701),(3,t116702),(5,t116703),(7,t116704)])
theorem t77616_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,0,9,3,5] [] [] t77616 = true := by
  dsimp only [t77616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116700_ok,t116701_ok,t116702_ok,t116703_ok,t116704_ok]
  decide +kernel
def t77615 : CertTree := (.branch false t116695 [(2,t116696),(3,t116697),(5,t116698),(8,t116699)])
theorem t77615_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,9,0,3,5] [] [] t77615 = true := by
  dsimp only [t77615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116695_ok,t116696_ok,t116697_ok,t116698_ok,t116699_ok]
  decide +kernel
def t77614 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77614_ok : checkTreeNode 12 85 10 [2,4,0,0,1,9,7,0,0,3,5] [] [] t77614 = true := by
  decide +kernel
def t77613 : CertTree := (.dual 10003 [(256,p 0xbae5a0e448314398834518828c2),(513,p 0xbae520e448314398834518828c2),(257,p 0xbae520e44831439882c518828c2),(512,p 0x1521081a318a),(513,p 0x4a52)] [])
theorem t77613_ok : checkTreeNode 12 85 10 [2,4,0,9,1,0,7,0,0,3,5] [] [] t77613 = true := by
  decide +kernel
def t77612 : CertTree := (.branch false t116690 [(3,t116691),(5,t116692),(7,t116693),(8,t116694)])
theorem t77612_ok : checkTreeNode 12 85 10 [2,4,9,0,1,0,7,0,0,3,5] [] [] t77612 = true := by
  dsimp only [t77612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116690_ok,t116691_ok,t116692_ok,t116693_ok,t116694_ok]
  decide +kernel
def t77611 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77611_ok : checkTreeNode 12 85 10 [2,4,0,0,1,0,7,0,0,3,5] [9] [] t77611 = true := by
  decide +kernel
def t42062 : CertTree := (.branch false t77617 [(2,t77618),(3,t77619),(5,t77620),(6,t77621),(8,t77622)])
theorem t42062_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,0,7,0,3,5] [] [] t42062 = true := by
  dsimp only [t42062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77617_ok,t77618_ok,t77619_ok,t77620_ok,t77621_ok,t77622_ok]
  decide +kernel
def t42061 : CertTree := (.branch false t77611 [(2,t77612),(3,t77613),(5,t77614),(7,t77615),(8,t77616)])
theorem t42061_ok : checkTreeNode 12 85 9 [2,4,0,0,1,0,7,0,0,3,5] [] [] t42061 = true := by
  dsimp only [t42061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77611_ok,t77612_ok,t77613_ok,t77614_ok,t77615_ok,t77616_ok]
  decide +kernel
def t20919 : CertTree := (.dual 10001 [(1667,p 0xaa268c628b1c318818c2),(833,p 0x89e68c628b1c318818c2),(2500,p 0x113cd18c51618c6),(3333,p 0x39ce)] [])
theorem t20919_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,0,7,3,5] [] [] t20919 = true := by
  decide +kernel
def t20918 : CertTree := (.advance 9 11 t42062)
theorem t20918_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,7,0,3,5] [] [] t20918 = true := by
  dsimp only [t20918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42062_ok]
  decide +kernel
def t20917 : CertTree := (.advance 9 11 t42061)
theorem t20917_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,7,0,0,3,5] [] [] t20917 = true := by
  dsimp only [t20917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42061_ok]
  decide +kernel
def t20916 : CertTree := (.conflictDup 4 6 9 11)
theorem t20916_ok : checkTreeNode 12 85 8 [2,4,0,0,1,7,0,0,0,3,5] [] [] t20916 = true := by
  decide +kernel
def t20915 : CertTree := (.conflictDup 3 5 9 11)
theorem t20915_ok : checkTreeNode 12 85 8 [2,4,0,7,1,0,0,0,0,3,5] [] [] t20915 = true := by
  decide +kernel
def t20914 : CertTree := (.dual 2 [(1,p 0x1544f3463142908),(1,p 0x2239ce)] [])
theorem t20914_ok : checkTreeNode 12 85 8 [2,4,7,0,1,0,0,0,0,3,5] [] [] t20914 = true := by
  decide +kernel
def t20913 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t20913_ok : checkTreeNode 12 85 8 [2,4,0,0,1,0,0,0,0,3,5] [7] [] t20913 = true := by
  decide +kernel
def t9859 : CertTree := (.branch false t20913 [(2,t20914),(3,t20915),(5,t20916),(6,t20917),(7,t20918),(8,t20919)])
theorem t9859_ok : checkTreeNode 12 85 7 [2,4,0,0,1,0,0,0,0,3,5] [] [] t9859 = true := by
  dsimp only [t9859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20913_ok,t20914_ok,t20915_ok,t20916_ok,t20917_ok,t20918_ok,t20919_ok]
  decide +kernel
def t3963 : CertTree := (.advance 0 2 t9859)
theorem t3963_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,0,0,3,5] [] [] t3963 = true := by
  dsimp only [t3963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9859_ok]
  decide +kernel
def t3962 : CertTree := (.dual 10003 [(93,p 0xb96b50b5a4bae992628f34518828c2),(561,p 0xb96b50b5a4bae990628f34518828c2),(94,p 0xb96b50b5a4bae990628f2c518828c2),(327,p 0xb96b50b5a499e78e628b1c318818c2),(514,p 0xb96b50b5a499e68c628b1c318818c2),(93,p 0x5cb5a85ad23cd18c51618c6),(94,p 0x5cb5a839ce),(3271,p 0x5ad6)] [])
theorem t3962_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,0,5,3,0] [] [] t3962 = true := by
  decide +kernel
def t3961 : CertTree := (.dual 10001 [(417,p 0xb96b5172d282a890628d34518828c2),(833,p 0xb96b5172d282a890628d2c418820c2),(833,p 0xb5ac318c),(4167,p 0x5ad6)] [])
theorem t3961_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,5,0,3,0] [] [] t3961 = true := by
  decide +kernel
def t3960 : CertTree := (.dual 10000 [(833,p 0xb96b5175cb41c890628f2c518828c2),(834,p 0xb96b51744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t3960_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,5,0,0,3,0] [] [] t3960 = true := by
  decide +kernel
def t3959 : CertTree := (.conflictDup 0 2 4 6)
theorem t3959_ok : checkTreeNode 12 85 6 [2,4,0,0,1,5,0,0,0,3,0] [] [] t3959 = true := by
  decide +kernel
def t3958 : CertTree := (.conflictDup 0 2 3 5)
theorem t3958_ok : checkTreeNode 12 85 6 [2,4,0,5,1,0,0,0,0,3,0] [] [] t3958 = true := by
  decide +kernel
def t3957 : CertTree := (.dual 9998 [(588,p 0xb96b5175d74c831478c41852082902),(294,p 0xb96b5175d544831468c41852082902),(147,p 0x2e5ad45d144f1cc5162906),(368,p 0x5cb5a8ba279a318a),(221,p 0x5cb5a89a279a318a),(3382,p 0x5ad6)] [])
theorem t3957_ok : checkTreeNode 12 85 6 [2,4,5,0,1,0,0,0,0,3,0] [] [] t3957 = true := by
  decide +kernel
def t3956 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t3956_ok : checkTreeNode 12 85 6 [2,4,0,0,1,0,0,0,0,3,0] [5] [] t3956 = true := by
  decide +kernel
def t1329 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t1329_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,0,4,3,0] [] [] t1329 = true := by
  decide +kernel
def t1328 : CertTree := (.dual 10000 [(345,p 0x172d6a2e5a505d120c51a6962882),(345,p 0x172d6a2e5a5055120c51a5962882),(689,p 0x172d6a2e5a5045120c51a58e1882),(1724,p 0xb5ac1084),(2414,p 0x5ad6)] [])
theorem t1328_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,4,0,3,0] [] [] t1328 = true := by
  decide +kernel
def t1327 : CertTree := (.dual 10000 [(833,p 0x172d6a2eb96839120c51e5962882),(834,p 0x172d6a2e890838f1cc51638e1882)] [])
theorem t1327_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,4,0,0,3,0] [] [] t1327 = true := by
  decide +kernel
def t1326 : CertTree := (.dual 9998 [(294,p 0x172d6a2ebae51cc28e52279a3082),(294,p 0x172d6a2ebaa49cc24e51e69a3082),(294,p 0x172d6a2e9a239cc1ce51a38e1882),(294,p 0x172d6a2e99e39cc1ce51a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t1326_ok : checkTreeNode 12 85 5 [2,0,0,0,1,4,0,0,0,3,0] [] [] t1326 = true := by
  decide +kernel
def t1325 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t1325_ok : checkTreeNode 12 85 5 [2,0,0,4,1,0,0,0,0,3,0] [] [] t1325 = true := by
  decide +kernel
def t1324 : CertTree := (.dual 10000 [(833,p 0x172d6a2ebaa890628d1883162882),(834,p 0x5cb5a8ba689e398a14840e1882)] [])
theorem t1324_ok : checkTreeNode 12 85 5 [2,0,4,0,1,0,0,0,0,3,0] [] [] t1324 = true := by
  decide +kernel
def t1323 : CertTree := (.branch false t3956 [(2,t3957),(3,t3958),(5,t3959),(6,t3960),(7,t3961),(8,t3962),(10,t3963)])
theorem t1323_ok : checkTreeNode 12 85 5 [2,4,0,0,1,0,0,0,0,3,0] [] [] t1323 = true := by
  dsimp only [t1323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3956_ok,t3957_ok,t3958_ok,t3959_ok,t3960_ok,t3961_ok,t3962_ok,t3963_ok]
  decide +kernel
end Pure12L85
