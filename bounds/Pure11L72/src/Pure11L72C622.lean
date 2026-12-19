import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225839 : CertTree := (.conflictDup 0 3 7 10)
theorem t225839_ok : checkTreeNode 11 72 16 [1,2,15,7,5,11,9,4,6,8] [] [] t225839 = true := by
  decide +kernel
def t225838 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225838_ok : checkTreeNode 11 72 16 [1,2,0,7,5,11,9,4,6,8] [15] [] t225838 = true := by
  decide +kernel
def t225837 : CertTree := (.conflictDup 0 3 6 9)
theorem t225837_ok : checkTreeNode 11 72 16 [1,2,15,10,7,9,4,8,6,5] [] [] t225837 = true := by
  decide +kernel
def t225836 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225836_ok : checkTreeNode 11 72 16 [1,2,0,10,7,9,4,8,6,5] [15] [] t225836 = true := by
  decide +kernel
def t220365 : CertTree := (.branch false t225838 [(2,t225839)])
theorem t220365_ok : checkTreeNode 11 72 15 [1,2,0,7,5,11,9,4,6,8] [] [] t220365 = true := by
  dsimp only [t220365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225838_ok,t225839_ok]
  decide +kernel
def t220364 : CertTree := (.branch false t225836 [(2,t225837)])
theorem t220364_ok : checkTreeNode 11 72 15 [1,2,0,10,7,9,4,8,6,5] [] [] t220364 = true := by
  dsimp only [t220364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225836_ok,t225837_ok]
  decide +kernel
def t220363 : CertTree := (.conflictDup 0 4 6 10)
theorem t220363_ok : checkTreeNode 11 72 15 [1,2,14,7,10,8,4,9,6,5] [] [] t220363 = true := by
  decide +kernel
def t220362 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220362_ok : checkTreeNode 11 72 15 [1,2,0,7,10,8,4,9,6,5] [14] [] t220362 = true := by
  decide +kernel
def t207759 : CertTree := (.advance 8 10 t220365)
theorem t207759_ok : checkTreeNode 11 72 14 [1,2,0,7,5,11,9,4,6,8] [] [] t207759 = true := by
  dsimp only [t207759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220365_ok]
  decide +kernel
def t207756 : CertTree := (.advance 7 9 t220364)
theorem t207756_ok : checkTreeNode 11 72 14 [1,2,0,10,7,9,4,8,6,5] [] [] t207756 = true := by
  dsimp only [t207756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220364_ok]
  decide +kernel
def t207755 : CertTree := (.branch false t220362 [(2,t220363)])
theorem t207755_ok : checkTreeNode 11 72 14 [1,2,0,7,10,8,4,9,6,5] [] [] t207755 = true := by
  dsimp only [t207755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220362_ok,t220363_ok]
  decide +kernel
def t183626 : CertTree := (.conflictDup 5 7 7 10)
theorem t183626_ok : checkTreeNode 11 72 13 [1,2,0,8,5,12,7,4,6,9] [] [] t183626 = true := by
  decide +kernel
def t183625 : CertTree := (.conflictDup 0 3 8 10)
theorem t183625_ok : checkTreeNode 11 72 13 [1,2,12,8,5,0,7,4,6,9] [] [] t183625 = true := by
  decide +kernel
def t183624 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183624_ok : checkTreeNode 11 72 13 [1,2,0,8,5,0,7,4,6,9] [12] [] t183624 = true := by
  decide +kernel
def t183623 : CertTree := (.advance 6 8 t207759)
theorem t183623_ok : checkTreeNode 11 72 13 [1,2,0,7,5,11,9,4,6,8] [] [] t183623 = true := by
  dsimp only [t183623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207759_ok]
  decide +kernel
def t183622 : CertTree := (.conflictDup 4 6 6 9)
theorem t183622_ok : checkTreeNode 11 72 13 [1,2,0,9,5,12,6,4,7,8] [] [] t183622 = true := by
  decide +kernel
def t183621 : CertTree := (.conflictDup 0 3 8 10)
theorem t183621_ok : checkTreeNode 11 72 13 [1,2,12,9,5,0,6,4,7,8] [] [] t183621 = true := by
  decide +kernel
def t183620 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183620_ok : checkTreeNode 11 72 13 [1,2,0,9,5,0,6,4,7,8] [12] [] t183620 = true := by
  decide +kernel
def t183619 : CertTree := (.conflictDup 4 6 8 10)
theorem t183619_ok : checkTreeNode 11 72 13 [1,2,6,0,5,12,11,4,10,7] [] [] t183619 = true := by
  decide +kernel
def t183618 : CertTree := (.conflictDup 3 5 8 10)
theorem t183618_ok : checkTreeNode 11 72 13 [1,2,6,12,5,0,11,4,10,7] [] [] t183618 = true := by
  decide +kernel
def t183617 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183617_ok : checkTreeNode 11 72 13 [1,2,6,0,5,0,11,4,10,7] [12] [] t183617 = true := by
  decide +kernel
def t183616 : CertTree := (.conflictDup 4 6 6 8)
theorem t183616_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,12,4,10,7] [] [] t183616 = true := by
  decide +kernel
def t183615 : CertTree := (.conflictDup 3 5 8 10)
theorem t183615_ok : checkTreeNode 11 72 13 [1,2,6,12,5,11,0,4,10,7] [] [] t183615 = true := by
  decide +kernel
def t183614 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t183614_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,0,4,10,7] [12] [] t183614 = true := by
  decide +kernel
def t183607 : CertTree := (.advance 5 7 t207756)
theorem t183607_ok : checkTreeNode 11 72 13 [1,2,0,10,7,9,4,8,6,5] [] [] t183607 = true := by
  dsimp only [t183607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207756_ok]
  decide +kernel
def t183606 : CertTree := (.advance 6 8 t207755)
theorem t183606_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,4,9,6,5] [] [] t183606 = true := by
  dsimp only [t183606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207755_ok]
  decide +kernel
def t151292 : CertTree := (.conflictDup 3 6 6 10)
theorem t151292_ok : checkTreeNode 11 72 12 [1,2,0,9,5,11,8,4,6,7] [] [] t151292 = true := by
  decide +kernel
def t151291 : CertTree := (.conflictDup 1 3 8 10)
theorem t151291_ok : checkTreeNode 11 72 12 [1,2,11,9,5,0,8,4,6,7] [] [] t151291 = true := by
  decide +kernel
def t151290 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151290_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,8,4,6,7] [11] [] t151290 = true := by
  decide +kernel
def t151289 : CertTree := (.branch false t183624 [(2,t183625),(5,t183626)])
theorem t151289_ok : checkTreeNode 11 72 12 [1,2,0,8,5,0,7,4,6,9] [] [] t151289 = true := by
  dsimp only [t151289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183624_ok,t183625_ok,t183626_ok]
  decide +kernel
def t151288 : CertTree := (.conflictDup 6 8 8 10)
theorem t151288_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,11,4,6,9] [] [] t151288 = true := by
  decide +kernel
def t151287 : CertTree := (.conflictDup 2 4 7 10)
theorem t151287_ok : checkTreeNode 11 72 12 [1,2,11,8,5,7,0,4,6,9] [] [] t151287 = true := by
  decide +kernel
def t151286 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151286_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,0,4,6,9] [11] [] t151286 = true := by
  decide +kernel
def t151285 : CertTree := (.advance 3 5 t183623)
theorem t151285_ok : checkTreeNode 11 72 12 [1,2,0,7,5,11,9,4,6,8] [] [] t151285 = true := by
  dsimp only [t151285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183623_ok]
  decide +kernel
def t151284 : CertTree := (.conflictDup 0 3 8 10)
theorem t151284_ok : checkTreeNode 11 72 12 [1,2,11,7,5,0,9,4,6,8] [] [] t151284 = true := by
  decide +kernel
def t151283 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151283_ok : checkTreeNode 11 72 12 [1,2,0,7,5,0,9,4,6,8] [11] [] t151283 = true := by
  decide +kernel
def t151282 : CertTree := (.conflictDup 6 8 8 10)
theorem t151282_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,11,4,6,9] [] [] t151282 = true := by
  decide +kernel
def t151281 : CertTree := (.conflictDup 1 3 4 6)
theorem t151281_ok : checkTreeNode 11 72 12 [1,2,11,7,5,8,0,4,6,9] [] [] t151281 = true := by
  decide +kernel
def t151280 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151280_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,0,4,6,9] [11] [] t151280 = true := by
  decide +kernel
def t151279 : CertTree := (.conflictDup 3 6 6 10)
theorem t151279_ok : checkTreeNode 11 72 12 [1,2,0,9,5,11,6,4,8,7] [] [] t151279 = true := by
  decide +kernel
def t151278 : CertTree := (.conflictDup 2 5 6 10)
theorem t151278_ok : checkTreeNode 11 72 12 [1,2,11,9,5,0,6,4,8,7] [] [] t151278 = true := by
  decide +kernel
def t151277 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151277_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,6,4,8,7] [11] [] t151277 = true := by
  decide +kernel
def t151276 : CertTree := (.branch false t183620 [(2,t183621),(5,t183622)])
theorem t151276_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,6,4,7,8] [] [] t151276 = true := by
  dsimp only [t151276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183620_ok,t183621_ok,t183622_ok]
  decide +kernel
def t151275 : CertTree := (.branch false t183617 [(3,t183618),(5,t183619)])
theorem t151275_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,11,4,10,7] [] [] t151275 = true := by
  dsimp only [t151275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183617_ok,t183618_ok,t183619_ok]
  decide +kernel
def t151274 : CertTree := (.branch false t183614 [(3,t183615),(6,t183616)])
theorem t151274_ok : checkTreeNode 11 72 12 [1,2,6,0,5,11,0,4,10,7] [] [] t151274 = true := by
  dsimp only [t151274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183614_ok,t183615_ok,t183616_ok]
  decide +kernel
def t151273 : CertTree := (.conflictDup 2 4 8 10)
theorem t151273_ok : checkTreeNode 11 72 12 [1,2,6,11,5,0,0,4,10,7] [] [] t151273 = true := by
  decide +kernel
def t151272 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t151272_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,0,4,10,7] [11] [] t151272 = true := by
  decide +kernel
def t151249 : CertTree := (.advance 6 8 t183607)
theorem t151249_ok : checkTreeNode 11 72 12 [1,2,0,10,7,9,4,8,6,5] [] [] t151249 = true := by
  dsimp only [t151249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183607_ok]
  decide +kernel
def t151248 : CertTree := (.advance 5 7 t183606)
theorem t151248_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,4,9,6,5] [] [] t151248 = true := by
  dsimp only [t151248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183606_ok]
  decide +kernel
def t112801 : CertTree := (.branch false t151290 [(2,t151291),(5,t151292)])
theorem t112801_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,8,4,6,7] [] [] t112801 = true := by
  dsimp only [t112801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151290_ok,t151291_ok,t151292_ok]
  decide +kernel
def t112800 : CertTree := (.advance 6 8 t151289)
theorem t112800_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,7,4,6,9] [] [] t112800 = true := by
  dsimp only [t112800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151289_ok]
  decide +kernel
def t112799 : CertTree := (.branch false t151286 [(2,t151287),(6,t151288)])
theorem t112799_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,0,4,6,9] [] [] t112799 = true := by
  dsimp only [t112799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151286_ok,t151287_ok,t151288_ok]
  decide +kernel
def t112798 : CertTree := (.branch false t151283 [(2,t151284),(5,t151285)])
theorem t112798_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,9,4,6,8] [] [] t112798 = true := by
  dsimp only [t112798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151283_ok,t151284_ok,t151285_ok]
  decide +kernel
def t112797 : CertTree := (.branch false t151280 [(2,t151281),(6,t151282)])
theorem t112797_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,0,4,6,9] [] [] t112797 = true := by
  dsimp only [t112797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151280_ok,t151281_ok,t151282_ok]
  decide +kernel
def t112796 : CertTree := (.branch false t151277 [(2,t151278),(5,t151279)])
theorem t112796_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,6,4,8,7] [] [] t112796 = true := by
  dsimp only [t112796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151277_ok,t151278_ok,t151279_ok]
  decide +kernel
def t112795 : CertTree := (.advance 7 9 t151276)
theorem t112795_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,6,4,7,8] [] [] t112795 = true := by
  dsimp only [t112795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151276_ok]
  decide +kernel
def t112794 : CertTree := (.conflictDup 3 5 6 8)
theorem t112794_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,10,4,8,7] [] [] t112794 = true := by
  decide +kernel
def t112793 : CertTree := (.conflictDup 2 4 7 10)
theorem t112793_ok : checkTreeNode 11 72 11 [1,2,10,9,5,6,0,4,8,7] [] [] t112793 = true := by
  decide +kernel
def t112792 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112792_ok : checkTreeNode 11 72 11 [1,2,0,9,5,6,0,4,8,7] [10] [] t112792 = true := by
  decide +kernel
def t112791 : CertTree := (.conflictDup 4 6 8 10)
theorem t112791_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,9,4,8,7] [] [] t112791 = true := by
  decide +kernel
def t112790 : CertTree := (.conflictDup 0 4 7 10)
theorem t112790_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,9,4,8,7] [] [] t112790 = true := by
  decide +kernel
def t112789 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112789_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,9,4,8,7] [10] [] t112789 = true := by
  decide +kernel
def t112788 : CertTree := (.conflictDup 5 7 7 10)
theorem t112788_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,10,4,8,7] [] [] t112788 = true := by
  decide +kernel
def t112787 : CertTree := (.conflictDup 0 4 7 10)
theorem t112787_ok : checkTreeNode 11 72 11 [1,2,10,6,5,9,0,4,8,7] [] [] t112787 = true := by
  decide +kernel
def t112786 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112786_ok : checkTreeNode 11 72 11 [1,2,0,6,5,9,0,4,8,7] [10] [] t112786 = true := by
  decide +kernel
def t112785 : CertTree := (.conflictDup 3 6 6 9)
theorem t112785_ok : checkTreeNode 11 72 11 [1,2,0,6,5,10,8,4,9,7] [] [] t112785 = true := by
  decide +kernel
def t112784 : CertTree := (.conflictDup 2 4 8 10)
theorem t112784_ok : checkTreeNode 11 72 11 [1,2,10,6,5,0,8,4,9,7] [] [] t112784 = true := by
  decide +kernel
def t112783 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112783_ok : checkTreeNode 11 72 11 [1,2,0,6,5,0,8,4,9,7] [10] [] t112783 = true := by
  decide +kernel
def t112782 : CertTree := (.branch false t151272 [(3,t151273),(5,t151274),(6,t151275)])
theorem t112782_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,0,4,10,7] [] [] t112782 = true := by
  dsimp only [t112782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151272_ok,t151273_ok,t151274_ok,t151275_ok]
  decide +kernel
def t112781 : CertTree := (.dual 9 [(1,p 0x54a4a04a4e44731468a41852082902),(3,p 0x94a4318c)] [])
theorem t112781_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,10,4,0,7] [] [] t112781 = true := by
  decide +kernel
def t112780 : CertTree := (.dual 9 [(1,p 0x54a4a0990730739468a41852082902),(3,p 0x94a439ce)] [])
theorem t112780_ok : checkTreeNode 11 72 11 [1,2,6,0,5,10,0,4,0,7] [] [] t112780 = true := by
  decide +kernel
def t112779 : CertTree := (.dual 10002 [(556,p 0x1529282a88e62863103186),(555,p 0xa9494154473143188),(556,p 0xa9494113c73143188)] [])
theorem t112779_ok : checkTreeNode 11 72 11 [1,2,6,10,5,0,0,4,0,7] [] [] t112779 = true := by
  decide +kernel
def t112778 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t112778_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,0,4,0,7] [10] [] t112778 = true := by
  decide +kernel
def t112730 : CertTree := (.advance 8 10 t151249)
theorem t112730_ok : checkTreeNode 11 72 11 [1,2,0,10,7,9,4,8,6,5] [] [] t112730 = true := by
  dsimp only [t112730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151249_ok]
  decide +kernel
def t112729 : CertTree := (.conflictDup 1 3 6 8)
theorem t112729_ok : checkTreeNode 11 72 11 [1,2,10,0,7,9,4,8,6,5] [] [] t112729 = true := by
  decide +kernel
def t112728 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t112728_ok : checkTreeNode 11 72 11 [1,2,0,0,7,9,4,8,6,5] [10] [] t112728 = true := by
  decide +kernel
def t112727 : CertTree := (.conflictDup 5 7 7 9)
theorem t112727_ok : checkTreeNode 11 72 11 [1,2,0,9,7,10,4,8,6,5] [] [] t112727 = true := by
  decide +kernel
def t112726 : CertTree := (.conflictDup 2 4 7 10)
theorem t112726_ok : checkTreeNode 11 72 11 [1,2,10,9,7,0,4,8,6,5] [] [] t112726 = true := by
  decide +kernel
def t112725 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112725_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,4,8,6,5] [10] [] t112725 = true := by
  decide +kernel
def t112724 : CertTree := (.conflictDup 3 5 7 9)
theorem t112724_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,4,10,6,5] [] [] t112724 = true := by
  decide +kernel
def t112723 : CertTree := (.conflictDup 1 3 5 7)
theorem t112723_ok : checkTreeNode 11 72 11 [1,2,10,9,7,8,4,0,6,5] [] [] t112723 = true := by
  decide +kernel
def t112722 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112722_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,4,0,6,5] [10] [] t112722 = true := by
  decide +kernel
def t112721 : CertTree := (.conflictDup 4 6 7 9)
theorem t112721_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,4,10,6,5] [] [] t112721 = true := by
  decide +kernel
def t112720 : CertTree := (.conflictDup 0 3 5 7)
theorem t112720_ok : checkTreeNode 11 72 11 [1,2,10,8,7,9,4,0,6,5] [] [] t112720 = true := by
  decide +kernel
def t112719 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112719_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,4,0,6,5] [10] [] t112719 = true := by
  decide +kernel
def t112718 : CertTree := (.conflictDup 4 6 7 10)
theorem t112718_ok : checkTreeNode 11 72 11 [1,2,0,7,10,9,4,8,6,5] [] [] t112718 = true := by
  decide +kernel
def t112717 : CertTree := (.conflictDup 1 4 7 10)
theorem t112717_ok : checkTreeNode 11 72 11 [1,2,10,7,0,9,4,8,6,5] [] [] t112717 = true := by
  decide +kernel
def t112716 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112716_ok : checkTreeNode 11 72 11 [1,2,0,7,0,9,4,8,6,5] [10] [] t112716 = true := by
  decide +kernel
def t112715 : CertTree := (.conflictDup 4 6 7 10)
theorem t112715_ok : checkTreeNode 11 72 11 [1,2,0,7,9,10,4,8,6,5] [] [] t112715 = true := by
  decide +kernel
def t112714 : CertTree := (.conflictDup 1 4 7 10)
theorem t112714_ok : checkTreeNode 11 72 11 [1,2,10,7,9,0,4,8,6,5] [] [] t112714 = true := by
  decide +kernel
def t112713 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t112713_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,4,8,6,5] [10] [] t112713 = true := by
  decide +kernel
def t112712 : CertTree := (.advance 8 10 t151248)
theorem t112712_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,4,9,6,5] [] [] t112712 = true := by
  dsimp only [t112712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151248_ok]
  decide +kernel
def t112711 : CertTree := (.conflictDup 0 4 7 10)
theorem t112711_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,4,9,6,5] [] [] t112711 = true := by
  decide +kernel
def t112710 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112710_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,4,9,6,5] [10] [] t112710 = true := by
  decide +kernel
def t112709 : CertTree := (.conflictDup 4 7 7 10)
theorem t112709_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,4,10,6,5] [] [] t112709 = true := by
  decide +kernel
def t112708 : CertTree := (.conflictDup 1 3 5 7)
theorem t112708_ok : checkTreeNode 11 72 11 [1,2,10,7,9,8,4,0,6,5] [] [] t112708 = true := by
  decide +kernel
def t112707 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112707_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,4,0,6,5] [10] [] t112707 = true := by
  decide +kernel
def t112706 : CertTree := (.conflictDup 4 7 7 10)
theorem t112706_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,4,10,6,5] [] [] t112706 = true := by
  decide +kernel
def t112705 : CertTree := (.conflictDup 0 3 5 7)
theorem t112705_ok : checkTreeNode 11 72 11 [1,2,10,7,8,9,4,0,6,5] [] [] t112705 = true := by
  decide +kernel
def t112704 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112704_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,4,0,6,5] [10] [] t112704 = true := by
  decide +kernel
def t73688 : CertTree := (.conflictDup 5 7 7 10)
theorem t73688_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,8,4,6,7] [] [] t73688 = true := by
  decide +kernel
def t73687 : CertTree := (.advance 7 9 t112801)
theorem t73687_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,8,4,6,7] [] [] t73687 = true := by
  dsimp only [t73687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112801_ok]
  decide +kernel
def t73686 : CertTree := (.conflictDup 0 3 6 8)
theorem t73686_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,8,4,6,7] [] [] t73686 = true := by
  decide +kernel
def t73685 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73685_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,8,4,6,7] [9] [] t73685 = true := by
  decide +kernel
def t73684 : CertTree := (.conflictDup 4 6 8 10)
theorem t73684_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,7,4,6,8] [] [] t73684 = true := by
  decide +kernel
def t73683 : CertTree := (.conflictDup 3 5 8 10)
theorem t73683_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,7,4,6,8] [] [] t73683 = true := by
  decide +kernel
def t73682 : CertTree := (.conflictDup 1 3 6 8)
theorem t73682_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,7,4,6,8] [] [] t73682 = true := by
  decide +kernel
def t73681 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73681_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,7,4,6,8] [9] [] t73681 = true := by
  decide +kernel
def t73680 : CertTree := (.advance 7 9 t112800)
theorem t73680_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,4,6,9] [] [] t73680 = true := by
  dsimp only [t73680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112800_ok]
  decide +kernel
def t73679 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t73679_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,7,4,6,0] [] [] t73679 = true := by
  decide +kernel
def t73678 : CertTree := (.conflictDup 2 4 6 9)
theorem t73678_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,7,4,6,0] [] [] t73678 = true := by
  decide +kernel
def t73677 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t73677_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,4,6,0] [9] [] t73677 = true := by
  decide +kernel
def t73676 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t73676_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,9,4,6,8] [] [] t73676 = true := by
  decide +kernel
def t73675 : CertTree := (.conflictDup 3 5 8 10)
theorem t73675_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,0,4,6,8] [] [] t73675 = true := by
  decide +kernel
def t73674 : CertTree := (.conflictDup 0 3 4 6)
theorem t73674_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,0,4,6,8] [] [] t73674 = true := by
  decide +kernel
def t73673 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73673_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,0,4,6,8] [9] [] t73673 = true := by
  decide +kernel
def t73672 : CertTree := (.advance 7 9 t112799)
theorem t73672_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,4,6,9] [] [] t73672 = true := by
  dsimp only [t73672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112799_ok]
  decide +kernel
def t73671 : CertTree := (.conflictDup 3 5 6 8)
theorem t73671_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,9,4,6,0] [] [] t73671 = true := by
  decide +kernel
def t73670 : CertTree := (.conflictDup 0 3 4 6)
theorem t73670_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,0,4,6,0] [] [] t73670 = true := by
  decide +kernel
def t73669 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73669_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,4,6,0] [9] [] t73669 = true := by
  decide +kernel
def t73668 : CertTree := (.advance 7 9 t112798)
theorem t73668_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,9,4,6,8] [] [] t73668 = true := by
  dsimp only [t73668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112798_ok]
  decide +kernel
def t73667 : CertTree := (.conflictDup 4 6 8 10)
theorem t73667_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,0,4,6,8] [] [] t73667 = true := by
  decide +kernel
def t73666 : CertTree := (.conflictDup 1 4 7 10)
theorem t73666_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,0,4,6,8] [] [] t73666 = true := by
  decide +kernel
def t73665 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73665_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,0,4,6,8] [9] [] t73665 = true := by
  decide +kernel
def t73664 : CertTree := (.advance 7 9 t112797)
theorem t73664_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,4,6,9] [] [] t73664 = true := by
  dsimp only [t73664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112797_ok]
  decide +kernel
def t73663 : CertTree := (.conflictDup 4 6 6 8)
theorem t73663_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,9,4,6,0] [] [] t73663 = true := by
  decide +kernel
def t73662 : CertTree := (.conflictDup 0 3 3 5)
theorem t73662_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,0,4,6,0] [] [] t73662 = true := by
  decide +kernel
def t73661 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t73661_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,4,6,0] [9] [] t73661 = true := by
  decide +kernel
def t73660 : CertTree := (.conflictDup 5 7 8 10)
theorem t73660_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,6,4,8,7] [] [] t73660 = true := by
  decide +kernel
def t73659 : CertTree := (.advance 6 8 t112796)
theorem t73659_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,6,4,8,7] [] [] t73659 = true := by
  dsimp only [t73659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112796_ok]
  decide +kernel
def t73658 : CertTree := (.conflictDup 0 3 7 9)
theorem t73658_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,6,4,8,7] [] [] t73658 = true := by
  decide +kernel
def t73657 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73657_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,6,4,8,7] [9] [] t73657 = true := by
  decide +kernel
def t73656 : CertTree := (.conflictDup 4 6 7 9)
theorem t73656_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,6,4,9,7] [] [] t73656 = true := by
  decide +kernel
def t73655 : CertTree := (.conflictDup 3 5 5 7)
theorem t73655_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,6,4,0,7] [] [] t73655 = true := by
  decide +kernel
def t73654 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t73654_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,6,4,0,7] [] [] t73654 = true := by
  decide +kernel
def t73653 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73653_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,6,4,0,7] [9] [] t73653 = true := by
  decide +kernel
def t73652 : CertTree := (.conflictDup 3 5 7 9)
theorem t73652_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,6,4,9,7] [] [] t73652 = true := by
  decide +kernel
def t73651 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73651_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,6,4,0,7] [] [] t73651 = true := by
  decide +kernel
def t73650 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t73650_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,6,4,0,7] [] [] t73650 = true := by
  decide +kernel
def t73649 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73649_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,6,4,0,7] [9] [] t73649 = true := by
  decide +kernel
def t73648 : CertTree := (.conflictDup 5 7 8 10)
theorem t73648_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,6,4,7,8] [] [] t73648 = true := by
  decide +kernel
def t73647 : CertTree := (.advance 6 8 t112795)
theorem t73647_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,6,4,7,8] [] [] t73647 = true := by
  dsimp only [t73647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112795_ok]
  decide +kernel
def t73646 : CertTree := (.conflictDup 1 3 7 9)
theorem t73646_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,6,4,7,8] [] [] t73646 = true := by
  decide +kernel
def t73645 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73645_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,6,4,7,8] [9] [] t73645 = true := by
  decide +kernel
def t73644 : CertTree := (.conflictDup 5 7 8 10)
theorem t73644_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,9,4,8,7] [] [] t73644 = true := by
  decide +kernel
def t73643 : CertTree := (.branch false t112792 [(2,t112793),(6,t112794)])
theorem t73643_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,0,4,8,7] [] [] t73643 = true := by
  dsimp only [t73643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112792_ok,t112793_ok,t112794_ok]
  decide +kernel
def t73642 : CertTree := (.conflictDup 0 3 7 9)
theorem t73642_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,0,4,8,7] [] [] t73642 = true := by
  decide +kernel
def t73641 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73641_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,0,4,8,7] [9] [] t73641 = true := by
  decide +kernel
def t73640 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t73640_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,8,4,9,7] [] [] t73640 = true := by
  decide +kernel
def t73639 : CertTree := (.conflictDup 3 5 5 7)
theorem t73639_ok : checkTreeNode 11 72 10 [1,2,0,9,5,6,8,4,0,7] [] [] t73639 = true := by
  decide +kernel
def t73638 : CertTree := (.conflictDup 0 3 6 8)
theorem t73638_ok : checkTreeNode 11 72 10 [1,2,9,0,5,6,8,4,0,7] [] [] t73638 = true := by
  decide +kernel
def t73637 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t73637_ok : checkTreeNode 11 72 10 [1,2,0,0,5,6,8,4,0,7] [9] [] t73637 = true := by
  decide +kernel
def t73636 : CertTree := (.conflictDup 3 5 7 9)
theorem t73636_ok : checkTreeNode 11 72 10 [1,2,0,8,5,6,0,4,9,7] [] [] t73636 = true := by
  decide +kernel
def t73635 : CertTree := (.conflictDup 3 5 6 8)
theorem t73635_ok : checkTreeNode 11 72 10 [1,2,0,8,5,6,9,4,0,7] [] [] t73635 = true := by
  decide +kernel
def t73634 : CertTree := (.conflictDup 1 3 4 6)
theorem t73634_ok : checkTreeNode 11 72 10 [1,2,9,8,5,6,0,4,0,7] [] [] t73634 = true := by
  decide +kernel
def t73633 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73633_ok : checkTreeNode 11 72 10 [1,2,0,8,5,6,0,4,0,7] [9] [] t73633 = true := by
  decide +kernel
def t73632 : CertTree := (.branch false t112789 [(2,t112790),(5,t112791)])
theorem t73632_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,9,4,8,7] [] [] t73632 = true := by
  dsimp only [t73632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112789_ok,t112790_ok,t112791_ok]
  decide +kernel
def t73631 : CertTree := (.branch false t112786 [(2,t112787),(6,t112788)])
theorem t73631_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,0,4,8,7] [] [] t73631 = true := by
  dsimp only [t73631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112786_ok,t112787_ok,t112788_ok]
  decide +kernel
def t73630 : CertTree := (.conflictDup 2 4 8 10)
theorem t73630_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,0,4,8,7] [] [] t73630 = true := by
  decide +kernel
def t73629 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73629_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,0,4,8,7] [9] [] t73629 = true := by
  decide +kernel
def t73628 : CertTree := (.branch false t112783 [(2,t112784),(5,t112785)])
theorem t73628_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,8,4,9,7] [] [] t73628 = true := by
  dsimp only [t73628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112783_ok,t112784_ok,t112785_ok]
  decide +kernel
def t73627 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t73627_ok : checkTreeNode 11 72 10 [1,2,0,6,5,9,8,4,0,7] [] [] t73627 = true := by
  decide +kernel
def t73626 : CertTree := (.conflictDup 0 3 6 8)
theorem t73626_ok : checkTreeNode 11 72 10 [1,2,9,6,5,0,8,4,0,7] [] [] t73626 = true := by
  decide +kernel
def t73625 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t73625_ok : checkTreeNode 11 72 10 [1,2,0,6,5,0,8,4,0,7] [9] [] t73625 = true := by
  decide +kernel
def t73624 : CertTree := (.conflictDup 4 6 7 9)
theorem t73624_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,0,4,9,7] [] [] t73624 = true := by
  decide +kernel
def t73623 : CertTree := (.conflictDup 4 6 6 8)
theorem t73623_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,9,4,0,7] [] [] t73623 = true := by
  decide +kernel
def t73622 : CertTree := (.conflictDup 1 3 3 5)
theorem t73622_ok : checkTreeNode 11 72 10 [1,2,9,6,5,8,0,4,0,7] [] [] t73622 = true := by
  decide +kernel
def t73621 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t73621_ok : checkTreeNode 11 72 10 [1,2,0,6,5,8,0,4,0,7] [9] [] t73621 = true := by
  decide +kernel
def t73620 : CertTree := (.branch false t112778 [(3,t112779),(5,t112780),(6,t112781),(8,t112782)])
theorem t73620_ok : checkTreeNode 11 72 10 [1,2,6,0,5,0,0,4,0,7] [] [] t73620 = true := by
  dsimp only [t73620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112778_ok,t112779_ok,t112780_ok,t112781_ok,t112782_ok]
  decide +kernel
def t73495 : CertTree := (.branch false t112728 [(2,t112729),(3,t112730)])
theorem t73495_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,4,8,6,5] [] [] t73495 = true := by
  dsimp only [t73495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112728_ok,t112729_ok,t112730_ok]
  decide +kernel
def t73494 : CertTree := (.branch false t112725 [(2,t112726),(5,t112727)])
theorem t73494_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,4,8,6,5] [] [] t73494 = true := by
  dsimp only [t73494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112725_ok,t112726_ok,t112727_ok]
  decide +kernel
def t73493 : CertTree := (.conflictDup 1 3 8 10)
theorem t73493_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,4,8,6,5] [] [] t73493 = true := by
  decide +kernel
def t73492 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t73492_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,4,8,6,5] [9] [] t73492 = true := by
  decide +kernel
def t73491 : CertTree := (.conflictDup 4 6 7 9)
theorem t73491_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,9,6,5] [] [] t73491 = true := by
  decide +kernel
def t73490 : CertTree := (.branch false t112722 [(2,t112723),(7,t112724)])
theorem t73490_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,4,0,6,5] [] [] t73490 = true := by
  dsimp only [t73490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112722_ok,t112723_ok,t112724_ok]
  decide +kernel
def t73489 : CertTree := (.conflictDup 1 3 8 10)
theorem t73489_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,4,0,6,5] [] [] t73489 = true := by
  decide +kernel
def t73488 : CertTree := (.dual 10000 [(833,p 0x2a520e210610828f2c518828c2),(834,p 0xa90838b1c318818c2)] [])
theorem t73488_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,4,0,6,5] [9] [] t73488 = true := by
  decide +kernel
def t73487 : CertTree := (.conflictDup 3 5 7 9)
theorem t73487_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,9,6,5] [] [] t73487 = true := by
  decide +kernel
def t73486 : CertTree := (.branch false t112719 [(2,t112720),(7,t112721)])
theorem t73486_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,4,0,6,5] [] [] t73486 = true := by
  dsimp only [t73486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112719_ok,t112720_ok,t112721_ok]
  decide +kernel
def t73485 : CertTree := (.conflictDup 1 3 8 10)
theorem t73485_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,4,0,6,5] [] [] t73485 = true := by
  decide +kernel
def t73484 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t73484_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,4,0,6,5] [9] [] t73484 = true := by
  decide +kernel
def t73483 : CertTree := (.branch false t112716 [(2,t112717),(4,t112718)])
theorem t73483_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,4,8,6,5] [] [] t73483 = true := by
  dsimp only [t73483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112716_ok,t112717_ok,t112718_ok]
  decide +kernel
def t73482 : CertTree := (.branch false t112713 [(2,t112714),(5,t112715)])
theorem t73482_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,4,8,6,5] [] [] t73482 = true := by
  dsimp only [t73482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112713_ok,t112714_ok,t112715_ok]
  decide +kernel
def t73481 : CertTree := (.conflictDup 1 3 8 10)
theorem t73481_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,4,8,6,5] [] [] t73481 = true := by
  decide +kernel
def t73480 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73480_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,4,8,6,5] [9] [] t73480 = true := by
  decide +kernel
def t73479 : CertTree := (.branch false t112710 [(2,t112711),(4,t112712)])
theorem t73479_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,9,6,5] [] [] t73479 = true := by
  dsimp only [t73479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112710_ok,t112711_ok,t112712_ok]
  decide +kernel
def t73478 : CertTree := (.branch false t112707 [(2,t112708),(7,t112709)])
theorem t73478_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,4,0,6,5] [] [] t73478 = true := by
  dsimp only [t73478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112707_ok,t112708_ok,t112709_ok]
  decide +kernel
def t73477 : CertTree := (.conflictDup 1 3 8 10)
theorem t73477_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,4,0,6,5] [] [] t73477 = true := by
  decide +kernel
def t73476 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t73476_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,4,0,6,5] [9] [] t73476 = true := by
  decide +kernel
def t73475 : CertTree := (.conflictDup 3 5 7 9)
theorem t73475_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,9,6,5] [] [] t73475 = true := by
  decide +kernel
def t73474 : CertTree := (.branch false t112704 [(2,t112705),(7,t112706)])
theorem t73474_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,4,0,6,5] [] [] t73474 = true := by
  dsimp only [t73474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112704_ok,t112705_ok,t112706_ok]
  decide +kernel
def t73473 : CertTree := (.conflictDup 1 3 8 10)
theorem t73473_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,4,0,6,5] [] [] t73473 = true := by
  decide +kernel
def t73472 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t73472_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,4,0,6,5] [9] [] t73472 = true := by
  decide +kernel
def t41180 : CertTree := (.branch false t73685 [(2,t73686),(3,t73687),(5,t73688)])
theorem t41180_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,8,4,6,7] [] [] t41180 = true := by
  dsimp only [t41180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73685_ok,t73686_ok,t73687_ok,t73688_ok]
  decide +kernel
def t41179 : CertTree := (.conflictDup 4 6 8 10)
theorem t41179_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,0,4,6,7] [] [] t41179 = true := by
  decide +kernel
def t41178 : CertTree := (.conflictDup 3 5 8 10)
theorem t41178_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,0,4,6,7] [] [] t41178 = true := by
  decide +kernel
def t41177 : CertTree := (.conflictDup 1 3 7 9)
theorem t41177_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,0,4,6,7] [] [] t41177 = true := by
  decide +kernel
def t41176 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41176_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,0,4,6,7] [8] [] t41176 = true := by
  decide +kernel
def t41175 : CertTree := (.branch false t73681 [(2,t73682),(3,t73683),(5,t73684)])
theorem t41175_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,4,6,8] [] [] t41175 = true := by
  dsimp only [t41175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73681_ok,t73682_ok,t73683_ok,t73684_ok]
  decide +kernel
def t41174 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41174_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,7,4,6,0] [] [] t41174 = true := by
  decide +kernel
def t41173 : CertTree := (.branch false t73677 [(2,t73678),(5,t73679),(9,t73680)])
theorem t41173_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,7,4,6,0] [] [] t41173 = true := by
  dsimp only [t41173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73677_ok,t73678_ok,t73679_ok,t73680_ok]
  decide +kernel
def t41172 : CertTree := (.conflictDup 1 3 7 9)
theorem t41172_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,7,4,6,0] [] [] t41172 = true := by
  decide +kernel
def t41171 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41171_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,4,6,0] [8] [] t41171 = true := by
  decide +kernel
def t41170 : CertTree := (.branch false t73673 [(2,t73674),(3,t73675),(6,t73676)])
theorem t41170_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,4,6,8] [] [] t41170 = true := by
  dsimp only [t41170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73673_ok,t73674_ok,t73675_ok,t73676_ok]
  decide +kernel
def t41169 : CertTree := (.conflictDup 4 6 6 8)
theorem t41169_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,8,4,6,0] [] [] t41169 = true := by
  decide +kernel
def t41168 : CertTree := (.branch false t73669 [(2,t73670),(6,t73671),(9,t73672)])
theorem t41168_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,0,4,6,0] [] [] t41168 = true := by
  dsimp only [t41168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73669_ok,t73670_ok,t73671_ok,t73672_ok]
  decide +kernel
def t41167 : CertTree := (.conflictDup 1 3 7 9)
theorem t41167_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,0,4,6,0] [] [] t41167 = true := by
  decide +kernel
def t41166 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t41166_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,4,6,0] [8] [] t41166 = true := by
  decide +kernel
def t41165 : CertTree := (.branch false t73665 [(2,t73666),(5,t73667),(6,t73668)])
theorem t41165_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,4,6,8] [] [] t41165 = true := by
  dsimp only [t41165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73665_ok,t73666_ok,t73667_ok,t73668_ok]
  decide +kernel
def t41164 : CertTree := (.conflictDup 3 5 6 8)
theorem t41164_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,8,4,6,0] [] [] t41164 = true := by
  decide +kernel
def t41163 : CertTree := (.branch false t73661 [(2,t73662),(6,t73663),(9,t73664)])
theorem t41163_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,0,4,6,0] [] [] t41163 = true := by
  dsimp only [t41163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73661_ok,t73662_ok,t73663_ok,t73664_ok]
  decide +kernel
def t41162 : CertTree := (.conflictDup 1 3 7 9)
theorem t41162_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,0,4,6,0] [] [] t41162 = true := by
  decide +kernel
def t41161 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41161_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,4,6,0] [8] [] t41161 = true := by
  decide +kernel
def t41160 : CertTree := (.branch false t73657 [(2,t73658),(3,t73659),(5,t73660)])
theorem t41160_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,4,8,7] [] [] t41160 = true := by
  dsimp only [t41160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73657_ok,t73658_ok,t73659_ok,t73660_ok]
  decide +kernel
def t41159 : CertTree := (.branch false t73653 [(2,t73654),(3,t73655),(8,t73656)])
theorem t41159_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,6,4,0,7] [] [] t41159 = true := by
  dsimp only [t41159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73653_ok,t73654_ok,t73655_ok,t73656_ok]
  decide +kernel
def t41158 : CertTree := (.branch false t73649 [(2,t73650),(5,t73651),(8,t73652)])
theorem t41158_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,6,4,0,7] [] [] t41158 = true := by
  dsimp only [t41158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73649_ok,t73650_ok,t73651_ok,t73652_ok]
  decide +kernel
def t41157 : CertTree := (.conflictDup 1 3 6 8)
theorem t41157_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,6,4,0,7] [] [] t41157 = true := by
  decide +kernel
def t41156 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t41156_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,4,0,7] [8] [] t41156 = true := by
  decide +kernel
def t41155 : CertTree := (.branch false t73645 [(2,t73646),(3,t73647),(5,t73648)])
theorem t41155_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,4,7,8] [] [] t41155 = true := by
  dsimp only [t41155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73645_ok,t73646_ok,t73647_ok,t73648_ok]
  decide +kernel
def t41154 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41154_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,6,4,7,0] [] [] t41154 = true := by
  decide +kernel
def t41153 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t41153_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,6,4,7,0] [] [] t41153 = true := by
  decide +kernel
def t41152 : CertTree := (.conflictDup 0 3 7 9)
theorem t41152_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,6,4,7,0] [] [] t41152 = true := by
  decide +kernel
def t41151 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41151_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,6,4,7,0] [8] [] t41151 = true := by
  decide +kernel
def t41150 : CertTree := (.branch false t73641 [(2,t73642),(3,t73643),(6,t73644)])
theorem t41150_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,0,4,8,7] [] [] t41150 = true := by
  dsimp only [t41150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73641_ok,t73642_ok,t73643_ok,t73644_ok]
  decide +kernel
def t41149 : CertTree := (.branch false t73637 [(2,t73638),(3,t73639),(8,t73640)])
theorem t41149_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,8,4,0,7] [] [] t41149 = true := by
  dsimp only [t41149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73637_ok,t73638_ok,t73639_ok,t73640_ok]
  decide +kernel
def t41148 : CertTree := (.branch false t73633 [(2,t73634),(6,t73635),(8,t73636)])
theorem t41148_ok : checkTreeNode 11 72 9 [1,2,0,8,5,6,0,4,0,7] [] [] t41148 = true := by
  dsimp only [t41148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73633_ok,t73634_ok,t73635_ok,t73636_ok]
  decide +kernel
def t41147 : CertTree := (.conflictDup 0 3 4 6)
theorem t41147_ok : checkTreeNode 11 72 9 [1,2,8,0,5,6,0,4,0,7] [] [] t41147 = true := by
  decide +kernel
def t41146 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t41146_ok : checkTreeNode 11 72 9 [1,2,0,0,5,6,0,4,0,7] [8] [] t41146 = true := by
  decide +kernel
def t41145 : CertTree := (.branch false t73629 [(2,t73630),(5,t73631),(6,t73632)])
theorem t41145_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,0,4,8,7] [] [] t41145 = true := by
  dsimp only [t41145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73629_ok,t73630_ok,t73631_ok,t73632_ok]
  decide +kernel
def t41144 : CertTree := (.branch false t73625 [(2,t73626),(5,t73627),(8,t73628)])
theorem t41144_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,8,4,0,7] [] [] t41144 = true := by
  dsimp only [t41144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73625_ok,t73626_ok,t73627_ok,t73628_ok]
  decide +kernel
def t41143 : CertTree := (.branch false t73621 [(2,t73622),(6,t73623),(8,t73624)])
theorem t41143_ok : checkTreeNode 11 72 9 [1,2,0,6,5,8,0,4,0,7] [] [] t41143 = true := by
  dsimp only [t41143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73621_ok,t73622_ok,t73623_ok,t73624_ok]
  decide +kernel
def t41142 : CertTree := (.conflictDup 0 3 3 5)
theorem t41142_ok : checkTreeNode 11 72 9 [1,2,8,6,5,0,0,4,0,7] [] [] t41142 = true := by
  decide +kernel
def t41141 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t41141_ok : checkTreeNode 11 72 9 [1,2,0,6,5,0,0,4,0,7] [8] [] t41141 = true := by
  decide +kernel
def t41140 : CertTree := (.advance 0 3 t73620)
theorem t41140_ok : checkTreeNode 11 72 9 [1,2,6,0,5,0,0,4,0,7] [] [] t41140 = true := by
  dsimp only [t41140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73620_ok]
  decide +kernel
def t41064 : CertTree := (.branch false t73492 [(2,t73493),(3,t73494),(5,t73495)])
theorem t41064_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,8,6,5] [] [] t41064 = true := by
  dsimp only [t41064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73492_ok,t73493_ok,t73494_ok,t73495_ok]
  decide +kernel
def t41063 : CertTree := (.branch false t73488 [(2,t73489),(3,t73490),(7,t73491)])
theorem t41063_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,4,0,6,5] [] [] t41063 = true := by
  dsimp only [t41063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73488_ok,t73489_ok,t73490_ok,t73491_ok]
  decide +kernel
def t41062 : CertTree := (.branch false t73484 [(2,t73485),(5,t73486),(7,t73487)])
theorem t41062_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,4,0,6,5] [] [] t41062 = true := by
  dsimp only [t41062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73484_ok,t73485_ok,t73486_ok,t73487_ok]
  decide +kernel
def t41061 : CertTree := (.conflictDup 0 3 8 10)
theorem t41061_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,4,0,6,5] [] [] t41061 = true := by
  decide +kernel
def t41060 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] [])
theorem t41060_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,4,0,6,5] [8] [] t41060 = true := by
  decide +kernel
def t41059 : CertTree := (.branch false t73480 [(2,t73481),(4,t73482),(5,t73483)])
theorem t41059_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,8,6,5] [] [] t41059 = true := by
  dsimp only [t41059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73480_ok,t73481_ok,t73482_ok,t73483_ok]
  decide +kernel
def t41058 : CertTree := (.branch false t73476 [(2,t73477),(4,t73478),(7,t73479)])
theorem t41058_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,4,0,6,5] [] [] t41058 = true := by
  dsimp only [t41058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73476_ok,t73477_ok,t73478_ok,t73479_ok]
  decide +kernel
def t41057 : CertTree := (.branch false t73472 [(2,t73473),(5,t73474),(7,t73475)])
theorem t41057_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,4,0,6,5] [] [] t41057 = true := by
  dsimp only [t41057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73472_ok,t73473_ok,t73474_ok,t73475_ok]
  decide +kernel
def t41056 : CertTree := (.conflictDup 0 3 8 10)
theorem t41056_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,4,0,6,5] [] [] t41056 = true := by
  decide +kernel
def t41055 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t41055_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,4,0,6,5] [8] [] t41055 = true := by
  decide +kernel
def t19751 : CertTree := (.branch false t41176 [(2,t41177),(3,t41178),(5,t41179),(6,t41180)])
theorem t19751_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,4,6,7] [] [] t19751 = true := by
  dsimp only [t19751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41176_ok,t41177_ok,t41178_ok,t41179_ok,t41180_ok]
  decide +kernel
def t19750 : CertTree := (.branch false t41171 [(2,t41172),(3,t41173),(5,t41174),(9,t41175)])
theorem t19750_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,7,4,6,0] [] [] t19750 = true := by
  dsimp only [t19750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41171_ok,t41172_ok,t41173_ok,t41174_ok,t41175_ok]
  decide +kernel
def t19749 : CertTree := (.branch false t41166 [(2,t41167),(3,t41168),(6,t41169),(9,t41170)])
theorem t19749_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,0,4,6,0] [] [] t19749 = true := by
  dsimp only [t19749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41166_ok,t41167_ok,t41168_ok,t41169_ok,t41170_ok]
  decide +kernel
def t19748 : CertTree := (.branch false t41161 [(2,t41162),(5,t41163),(6,t41164),(9,t41165)])
theorem t19748_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,0,4,6,0] [] [] t19748 = true := by
  dsimp only [t19748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41161_ok,t41162_ok,t41163_ok,t41164_ok,t41165_ok]
  decide +kernel
def t19747 : CertTree := (.conflictDup 0 3 7 9)
theorem t19747_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,0,4,6,0] [] [] t19747 = true := by
  decide +kernel
def t19746 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t19746_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,4,6,0] [7] [] t19746 = true := by
  decide +kernel
def t19745 : CertTree := (.branch false t41156 [(2,t41157),(3,t41158),(5,t41159),(8,t41160)])
theorem t19745_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,4,0,7] [] [] t19745 = true := by
  dsimp only [t19745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41156_ok,t41157_ok,t41158_ok,t41159_ok,t41160_ok]
  decide +kernel
def t19744 : CertTree := (.branch false t41151 [(2,t41152),(3,t41153),(5,t41154),(9,t41155)])
theorem t19744_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,4,7,0] [] [] t19744 = true := by
  dsimp only [t19744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41151_ok,t41152_ok,t41153_ok,t41154_ok,t41155_ok]
  decide +kernel
def t19743 : CertTree := (.dual 10002 [(244,p 0x1554a4a0524e292612929134518828c2),(244,p 0xaaa5250292714930f34518828c2),(244,p 0xaaa5250292714930f2c518828c2),(975,p 0x2aa94940b1c318818c2)] [])
theorem t19743_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,6,4,0,0] [] [] t19743 = true := by
  decide +kernel
def t19742 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19742_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,6,4,0,0] [] [] t19742 = true := by
  decide +kernel
def t19741 : CertTree := (.conflictDup 0 3 6 8)
theorem t19741_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,6,4,0,0] [] [] t19741 = true := by
  decide +kernel
def t19740 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19740_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,6,4,0,0] [7] [] t19740 = true := by
  decide +kernel
def t19739 : CertTree := (.branch false t41146 [(2,t41147),(3,t41148),(6,t41149),(8,t41150)])
theorem t19739_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,4,0,7] [] [] t19739 = true := by
  dsimp only [t19739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41146_ok,t41147_ok,t41148_ok,t41149_ok,t41150_ok]
  decide +kernel
def t19738 : CertTree := (.conflictDup 4 6 7 9)
theorem t19738_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,4,7,0] [] [] t19738 = true := by
  decide +kernel
def t19737 : CertTree := (.conflictDup 4 6 6 8)
theorem t19737_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,7,4,0,0] [] [] t19737 = true := by
  decide +kernel
def t19736 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19736_ok : checkTreeNode 11 72 8 [1,2,0,7,5,6,0,4,0,0] [] [] t19736 = true := by
  decide +kernel
def t19735 : CertTree := (.dual 10000 [(1111,p 0x1554a4a0990730839468a41852082902),(741,p 0x1525292239cc),(3704,p 0x2a4a52)] [])
theorem t19735_ok : checkTreeNode 11 72 8 [1,2,7,0,5,6,0,4,0,0] [] [] t19735 = true := by
  decide +kernel
def t19734 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t19734_ok : checkTreeNode 11 72 8 [1,2,0,0,5,6,0,4,0,0] [7] [] t19734 = true := by
  decide +kernel
def t19733 : CertTree := (.branch false t41141 [(2,t41142),(5,t41143),(6,t41144),(8,t41145)])
theorem t19733_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,4,0,7] [] [] t19733 = true := by
  dsimp only [t19733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41141_ok,t41142_ok,t41143_ok,t41144_ok,t41145_ok]
  decide +kernel
def t19732 : CertTree := (.conflictDup 3 5 7 9)
theorem t19732_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,4,7,0] [] [] t19732 = true := by
  decide +kernel
def t19731 : CertTree := (.conflictDup 3 5 6 8)
theorem t19731_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,7,4,0,0] [] [] t19731 = true := by
  decide +kernel
def t19730 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19730_ok : checkTreeNode 11 72 8 [1,2,0,6,5,7,0,4,0,0] [] [] t19730 = true := by
  decide +kernel
def t19729 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19729_ok : checkTreeNode 11 72 8 [1,2,7,6,5,0,0,4,0,0] [] [] t19729 = true := by
  decide +kernel
def t19728 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19728_ok : checkTreeNode 11 72 8 [1,2,0,6,5,0,0,4,0,0] [7] [] t19728 = true := by
  decide +kernel
def t19727 : CertTree := (.advance 1 3 t41140)
theorem t19727_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,0,4,0,7] [] [] t19727 = true := by
  dsimp only [t19727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41140_ok]
  decide +kernel
def t19726 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t19726_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,0,4,7,0] [] [] t19726 = true := by
  decide +kernel
def t19725 : CertTree := (.dual 11 [(1,p 0x1554a4a0524e44831468a41852082902),(1,p 0xaaa4a503c73142908),(2,p 0x2a4a52)] [])
theorem t19725_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,7,4,0,0] [] [] t19725 = true := by
  decide +kernel
def t19724 : CertTree := (.dual 10005 [(556,p 0x1554a4a0a92730939478c41862083102),(2777,p 0x2a992940739c2108),(5000,p 0x5294)] [])
theorem t19724_ok : checkTreeNode 11 72 8 [1,2,6,0,5,7,0,4,0,0] [] [] t19724 = true := by
  decide +kernel
def t19723 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t19723_ok : checkTreeNode 11 72 8 [1,2,6,7,5,0,0,4,0,0] [] [] t19723 = true := by
  decide +kernel
def t19722 : CertTree := (.dual 30 [(1,p 0x2aa94941554831478c41852082902),(2,p 0x2aa94941544731468a41842082102),(2,p 0x2aa94940f3c63142908),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t19722_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,0,4,0,0] [7] [] t19722 = true := by
  decide +kernel
def t19691 : CertTree := (.conflictDup 6 8 8 10)
theorem t19691_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,7,6,5] [] [] t19691 = true := by
  decide +kernel
def t19690 : CertTree := (.conflictDup 5 7 8 10)
theorem t19690_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,4,0,6,5] [] [] t19690 = true := by
  decide +kernel
def t19689 : CertTree := (.branch false t41060 [(2,t41061),(3,t41062),(5,t41063),(7,t41064)])
theorem t19689_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,4,0,6,5] [] [] t19689 = true := by
  dsimp only [t19689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41060_ok,t41061_ok,t41062_ok,t41063_ok,t41064_ok]
  decide +kernel
def t19688 : CertTree := (.branch false t41055 [(2,t41056),(4,t41057),(5,t41058),(7,t41059)])
theorem t19688_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,4,0,6,5] [] [] t19688 = true := by
  dsimp only [t19688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41055_ok,t41056_ok,t41057_ok,t41058_ok,t41059_ok]
  decide +kernel
def t19687 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t19687_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,4,0,6,5] [] [] t19687 = true := by
  decide +kernel
def t19686 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t19686_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,4,0,6,5] [7] [] t19686 = true := by
  decide +kernel
def t7099 : CertTree := (.branch false t19746 [(2,t19747),(3,t19748),(5,t19749),(6,t19750),(9,t19751)])
theorem t7099_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,4,6,0] [] [] t7099 = true := by
  dsimp only [t7099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19746_ok,t19747_ok,t19748_ok,t19749_ok,t19750_ok,t19751_ok]
  decide +kernel
def t7098 : CertTree := (.branch false t19740 [(2,t19741),(3,t19742),(5,t19743),(8,t19744),(9,t19745)])
theorem t7098_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,6,4,0,0] [] [] t7098 = true := by
  dsimp only [t7098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19740_ok,t19741_ok,t19742_ok,t19743_ok,t19744_ok,t19745_ok]
  decide +kernel
def t7097 : CertTree := (.branch false t19734 [(2,t19735),(3,t19736),(6,t19737),(8,t19738),(9,t19739)])
theorem t7097_ok : checkTreeNode 11 72 7 [1,2,0,0,5,6,0,4,0,0] [] [] t7097 = true := by
  dsimp only [t7097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19734_ok,t19735_ok,t19736_ok,t19737_ok,t19738_ok,t19739_ok]
  decide +kernel
def t7096 : CertTree := (.branch false t19728 [(2,t19729),(5,t19730),(6,t19731),(8,t19732),(9,t19733)])
theorem t7096_ok : checkTreeNode 11 72 7 [1,2,0,6,5,0,0,4,0,0] [] [] t7096 = true := by
  dsimp only [t7096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19728_ok,t19729_ok,t19730_ok,t19731_ok,t19732_ok,t19733_ok]
  decide +kernel
def t7095 : CertTree := (.branch false t19722 [(3,t19723),(5,t19724),(6,t19725),(8,t19726),(9,t19727)])
theorem t7095_ok : checkTreeNode 11 72 7 [1,2,6,0,5,0,0,4,0,0] [] [] t7095 = true := by
  dsimp only [t7095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19722_ok,t19723_ok,t19724_ok,t19725_ok,t19726_ok,t19727_ok]
  decide +kernel
def t7094 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t7094_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,4,0,0] [6] [] t7094 = true := by
  decide +kernel
def t7086 : CertTree := (.branch false t19686 [(2,t19687),(3,t19688),(4,t19689),(5,t19690),(7,t19691)])
theorem t7086_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,4,0,6,5] [] [] t7086 = true := by
  dsimp only [t7086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19686_ok,t19687_ok,t19688_ok,t19689_ok,t19690_ok,t19691_ok]
  decide +kernel
end Pure11L72
