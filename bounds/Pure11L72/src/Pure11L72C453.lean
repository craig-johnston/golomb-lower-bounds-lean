import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228809 : CertTree := (.conflictDup 2 5 7 10)
theorem t228809_ok : checkTreeNode 11 72 17 [1,5,14,8,4,9,2,16,7,3] [] [] t228809 = true := by
  decide +kernel
def t228808 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t228808_ok : checkTreeNode 11 72 17 [1,5,14,8,4,9,2,0,7,3] [16] [] t228808 = true := by
  decide +kernel
def t228807 : CertTree := (.conflictDup 2 5 7 10)
theorem t228807_ok : checkTreeNode 11 72 17 [1,11,14,4,6,7,2,16,5,3] [] [] t228807 = true := by
  decide +kernel
def t228806 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228806_ok : checkTreeNode 11 72 17 [1,11,14,4,6,7,2,0,5,3] [16] [] t228806 = true := by
  decide +kernel
def t226382 : CertTree := (.branch false t228808 [(7,t228809)])
theorem t226382_ok : checkTreeNode 11 72 16 [1,5,14,8,4,9,2,0,7,3] [] [] t226382 = true := by
  dsimp only [t226382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228808_ok,t228809_ok]
  decide +kernel
def t226381 : CertTree := (.conflictDup 2 4 7 10)
theorem t226381_ok : checkTreeNode 11 72 16 [1,5,14,12,4,7,2,8,15,3] [] [] t226381 = true := by
  decide +kernel
def t226380 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t226380_ok : checkTreeNode 11 72 16 [1,5,14,12,4,7,2,8,0,3] [15] [] t226380 = true := by
  decide +kernel
def t226379 : CertTree := (.branch false t228806 [(7,t228807)])
theorem t226379_ok : checkTreeNode 11 72 16 [1,11,14,4,6,7,2,0,5,3] [] [] t226379 = true := by
  dsimp only [t226379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228806_ok,t228807_ok]
  decide +kernel
def t221537 : CertTree := (.conflictDup 3 6 7 9)
theorem t221537_ok : checkTreeNode 11 72 15 [1,5,0,8,4,9,2,14,7,3] [] [] t221537 = true := by
  decide +kernel
def t221536 : CertTree := (.advance 4 7 t226382)
theorem t221536_ok : checkTreeNode 11 72 15 [1,5,14,8,4,9,2,0,7,3] [] [] t221536 = true := by
  dsimp only [t221536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226382_ok]
  decide +kernel
def t221535 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t221535_ok : checkTreeNode 11 72 15 [1,5,0,8,4,9,2,0,7,3] [14] [] t221535 = true := by
  decide +kernel
def t221534 : CertTree := (.conflictDup 5 8 8 10)
theorem t221534_ok : checkTreeNode 11 72 15 [1,5,0,12,4,7,2,8,14,3] [] [] t221534 = true := by
  decide +kernel
def t221533 : CertTree := (.branch false t226380 [(8,t226381)])
theorem t221533_ok : checkTreeNode 11 72 15 [1,5,14,12,4,7,2,8,0,3] [] [] t221533 = true := by
  dsimp only [t221533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226380_ok,t226381_ok]
  decide +kernel
def t221532 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t221532_ok : checkTreeNode 11 72 15 [1,5,0,12,4,7,2,8,0,3] [14] [] t221532 = true := by
  decide +kernel
def t221531 : CertTree := (.conflictDup 3 7 7 9)
theorem t221531_ok : checkTreeNode 11 72 15 [1,11,0,4,6,7,2,14,5,3] [] [] t221531 = true := by
  decide +kernel
def t221530 : CertTree := (.advance 4 7 t226379)
theorem t221530_ok : checkTreeNode 11 72 15 [1,11,14,4,6,7,2,0,5,3] [] [] t221530 = true := by
  dsimp only [t221530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226379_ok]
  decide +kernel
def t221529 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221529_ok : checkTreeNode 11 72 15 [1,11,0,4,6,7,2,0,5,3] [14] [] t221529 = true := by
  decide +kernel
def t210445 : CertTree := (.conflictDup 4 7 7 10)
theorem t210445_ok : checkTreeNode 11 72 14 [1,5,0,8,4,13,2,9,7,3] [] [] t210445 = true := by
  decide +kernel
def t210444 : CertTree := (.conflictDup 0 3 7 10)
theorem t210444_ok : checkTreeNode 11 72 14 [1,5,13,8,4,0,2,9,7,3] [] [] t210444 = true := by
  decide +kernel
def t210443 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t210443_ok : checkTreeNode 11 72 14 [1,5,0,8,4,0,2,9,7,3] [13] [] t210443 = true := by
  decide +kernel
def t210442 : CertTree := (.branch false t221535 [(2,t221536),(7,t221537)])
theorem t210442_ok : checkTreeNode 11 72 14 [1,5,0,8,4,9,2,0,7,3] [] [] t210442 = true := by
  dsimp only [t210442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221535_ok,t221536_ok,t221537_ok]
  decide +kernel
def t210441 : CertTree := (.conflictDup 3 6 7 10)
theorem t210441_ok : checkTreeNode 11 72 14 [1,5,0,11,4,8,2,7,13,3] [] [] t210441 = true := by
  decide +kernel
def t210440 : CertTree := (.dual 9 [(1,p 0x15292814938a4984a4a)] [])
theorem t210440_ok : checkTreeNode 11 72 14 [1,5,13,11,4,8,2,7,0,3] [] [] t210440 = true := by
  decide +kernel
def t210439 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t210439_ok : checkTreeNode 11 72 14 [1,5,0,11,4,8,2,7,0,3] [13] [] t210439 = true := by
  decide +kernel
def t210438 : CertTree := (.branch false t221532 [(2,t221533),(8,t221534)])
theorem t210438_ok : checkTreeNode 11 72 14 [1,5,0,12,4,7,2,8,0,3] [] [] t210438 = true := by
  dsimp only [t210438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221532_ok,t221533_ok,t221534_ok]
  decide +kernel
def t210437 : CertTree := (.conflictDup 4 6 7 9)
theorem t210437_ok : checkTreeNode 11 72 14 [1,5,0,7,4,13,2,8,9,3] [] [] t210437 = true := by
  decide +kernel
def t210436 : CertTree := (.conflictDup 2 4 7 10)
theorem t210436_ok : checkTreeNode 11 72 14 [1,5,13,7,4,0,2,8,9,3] [] [] t210436 = true := by
  decide +kernel
def t210435 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t210435_ok : checkTreeNode 11 72 14 [1,5,0,7,4,0,2,8,9,3] [13] [] t210435 = true := by
  decide +kernel
def t210434 : CertTree := (.branch false t221529 [(2,t221530),(7,t221531)])
theorem t210434_ok : checkTreeNode 11 72 14 [1,11,0,4,6,7,2,0,5,3] [] [] t210434 = true := by
  dsimp only [t210434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221529_ok,t221530_ok,t221531_ok]
  decide +kernel
def t210433 : CertTree := (.conflictDup 1 4 7 10)
theorem t210433_ok : checkTreeNode 11 72 14 [1,11,6,4,0,7,2,13,5,3] [] [] t210433 = true := by
  decide +kernel
def t210432 : CertTree := (.conflictDup 0 4 4 7)
theorem t210432_ok : checkTreeNode 11 72 14 [1,11,6,4,13,7,2,0,5,3] [] [] t210432 = true := by
  decide +kernel
def t210431 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210431_ok : checkTreeNode 11 72 14 [1,11,6,4,0,7,2,0,5,3] [13] [] t210431 = true := by
  decide +kernel
def t210430 : CertTree := (.conflictDup 3 5 7 10)
theorem t210430_ok : checkTreeNode 11 72 14 [1,6,0,4,13,10,2,9,5,3] [] [] t210430 = true := by
  decide +kernel
def t210429 : CertTree := (.conflictDup 2 4 7 10)
theorem t210429_ok : checkTreeNode 11 72 14 [1,6,13,4,0,10,2,9,5,3] [] [] t210429 = true := by
  decide +kernel
def t210428 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210428_ok : checkTreeNode 11 72 14 [1,6,0,4,0,10,2,9,5,3] [13] [] t210428 = true := by
  decide +kernel
def t210427 : CertTree := (.conflictDup 3 5 6 9)
theorem t210427_ok : checkTreeNode 11 72 14 [1,6,0,4,13,9,2,10,5,3] [] [] t210427 = true := by
  decide +kernel
def t210426 : CertTree := (.conflictDup 0 3 6 10)
theorem t210426_ok : checkTreeNode 11 72 14 [1,6,13,4,0,9,2,10,5,3] [] [] t210426 = true := by
  decide +kernel
def t210425 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210425_ok : checkTreeNode 11 72 14 [1,6,0,4,0,9,2,10,5,3] [13] [] t210425 = true := by
  decide +kernel
def t188776 : CertTree := (.branch false t210443 [(2,t210444),(5,t210445)])
theorem t188776_ok : checkTreeNode 11 72 13 [1,5,0,8,4,0,2,9,7,3] [] [] t188776 = true := by
  dsimp only [t188776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210443_ok,t210444_ok,t210445_ok]
  decide +kernel
def t188775 : CertTree := (.advance 4 6 t210442)
theorem t188775_ok : checkTreeNode 11 72 13 [1,5,0,8,4,9,2,0,7,3] [] [] t188775 = true := by
  dsimp only [t188775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210442_ok]
  decide +kernel
def t188774 : CertTree := (.conflictDup 4 6 7 9)
theorem t188774_ok : checkTreeNode 11 72 13 [1,5,8,0,4,12,2,9,7,3] [] [] t188774 = true := by
  decide +kernel
def t188773 : CertTree := (.conflictDup 3 5 7 9)
theorem t188773_ok : checkTreeNode 11 72 13 [1,5,8,12,4,0,2,9,7,3] [] [] t188773 = true := by
  decide +kernel
def t188772 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188772_ok : checkTreeNode 11 72 13 [1,5,8,0,4,0,2,9,7,3] [12] [] t188772 = true := by
  decide +kernel
def t188771 : CertTree := (.conflictDup 4 7 7 10)
theorem t188771_ok : checkTreeNode 11 72 13 [1,5,0,10,4,12,2,7,8,3] [] [] t188771 = true := by
  decide +kernel
def t188770 : CertTree := (.conflictDup 0 3 7 10)
theorem t188770_ok : checkTreeNode 11 72 13 [1,5,12,10,4,0,2,7,8,3] [] [] t188770 = true := by
  decide +kernel
def t188769 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188769_ok : checkTreeNode 11 72 13 [1,5,0,10,4,0,2,7,8,3] [12] [] t188769 = true := by
  decide +kernel
def t188768 : CertTree := (.branch false t210439 [(2,t210440),(8,t210441)])
theorem t188768_ok : checkTreeNode 11 72 13 [1,5,0,11,4,8,2,7,0,3] [] [] t188768 = true := by
  dsimp only [t188768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210439_ok,t210440_ok,t210441_ok]
  decide +kernel
def t188767 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t188767_ok : checkTreeNode 11 72 13 [1,5,0,0,4,7,2,8,12,3] [] [] t188767 = true := by
  decide +kernel
def t188766 : CertTree := (.advance 4 7 t210438)
theorem t188766_ok : checkTreeNode 11 72 13 [1,5,0,12,4,7,2,8,0,3] [] [] t188766 = true := by
  dsimp only [t188766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210438_ok]
  decide +kernel
def t188765 : CertTree := (.conflictDup 1 3 5 8)
theorem t188765_ok : checkTreeNode 11 72 13 [1,5,12,0,4,7,2,8,0,3] [] [] t188765 = true := by
  decide +kernel
def t188764 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t188764_ok : checkTreeNode 11 72 13 [1,5,0,0,4,7,2,8,0,3] [12] [] t188764 = true := by
  decide +kernel
def t188763 : CertTree := (.branch false t210435 [(2,t210436),(5,t210437)])
theorem t188763_ok : checkTreeNode 11 72 13 [1,5,0,7,4,0,2,8,9,3] [] [] t188763 = true := by
  dsimp only [t188763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210435_ok,t210436_ok,t210437_ok]
  decide +kernel
def t188762 : CertTree := (.advance 4 6 t210434)
theorem t188762_ok : checkTreeNode 11 72 13 [1,11,0,4,6,7,2,0,5,3] [] [] t188762 = true := by
  dsimp only [t188762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210434_ok]
  decide +kernel
def t188761 : CertTree := (.conflictDup 4 7 7 10)
theorem t188761_ok : checkTreeNode 11 72 13 [1,0,6,4,11,7,2,12,5,3] [] [] t188761 = true := by
  decide +kernel
def t188760 : CertTree := (.conflictDup 1 3 4 6)
theorem t188760_ok : checkTreeNode 11 72 13 [1,12,6,4,11,7,2,0,5,3] [] [] t188760 = true := by
  decide +kernel
def t188759 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188759_ok : checkTreeNode 11 72 13 [1,0,6,4,11,7,2,0,5,3] [12] [] t188759 = true := by
  decide +kernel
def t188758 : CertTree := (.branch false t210431 [(4,t210432),(7,t210433)])
theorem t188758_ok : checkTreeNode 11 72 13 [1,11,6,4,0,7,2,0,5,3] [] [] t188758 = true := by
  dsimp only [t188758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210431_ok,t210432_ok,t210433_ok]
  decide +kernel
def t188757 : CertTree := (.branch false t210428 [(2,t210429),(4,t210430)])
theorem t188757_ok : checkTreeNode 11 72 13 [1,6,0,4,0,10,2,9,5,3] [] [] t188757 = true := by
  dsimp only [t188757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210428_ok,t210429_ok,t210430_ok]
  decide +kernel
def t188756 : CertTree := (.branch false t210425 [(2,t210426),(4,t210427)])
theorem t188756_ok : checkTreeNode 11 72 13 [1,6,0,4,0,9,2,10,5,3] [] [] t188756 = true := by
  dsimp only [t188756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210425_ok,t210426_ok,t210427_ok]
  decide +kernel
def t188755 : CertTree := (.conflictDup 4 6 6 9)
theorem t188755_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,2,12,5,3] [] [] t188755 = true := by
  decide +kernel
def t188754 : CertTree := (.conflictDup 0 3 4 6)
theorem t188754_ok : checkTreeNode 11 72 13 [1,6,12,4,10,9,2,0,5,3] [] [] t188754 = true := by
  decide +kernel
def t188753 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188753_ok : checkTreeNode 11 72 13 [1,6,0,4,10,9,2,0,5,3] [12] [] t188753 = true := by
  decide +kernel
def t188752 : CertTree := (.conflictDup 1 4 7 10)
theorem t188752_ok : checkTreeNode 11 72 13 [1,6,10,4,0,9,2,12,5,3] [] [] t188752 = true := by
  decide +kernel
def t188751 : CertTree := (.conflictDup 0 4 4 6)
theorem t188751_ok : checkTreeNode 11 72 13 [1,6,10,4,12,9,2,0,5,3] [] [] t188751 = true := by
  decide +kernel
def t188750 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t188750_ok : checkTreeNode 11 72 13 [1,6,10,4,0,9,2,0,5,3] [12] [] t188750 = true := by
  decide +kernel
def t188749 : CertTree := (.conflictDup 5 7 8 10)
theorem t188749_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,2,5,11,3] [] [] t188749 = true := by
  decide +kernel
def t188748 : CertTree := (.conflictDup 2 4 7 9)
theorem t188748_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,2,5,11,3] [] [] t188748 = true := by
  decide +kernel
def t188747 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188747_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,2,5,11,3] [12] [] t188747 = true := by
  decide +kernel
def t188746 : CertTree := (.conflictDup 2 4 8 10)
theorem t188746_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,2,5,12,3] [] [] t188746 = true := by
  decide +kernel
def t188745 : CertTree := (.conflictDup 1 3 5 8)
theorem t188745_ok : checkTreeNode 11 72 13 [1,8,11,4,6,12,2,5,0,3] [] [] t188745 = true := by
  decide +kernel
def t188744 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t188744_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,2,5,0,3] [12] [] t188744 = true := by
  decide +kernel
def t158407 : CertTree := (.conflictDup 1 4 6 10)
theorem t158407_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,2,11,6,3] [] [] t158407 = true := by
  decide +kernel
def t158406 : CertTree := (.conflictDup 0 3 5 7)
theorem t158406_ok : checkTreeNode 11 72 12 [1,7,5,10,4,11,2,0,6,3] [] [] t158406 = true := by
  decide +kernel
def t158405 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t158405_ok : checkTreeNode 11 72 12 [1,7,5,10,4,0,2,0,6,3] [11] [] t158405 = true := by
  decide +kernel
def t158404 : CertTree := (.advance 3 5 t188776)
theorem t158404_ok : checkTreeNode 11 72 12 [1,5,0,8,4,0,2,9,7,3] [] [] t158404 = true := by
  dsimp only [t158404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188776_ok]
  decide +kernel
def t158403 : CertTree := (.advance 3 5 t188775)
theorem t158403_ok : checkTreeNode 11 72 12 [1,5,0,8,4,9,2,0,7,3] [] [] t158403 = true := by
  dsimp only [t158403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188775_ok]
  decide +kernel
def t158402 : CertTree := (.conflictDup 2 5 7 10)
theorem t158402_ok : checkTreeNode 11 72 12 [1,5,9,8,4,0,2,11,7,3] [] [] t158402 = true := by
  decide +kernel
def t158401 : CertTree := (.conflictDup 2 4 4 7)
theorem t158401_ok : checkTreeNode 11 72 12 [1,5,9,8,4,11,2,0,7,3] [] [] t158401 = true := by
  decide +kernel
def t158400 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158400_ok : checkTreeNode 11 72 12 [1,5,9,8,4,0,2,0,7,3] [11] [] t158400 = true := by
  decide +kernel
def t158399 : CertTree := (.branch false t188772 [(3,t188773),(5,t188774)])
theorem t158399_ok : checkTreeNode 11 72 12 [1,5,8,0,4,0,2,9,7,3] [] [] t158399 = true := by
  dsimp only [t158399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188772_ok,t188773_ok,t188774_ok]
  decide +kernel
def t158398 : CertTree := (.branch false t188769 [(2,t188770),(5,t188771)])
theorem t158398_ok : checkTreeNode 11 72 12 [1,5,0,10,4,0,2,7,8,3] [] [] t158398 = true := by
  dsimp only [t158398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188769_ok,t188770_ok,t188771_ok]
  decide +kernel
def t158397 : CertTree := (.conflictDup 4 7 8 10)
theorem t158397_ok : checkTreeNode 11 72 12 [1,5,0,0,4,8,2,7,11,3] [] [] t158397 = true := by
  decide +kernel
def t158396 : CertTree := (.advance 4 6 t188768)
theorem t158396_ok : checkTreeNode 11 72 12 [1,5,0,11,4,8,2,7,0,3] [] [] t158396 = true := by
  dsimp only [t158396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188768_ok]
  decide +kernel
def t158395 : CertTree := (.conflictDup 0 3 5 8)
theorem t158395_ok : checkTreeNode 11 72 12 [1,5,11,0,4,8,2,7,0,3] [] [] t158395 = true := by
  decide +kernel
def t158394 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t158394_ok : checkTreeNode 11 72 12 [1,5,0,0,4,8,2,7,0,3] [11] [] t158394 = true := by
  decide +kernel
def t158393 : CertTree := (.conflictDup 5 7 8 10)
theorem t158393_ok : checkTreeNode 11 72 12 [1,5,0,8,4,11,2,7,10,3] [] [] t158393 = true := by
  decide +kernel
def t158392 : CertTree := (.conflictDup 0 3 7 9)
theorem t158392_ok : checkTreeNode 11 72 12 [1,5,11,8,4,0,2,7,10,3] [] [] t158392 = true := by
  decide +kernel
def t158391 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158391_ok : checkTreeNode 11 72 12 [1,5,0,8,4,0,2,7,10,3] [11] [] t158391 = true := by
  decide +kernel
def t158390 : CertTree := (.conflictDup 2 4 7 9)
theorem t158390_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,2,7,11,3] [] [] t158390 = true := by
  decide +kernel
def t158389 : CertTree := (.conflictDup 0 4 4 8)
theorem t158389_ok : checkTreeNode 11 72 12 [1,5,10,8,4,11,2,7,0,3] [] [] t158389 = true := by
  decide +kernel
def t158388 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158388_ok : checkTreeNode 11 72 12 [1,5,10,8,4,0,2,7,0,3] [11] [] t158388 = true := by
  decide +kernel
def t158387 : CertTree := (.branch false t188764 [(2,t188765),(3,t188766),(8,t188767)])
theorem t158387_ok : checkTreeNode 11 72 12 [1,5,0,0,4,7,2,8,0,3] [] [] t158387 = true := by
  dsimp only [t158387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188764_ok,t188765_ok,t188766_ok,t188767_ok]
  decide +kernel
def t158386 : CertTree := (.advance 8 10 t188763)
theorem t158386_ok : checkTreeNode 11 72 12 [1,5,0,7,4,0,2,8,9,3] [] [] t158386 = true := by
  dsimp only [t158386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188763_ok]
  decide +kernel
def t158385 : CertTree := (.conflictDup 3 7 7 10)
theorem t158385_ok : checkTreeNode 11 72 12 [1,0,0,4,6,7,2,11,5,3] [] [] t158385 = true := by
  decide +kernel
def t158384 : CertTree := (.conflictDup 2 4 4 7)
theorem t158384_ok : checkTreeNode 11 72 12 [1,0,11,4,6,7,2,0,5,3] [] [] t158384 = true := by
  decide +kernel
def t158383 : CertTree := (.advance 0 2 t188762)
theorem t158383_ok : checkTreeNode 11 72 12 [1,11,0,4,6,7,2,0,5,3] [] [] t158383 = true := by
  dsimp only [t158383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188762_ok]
  decide +kernel
def t158382 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t158382_ok : checkTreeNode 11 72 12 [1,0,0,4,6,7,2,0,5,3] [11] [] t158382 = true := by
  decide +kernel
def t158381 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t158381_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,2,11,5,3] [] [] t158381 = true := by
  decide +kernel
def t158380 : CertTree := (.branch false t188759 [(1,t188760),(7,t188761)])
theorem t158380_ok : checkTreeNode 11 72 12 [1,0,6,4,11,7,2,0,5,3] [] [] t158380 = true := by
  dsimp only [t158380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188759_ok,t188760_ok,t188761_ok]
  decide +kernel
def t158379 : CertTree := (.advance 0 2 t188758)
theorem t158379_ok : checkTreeNode 11 72 12 [1,11,6,4,0,7,2,0,5,3] [] [] t158379 = true := by
  dsimp only [t158379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188758_ok]
  decide +kernel
def t158378 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t158378_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,2,0,5,3] [11] [] t158378 = true := by
  decide +kernel
def t158377 : CertTree := (.advance 5 7 t188757)
theorem t158377_ok : checkTreeNode 11 72 12 [1,6,0,4,0,10,2,9,5,3] [] [] t158377 = true := by
  dsimp only [t158377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188757_ok]
  decide +kernel
def t158376 : CertTree := (.advance 6 8 t188756)
theorem t158376_ok : checkTreeNode 11 72 12 [1,6,0,4,0,9,2,10,5,3] [] [] t158376 = true := by
  dsimp only [t158376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188756_ok]
  decide +kernel
def t158375 : CertTree := (.branch false t188753 [(2,t188754),(7,t188755)])
theorem t158375_ok : checkTreeNode 11 72 12 [1,6,0,4,10,9,2,0,5,3] [] [] t158375 = true := by
  dsimp only [t158375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188753_ok,t188754_ok,t188755_ok]
  decide +kernel
def t158374 : CertTree := (.branch false t188750 [(4,t188751),(7,t188752)])
theorem t158374_ok : checkTreeNode 11 72 12 [1,6,10,4,0,9,2,0,5,3] [] [] t158374 = true := by
  dsimp only [t158374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188750_ok,t188751_ok,t188752_ok]
  decide +kernel
def t158373 : CertTree := (.conflictDup 4 6 6 10)
theorem t158373_ok : checkTreeNode 11 72 12 [1,6,0,4,9,11,2,10,5,3] [] [] t158373 = true := by
  decide +kernel
def t158372 : CertTree := (.conflictDup 0 3 7 10)
theorem t158372_ok : checkTreeNode 11 72 12 [1,6,11,4,9,0,2,10,5,3] [] [] t158372 = true := by
  decide +kernel
def t158371 : CertTree := (.dual 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] [])
theorem t158371_ok : checkTreeNode 11 72 12 [1,6,0,4,9,0,2,10,5,3] [11] [] t158371 = true := by
  decide +kernel
def t158370 : CertTree := (.conflictDup 4 6 7 10)
theorem t158370_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,2,11,5,3] [] [] t158370 = true := by
  decide +kernel
def t158369 : CertTree := (.conflictDup 1 4 4 7)
theorem t158369_ok : checkTreeNode 11 72 12 [1,6,11,4,9,10,2,0,5,3] [] [] t158369 = true := by
  decide +kernel
def t158368 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t158368_ok : checkTreeNode 11 72 12 [1,6,0,4,9,10,2,0,5,3] [11] [] t158368 = true := by
  decide +kernel
def t158367 : CertTree := (.conflictDup 1 3 7 9)
theorem t158367_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,2,11,5,3] [] [] t158367 = true := by
  decide +kernel
def t158366 : CertTree := (.conflictDup 3 5 5 7)
theorem t158366_ok : checkTreeNode 11 72 12 [1,6,10,4,9,11,2,0,5,3] [] [] t158366 = true := by
  decide +kernel
def t158365 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t158365_ok : checkTreeNode 11 72 12 [1,6,10,4,9,0,2,0,5,3] [11] [] t158365 = true := by
  decide +kernel
def t158364 : CertTree := (.conflictDup 1 4 7 10)
theorem t158364_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,2,11,5,3] [] [] t158364 = true := by
  decide +kernel
def t158363 : CertTree := (.conflictDup 1 3 3 5)
theorem t158363_ok : checkTreeNode 11 72 12 [1,6,9,4,11,10,2,0,5,3] [] [] t158363 = true := by
  decide +kernel
def t158362 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e3948),(1428,p 0x294a)] [])
theorem t158362_ok : checkTreeNode 11 72 12 [1,6,9,4,0,10,2,0,5,3] [11] [] t158362 = true := by
  decide +kernel
def t158361 : CertTree := (.conflictDup 1 4 7 10)
theorem t158361_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,2,11,5,3] [] [] t158361 = true := by
  decide +kernel
def t158360 : CertTree := (.conflictDup 2 4 5 7)
theorem t158360_ok : checkTreeNode 11 72 12 [1,6,9,4,10,11,2,0,5,3] [] [] t158360 = true := by
  decide +kernel
def t158359 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158359_ok : checkTreeNode 11 72 12 [1,6,9,4,10,0,2,0,5,3] [11] [] t158359 = true := by
  decide +kernel
def t158358 : CertTree := (.branch false t188747 [(2,t188748),(5,t188749)])
theorem t158358_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,2,5,11,3] [] [] t158358 = true := by
  dsimp only [t158358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188747_ok,t188748_ok,t188749_ok]
  decide +kernel
def t158357 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t158357_ok : checkTreeNode 11 72 12 [1,8,0,4,6,11,2,5,0,3] [] [] t158357 = true := by
  decide +kernel
def t158356 : CertTree := (.branch false t188744 [(5,t188745),(8,t188746)])
theorem t158356_ok : checkTreeNode 11 72 12 [1,8,11,4,6,0,2,5,0,3] [] [] t158356 = true := by
  dsimp only [t158356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188744_ok,t188745_ok,t188746_ok]
  decide +kernel
def t158355 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t158355_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,2,5,0,3] [11] [] t158355 = true := by
  decide +kernel
def t158354 : CertTree := (.conflictDup 1 3 8 10)
theorem t158354_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,2,5,11,3] [] [] t158354 = true := by
  decide +kernel
def t158353 : CertTree := (.conflictDup 1 4 5 8)
theorem t158353_ok : checkTreeNode 11 72 12 [1,8,6,4,0,11,2,5,0,3] [] [] t158353 = true := by
  decide +kernel
def t158352 : CertTree := (.conflictDup 0 3 3 5)
theorem t158352_ok : checkTreeNode 11 72 12 [1,8,6,4,11,0,2,5,0,3] [] [] t158352 = true := by
  decide +kernel
def t158351 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t158351_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,2,5,0,3] [11] [] t158351 = true := by
  decide +kernel
def t121452 : CertTree := (.conflictDup 1 3 6 8)
theorem t121452_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,2,10,6,3] [] [] t121452 = true := by
  decide +kernel
def t121451 : CertTree := (.conflictDup 1 3 5 7)
theorem t121451_ok : checkTreeNode 11 72 11 [1,7,5,0,4,10,2,0,6,3] [] [] t121451 = true := by
  decide +kernel
def t121450 : CertTree := (.branch false t158405 [(5,t158406),(7,t158407)])
theorem t121450_ok : checkTreeNode 11 72 11 [1,7,5,10,4,0,2,0,6,3] [] [] t121450 = true := by
  dsimp only [t121450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158405_ok,t158406_ok,t158407_ok]
  decide +kernel
def t121449 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t121449_ok : checkTreeNode 11 72 11 [1,7,5,0,4,0,2,0,6,3] [10] [] t121449 = true := by
  decide +kernel
def t121448 : CertTree := (.advance 6 8 t158404)
theorem t121448_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,2,9,7,3] [] [] t121448 = true := by
  dsimp only [t121448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158404_ok]
  decide +kernel
def t121447 : CertTree := (.advance 5 7 t158403)
theorem t121447_ok : checkTreeNode 11 72 11 [1,5,0,8,4,9,2,0,7,3] [] [] t121447 = true := by
  dsimp only [t121447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158403_ok]
  decide +kernel
def t121446 : CertTree := (.branch false t158400 [(5,t158401),(7,t158402)])
theorem t121446_ok : checkTreeNode 11 72 11 [1,5,9,8,4,0,2,0,7,3] [] [] t121446 = true := by
  dsimp only [t121446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158400_ok,t158401_ok,t158402_ok]
  decide +kernel
def t121445 : CertTree := (.advance 6 8 t158399)
theorem t121445_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,2,9,7,3] [] [] t121445 = true := by
  dsimp only [t121445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158399_ok]
  decide +kernel
def t121444 : CertTree := (.dual 4 [(1,p 0xb24318818c2)] [])
theorem t121444_ok : checkTreeNode 11 72 11 [1,5,0,0,4,10,2,7,8,3] [] [] t121444 = true := by
  decide +kernel
def t121443 : CertTree := (.advance 8 10 t158398)
theorem t121443_ok : checkTreeNode 11 72 11 [1,5,0,10,4,0,2,7,8,3] [] [] t121443 = true := by
  dsimp only [t121443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158398_ok]
  decide +kernel
def t121442 : CertTree := (.conflictDup 1 3 7 9)
theorem t121442_ok : checkTreeNode 11 72 11 [1,5,10,0,4,0,2,7,8,3] [] [] t121442 = true := by
  decide +kernel
def t121441 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121441_ok : checkTreeNode 11 72 11 [1,5,0,0,4,0,2,7,8,3] [10] [] t121441 = true := by
  decide +kernel
def t121440 : CertTree := (.branch false t158394 [(2,t158395),(3,t158396),(8,t158397)])
theorem t121440_ok : checkTreeNode 11 72 11 [1,5,0,0,4,8,2,7,0,3] [] [] t121440 = true := by
  dsimp only [t121440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158394_ok,t158395_ok,t158396_ok,t158397_ok]
  decide +kernel
def t121439 : CertTree := (.branch false t158391 [(2,t158392),(5,t158393)])
theorem t121439_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,2,7,10,3] [] [] t121439 = true := by
  dsimp only [t121439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158391_ok,t158392_ok,t158393_ok]
  decide +kernel
def t121438 : CertTree := (.conflictDup 3 5 5 7)
theorem t121438_ok : checkTreeNode 11 72 11 [1,5,0,8,4,10,2,7,0,3] [] [] t121438 = true := by
  decide +kernel
def t121437 : CertTree := (.branch false t158388 [(5,t158389),(8,t158390)])
theorem t121437_ok : checkTreeNode 11 72 11 [1,5,10,8,4,0,2,7,0,3] [] [] t121437 = true := by
  dsimp only [t121437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158388_ok,t158389_ok,t158390_ok]
  decide +kernel
def t121436 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t121436_ok : checkTreeNode 11 72 11 [1,5,0,8,4,0,2,7,0,3] [10] [] t121436 = true := by
  decide +kernel
def t121435 : CertTree := (.conflictDup 1 3 8 10)
theorem t121435_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,2,7,10,3] [] [] t121435 = true := by
  decide +kernel
def t121434 : CertTree := (.conflictDup 0 3 4 6)
theorem t121434_ok : checkTreeNode 11 72 11 [1,5,8,0,4,10,2,7,0,3] [] [] t121434 = true := by
  decide +kernel
def t121433 : CertTree := (.conflictDup 0 3 3 5)
theorem t121433_ok : checkTreeNode 11 72 11 [1,5,8,10,4,0,2,7,0,3] [] [] t121433 = true := by
  decide +kernel
def t121432 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121432_ok : checkTreeNode 11 72 11 [1,5,8,0,4,0,2,7,0,3] [10] [] t121432 = true := by
  decide +kernel
def t121431 : CertTree := (.advance 4 6 t158387)
theorem t121431_ok : checkTreeNode 11 72 11 [1,5,0,0,4,7,2,8,0,3] [] [] t121431 = true := by
  dsimp only [t121431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158387_ok]
  decide +kernel
def t121430 : CertTree := (.conflictDup 4 7 8 10)
theorem t121430_ok : checkTreeNode 11 72 11 [1,5,0,8,4,7,2,0,10,3] [] [] t121430 = true := by
  decide +kernel
def t121429 : CertTree := (.conflictDup 3 5 6 8)
theorem t121429_ok : checkTreeNode 11 72 11 [1,5,0,8,4,7,2,10,0,3] [] [] t121429 = true := by
  decide +kernel
def t121428 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t121428_ok : checkTreeNode 11 72 11 [1,5,10,8,4,7,2,0,0,3] [] [] t121428 = true := by
  decide +kernel
def t121427 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t121427_ok : checkTreeNode 11 72 11 [1,5,0,8,4,7,2,0,0,3] [10] [] t121427 = true := by
  decide +kernel
def t121426 : CertTree := (.advance 3 5 t158386)
theorem t121426_ok : checkTreeNode 11 72 11 [1,5,0,7,4,0,2,8,9,3] [] [] t121426 = true := by
  dsimp only [t121426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158386_ok]
  decide +kernel
def t121425 : CertTree := (.branch false t158382 [(1,t158383),(2,t158384),(7,t158385)])
theorem t121425_ok : checkTreeNode 11 72 11 [1,0,0,4,6,7,2,0,5,3] [] [] t121425 = true := by
  dsimp only [t121425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158382_ok,t158383_ok,t158384_ok,t158385_ok]
  decide +kernel
def t121424 : CertTree := (.branch false t158378 [(1,t158379),(4,t158380),(7,t158381)])
theorem t121424_ok : checkTreeNode 11 72 11 [1,0,6,4,0,7,2,0,5,3] [] [] t121424 = true := by
  dsimp only [t121424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158378_ok,t158379_ok,t158380_ok,t158381_ok]
  decide +kernel
def t121423 : CertTree := (.advance 6 8 t158377)
theorem t121423_ok : checkTreeNode 11 72 11 [1,6,0,4,0,10,2,9,5,3] [] [] t121423 = true := by
  dsimp only [t121423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158377_ok]
  decide +kernel
def t121422 : CertTree := (.conflictDup 3 5 7 9)
theorem t121422_ok : checkTreeNode 11 72 11 [1,6,0,4,10,0,2,9,5,3] [] [] t121422 = true := by
  decide +kernel
def t121421 : CertTree := (.conflictDup 0 3 7 10)
theorem t121421_ok : checkTreeNode 11 72 11 [1,6,10,4,0,0,2,9,5,3] [] [] t121421 = true := by
  decide +kernel
def t121420 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121420_ok : checkTreeNode 11 72 11 [1,6,0,4,0,0,2,9,5,3] [10] [] t121420 = true := by
  decide +kernel
def t121419 : CertTree := (.advance 5 7 t158376)
theorem t121419_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,2,10,5,3] [] [] t121419 = true := by
  dsimp only [t121419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158376_ok]
  decide +kernel
def t121418 : CertTree := (.advance 5 7 t158375)
theorem t121418_ok : checkTreeNode 11 72 11 [1,6,0,4,10,9,2,0,5,3] [] [] t121418 = true := by
  dsimp only [t121418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158375_ok]
  decide +kernel
def t121417 : CertTree := (.advance 5 7 t158374)
theorem t121417_ok : checkTreeNode 11 72 11 [1,6,10,4,0,9,2,0,5,3] [] [] t121417 = true := by
  dsimp only [t121417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158374_ok]
  decide +kernel
def t121416 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t121416_ok : checkTreeNode 11 72 11 [1,6,0,4,0,9,2,0,5,3] [10] [] t121416 = true := by
  decide +kernel
def t121415 : CertTree := (.branch false t158371 [(2,t158372),(5,t158373)])
theorem t121415_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,2,10,5,3] [] [] t121415 = true := by
  dsimp only [t121415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158371_ok,t158372_ok,t158373_ok]
  decide +kernel
def t121414 : CertTree := (.branch false t158368 [(2,t158369),(7,t158370)])
theorem t121414_ok : checkTreeNode 11 72 11 [1,6,0,4,9,10,2,0,5,3] [] [] t121414 = true := by
  dsimp only [t121414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158368_ok,t158369_ok,t158370_ok]
  decide +kernel
def t121413 : CertTree := (.branch false t158365 [(5,t158366),(7,t158367)])
theorem t121413_ok : checkTreeNode 11 72 11 [1,6,10,4,9,0,2,0,5,3] [] [] t121413 = true := by
  dsimp only [t121413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158365_ok,t158366_ok,t158367_ok]
  decide +kernel
def t121412 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t121412_ok : checkTreeNode 11 72 11 [1,6,0,4,9,0,2,0,5,3] [10] [] t121412 = true := by
  decide +kernel
def t121411 : CertTree := (.conflictDup 1 3 7 9)
theorem t121411_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,2,10,5,3] [] [] t121411 = true := by
  decide +kernel
def t121410 : CertTree := (.branch false t158362 [(4,t158363),(7,t158364)])
theorem t121410_ok : checkTreeNode 11 72 11 [1,6,9,4,0,10,2,0,5,3] [] [] t121410 = true := by
  dsimp only [t121410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158362_ok,t158363_ok,t158364_ok]
  decide +kernel
def t121409 : CertTree := (.branch false t158359 [(5,t158360),(7,t158361)])
theorem t121409_ok : checkTreeNode 11 72 11 [1,6,9,4,10,0,2,0,5,3] [] [] t121409 = true := by
  dsimp only [t121409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158359_ok,t158360_ok,t158361_ok]
  decide +kernel
def t121408 : CertTree := (.dual 9998 [(667,p 0x1529072678e520528c2944),(666,p 0xa9483913c72902946)] [])
theorem t121408_ok : checkTreeNode 11 72 11 [1,6,9,4,0,0,2,0,5,3] [10] [] t121408 = true := by
  decide +kernel
def t121407 : CertTree := (.branch false t158355 [(2,t158356),(5,t158357),(8,t158358)])
theorem t121407_ok : checkTreeNode 11 72 11 [1,8,0,4,6,0,2,5,0,3] [] [] t121407 = true := by
  dsimp only [t121407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158355_ok,t158356_ok,t158357_ok,t158358_ok]
  decide +kernel
def t121406 : CertTree := (.branch false t158351 [(4,t158352),(5,t158353),(8,t158354)])
theorem t121406_ok : checkTreeNode 11 72 11 [1,8,6,4,0,0,2,5,0,3] [] [] t121406 = true := by
  dsimp only [t121406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158351_ok,t158352_ok,t158353_ok,t158354_ok]
  decide +kernel
def t82834 : CertTree := (.branch false t121449 [(3,t121450),(5,t121451),(7,t121452)])
theorem t82834_ok : checkTreeNode 11 72 10 [1,7,5,0,4,0,2,0,6,3] [] [] t82834 = true := by
  dsimp only [t82834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121449_ok,t121450_ok,t121451_ok,t121452_ok]
  decide +kernel
def t82833 : CertTree := (.conflictDup 2 4 8 10)
theorem t82833_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,2,6,9,3] [] [] t82833 = true := by
  decide +kernel
def t82832 : CertTree := (.conflictDup 3 5 5 7)
theorem t82832_ok : checkTreeNode 11 72 10 [1,0,5,7,4,9,2,6,0,3] [] [] t82832 = true := by
  decide +kernel
def t82831 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4c83143988),(833,p 0x2a5250292722398a),(417,p 0x2a5250252722398a)] [])
theorem t82831_ok : checkTreeNode 11 72 10 [1,9,5,7,4,0,2,6,0,3] [] [] t82831 = true := by
  decide +kernel
def t82830 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82830_ok : checkTreeNode 11 72 10 [1,0,5,7,4,0,2,6,0,3] [9] [] t82830 = true := by
  decide +kernel
def t82829 : CertTree := (.conflictDup 0 3 8 10)
theorem t82829_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,2,8,9,3] [] [] t82829 = true := by
  decide +kernel
def t82828 : CertTree := (.conflictDup 1 3 5 7)
theorem t82828_ok : checkTreeNode 11 72 10 [1,6,5,0,4,9,2,8,0,3] [] [] t82828 = true := by
  decide +kernel
def t82827 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4c83143988),(833,p 0x2a5250292722398a),(417,p 0x2a5250252722398a)] [])
theorem t82827_ok : checkTreeNode 11 72 10 [1,6,5,9,4,0,2,8,0,3] [] [] t82827 = true := by
  decide +kernel
def t82826 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t82826_ok : checkTreeNode 11 72 10 [1,6,5,0,4,0,2,8,0,3] [9] [] t82826 = true := by
  decide +kernel
def t82825 : CertTree := (.advance 8 10 t121448)
theorem t82825_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,2,9,7,3] [] [] t82825 = true := by
  dsimp only [t82825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121448_ok]
  decide +kernel
def t82824 : CertTree := (.advance 8 10 t121447)
theorem t82824_ok : checkTreeNode 11 72 10 [1,5,0,8,4,9,2,0,7,3] [] [] t82824 = true := by
  dsimp only [t82824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121447_ok]
  decide +kernel
def t82823 : CertTree := (.advance 8 10 t121446)
theorem t82823_ok : checkTreeNode 11 72 10 [1,5,9,8,4,0,2,0,7,3] [] [] t82823 = true := by
  dsimp only [t82823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121446_ok]
  decide +kernel
def t82822 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t82822_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,2,0,7,3] [9] [] t82822 = true := by
  decide +kernel
def t82821 : CertTree := (.advance 8 10 t121445)
theorem t82821_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,2,9,7,3] [] [] t82821 = true := by
  dsimp only [t82821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121445_ok]
  decide +kernel
def t82820 : CertTree := (.conflictDup 1 3 4 6)
theorem t82820_ok : checkTreeNode 11 72 10 [1,5,8,0,4,9,2,0,7,3] [] [] t82820 = true := by
  decide +kernel
def t82819 : CertTree := (.conflictDup 1 3 3 5)
theorem t82819_ok : checkTreeNode 11 72 10 [1,5,8,9,4,0,2,0,7,3] [] [] t82819 = true := by
  decide +kernel
def t82818 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t82818_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,2,0,7,3] [9] [] t82818 = true := by
  decide +kernel
def t82817 : CertTree := (.branch false t121441 [(2,t121442),(3,t121443),(5,t121444)])
theorem t82817_ok : checkTreeNode 11 72 10 [1,5,0,0,4,0,2,7,8,3] [] [] t82817 = true := by
  dsimp only [t82817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121441_ok,t121442_ok,t121443_ok,t121444_ok]
  decide +kernel
def t82816 : CertTree := (.advance 5 7 t121440)
theorem t82816_ok : checkTreeNode 11 72 10 [1,5,0,0,4,8,2,7,0,3] [] [] t82816 = true := by
  dsimp only [t82816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121440_ok]
  decide +kernel
def t82815 : CertTree := (.branch false t121436 [(2,t121437),(5,t121438),(8,t121439)])
theorem t82815_ok : checkTreeNode 11 72 10 [1,5,0,8,4,0,2,7,0,3] [] [] t82815 = true := by
  dsimp only [t82815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121436_ok,t121437_ok,t121438_ok,t121439_ok]
  decide +kernel
def t82814 : CertTree := (.branch false t121432 [(3,t121433),(5,t121434),(8,t121435)])
theorem t82814_ok : checkTreeNode 11 72 10 [1,5,8,0,4,0,2,7,0,3] [] [] t82814 = true := by
  dsimp only [t82814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121432_ok,t121433_ok,t121434_ok,t121435_ok]
  decide +kernel
def t82813 : CertTree := (.advance 6 8 t121431)
theorem t82813_ok : checkTreeNode 11 72 10 [1,5,0,0,4,7,2,8,0,3] [] [] t82813 = true := by
  dsimp only [t82813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121431_ok]
  decide +kernel
def t82812 : CertTree := (.branch false t121427 [(2,t121428),(7,t121429),(8,t121430)])
theorem t82812_ok : checkTreeNode 11 72 10 [1,5,0,8,4,7,2,0,0,3] [] [] t82812 = true := by
  dsimp only [t82812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121427_ok,t121428_ok,t121429_ok,t121430_ok]
  decide +kernel
def t82811 : CertTree := (.advance 6 8 t121426)
theorem t82811_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,2,8,9,3] [] [] t82811 = true := by
  dsimp only [t82811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121426_ok]
  decide +kernel
def t82810 : CertTree := (.conflictDup 3 5 5 7)
theorem t82810_ok : checkTreeNode 11 72 10 [1,5,0,7,4,9,2,8,0,3] [] [] t82810 = true := by
  decide +kernel
def t82809 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t82809_ok : checkTreeNode 11 72 10 [1,5,9,7,4,0,2,8,0,3] [] [] t82809 = true := by
  decide +kernel
def t82808 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t82808_ok : checkTreeNode 11 72 10 [1,5,0,7,4,0,2,8,0,3] [9] [] t82808 = true := by
  decide +kernel
def t82807 : CertTree := (.conflictDup 4 6 8 10)
theorem t82807_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,2,0,9,3] [] [] t82807 = true := by
  decide +kernel
def t82806 : CertTree := (.conflictDup 3 5 6 8)
theorem t82806_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,2,9,0,3] [] [] t82806 = true := by
  decide +kernel
def t82805 : CertTree := (.conflictDup 1 3 4 7)
theorem t82805_ok : checkTreeNode 11 72 10 [1,5,9,7,4,8,2,0,0,3] [] [] t82805 = true := by
  decide +kernel
def t82804 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t82804_ok : checkTreeNode 11 72 10 [1,5,0,7,4,8,2,0,0,3] [9] [] t82804 = true := by
  decide +kernel
def t82803 : CertTree := (.conflictDup 6 8 8 10)
theorem t82803_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,2,9,8,3] [] [] t82803 = true := by
  decide +kernel
def t82802 : CertTree := (.conflictDup 5 7 8 10)
theorem t82802_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,2,0,8,3] [] [] t82802 = true := by
  decide +kernel
def t82801 : CertTree := (.conflictDup 0 3 3 5)
theorem t82801_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,2,0,8,3] [] [] t82801 = true := by
  decide +kernel
def t82800 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t82800_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,2,0,8,3] [9] [] t82800 = true := by
  decide +kernel
def t82799 : CertTree := (.conflictDup 1 3 8 10)
theorem t82799_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,2,8,9,3] [] [] t82799 = true := by
  decide +kernel
def t82798 : CertTree := (.conflictDup 0 3 4 6)
theorem t82798_ok : checkTreeNode 11 72 10 [1,5,7,0,4,9,2,8,0,3] [] [] t82798 = true := by
  decide +kernel
def t82797 : CertTree := (.conflictDup 0 3 3 5)
theorem t82797_ok : checkTreeNode 11 72 10 [1,5,7,9,4,0,2,8,0,3] [] [] t82797 = true := by
  decide +kernel
def t82796 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t82796_ok : checkTreeNode 11 72 10 [1,5,7,0,4,0,2,8,0,3] [9] [] t82796 = true := by
  decide +kernel
def t82795 : CertTree := (.advance 3 5 t121425)
theorem t82795_ok : checkTreeNode 11 72 10 [1,0,0,4,6,7,2,0,5,3] [] [] t82795 = true := by
  dsimp only [t82795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121425_ok]
  decide +kernel
def t82794 : CertTree := (.conflictDup 2 5 7 10)
theorem t82794_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,2,9,5,3] [] [] t82794 = true := by
  decide +kernel
def t82793 : CertTree := (.conflictDup 2 4 5 7)
theorem t82793_ok : checkTreeNode 11 72 10 [1,0,7,4,6,9,2,0,5,3] [] [] t82793 = true := by
  decide +kernel
def t82792 : CertTree := (.conflictDup 0 2 3 5)
theorem t82792_ok : checkTreeNode 11 72 10 [1,9,7,4,6,0,2,0,5,3] [] [] t82792 = true := by
  decide +kernel
def t82791 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82791_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,2,0,5,3] [9] [] t82791 = true := by
  decide +kernel
def t82790 : CertTree := (.advance 2 4 t121424)
theorem t82790_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,2,0,5,3] [] [] t82790 = true := by
  dsimp only [t82790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121424_ok]
  decide +kernel
def t82789 : CertTree := (.conflictDup 2 5 7 10)
theorem t82789_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,2,9,5,3] [] [] t82789 = true := by
  decide +kernel
def t82788 : CertTree := (.conflictDup 3 5 5 7)
theorem t82788_ok : checkTreeNode 11 72 10 [1,0,6,4,7,9,2,0,5,3] [] [] t82788 = true := by
  decide +kernel
def t82787 : CertTree := (.conflictDup 0 2 2 4)
theorem t82787_ok : checkTreeNode 11 72 10 [1,9,6,4,7,0,2,0,5,3] [] [] t82787 = true := by
  decide +kernel
def t82786 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82786_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,2,0,5,3] [9] [] t82786 = true := by
  decide +kernel
def t82785 : CertTree := (.branch false t121420 [(2,t121421),(4,t121422),(5,t121423)])
theorem t82785_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,2,9,5,3] [] [] t82785 = true := by
  dsimp only [t82785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121420_ok,t121421_ok,t121422_ok,t121423_ok]
  decide +kernel
def t82784 : CertTree := (.branch false t121416 [(2,t121417),(4,t121418),(7,t121419)])
theorem t82784_ok : checkTreeNode 11 72 10 [1,6,0,4,0,9,2,0,5,3] [] [] t82784 = true := by
  dsimp only [t82784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121416_ok,t121417_ok,t121418_ok,t121419_ok]
  decide +kernel
def t82783 : CertTree := (.branch false t121412 [(2,t121413),(5,t121414),(7,t121415)])
theorem t82783_ok : checkTreeNode 11 72 10 [1,6,0,4,9,0,2,0,5,3] [] [] t82783 = true := by
  dsimp only [t82783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121412_ok,t121413_ok,t121414_ok,t121415_ok]
  decide +kernel
def t82782 : CertTree := (.branch false t121408 [(4,t121409),(5,t121410),(7,t121411)])
theorem t82782_ok : checkTreeNode 11 72 10 [1,6,9,4,0,0,2,0,5,3] [] [] t82782 = true := by
  dsimp only [t82782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121408_ok,t121409_ok,t121410_ok,t121411_ok]
  decide +kernel
def t82781 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t82781_ok : checkTreeNode 11 72 10 [1,6,0,4,0,0,2,0,5,3] [9] [] t82781 = true := by
  decide +kernel
def t82780 : CertTree := (.conflictDup 5 7 8 10)
theorem t82780_ok : checkTreeNode 11 72 10 [1,0,0,4,6,9,2,5,8,3] [] [] t82780 = true := by
  decide +kernel
def t82779 : CertTree := (.conflictDup 2 4 7 9)
theorem t82779_ok : checkTreeNode 11 72 10 [1,0,9,4,6,0,2,5,8,3] [] [] t82779 = true := by
  decide +kernel
def t82778 : CertTree := (.conflictDup 0 2 3 5)
theorem t82778_ok : checkTreeNode 11 72 10 [1,9,0,4,6,0,2,5,8,3] [] [] t82778 = true := by
  decide +kernel
def t82777 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t82777_ok : checkTreeNode 11 72 10 [1,0,0,4,6,0,2,5,8,3] [9] [] t82777 = true := by
  decide +kernel
def t82776 : CertTree := (.conflictDup 2 4 8 10)
theorem t82776_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,2,5,9,3] [] [] t82776 = true := by
  decide +kernel
def t82775 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82775_ok : checkTreeNode 11 72 10 [1,0,8,4,6,9,2,5,0,3] [] [] t82775 = true := by
  decide +kernel
def t82774 : CertTree := (.conflictDup 0 2 3 5)
theorem t82774_ok : checkTreeNode 11 72 10 [1,9,8,4,6,0,2,5,0,3] [] [] t82774 = true := by
  decide +kernel
def t82773 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82773_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,2,5,0,3] [9] [] t82773 = true := by
  decide +kernel
def t82772 : CertTree := (.advance 3 5 t121407)
theorem t82772_ok : checkTreeNode 11 72 10 [1,8,0,4,6,0,2,5,0,3] [] [] t82772 = true := by
  dsimp only [t82772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121407_ok]
  decide +kernel
def t82771 : CertTree := (.conflictDup 3 5 8 10)
theorem t82771_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,2,5,9,3] [] [] t82771 = true := by
  decide +kernel
def t82770 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82770_ok : checkTreeNode 11 72 10 [1,0,6,4,8,9,2,5,0,3] [] [] t82770 = true := by
  decide +kernel
def t82769 : CertTree := (.conflictDup 0 2 2 4)
theorem t82769_ok : checkTreeNode 11 72 10 [1,9,6,4,8,0,2,5,0,3] [] [] t82769 = true := by
  decide +kernel
def t82768 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82768_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,2,5,0,3] [9] [] t82768 = true := by
  decide +kernel
def t82767 : CertTree := (.advance 2 4 t121406)
theorem t82767_ok : checkTreeNode 11 72 10 [1,8,6,4,0,0,2,5,0,3] [] [] t82767 = true := by
  dsimp only [t82767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121406_ok]
  decide +kernel
def t48901 : CertTree := (.conflictDup 2 5 6 9)
theorem t48901_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,2,8,6,3] [] [] t48901 = true := by
  decide +kernel
def t48900 : CertTree := (.conflictDup 2 4 4 6)
theorem t48900_ok : checkTreeNode 11 72 9 [1,0,5,7,4,8,2,0,6,3] [] [] t48900 = true := by
  decide +kernel
def t48899 : CertTree := (.conflictDup 0 2 8 10)
theorem t48899_ok : checkTreeNode 11 72 9 [1,8,5,7,4,0,2,0,6,3] [] [] t48899 = true := by
  decide +kernel
def t48898 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48898_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,2,0,6,3] [8] [] t48898 = true := by
  decide +kernel
def t48897 : CertTree := (.advance 8 10 t82834)
theorem t48897_ok : checkTreeNode 11 72 9 [1,7,5,0,4,0,2,0,6,3] [] [] t48897 = true := by
  dsimp only [t48897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82834_ok]
  decide +kernel
def t48896 : CertTree := (.branch false t82830 [(1,t82831),(5,t82832),(8,t82833)])
theorem t48896_ok : checkTreeNode 11 72 9 [1,0,5,7,4,0,2,6,0,3] [] [] t48896 = true := by
  dsimp only [t48896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82830_ok,t82831_ok,t82832_ok,t82833_ok]
  decide +kernel
def t48895 : CertTree := (.conflictDup 2 4 8 10)
theorem t48895_ok : checkTreeNode 11 72 9 [1,0,5,6,4,0,2,7,8,3] [] [] t48895 = true := by
  decide +kernel
def t48894 : CertTree := (.conflictDup 3 5 5 7)
theorem t48894_ok : checkTreeNode 11 72 9 [1,0,5,6,4,8,2,7,0,3] [] [] t48894 = true := by
  decide +kernel
def t48893 : CertTree := (.conflictDup 0 2 6 8)
theorem t48893_ok : checkTreeNode 11 72 9 [1,8,5,6,4,0,2,7,0,3] [] [] t48893 = true := by
  decide +kernel
def t48892 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t48892_ok : checkTreeNode 11 72 9 [1,0,5,6,4,0,2,7,0,3] [8] [] t48892 = true := by
  decide +kernel
def t48891 : CertTree := (.conflictDup 1 3 8 10)
theorem t48891_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,2,0,8,3] [] [] t48891 = true := by
  decide +kernel
def t48890 : CertTree := (.branch false t82826 [(3,t82827),(5,t82828),(8,t82829)])
theorem t48890_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,2,8,0,3] [] [] t48890 = true := by
  dsimp only [t48890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82826_ok,t82827_ok,t82828_ok,t82829_ok]
  decide +kernel
def t48889 : CertTree := (.conflictDup 0 3 4 6)
theorem t48889_ok : checkTreeNode 11 72 9 [1,6,5,0,4,8,2,0,0,3] [] [] t48889 = true := by
  decide +kernel
def t48888 : CertTree := (.conflictDup 0 3 3 5)
theorem t48888_ok : checkTreeNode 11 72 9 [1,6,5,8,4,0,2,0,0,3] [] [] t48888 = true := by
  decide +kernel
def t48887 : CertTree := (.dual 50 [(2,p 0xaaa520e54831478c41852082902),(4,p 0xaaa520e44731468a41842082102),(1,p 0x55121071e398a)] [])
theorem t48887_ok : checkTreeNode 11 72 9 [1,6,5,0,4,0,2,0,0,3] [8] [] t48887 = true := by
  decide +kernel
def t48886 : CertTree := (.conflictDup 6 8 8 10)
theorem t48886_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,2,8,7,3] [] [] t48886 = true := by
  decide +kernel
def t48885 : CertTree := (.conflictDup 5 7 8 10)
theorem t48885_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,2,0,7,3] [] [] t48885 = true := by
  decide +kernel
def t48884 : CertTree := (.branch false t82822 [(2,t82823),(5,t82824),(7,t82825)])
theorem t48884_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,2,0,7,3] [] [] t48884 = true := by
  dsimp only [t48884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82822_ok,t82823_ok,t82824_ok,t82825_ok]
  decide +kernel
def t48883 : CertTree := (.branch false t82818 [(3,t82819),(5,t82820),(7,t82821)])
theorem t48883_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,2,0,7,3] [] [] t48883 = true := by
  dsimp only [t48883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82818_ok,t82819_ok,t82820_ok,t82821_ok]
  decide +kernel
def t48882 : CertTree := (.dual 10000 [(490,p 0x54a41c990628f2c518828c2),(588,p 0x54a41c88e628d2c418820c2),(98,p 0x54a41c88e628b1c318818c2),(393,p 0x44841c78e628b1c318818c2)] [])
theorem t48882_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,2,0,7,3] [8] [] t48882 = true := by
  decide +kernel
def t48881 : CertTree := (.advance 6 8 t82817)
theorem t48881_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,2,7,8,3] [] [] t48881 = true := by
  dsimp only [t48881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82817_ok]
  decide +kernel
def t48880 : CertTree := (.advance 6 8 t82816)
theorem t48880_ok : checkTreeNode 11 72 9 [1,5,0,0,4,8,2,7,0,3] [] [] t48880 = true := by
  dsimp only [t48880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82816_ok]
  decide +kernel
def t48879 : CertTree := (.advance 6 8 t82815)
theorem t48879_ok : checkTreeNode 11 72 9 [1,5,0,8,4,0,2,7,0,3] [] [] t48879 = true := by
  dsimp only [t48879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82815_ok]
  decide +kernel
def t48878 : CertTree := (.advance 6 8 t82814)
theorem t48878_ok : checkTreeNode 11 72 9 [1,5,8,0,4,0,2,7,0,3] [] [] t48878 = true := by
  dsimp only [t48878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82814_ok]
  decide +kernel
def t48877 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t48877_ok : checkTreeNode 11 72 9 [1,5,0,0,4,0,2,7,0,3] [8] [] t48877 = true := by
  decide +kernel
def t48876 : CertTree := (.conflictDup 4 6 8 10)
theorem t48876_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,2,0,8,3] [] [] t48876 = true := by
  decide +kernel
def t48875 : CertTree := (.advance 5 7 t82813)
theorem t48875_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,2,8,0,3] [] [] t48875 = true := by
  dsimp only [t48875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82813_ok]
  decide +kernel
def t48874 : CertTree := (.advance 5 7 t82812)
theorem t48874_ok : checkTreeNode 11 72 9 [1,5,0,8,4,7,2,0,0,3] [] [] t48874 = true := by
  dsimp only [t48874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82812_ok]
  decide +kernel
def t48873 : CertTree := (.conflictDup 1 3 4 7)
theorem t48873_ok : checkTreeNode 11 72 9 [1,5,8,0,4,7,2,0,0,3] [] [] t48873 = true := by
  decide +kernel
def t48872 : CertTree := (.dual 8 [(1,p 0x555290710830d2c418820c2),(1,p 0x1521081218c6)] [])
theorem t48872_ok : checkTreeNode 11 72 9 [1,5,0,0,4,7,2,0,0,3] [8] [] t48872 = true := by
  decide +kernel
def t48871 : CertTree := (.conflictDup 3 5 8 10)
theorem t48871_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,2,0,8,3] [] [] t48871 = true := by
  decide +kernel
def t48870 : CertTree := (.branch false t82808 [(2,t82809),(5,t82810),(8,t82811)])
theorem t48870_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,2,8,0,3] [] [] t48870 = true := by
  dsimp only [t48870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82808_ok,t82809_ok,t82810_ok,t82811_ok]
  decide +kernel
def t48869 : CertTree := (.branch false t82804 [(2,t82805),(7,t82806),(8,t82807)])
theorem t48869_ok : checkTreeNode 11 72 9 [1,5,0,7,4,8,2,0,0,3] [] [] t48869 = true := by
  dsimp only [t48869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82804_ok,t82805_ok,t82806_ok,t82807_ok]
  decide +kernel
def t48868 : CertTree := (.dual 6 [(1,p 0xaaa520e3c73143988)] [])
theorem t48868_ok : checkTreeNode 11 72 9 [1,5,8,7,4,0,2,0,0,3] [] [] t48868 = true := by
  decide +kernel
def t48867 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48867_ok : checkTreeNode 11 72 9 [1,5,0,7,4,0,2,0,0,3] [8] [] t48867 = true := by
  decide +kernel
def t48866 : CertTree := (.branch false t82800 [(3,t82801),(5,t82802),(7,t82803)])
theorem t48866_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,2,0,8,3] [] [] t48866 = true := by
  dsimp only [t48866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82800_ok,t82801_ok,t82802_ok,t82803_ok]
  decide +kernel
def t48865 : CertTree := (.branch false t82796 [(3,t82797),(5,t82798),(8,t82799)])
theorem t48865_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,2,8,0,3] [] [] t48865 = true := by
  dsimp only [t48865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82796_ok,t82797_ok,t82798_ok,t82799_ok]
  decide +kernel
def t48864 : CertTree := (.conflictDup 1 3 4 6)
theorem t48864_ok : checkTreeNode 11 72 9 [1,5,7,0,4,8,2,0,0,3] [] [] t48864 = true := by
  decide +kernel
def t48863 : CertTree := (.conflictDup 1 3 3 5)
theorem t48863_ok : checkTreeNode 11 72 9 [1,5,7,8,4,0,2,0,0,3] [] [] t48863 = true := by
  decide +kernel
def t48862 : CertTree := (.dual 50 [(2,p 0xaaa520e54831478c41852082902),(4,p 0xaaa520e44731468a41842082102),(1,p 0x55121071e398a)] [])
theorem t48862_ok : checkTreeNode 11 72 9 [1,5,7,0,4,0,2,0,0,3] [8] [] t48862 = true := by
  decide +kernel
def t48861 : CertTree := (.advance 5 7 t82795)
theorem t48861_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,2,0,5,3] [] [] t48861 = true := by
  dsimp only [t48861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82795_ok]
  decide +kernel
def t48860 : CertTree := (.branch false t82791 [(1,t82792),(5,t82793),(7,t82794)])
theorem t48860_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,2,0,5,3] [] [] t48860 = true := by
  dsimp only [t48860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82791_ok,t82792_ok,t82793_ok,t82794_ok]
  decide +kernel
def t48859 : CertTree := (.advance 5 7 t82790)
theorem t48859_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,2,0,5,3] [] [] t48859 = true := by
  dsimp only [t48859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82790_ok]
  decide +kernel
def t48858 : CertTree := (.branch false t82786 [(1,t82787),(5,t82788),(7,t82789)])
theorem t48858_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,2,0,5,3] [] [] t48858 = true := by
  dsimp only [t48858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82786_ok,t82787_ok,t82788_ok,t82789_ok]
  decide +kernel
def t48857 : CertTree := (.branch false t82781 [(2,t82782),(4,t82783),(5,t82784),(7,t82785)])
theorem t48857_ok : checkTreeNode 11 72 9 [1,6,0,4,0,0,2,0,5,3] [] [] t48857 = true := by
  dsimp only [t48857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82781_ok,t82782_ok,t82783_ok,t82784_ok,t82785_ok]
  decide +kernel
def t48856 : CertTree := (.branch false t82777 [(1,t82778),(2,t82779),(5,t82780)])
theorem t48856_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,2,5,8,3] [] [] t48856 = true := by
  dsimp only [t48856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82777_ok,t82778_ok,t82779_ok,t82780_ok]
  decide +kernel
def t48855 : CertTree := (.conflictDup 3 5 5 7)
theorem t48855_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,2,5,0,3] [] [] t48855 = true := by
  decide +kernel
def t48854 : CertTree := (.branch false t82773 [(1,t82774),(5,t82775),(8,t82776)])
theorem t48854_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,2,5,0,3] [] [] t48854 = true := by
  dsimp only [t48854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82773_ok,t82774_ok,t82775_ok,t82776_ok]
  decide +kernel
def t48853 : CertTree := (.advance 0 2 t82772)
theorem t48853_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,2,5,0,3] [] [] t48853 = true := by
  dsimp only [t48853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82772_ok]
  decide +kernel
def t48852 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48852_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,2,5,0,3] [8] [] t48852 = true := by
  decide +kernel
def t48851 : CertTree := (.dual 10004 [(455,p 0xaa2394814a3122082),(1818,p 0x896294814a30e1882)] [])
theorem t48851_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,2,5,8,3] [] [] t48851 = true := by
  decide +kernel
def t48850 : CertTree := (.conflictDup 2 4 5 7)
theorem t48850_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,2,5,0,3] [] [] t48850 = true := by
  decide +kernel
def t48849 : CertTree := (.branch false t82768 [(1,t82769),(5,t82770),(8,t82771)])
theorem t48849_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,2,5,0,3] [] [] t48849 = true := by
  dsimp only [t48849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82768_ok,t82769_ok,t82770_ok,t82771_ok]
  decide +kernel
def t48848 : CertTree := (.advance 0 2 t82767)
theorem t48848_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,2,5,0,3] [] [] t48848 = true := by
  dsimp only [t48848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82767_ok]
  decide +kernel
def t48847 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t48847_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,2,5,0,3] [8] [] t48847 = true := by
  decide +kernel
def t24765 : CertTree := (.conflictDup 6 8 8 10)
theorem t24765_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,2,7,6,3] [] [] t24765 = true := by
  decide +kernel
def t24764 : CertTree := (.conflictDup 5 7 8 10)
theorem t24764_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,2,0,6,3] [] [] t24764 = true := by
  decide +kernel
def t24763 : CertTree := (.branch false t48898 [(1,t48899),(5,t48900),(7,t48901)])
theorem t24763_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,2,0,6,3] [] [] t24763 = true := by
  dsimp only [t24763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48898_ok,t48899_ok,t48900_ok,t48901_ok]
  decide +kernel
def t24762 : CertTree := (.advance 0 2 t48897)
theorem t24762_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,2,0,6,3] [] [] t24762 = true := by
  dsimp only [t24762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48897_ok]
  decide +kernel
def t24761 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24761_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,2,0,6,3] [7] [] t24761 = true := by
  decide +kernel
def t24760 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24760_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,2,6,7,3] [] [] t24760 = true := by
  decide +kernel
def t24759 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t24759_ok : checkTreeNode 11 72 8 [1,0,5,0,4,7,2,6,0,3] [] [] t24759 = true := by
  decide +kernel
def t24758 : CertTree := (.advance 6 8 t48896)
theorem t24758_ok : checkTreeNode 11 72 8 [1,0,5,7,4,0,2,6,0,3] [] [] t24758 = true := by
  dsimp only [t24758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48896_ok]
  decide +kernel
def t24757 : CertTree := (.conflictDup 0 2 6 8)
theorem t24757_ok : checkTreeNode 11 72 8 [1,7,5,0,4,0,2,6,0,3] [] [] t24757 = true := by
  decide +kernel
def t24756 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t24756_ok : checkTreeNode 11 72 8 [1,0,5,0,4,0,2,6,0,3] [7] [] t24756 = true := by
  decide +kernel
def t24755 : CertTree := (.conflictDup 4 6 8 10)
theorem t24755_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,2,0,7,3] [] [] t24755 = true := by
  decide +kernel
def t24754 : CertTree := (.dual 5002 [(80,p 0x54a4a0524e292614928f1c831e3882),(319,p 0x54a4a0524e292612928f1c83122082),(532,p 0x525210840e1882)] [])
theorem t24754_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,2,7,0,3] [] [] t24754 = true := by
  decide +kernel
def t24753 : CertTree := (.conflictDup 2 4 4 7)
theorem t24753_ok : checkTreeNode 11 72 8 [1,0,5,7,4,6,2,0,0,3] [] [] t24753 = true := by
  decide +kernel
def t24752 : CertTree := (.conflictDup 0 2 5 7)
theorem t24752_ok : checkTreeNode 11 72 8 [1,7,5,0,4,6,2,0,0,3] [] [] t24752 = true := by
  decide +kernel
def t24751 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t24751_ok : checkTreeNode 11 72 8 [1,0,5,0,4,6,2,0,0,3] [7] [] t24751 = true := by
  decide +kernel
def t24750 : CertTree := (.conflictDup 3 5 8 10)
theorem t24750_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,2,0,7,3] [] [] t24750 = true := by
  decide +kernel
def t24749 : CertTree := (.branch false t48892 [(1,t48893),(5,t48894),(8,t48895)])
theorem t24749_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,2,7,0,3] [] [] t24749 = true := by
  dsimp only [t24749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48892_ok,t48893_ok,t48894_ok,t48895_ok]
  decide +kernel
def t24748 : CertTree := (.conflictDup 2 4 4 6)
theorem t24748_ok : checkTreeNode 11 72 8 [1,0,5,6,4,7,2,0,0,3] [] [] t24748 = true := by
  decide +kernel
def t24747 : CertTree := (.dual 10000 [(323,p 0x555250722318a),(322,p 0x55525071e318a),(323,p 0x55325071e318a),(1613,p 0x55121071e318a),(967,p 0x1544841c398c)] [])
theorem t24747_ok : checkTreeNode 11 72 8 [1,7,5,6,4,0,2,0,0,3] [] [] t24747 = true := by
  decide +kernel
def t24746 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t24746_ok : checkTreeNode 11 72 8 [1,0,5,6,4,0,2,0,0,3] [7] [] t24746 = true := by
  decide +kernel
def t24745 : CertTree := (.branch false t48887 [(3,t48888),(5,t48889),(7,t48890),(8,t48891)])
theorem t24745_ok : checkTreeNode 11 72 8 [1,6,5,0,4,0,2,0,0,3] [] [] t24745 = true := by
  dsimp only [t24745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48887_ok,t48888_ok,t48889_ok,t48890_ok,t48891_ok]
  decide +kernel
def t24744 : CertTree := (.branch false t48882 [(2,t48883),(3,t48884),(5,t48885),(7,t48886)])
theorem t24744_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,2,0,7,3] [] [] t24744 = true := by
  dsimp only [t24744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48882_ok,t48883_ok,t48884_ok,t48885_ok,t48886_ok]
  decide +kernel
def t24743 : CertTree := (.branch false t48877 [(2,t48878),(3,t48879),(5,t48880),(8,t48881)])
theorem t24743_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,2,7,0,3] [] [] t24743 = true := by
  dsimp only [t24743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48877_ok,t48878_ok,t48879_ok,t48880_ok,t48881_ok]
  decide +kernel
def t24742 : CertTree := (.branch false t48872 [(2,t48873),(3,t48874),(7,t48875),(8,t48876)])
theorem t24742_ok : checkTreeNode 11 72 8 [1,5,0,0,4,7,2,0,0,3] [] [] t24742 = true := by
  dsimp only [t24742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48872_ok,t48873_ok,t48874_ok,t48875_ok,t48876_ok]
  decide +kernel
def t24741 : CertTree := (.branch false t48867 [(2,t48868),(5,t48869),(7,t48870),(8,t48871)])
theorem t24741_ok : checkTreeNode 11 72 8 [1,5,0,7,4,0,2,0,0,3] [] [] t24741 = true := by
  dsimp only [t24741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48867_ok,t48868_ok,t48869_ok,t48870_ok,t48871_ok]
  decide +kernel
def t24740 : CertTree := (.branch false t48862 [(3,t48863),(5,t48864),(7,t48865),(8,t48866)])
theorem t24740_ok : checkTreeNode 11 72 8 [1,5,7,0,4,0,2,0,0,3] [] [] t24740 = true := by
  dsimp only [t24740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48862_ok,t48863_ok,t48864_ok,t48865_ok,t48866_ok]
  decide +kernel
def t24739 : CertTree := (.dual 33 [(1,p 0x1554a41c990628f2c518828c2),(1,p 0x1554a41c890628f2c418820c2),(2,p 0x1554a41c88e628d2c418820c2),(1,p 0x1544841c78e62891c318818c2)] [])
theorem t24739_ok : checkTreeNode 11 72 8 [1,5,0,0,4,0,2,0,0,3] [7] [] t24739 = true := by
  decide +kernel
def t24738 : CertTree := (.dual 2 [(1,p 0x731848a1082)] [])
theorem t24738_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,2,7,5,3] [] [] t24738 = true := by
  decide +kernel
def t24737 : CertTree := (.advance 8 10 t48861)
theorem t24737_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,2,0,5,3] [] [] t24737 = true := by
  dsimp only [t24737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48861_ok]
  decide +kernel
def t24736 : CertTree := (.advance 8 10 t48860)
theorem t24736_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,2,0,5,3] [] [] t24736 = true := by
  dsimp only [t24736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48860_ok]
  decide +kernel
def t24735 : CertTree := (.conflictDup 0 2 8 10)
theorem t24735_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,2,0,5,3] [] [] t24735 = true := by
  decide +kernel
def t24734 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t24734_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,2,0,5,3] [7] [] t24734 = true := by
  decide +kernel
def t24733 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t24733_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,2,7,5,3] [] [] t24733 = true := by
  decide +kernel
def t24732 : CertTree := (.advance 8 10 t48859)
theorem t24732_ok : checkTreeNode 11 72 8 [1,0,6,4,0,7,2,0,5,3] [] [] t24732 = true := by
  dsimp only [t24732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48859_ok]
  decide +kernel
def t24731 : CertTree := (.advance 8 10 t48858)
theorem t24731_ok : checkTreeNode 11 72 8 [1,0,6,4,7,0,2,0,5,3] [] [] t24731 = true := by
  dsimp only [t24731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48858_ok]
  decide +kernel
def t24730 : CertTree := (.conflictDup 0 2 8 10)
theorem t24730_ok : checkTreeNode 11 72 8 [1,7,6,4,0,0,2,0,5,3] [] [] t24730 = true := by
  decide +kernel
def t24729 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t24729_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,2,0,5,3] [7] [] t24729 = true := by
  decide +kernel
def t24728 : CertTree := (.advance 8 10 t48857)
theorem t24728_ok : checkTreeNode 11 72 8 [1,6,0,4,0,0,2,0,5,3] [] [] t24728 = true := by
  dsimp only [t24728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48857_ok]
  decide +kernel
def t24727 : CertTree := (.branch false t48852 [(1,t48853),(2,t48854),(5,t48855),(8,t48856)])
theorem t24727_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,2,5,0,3] [] [] t24727 = true := by
  dsimp only [t24727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48852_ok,t48853_ok,t48854_ok,t48855_ok,t48856_ok]
  decide +kernel
def t24726 : CertTree := (.branch false t48847 [(1,t48848),(4,t48849),(5,t48850),(8,t48851)])
theorem t24726_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,2,5,0,3] [] [] t24726 = true := by
  dsimp only [t24726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48847_ok,t48848_ok,t48849_ok,t48850_ok,t48851_ok]
  decide +kernel
def t9960 : CertTree := (.branch false t24761 [(1,t24762),(3,t24763),(5,t24764),(7,t24765)])
theorem t9960_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,2,0,6,3] [] [] t9960 = true := by
  dsimp only [t9960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24761_ok,t24762_ok,t24763_ok,t24764_ok,t24765_ok]
  decide +kernel
def t9959 : CertTree := (.branch false t24756 [(1,t24757),(3,t24758),(5,t24759),(8,t24760)])
theorem t9959_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,2,6,0,3] [] [] t9959 = true := by
  dsimp only [t9959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24756_ok,t24757_ok,t24758_ok,t24759_ok,t24760_ok]
  decide +kernel
def t9958 : CertTree := (.branch false t24751 [(1,t24752),(3,t24753),(7,t24754),(8,t24755)])
theorem t9958_ok : checkTreeNode 11 72 7 [1,0,5,0,4,6,2,0,0,3] [] [] t9958 = true := by
  dsimp only [t9958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24751_ok,t24752_ok,t24753_ok,t24754_ok,t24755_ok]
  decide +kernel
def t9957 : CertTree := (.branch false t24746 [(1,t24747),(5,t24748),(7,t24749),(8,t24750)])
theorem t9957_ok : checkTreeNode 11 72 7 [1,0,5,6,4,0,2,0,0,3] [] [] t9957 = true := by
  dsimp only [t9957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24746_ok,t24747_ok,t24748_ok,t24749_ok,t24750_ok]
  decide +kernel
def t9956 : CertTree := (.advance 0 2 t24745)
theorem t9956_ok : checkTreeNode 11 72 7 [1,6,5,0,4,0,2,0,0,3] [] [] t9956 = true := by
  dsimp only [t9956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24745_ok]
  decide +kernel
def t9955 : CertTree := (.dual 9998 [(217,p 0x1554a41c990628f1883162882),(1087,p 0x1554a41c88e628d1483122082),(435,p 0xa90840f18c50e1882)] [])
theorem t9955_ok : checkTreeNode 11 72 7 [1,0,5,0,4,0,2,0,0,3] [6] [] t9955 = true := by
  decide +kernel
def t9954 : CertTree := (.branch false t24739 [(2,t24740),(3,t24741),(5,t24742),(7,t24743),(8,t24744)])
theorem t9954_ok : checkTreeNode 11 72 7 [1,5,0,0,4,0,2,0,0,3] [] [] t9954 = true := by
  dsimp only [t9954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24739_ok,t24740_ok,t24741_ok,t24742_ok,t24743_ok,t24744_ok]
  decide +kernel
def t9953 : CertTree := (.conflictDup 6 8 8 10)
theorem t9953_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,2,6,5,3] [] [] t9953 = true := by
  decide +kernel
def t9952 : CertTree := (.conflictDup 5 7 8 10)
theorem t9952_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,2,0,5,3] [] [] t9952 = true := by
  decide +kernel
def t9951 : CertTree := (.branch false t24734 [(1,t24735),(2,t24736),(5,t24737),(7,t24738)])
theorem t9951_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,2,0,5,3] [] [] t9951 = true := by
  dsimp only [t9951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24734_ok,t24735_ok,t24736_ok,t24737_ok,t24738_ok]
  decide +kernel
def t9950 : CertTree := (.branch false t24729 [(1,t24730),(4,t24731),(5,t24732),(7,t24733)])
theorem t9950_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,2,0,5,3] [] [] t9950 = true := by
  dsimp only [t9950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24729_ok,t24730_ok,t24731_ok,t24732_ok,t24733_ok]
  decide +kernel
def t9949 : CertTree := (.advance 0 2 t24728)
theorem t9949_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,2,0,5,3] [] [] t9949 = true := by
  dsimp only [t9949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24728_ok]
  decide +kernel
def t9948 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t9948_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,2,0,5,3] [6] [] t9948 = true := by
  decide +kernel
def t9947 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t9947_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,2,5,6,3] [] [] t9947 = true := by
  decide +kernel
def t9946 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t9946_ok : checkTreeNode 11 72 7 [1,0,0,4,0,6,2,5,0,3] [] [] t9946 = true := by
  decide +kernel
def t9945 : CertTree := (.advance 6 8 t24727)
theorem t9945_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,2,5,0,3] [] [] t9945 = true := by
  dsimp only [t9945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24727_ok]
  decide +kernel
def t9944 : CertTree := (.advance 6 8 t24726)
theorem t9944_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,2,5,0,3] [] [] t9944 = true := by
  dsimp only [t9944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24726_ok]
  decide +kernel
def t9943 : CertTree := (.conflictDup 0 2 6 8)
theorem t9943_ok : checkTreeNode 11 72 7 [1,6,0,4,0,0,2,5,0,3] [] [] t9943 = true := by
  decide +kernel
def t9942 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9942_ok : checkTreeNode 11 72 7 [1,0,0,4,0,0,2,5,0,3] [6] [] t9942 = true := by
  decide +kernel
def t3078 : CertTree := (.branch false t9955 [(1,t9956),(3,t9957),(5,t9958),(7,t9959),(8,t9960)])
theorem t3078_ok : checkTreeNode 11 72 6 [1,0,5,0,4,0,2,0,0,3] [] [] t3078 = true := by
  dsimp only [t3078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9955_ok,t9956_ok,t9957_ok,t9958_ok,t9959_ok,t9960_ok]
  decide +kernel
def t3077 : CertTree := (.advance 0 2 t9954)
theorem t3077_ok : checkTreeNode 11 72 6 [1,5,0,0,4,0,2,0,0,3] [] [] t3077 = true := by
  dsimp only [t3077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9954_ok]
  decide +kernel
def t3076 : CertTree := (.dual 10002 [(1364,p 0x2aa9483911cc51a5922082),(454,p 0xa90840f18c51238a1082),(455,p 0x525218c60a1082)] [])
theorem t3076_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,2,0,0,3] [5] [] t3076 = true := by
  decide +kernel
def t3075 : CertTree := (.branch false t9948 [(1,t9949),(2,t9950),(4,t9951),(5,t9952),(7,t9953)])
theorem t3075_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,2,0,5,3] [] [] t3075 = true := by
  dsimp only [t3075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9948_ok,t9949_ok,t9950_ok,t9951_ok,t9952_ok,t9953_ok]
  decide +kernel
def t3074 : CertTree := (.branch false t9942 [(1,t9943),(2,t9944),(4,t9945),(5,t9946),(8,t9947)])
theorem t3074_ok : checkTreeNode 11 72 6 [1,0,0,4,0,0,2,5,0,3] [] [] t3074 = true := by
  dsimp only [t3074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9942_ok,t9943_ok,t9944_ok,t9945_ok,t9946_ok,t9947_ok]
  decide +kernel
end Pure11L72
