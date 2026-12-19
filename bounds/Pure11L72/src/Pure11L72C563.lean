import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224210 : CertTree := (.conflictDup 3 6 7 10)
theorem t224210_ok : checkTreeNode 11 72 15 [3,1,12,10,8,7,2,14,5,6] [] [] t224210 = true := by
  decide +kernel
def t224209 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224209_ok : checkTreeNode 11 72 15 [3,1,12,10,8,7,2,0,5,6] [14] [] t224209 = true := by
  decide +kernel
def t224208 : CertTree := (.conflictDup 3 6 7 10)
theorem t224208_ok : checkTreeNode 11 72 15 [3,1,12,8,10,7,2,14,5,6] [] [] t224208 = true := by
  decide +kernel
def t224207 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224207_ok : checkTreeNode 11 72 15 [3,1,12,8,10,7,2,0,5,6] [14] [] t224207 = true := by
  decide +kernel
def t216223 : CertTree := (.branch false t224209 [(7,t224210)])
theorem t216223_ok : checkTreeNode 11 72 14 [3,1,12,10,8,7,2,0,5,6] [] [] t216223 = true := by
  dsimp only [t216223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224209_ok,t224210_ok]
  decide +kernel
def t216222 : CertTree := (.branch false t224207 [(7,t224208)])
theorem t216222_ok : checkTreeNode 11 72 14 [3,1,12,8,10,7,2,0,5,6] [] [] t216222 = true := by
  dsimp only [t216222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224207_ok,t224208_ok]
  decide +kernel
def t216221 : CertTree := (.conflictDup 2 4 7 9)
theorem t216221_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,2,13,5,6] [] [] t216221 = true := by
  decide +kernel
def t216220 : CertTree := (.conflictDup 0 4 4 7)
theorem t216220_ok : checkTreeNode 11 72 14 [3,1,8,10,7,13,2,0,5,6] [] [] t216220 = true := by
  decide +kernel
def t216219 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216219_ok : checkTreeNode 11 72 14 [3,1,8,10,7,0,2,0,5,6] [13] [] t216219 = true := by
  decide +kernel
def t216218 : CertTree := (.conflictDup 1 4 6 9)
theorem t216218_ok : checkTreeNode 11 72 14 [3,1,10,9,0,6,2,13,5,7] [] [] t216218 = true := by
  decide +kernel
def t216217 : CertTree := (.conflictDup 2 4 4 6)
theorem t216217_ok : checkTreeNode 11 72 14 [3,1,10,9,13,6,2,0,5,7] [] [] t216217 = true := by
  decide +kernel
def t216216 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216216_ok : checkTreeNode 11 72 14 [3,1,10,9,0,6,2,0,5,7] [13] [] t216216 = true := by
  decide +kernel
def t199823 : CertTree := (.conflictDup 4 7 7 9)
theorem t199823_ok : checkTreeNode 11 72 13 [3,1,0,10,8,7,2,12,5,6] [] [] t199823 = true := by
  decide +kernel
def t199822 : CertTree := (.advance 1 3 t216223)
theorem t199822_ok : checkTreeNode 11 72 13 [3,1,12,10,8,7,2,0,5,6] [] [] t199822 = true := by
  dsimp only [t199822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216223_ok]
  decide +kernel
def t199821 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199821_ok : checkTreeNode 11 72 13 [3,1,0,10,8,7,2,0,5,6] [12] [] t199821 = true := by
  decide +kernel
def t199820 : CertTree := (.conflictDup 4 6 7 9)
theorem t199820_ok : checkTreeNode 11 72 13 [3,1,0,8,10,7,2,12,5,6] [] [] t199820 = true := by
  decide +kernel
def t199819 : CertTree := (.advance 1 3 t216222)
theorem t199819_ok : checkTreeNode 11 72 13 [3,1,12,8,10,7,2,0,5,6] [] [] t199819 = true := by
  dsimp only [t199819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216222_ok]
  decide +kernel
def t199818 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199818_ok : checkTreeNode 11 72 13 [3,1,0,8,10,7,2,0,5,6] [12] [] t199818 = true := by
  decide +kernel
def t199817 : CertTree := (.conflictDup 4 6 7 10)
theorem t199817_ok : checkTreeNode 11 72 13 [3,1,0,9,7,12,2,8,5,6] [] [] t199817 = true := by
  decide +kernel
def t199816 : CertTree := (.conflictDup 1 3 7 9)
theorem t199816_ok : checkTreeNode 11 72 13 [3,1,12,9,7,0,2,8,5,6] [] [] t199816 = true := by
  decide +kernel
def t199815 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199815_ok : checkTreeNode 11 72 13 [3,1,0,9,7,0,2,8,5,6] [12] [] t199815 = true := by
  decide +kernel
def t199814 : CertTree := (.conflictDup 4 7 7 9)
theorem t199814_ok : checkTreeNode 11 72 13 [3,1,0,9,7,8,2,12,5,6] [] [] t199814 = true := by
  decide +kernel
def t199813 : CertTree := (.conflictDup 0 3 3 5)
theorem t199813_ok : checkTreeNode 11 72 13 [3,1,12,9,7,8,2,0,5,6] [] [] t199813 = true := by
  decide +kernel
def t199812 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199812_ok : checkTreeNode 11 72 13 [3,1,0,9,7,8,2,0,5,6] [12] [] t199812 = true := by
  decide +kernel
def t199811 : CertTree := (.branch false t216219 [(5,t216220),(7,t216221)])
theorem t199811_ok : checkTreeNode 11 72 13 [3,1,8,10,7,0,2,0,5,6] [] [] t199811 = true := by
  dsimp only [t199811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216219_ok,t216220_ok,t216221_ok]
  decide +kernel
def t199810 : CertTree := (.conflictDup 4 6 6 10)
theorem t199810_ok : checkTreeNode 11 72 13 [3,1,0,7,9,12,2,8,5,6] [] [] t199810 = true := by
  decide +kernel
def t199809 : CertTree := (.conflictDup 2 4 7 10)
theorem t199809_ok : checkTreeNode 11 72 13 [3,1,12,7,9,0,2,8,5,6] [] [] t199809 = true := by
  decide +kernel
def t199808 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199808_ok : checkTreeNode 11 72 13 [3,1,0,7,9,0,2,8,5,6] [12] [] t199808 = true := by
  decide +kernel
def t199807 : CertTree := (.conflictDup 4 6 7 9)
theorem t199807_ok : checkTreeNode 11 72 13 [3,1,0,7,9,8,2,12,5,6] [] [] t199807 = true := by
  decide +kernel
def t199806 : CertTree := (.conflictDup 2 4 4 7)
theorem t199806_ok : checkTreeNode 11 72 13 [3,1,12,7,9,8,2,0,5,6] [] [] t199806 = true := by
  decide +kernel
def t199805 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199805_ok : checkTreeNode 11 72 13 [3,1,0,7,9,8,2,0,5,6] [12] [] t199805 = true := by
  decide +kernel
def t199804 : CertTree := (.branch false t216216 [(4,t216217),(7,t216218)])
theorem t199804_ok : checkTreeNode 11 72 13 [3,1,10,9,0,6,2,0,5,7] [] [] t199804 = true := by
  dsimp only [t199804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216216_ok,t216217_ok,t216218_ok]
  decide +kernel
def t172623 : CertTree := (.branch false t199821 [(2,t199822),(7,t199823)])
theorem t172623_ok : checkTreeNode 11 72 12 [3,1,0,10,8,7,2,0,5,6] [] [] t172623 = true := by
  dsimp only [t172623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199821_ok,t199822_ok,t199823_ok]
  decide +kernel
def t172622 : CertTree := (.branch false t199818 [(2,t199819),(7,t199820)])
theorem t172622_ok : checkTreeNode 11 72 12 [3,1,0,8,10,7,2,0,5,6] [] [] t172622 = true := by
  dsimp only [t172622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199818_ok,t199819_ok,t199820_ok]
  decide +kernel
def t172621 : CertTree := (.branch false t199815 [(2,t199816),(5,t199817)])
theorem t172621_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,2,8,5,6] [] [] t172621 = true := by
  dsimp only [t172621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199815_ok,t199816_ok,t199817_ok]
  decide +kernel
def t172620 : CertTree := (.branch false t199812 [(2,t199813),(7,t199814)])
theorem t172620_ok : checkTreeNode 11 72 12 [3,1,0,9,7,8,2,0,5,6] [] [] t172620 = true := by
  dsimp only [t172620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199812_ok,t199813_ok,t199814_ok]
  decide +kernel
def t172619 : CertTree := (.advance 0 3 t199811)
theorem t172619_ok : checkTreeNode 11 72 12 [3,1,8,10,7,0,2,0,5,6] [] [] t172619 = true := by
  dsimp only [t172619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199811_ok]
  decide +kernel
def t172618 : CertTree := (.branch false t199808 [(2,t199809),(5,t199810)])
theorem t172618_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,2,8,5,6] [] [] t172618 = true := by
  dsimp only [t172618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199808_ok,t199809_ok,t199810_ok]
  decide +kernel
def t172617 : CertTree := (.branch false t199805 [(2,t199806),(7,t199807)])
theorem t172617_ok : checkTreeNode 11 72 12 [3,1,0,7,9,8,2,0,5,6] [] [] t172617 = true := by
  dsimp only [t172617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199805_ok,t199806_ok,t199807_ok]
  decide +kernel
def t172616 : CertTree := (.conflictDup 3 6 6 10)
theorem t172616_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,2,11,5,7] [] [] t172616 = true := by
  decide +kernel
def t172615 : CertTree := (.conflictDup 1 3 8 10)
theorem t172615_ok : checkTreeNode 11 72 12 [3,1,11,10,9,6,2,0,5,7] [] [] t172615 = true := by
  decide +kernel
def t172614 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172614_ok : checkTreeNode 11 72 12 [3,1,0,10,9,6,2,0,5,7] [11] [] t172614 = true := by
  decide +kernel
def t172613 : CertTree := (.conflictDup 4 6 7 9)
theorem t172613_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,2,11,5,7] [] [] t172613 = true := by
  decide +kernel
def t172612 : CertTree := (.conflictDup 1 3 8 10)
theorem t172612_ok : checkTreeNode 11 72 12 [3,1,11,9,10,6,2,0,5,7] [] [] t172612 = true := by
  decide +kernel
def t172611 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172611_ok : checkTreeNode 11 72 12 [3,1,0,9,10,6,2,0,5,7] [11] [] t172611 = true := by
  decide +kernel
def t172610 : CertTree := (.advance 8 10 t199804)
theorem t172610_ok : checkTreeNode 11 72 12 [3,1,10,9,0,6,2,0,5,7] [] [] t172610 = true := by
  dsimp only [t172610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199804_ok]
  decide +kernel
def t172609 : CertTree := (.conflictDup 3 6 7 10)
theorem t172609_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,2,11,5,7] [] [] t172609 = true := by
  decide +kernel
def t172608 : CertTree := (.conflictDup 1 3 8 10)
theorem t172608_ok : checkTreeNode 11 72 12 [3,1,11,9,6,8,2,0,5,7] [] [] t172608 = true := by
  decide +kernel
def t172607 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172607_ok : checkTreeNode 11 72 12 [3,1,0,9,6,8,2,0,5,7] [11] [] t172607 = true := by
  decide +kernel
def t172606 : CertTree := (.conflictDup 3 6 7 10)
theorem t172606_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,2,11,5,7] [] [] t172606 = true := by
  decide +kernel
def t172605 : CertTree := (.conflictDup 1 3 8 10)
theorem t172605_ok : checkTreeNode 11 72 12 [3,1,11,6,9,8,2,0,5,7] [] [] t172605 = true := by
  decide +kernel
def t172604 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172604_ok : checkTreeNode 11 72 12 [3,1,0,6,9,8,2,0,5,7] [11] [] t172604 = true := by
  decide +kernel
def t137561 : CertTree := (.conflictDup 4 6 7 9)
theorem t137561_ok : checkTreeNode 11 72 11 [3,1,0,0,8,7,2,10,5,6] [] [] t137561 = true := by
  decide +kernel
def t137560 : CertTree := (.advance 8 10 t172623)
theorem t137560_ok : checkTreeNode 11 72 11 [3,1,0,10,8,7,2,0,5,6] [] [] t137560 = true := by
  dsimp only [t137560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172623_ok]
  decide +kernel
def t137559 : CertTree := (.conflictDup 1 3 8 10)
theorem t137559_ok : checkTreeNode 11 72 11 [3,1,10,0,8,7,2,0,5,6] [] [] t137559 = true := by
  decide +kernel
def t137558 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137558_ok : checkTreeNode 11 72 11 [3,1,0,0,8,7,2,0,5,6] [10] [] t137558 = true := by
  decide +kernel
def t137557 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t137557_ok : checkTreeNode 11 72 11 [3,1,0,8,0,7,2,10,5,6] [] [] t137557 = true := by
  decide +kernel
def t137556 : CertTree := (.advance 8 10 t172622)
theorem t137556_ok : checkTreeNode 11 72 11 [3,1,0,8,10,7,2,0,5,6] [] [] t137556 = true := by
  dsimp only [t137556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172622_ok]
  decide +kernel
def t137555 : CertTree := (.conflictDup 1 3 8 10)
theorem t137555_ok : checkTreeNode 11 72 11 [3,1,10,8,0,7,2,0,5,6] [] [] t137555 = true := by
  decide +kernel
def t137554 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137554_ok : checkTreeNode 11 72 11 [3,1,0,8,0,7,2,0,5,6] [10] [] t137554 = true := by
  decide +kernel
def t137553 : CertTree := (.advance 8 10 t172621)
theorem t137553_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,2,8,5,6] [] [] t137553 = true := by
  dsimp only [t137553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172621_ok]
  decide +kernel
def t137552 : CertTree := (.advance 8 10 t172620)
theorem t137552_ok : checkTreeNode 11 72 11 [3,1,0,9,7,8,2,0,5,6] [] [] t137552 = true := by
  dsimp only [t137552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172620_ok]
  decide +kernel
def t137551 : CertTree := (.conflictDup 0 3 6 8)
theorem t137551_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,2,10,5,6] [] [] t137551 = true := by
  decide +kernel
def t137550 : CertTree := (.conflictDup 0 3 5 7)
theorem t137550_ok : checkTreeNode 11 72 11 [3,1,8,0,7,10,2,0,5,6] [] [] t137550 = true := by
  decide +kernel
def t137549 : CertTree := (.advance 8 10 t172619)
theorem t137549_ok : checkTreeNode 11 72 11 [3,1,8,10,7,0,2,0,5,6] [] [] t137549 = true := by
  dsimp only [t137549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172619_ok]
  decide +kernel
def t137548 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t137548_ok : checkTreeNode 11 72 11 [3,1,8,0,7,0,2,0,5,6] [10] [] t137548 = true := by
  decide +kernel
def t137547 : CertTree := (.advance 8 10 t172618)
theorem t137547_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,2,8,5,6] [] [] t137547 = true := by
  dsimp only [t137547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172618_ok]
  decide +kernel
def t137546 : CertTree := (.advance 8 10 t172617)
theorem t137546_ok : checkTreeNode 11 72 11 [3,1,0,7,9,8,2,0,5,6] [] [] t137546 = true := by
  dsimp only [t137546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172617_ok]
  decide +kernel
def t137545 : CertTree := (.conflictDup 6 8 8 10)
theorem t137545_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,2,10,5,7] [] [] t137545 = true := by
  decide +kernel
def t137544 : CertTree := (.branch false t172614 [(2,t172615),(7,t172616)])
theorem t137544_ok : checkTreeNode 11 72 11 [3,1,0,10,9,6,2,0,5,7] [] [] t137544 = true := by
  dsimp only [t137544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172614_ok,t172615_ok,t172616_ok]
  decide +kernel
def t137543 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t137543_ok : checkTreeNode 11 72 11 [3,1,10,0,9,6,2,0,5,7] [] [] t137543 = true := by
  decide +kernel
def t137542 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t137542_ok : checkTreeNode 11 72 11 [3,1,0,0,9,6,2,0,5,7] [10] [] t137542 = true := by
  decide +kernel
def t137541 : CertTree := (.conflictDup 6 8 8 10)
theorem t137541_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,2,10,5,7] [] [] t137541 = true := by
  decide +kernel
def t137540 : CertTree := (.branch false t172611 [(2,t172612),(7,t172613)])
theorem t137540_ok : checkTreeNode 11 72 11 [3,1,0,9,10,6,2,0,5,7] [] [] t137540 = true := by
  dsimp only [t137540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172611_ok,t172612_ok,t172613_ok]
  decide +kernel
def t137539 : CertTree := (.advance 1 3 t172610)
theorem t137539_ok : checkTreeNode 11 72 11 [3,1,10,9,0,6,2,0,5,7] [] [] t137539 = true := by
  dsimp only [t137539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172610_ok]
  decide +kernel
def t137538 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137538_ok : checkTreeNode 11 72 11 [3,1,0,9,0,6,2,0,5,7] [10] [] t137538 = true := by
  decide +kernel
def t137537 : CertTree := (.branch false t172607 [(2,t172608),(7,t172609)])
theorem t137537_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,2,0,5,7] [] [] t137537 = true := by
  dsimp only [t137537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172607_ok,t172608_ok,t172609_ok]
  decide +kernel
def t137536 : CertTree := (.conflictDup 6 8 8 10)
theorem t137536_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,2,10,5,7] [] [] t137536 = true := by
  decide +kernel
def t137535 : CertTree := (.conflictDup 1 3 5 7)
theorem t137535_ok : checkTreeNode 11 72 11 [3,1,10,8,6,9,2,0,5,7] [] [] t137535 = true := by
  decide +kernel
def t137534 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t137534_ok : checkTreeNode 11 72 11 [3,1,0,8,6,9,2,0,5,7] [10] [] t137534 = true := by
  decide +kernel
def t137533 : CertTree := (.branch false t172604 [(2,t172605),(7,t172606)])
theorem t137533_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,2,0,5,7] [] [] t137533 = true := by
  dsimp only [t137533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172604_ok,t172605_ok,t172606_ok]
  decide +kernel
def t137532 : CertTree := (.conflictDup 6 8 8 10)
theorem t137532_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,2,10,5,7] [] [] t137532 = true := by
  decide +kernel
def t137531 : CertTree := (.conflictDup 1 3 5 7)
theorem t137531_ok : checkTreeNode 11 72 11 [3,1,10,6,8,9,2,0,5,7] [] [] t137531 = true := by
  decide +kernel
def t137530 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t137530_ok : checkTreeNode 11 72 11 [3,1,0,6,8,9,2,0,5,7] [10] [] t137530 = true := by
  decide +kernel
def t98748 : CertTree := (.branch false t137558 [(2,t137559),(3,t137560),(7,t137561)])
theorem t98748_ok : checkTreeNode 11 72 10 [3,1,0,0,8,7,2,0,5,6] [] [] t98748 = true := by
  dsimp only [t98748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137558_ok,t137559_ok,t137560_ok,t137561_ok]
  decide +kernel
def t98747 : CertTree := (.branch false t137554 [(2,t137555),(4,t137556),(7,t137557)])
theorem t98747_ok : checkTreeNode 11 72 10 [3,1,0,8,0,7,2,0,5,6] [] [] t98747 = true := by
  dsimp only [t98747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137554_ok,t137555_ok,t137556_ok,t137557_ok]
  decide +kernel
def t98746 : CertTree := (.conflictDup 5 7 8 10)
theorem t98746_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,2,8,5,6] [] [] t98746 = true := by
  decide +kernel
def t98745 : CertTree := (.advance 6 8 t137553)
theorem t98745_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,2,8,5,6] [] [] t98745 = true := by
  dsimp only [t98745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137553_ok]
  decide +kernel
def t98744 : CertTree := (.conflictDup 0 3 7 9)
theorem t98744_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,2,8,5,6] [] [] t98744 = true := by
  decide +kernel
def t98743 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98743_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,2,8,5,6] [9] [] t98743 = true := by
  decide +kernel
def t98742 : CertTree := (.conflictDup 6 8 8 10)
theorem t98742_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,2,9,5,6] [] [] t98742 = true := by
  decide +kernel
def t98741 : CertTree := (.advance 5 7 t137552)
theorem t98741_ok : checkTreeNode 11 72 10 [3,1,0,9,7,8,2,0,5,6] [] [] t98741 = true := by
  dsimp only [t98741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137552_ok]
  decide +kernel
def t98740 : CertTree := (.conflictDup 1 3 5 7)
theorem t98740_ok : checkTreeNode 11 72 10 [3,1,9,0,7,8,2,0,5,6] [] [] t98740 = true := by
  decide +kernel
def t98739 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t98739_ok : checkTreeNode 11 72 10 [3,1,0,0,7,8,2,0,5,6] [9] [] t98739 = true := by
  decide +kernel
def t98738 : CertTree := (.conflictDup 6 8 8 10)
theorem t98738_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,2,9,5,6] [] [] t98738 = true := by
  decide +kernel
def t98737 : CertTree := (.conflictDup 5 7 8 10)
theorem t98737_ok : checkTreeNode 11 72 10 [3,1,0,8,7,9,2,0,5,6] [] [] t98737 = true := by
  decide +kernel
def t98736 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t98736_ok : checkTreeNode 11 72 10 [3,1,9,8,7,0,2,0,5,6] [] [] t98736 = true := by
  decide +kernel
def t98735 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98735_ok : checkTreeNode 11 72 10 [3,1,0,8,7,0,2,0,5,6] [9] [] t98735 = true := by
  decide +kernel
def t98734 : CertTree := (.branch false t137548 [(3,t137549),(5,t137550),(7,t137551)])
theorem t98734_ok : checkTreeNode 11 72 10 [3,1,8,0,7,0,2,0,5,6] [] [] t98734 = true := by
  dsimp only [t98734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137548_ok,t137549_ok,t137550_ok,t137551_ok]
  decide +kernel
def t98733 : CertTree := (.conflictDup 5 7 8 10)
theorem t98733_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,2,8,5,6] [] [] t98733 = true := by
  decide +kernel
def t98732 : CertTree := (.advance 6 8 t137547)
theorem t98732_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,2,8,5,6] [] [] t98732 = true := by
  dsimp only [t98732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137547_ok]
  decide +kernel
def t98731 : CertTree := (.conflictDup 0 3 7 9)
theorem t98731_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,2,8,5,6] [] [] t98731 = true := by
  decide +kernel
def t98730 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98730_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,2,8,5,6] [9] [] t98730 = true := by
  decide +kernel
def t98729 : CertTree := (.conflictDup 6 8 8 10)
theorem t98729_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,2,9,5,6] [] [] t98729 = true := by
  decide +kernel
def t98728 : CertTree := (.advance 5 7 t137546)
theorem t98728_ok : checkTreeNode 11 72 10 [3,1,0,7,9,8,2,0,5,6] [] [] t98728 = true := by
  dsimp only [t98728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137546_ok]
  decide +kernel
def t98727 : CertTree := (.conflictDup 1 3 5 7)
theorem t98727_ok : checkTreeNode 11 72 10 [3,1,9,7,0,8,2,0,5,6] [] [] t98727 = true := by
  decide +kernel
def t98726 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98726_ok : checkTreeNode 11 72 10 [3,1,0,7,0,8,2,0,5,6] [9] [] t98726 = true := by
  decide +kernel
def t98725 : CertTree := (.conflictDup 6 8 8 10)
theorem t98725_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,2,9,5,6] [] [] t98725 = true := by
  decide +kernel
def t98724 : CertTree := (.conflictDup 5 7 8 10)
theorem t98724_ok : checkTreeNode 11 72 10 [3,1,0,7,8,9,2,0,5,6] [] [] t98724 = true := by
  decide +kernel
def t98723 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t98723_ok : checkTreeNode 11 72 10 [3,1,9,7,8,0,2,0,5,6] [] [] t98723 = true := by
  decide +kernel
def t98722 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98722_ok : checkTreeNode 11 72 10 [3,1,0,7,8,0,2,0,5,6] [9] [] t98722 = true := by
  decide +kernel
def t98721 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t98721_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,2,9,5,7] [] [] t98721 = true := by
  decide +kernel
def t98720 : CertTree := (.branch false t137542 [(2,t137543),(3,t137544),(7,t137545)])
theorem t98720_ok : checkTreeNode 11 72 10 [3,1,0,0,9,6,2,0,5,7] [] [] t98720 = true := by
  dsimp only [t98720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137542_ok,t137543_ok,t137544_ok,t137545_ok]
  decide +kernel
def t98719 : CertTree := (.branch false t137538 [(2,t137539),(4,t137540),(7,t137541)])
theorem t98719_ok : checkTreeNode 11 72 10 [3,1,0,9,0,6,2,0,5,7] [] [] t98719 = true := by
  dsimp only [t98719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137538_ok,t137539_ok,t137540_ok,t137541_ok]
  decide +kernel
def t98718 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98718_ok : checkTreeNode 11 72 10 [3,1,9,0,0,6,2,0,5,7] [] [] t98718 = true := by
  decide +kernel
def t98717 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98717_ok : checkTreeNode 11 72 10 [3,1,0,0,0,6,2,0,5,7] [9] [] t98717 = true := by
  decide +kernel
def t98716 : CertTree := (.conflictDup 4 6 6 9)
theorem t98716_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,2,8,5,7] [] [] t98716 = true := by
  decide +kernel
def t98715 : CertTree := (.conflictDup 3 5 6 9)
theorem t98715_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,2,8,5,7] [] [] t98715 = true := by
  decide +kernel
def t98714 : CertTree := (.conflictDup 0 3 7 9)
theorem t98714_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,2,8,5,7] [] [] t98714 = true := by
  decide +kernel
def t98713 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t98713_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,2,8,5,7] [9] [] t98713 = true := by
  decide +kernel
def t98712 : CertTree := (.conflictDup 4 6 7 9)
theorem t98712_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,2,9,5,7] [] [] t98712 = true := by
  decide +kernel
def t98711 : CertTree := (.advance 5 7 t137537)
theorem t98711_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,2,0,5,7] [] [] t98711 = true := by
  dsimp only [t98711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137537_ok]
  decide +kernel
def t98710 : CertTree := (.conflictDup 1 3 5 7)
theorem t98710_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,2,0,5,7] [] [] t98710 = true := by
  decide +kernel
def t98709 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t98709_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,2,0,5,7] [9] [] t98709 = true := by
  decide +kernel
def t98708 : CertTree := (.conflictDup 3 5 7 9)
theorem t98708_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,2,9,5,7] [] [] t98708 = true := by
  decide +kernel
def t98707 : CertTree := (.branch false t137534 [(2,t137535),(7,t137536)])
theorem t98707_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,2,0,5,7] [] [] t98707 = true := by
  dsimp only [t98707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137534_ok,t137535_ok,t137536_ok]
  decide +kernel
def t98706 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t98706_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,2,0,5,7] [] [] t98706 = true := by
  decide +kernel
def t98705 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98705_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,2,0,5,7] [9] [] t98705 = true := by
  decide +kernel
def t98704 : CertTree := (.dual 10002 [(196,p 0x2641483c718838c2),(588,p 0x1e394824418820c2),(589,p 0x1e314824418820c2)] [])
theorem t98704_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,2,8,5,7] [] [] t98704 = true := by
  decide +kernel
def t98703 : CertTree := (.conflictDup 3 5 6 9)
theorem t98703_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,2,8,5,7] [] [] t98703 = true := by
  decide +kernel
def t98702 : CertTree := (.conflictDup 0 3 7 9)
theorem t98702_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,2,8,5,7] [] [] t98702 = true := by
  decide +kernel
def t98701 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98701_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,2,8,5,7] [9] [] t98701 = true := by
  decide +kernel
def t98700 : CertTree := (.dual 10002 [(196,p 0x2641483c718838c2),(588,p 0x1e394824418820c2),(589,p 0x1e314824418820c2)] [])
theorem t98700_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,2,9,5,7] [] [] t98700 = true := by
  decide +kernel
def t98699 : CertTree := (.advance 5 7 t137533)
theorem t98699_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,2,0,5,7] [] [] t98699 = true := by
  dsimp only [t98699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137533_ok]
  decide +kernel
def t98698 : CertTree := (.conflictDup 1 3 5 7)
theorem t98698_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,2,0,5,7] [] [] t98698 = true := by
  decide +kernel
def t98697 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98697_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,2,0,5,7] [9] [] t98697 = true := by
  decide +kernel
def t98696 : CertTree := (.conflictDup 3 5 7 9)
theorem t98696_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,2,9,5,7] [] [] t98696 = true := by
  decide +kernel
def t98695 : CertTree := (.branch false t137530 [(2,t137531),(7,t137532)])
theorem t98695_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,2,0,5,7] [] [] t98695 = true := by
  dsimp only [t98695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137530_ok,t137531_ok,t137532_ok]
  decide +kernel
def t98694 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t98694_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,2,0,5,7] [] [] t98694 = true := by
  decide +kernel
def t98693 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t98693_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,2,0,5,7] [9] [] t98693 = true := by
  decide +kernel
def t60718 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t60718_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,2,8,5,6] [] [] t60718 = true := by
  decide +kernel
def t60717 : CertTree := (.advance 5 7 t98748)
theorem t60717_ok : checkTreeNode 11 72 9 [3,1,0,0,8,7,2,0,5,6] [] [] t60717 = true := by
  dsimp only [t60717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98748_ok]
  decide +kernel
def t60716 : CertTree := (.advance 5 7 t98747)
theorem t60716_ok : checkTreeNode 11 72 9 [3,1,0,8,0,7,2,0,5,6] [] [] t60716 = true := by
  dsimp only [t60716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98747_ok]
  decide +kernel
def t60715 : CertTree := (.conflictDup 1 3 5 7)
theorem t60715_ok : checkTreeNode 11 72 9 [3,1,8,0,0,7,2,0,5,6] [] [] t60715 = true := by
  decide +kernel
def t60714 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t60714_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,2,0,5,6] [8] [] t60714 = true := by
  decide +kernel
def t60713 : CertTree := (.branch false t98743 [(2,t98744),(3,t98745),(5,t98746)])
theorem t60713_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,2,8,5,6] [] [] t60713 = true := by
  dsimp only [t60713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98743_ok,t98744_ok,t98745_ok,t98746_ok]
  decide +kernel
def t60712 : CertTree := (.branch false t98739 [(2,t98740),(3,t98741),(7,t98742)])
theorem t60712_ok : checkTreeNode 11 72 9 [3,1,0,0,7,8,2,0,5,6] [] [] t60712 = true := by
  dsimp only [t60712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98739_ok,t98740_ok,t98741_ok,t98742_ok]
  decide +kernel
def t60711 : CertTree := (.branch false t98735 [(2,t98736),(5,t98737),(7,t98738)])
theorem t60711_ok : checkTreeNode 11 72 9 [3,1,0,8,7,0,2,0,5,6] [] [] t60711 = true := by
  dsimp only [t60711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98735_ok,t98736_ok,t98737_ok,t98738_ok]
  decide +kernel
def t60710 : CertTree := (.advance 1 3 t98734)
theorem t60710_ok : checkTreeNode 11 72 9 [3,1,8,0,7,0,2,0,5,6] [] [] t60710 = true := by
  dsimp only [t60710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98734_ok]
  decide +kernel
def t60709 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60709_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,2,0,5,6] [8] [] t60709 = true := by
  decide +kernel
def t60708 : CertTree := (.branch false t98730 [(2,t98731),(4,t98732),(5,t98733)])
theorem t60708_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,2,8,5,6] [] [] t60708 = true := by
  dsimp only [t60708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98730_ok,t98731_ok,t98732_ok,t98733_ok]
  decide +kernel
def t60707 : CertTree := (.branch false t98726 [(2,t98727),(4,t98728),(7,t98729)])
theorem t60707_ok : checkTreeNode 11 72 9 [3,1,0,7,0,8,2,0,5,6] [] [] t60707 = true := by
  dsimp only [t60707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98726_ok,t98727_ok,t98728_ok,t98729_ok]
  decide +kernel
def t60706 : CertTree := (.branch false t98722 [(2,t98723),(5,t98724),(7,t98725)])
theorem t60706_ok : checkTreeNode 11 72 9 [3,1,0,7,8,0,2,0,5,6] [] [] t60706 = true := by
  dsimp only [t60706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98722_ok,t98723_ok,t98724_ok,t98725_ok]
  decide +kernel
def t60705 : CertTree := (.dual 10000 [(3333,p 0x4c841c7962948),(3334,p 0x1a294a)] [])
theorem t60705_ok : checkTreeNode 11 72 9 [3,1,8,7,0,0,2,0,5,6] [] [] t60705 = true := by
  decide +kernel
def t60704 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60704_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,2,0,5,6] [8] [] t60704 = true := by
  decide +kernel
def t60703 : CertTree := (.branch false t98717 [(2,t98718),(3,t98719),(4,t98720),(7,t98721)])
theorem t60703_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,2,0,5,7] [] [] t60703 = true := by
  dsimp only [t60703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98717_ok,t98718_ok,t98719_ok,t98720_ok,t98721_ok]
  decide +kernel
def t60702 : CertTree := (.branch false t98713 [(2,t98714),(3,t98715),(5,t98716)])
theorem t60702_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,2,8,5,7] [] [] t60702 = true := by
  dsimp only [t60702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98713_ok,t98714_ok,t98715_ok,t98716_ok]
  decide +kernel
def t60701 : CertTree := (.branch false t98709 [(2,t98710),(3,t98711),(7,t98712)])
theorem t60701_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,2,0,5,7] [] [] t60701 = true := by
  dsimp only [t60701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98709_ok,t98710_ok,t98711_ok,t98712_ok]
  decide +kernel
def t60700 : CertTree := (.branch false t98705 [(2,t98706),(5,t98707),(7,t98708)])
theorem t60700_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,2,0,5,7] [] [] t60700 = true := by
  dsimp only [t60700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98705_ok,t98706_ok,t98707_ok,t98708_ok]
  decide +kernel
def t60699 : CertTree := (.conflictDup 0 3 8 10)
theorem t60699_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,2,0,5,7] [] [] t60699 = true := by
  decide +kernel
def t60698 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60698_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,2,0,5,7] [8] [] t60698 = true := by
  decide +kernel
def t60697 : CertTree := (.branch false t98701 [(2,t98702),(4,t98703),(5,t98704)])
theorem t60697_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,2,8,5,7] [] [] t60697 = true := by
  dsimp only [t60697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98701_ok,t98702_ok,t98703_ok,t98704_ok]
  decide +kernel
def t60696 : CertTree := (.branch false t98697 [(2,t98698),(4,t98699),(7,t98700)])
theorem t60696_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,2,0,5,7] [] [] t60696 = true := by
  dsimp only [t60696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98697_ok,t98698_ok,t98699_ok,t98700_ok]
  decide +kernel
def t60695 : CertTree := (.branch false t98693 [(2,t98694),(5,t98695),(7,t98696)])
theorem t60695_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,2,0,5,7] [] [] t60695 = true := by
  dsimp only [t60695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98693_ok,t98694_ok,t98695_ok,t98696_ok]
  decide +kernel
def t60694 : CertTree := (.conflictDup 0 3 8 10)
theorem t60694_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,2,0,5,7] [] [] t60694 = true := by
  decide +kernel
def t60693 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60693_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,2,0,5,7] [8] [] t60693 = true := by
  decide +kernel
def t30991 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t30991_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,2,7,5,6] [] [] t30991 = true := by
  decide +kernel
def t30990 : CertTree := (.branch false t60714 [(2,t60715),(3,t60716),(4,t60717),(7,t60718)])
theorem t30990_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,2,0,5,6] [] [] t30990 = true := by
  dsimp only [t30990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60714_ok,t60715_ok,t60716_ok,t60717_ok,t60718_ok]
  decide +kernel
def t30989 : CertTree := (.branch false t60709 [(2,t60710),(3,t60711),(5,t60712),(7,t60713)])
theorem t30989_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,2,0,5,6] [] [] t30989 = true := by
  dsimp only [t30989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60709_ok,t60710_ok,t60711_ok,t60712_ok,t60713_ok]
  decide +kernel
def t30988 : CertTree := (.branch false t60704 [(2,t60705),(4,t60706),(5,t60707),(7,t60708)])
theorem t30988_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,2,0,5,6] [] [] t30988 = true := by
  dsimp only [t30988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60704_ok,t60705_ok,t60706_ok,t60707_ok,t60708_ok]
  decide +kernel
def t30987 : CertTree := (.conflictDup 0 3 8 10)
theorem t30987_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,2,0,5,6] [] [] t30987 = true := by
  decide +kernel
def t30986 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t30986_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,2,0,5,6] [7] [] t30986 = true := by
  decide +kernel
def t30985 : CertTree := (.advance 5 7 t60703)
theorem t30985_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,2,0,5,7] [] [] t30985 = true := by
  dsimp only [t30985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60703_ok]
  decide +kernel
def t30984 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30984_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,2,7,5,0] [] [] t30984 = true := by
  decide +kernel
def t30983 : CertTree := (.dual 10006 [(233,p 0x1529492a520e29061482913c718838c2),(465,p 0x1529492a520e250610828f2c518820c2),(930,p 0x54a524990838b1c318818c2)] [])
theorem t30983_ok : checkTreeNode 11 72 8 [3,1,0,0,7,6,2,0,5,0] [] [] t30983 = true := by
  decide +kernel
def t30982 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30982_ok : checkTreeNode 11 72 8 [3,1,0,7,0,6,2,0,5,0] [] [] t30982 = true := by
  decide +kernel
def t30981 : CertTree := (.conflictDup 1 3 5 7)
theorem t30981_ok : checkTreeNode 11 72 8 [3,1,7,0,0,6,2,0,5,0] [] [] t30981 = true := by
  decide +kernel
def t30980 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t30980_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,2,0,5,0] [7] [] t30980 = true := by
  decide +kernel
def t30979 : CertTree := (.branch false t60698 [(2,t60699),(3,t60700),(5,t60701),(7,t60702)])
theorem t30979_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,2,0,5,7] [] [] t30979 = true := by
  dsimp only [t30979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60698_ok,t60699_ok,t60700_ok,t60701_ok,t60702_ok]
  decide +kernel
def t30978 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c990628d2c518820c2),(4,p 0xa94a48a52078c628b1c318818c2),(4,p 0xa5282108)] [])
theorem t30978_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,2,7,5,0] [] [] t30978 = true := by
  decide +kernel
def t30977 : CertTree := (.dual 10006 [(233,p 0x1529492a520e29061482913c718838c2),(465,p 0x1529492a520e250610828f2c518820c2),(930,p 0x54a524990838b1c318818c2)] [])
theorem t30977_ok : checkTreeNode 11 72 8 [3,1,0,0,6,7,2,0,5,0] [] [] t30977 = true := by
  decide +kernel
def t30976 : CertTree := (.dual 10000 [(741,p 0x1529492a520e4c931439882c518828c2),(370,p 0x1529492a520e44731439882c518828c2)] [])
theorem t30976_ok : checkTreeNode 11 72 8 [3,1,0,7,6,0,2,0,5,0] [] [] t30976 = true := by
  decide +kernel
def t30975 : CertTree := (.dual 4 [(1,p 0xa94a49325071e398a2c420c2104),(2,p 0x5294)] [])
theorem t30975_ok : checkTreeNode 11 72 8 [3,1,7,0,6,0,2,0,5,0] [] [] t30975 = true := by
  decide +kernel
def t30974 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30974_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,2,0,5,0] [7] [] t30974 = true := by
  decide +kernel
def t30973 : CertTree := (.branch false t60693 [(2,t60694),(4,t60695),(5,t60696),(7,t60697)])
theorem t30973_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,2,0,5,7] [] [] t30973 = true := by
  dsimp only [t30973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60693_ok,t60694_ok,t60695_ok,t60696_ok,t60697_ok]
  decide +kernel
def t30972 : CertTree := (.dual 8 [(1,p 0x15294914a40a51c99e39482c518820c2)] [])
theorem t30972_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,2,7,5,0] [] [] t30972 = true := by
  decide +kernel
def t30971 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e39482c518820c2)] [])
theorem t30971_ok : checkTreeNode 11 72 8 [3,1,0,6,0,7,2,0,5,0] [] [] t30971 = true := by
  decide +kernel
def t30970 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t30970_ok : checkTreeNode 11 72 8 [3,1,0,6,7,0,2,0,5,0] [] [] t30970 = true := by
  decide +kernel
def t30969 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t30969_ok : checkTreeNode 11 72 8 [3,1,7,6,0,0,2,0,5,0] [] [] t30969 = true := by
  decide +kernel
def t30968 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t30968_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,2,0,5,0] [7] [] t30968 = true := by
  decide +kernel
def t12933 : CertTree := (.branch false t30986 [(2,t30987),(3,t30988),(4,t30989),(5,t30990),(7,t30991)])
theorem t12933_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,2,0,5,6] [] [] t12933 = true := by
  dsimp only [t12933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30986_ok,t30987_ok,t30988_ok,t30989_ok,t30990_ok,t30991_ok]
  decide +kernel
def t12932 : CertTree := (.dual 10000 [(833,p 0x2a5292294814a3933cd24418820c2),(834,p 0x15294914a40f34b1c318818c2),(833,p 0x15294914a40f2cb1c318818c2),(1667,p 0x294a162108)] [])
theorem t12932_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,2,6,5,0] [] [] t12932 = true := by
  decide +kernel
def t12931 : CertTree := (.branch false t30980 [(2,t30981),(3,t30982),(4,t30983),(7,t30984),(9,t30985)])
theorem t12931_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,2,0,5,0] [] [] t12931 = true := by
  dsimp only [t12931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30980_ok,t30981_ok,t30982_ok,t30983_ok,t30984_ok,t30985_ok]
  decide +kernel
def t12930 : CertTree := (.branch false t30974 [(2,t30975),(3,t30976),(5,t30977),(7,t30978),(9,t30979)])
theorem t12930_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,2,0,5,0] [] [] t12930 = true := by
  dsimp only [t12930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30974_ok,t30975_ok,t30976_ok,t30977_ok,t30978_ok,t30979_ok]
  decide +kernel
def t12929 : CertTree := (.branch false t30968 [(2,t30969),(4,t30970),(5,t30971),(7,t30972),(9,t30973)])
theorem t12929_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,2,0,5,0] [] [] t12929 = true := by
  dsimp only [t12929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30968_ok,t30969_ok,t30970_ok,t30971_ok,t30972_ok,t30973_ok]
  decide +kernel
def t12928 : CertTree := (.dual 4 [(1,p 0x152949264a0e3cf2c420c2104),(2,p 0x5294)] [])
theorem t12928_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,2,0,5,0] [] [] t12928 = true := by
  decide +kernel
def t12927 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t12927_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,2,0,5,0] [6] [] t12927 = true := by
  decide +kernel
def t4191 : CertTree := (.dual 10002 [(483,p 0x55529282a9a268c41862083102),(827,p 0x55529282279a58841842082102),(69,p 0x55325282269a2108),(1518,p 0x154c94a089a294a),(69,p 0x55325281a294a),(3931,p 0x5294)] [])
theorem t4191_ok : checkTreeNode 11 72 6 [3,1,5,0,0,0,0,2,0,0] [] [] t4191 = true := by
  decide +kernel
def t4190 : CertTree := (.dual 30 [(1,p 0xaaa525055544f34518828c2),(2,p 0xaaa52505513cd2c418820c2),(2,p 0xaaa52503cf34b1c318818c2),(1,p 0x1529291e6962108),(9,p 0x5294)] [])
theorem t4190_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,0,2,0,0] [5] [] t4190 = true := by
  decide +kernel
def t4120 : CertTree := (.branch false t12927 [(2,t12928),(3,t12929),(4,t12930),(5,t12931),(7,t12932),(9,t12933)])
theorem t4120_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,2,0,5,0] [] [] t4120 = true := by
  dsimp only [t4120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12927_ok,t12928_ok,t12929_ok,t12930_ok,t12931_ok,t12932_ok,t12933_ok]
  decide +kernel
end Pure11L72
