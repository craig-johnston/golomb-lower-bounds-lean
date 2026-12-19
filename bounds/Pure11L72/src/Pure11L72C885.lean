import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224693 : CertTree := (.conflictDup 3 5 6 10)
theorem t224693_ok : checkTreeNode 11 72 15 [4,1,7,14,10,11,6,3,13,2] [] [] t224693 = true := by
  decide +kernel
def t224692 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224692_ok : checkTreeNode 11 72 15 [4,1,7,0,10,11,6,3,13,2] [14] [] t224692 = true := by
  decide +kernel
def t217494 : CertTree := (.conflictDup 1 3 7 10)
theorem t217494_ok : checkTreeNode 11 72 14 [6,1,13,4,11,10,8,9,3,2] [] [] t217494 = true := by
  decide +kernel
def t217493 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217493_ok : checkTreeNode 11 72 14 [6,1,0,4,11,10,8,9,3,2] [13] [] t217493 = true := by
  decide +kernel
def t217492 : CertTree := (.conflictDup 0 3 7 10)
theorem t217492_ok : checkTreeNode 11 72 14 [6,1,11,4,10,9,8,13,3,2] [] [] t217492 = true := by
  decide +kernel
def t217491 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t217491_ok : checkTreeNode 11 72 14 [6,1,11,4,10,9,8,0,3,2] [13] [] t217491 = true := by
  decide +kernel
def t217490 : CertTree := (.conflictDup 1 3 7 9)
theorem t217490_ok : checkTreeNode 11 72 14 [6,1,13,4,8,10,9,11,3,2] [] [] t217490 = true := by
  decide +kernel
def t217489 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t217489_ok : checkTreeNode 11 72 14 [6,1,0,4,8,10,9,11,3,2] [13] [] t217489 = true := by
  decide +kernel
def t217464 : CertTree := (.conflictDup 5 7 7 9)
theorem t217464_ok : checkTreeNode 11 72 14 [4,1,7,0,11,10,6,3,13,2] [] [] t217464 = true := by
  decide +kernel
def t217463 : CertTree := (.conflictDup 1 4 4 6)
theorem t217463_ok : checkTreeNode 11 72 14 [4,1,7,13,11,10,6,3,0,2] [] [] t217463 = true := by
  decide +kernel
def t217462 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217462_ok : checkTreeNode 11 72 14 [4,1,7,0,11,10,6,3,0,2] [13] [] t217462 = true := by
  decide +kernel
def t217461 : CertTree := (.branch false t224692 [(3,t224693)])
theorem t217461_ok : checkTreeNode 11 72 14 [4,1,7,0,10,11,6,3,13,2] [] [] t217461 = true := by
  dsimp only [t217461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224692_ok,t224693_ok]
  decide +kernel
def t217460 : CertTree := (.conflictDup 2 4 5 8)
theorem t217460_ok : checkTreeNode 11 72 14 [4,1,7,13,10,11,6,3,0,2] [] [] t217460 = true := by
  decide +kernel
def t217459 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t217459_ok : checkTreeNode 11 72 14 [4,1,7,0,10,11,6,3,0,2] [13] [] t217459 = true := by
  decide +kernel
def t202833 : CertTree := (.conflictDup 4 6 6 10)
theorem t202833_ok : checkTreeNode 11 72 13 [6,1,0,4,12,10,9,8,3,2] [] [] t202833 = true := by
  decide +kernel
def t202832 : CertTree := (.conflictDup 1 3 7 10)
theorem t202832_ok : checkTreeNode 11 72 13 [6,1,12,4,0,10,9,8,3,2] [] [] t202832 = true := by
  decide +kernel
def t202831 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202831_ok : checkTreeNode 11 72 13 [6,1,0,4,0,10,9,8,3,2] [12] [] t202831 = true := by
  decide +kernel
def t202830 : CertTree := (.conflictDup 4 6 6 10)
theorem t202830_ok : checkTreeNode 11 72 13 [6,1,0,4,10,12,9,8,3,2] [] [] t202830 = true := by
  decide +kernel
def t202829 : CertTree := (.conflictDup 1 3 7 10)
theorem t202829_ok : checkTreeNode 11 72 13 [6,1,12,4,10,0,9,8,3,2] [] [] t202829 = true := by
  decide +kernel
def t202828 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202828_ok : checkTreeNode 11 72 13 [6,1,0,4,10,0,9,8,3,2] [12] [] t202828 = true := by
  decide +kernel
def t202827 : CertTree := (.conflictDup 4 6 6 9)
theorem t202827_ok : checkTreeNode 11 72 13 [6,1,0,4,12,9,10,8,3,2] [] [] t202827 = true := by
  decide +kernel
def t202826 : CertTree := (.conflictDup 1 3 7 10)
theorem t202826_ok : checkTreeNode 11 72 13 [6,1,12,4,0,9,10,8,3,2] [] [] t202826 = true := by
  decide +kernel
def t202825 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202825_ok : checkTreeNode 11 72 13 [6,1,0,4,0,9,10,8,3,2] [12] [] t202825 = true := by
  decide +kernel
def t202824 : CertTree := (.conflictDup 3 6 6 9)
theorem t202824_ok : checkTreeNode 11 72 13 [6,1,0,4,10,9,12,8,3,2] [] [] t202824 = true := by
  decide +kernel
def t202823 : CertTree := (.conflictDup 1 3 7 10)
theorem t202823_ok : checkTreeNode 11 72 13 [6,1,12,4,10,9,0,8,3,2] [] [] t202823 = true := by
  decide +kernel
def t202822 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t202822_ok : checkTreeNode 11 72 13 [6,1,0,4,10,9,0,8,3,2] [12] [] t202822 = true := by
  decide +kernel
def t202821 : CertTree := (.branch false t217493 [(2,t217494)])
theorem t202821_ok : checkTreeNode 11 72 13 [6,1,0,4,11,10,8,9,3,2] [] [] t202821 = true := by
  dsimp only [t202821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217493_ok,t217494_ok]
  decide +kernel
def t202820 : CertTree := (.branch false t217491 [(7,t217492)])
theorem t202820_ok : checkTreeNode 11 72 13 [6,1,11,4,10,9,8,0,3,2] [] [] t202820 = true := by
  dsimp only [t202820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217491_ok,t217492_ok]
  decide +kernel
def t202819 : CertTree := (.conflictDup 0 3 7 10)
theorem t202819_ok : checkTreeNode 11 72 13 [6,1,10,4,9,0,8,12,3,2] [] [] t202819 = true := by
  decide +kernel
def t202818 : CertTree := (.conflictDup 0 4 4 6)
theorem t202818_ok : checkTreeNode 11 72 13 [6,1,10,4,9,12,8,0,3,2] [] [] t202818 = true := by
  decide +kernel
def t202817 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t202817_ok : checkTreeNode 11 72 13 [6,1,10,4,9,0,8,0,3,2] [12] [] t202817 = true := by
  decide +kernel
def t202816 : CertTree := (.branch false t217489 [(2,t217490)])
theorem t202816_ok : checkTreeNode 11 72 13 [6,1,0,4,8,10,9,11,3,2] [] [] t202816 = true := by
  dsimp only [t202816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217489_ok,t217490_ok]
  decide +kernel
def t202779 : CertTree := (.conflictDup 0 3 7 9)
theorem t202779_ok : checkTreeNode 11 72 13 [4,1,10,8,0,7,6,3,12,2] [] [] t202779 = true := by
  decide +kernel
def t202778 : CertTree := (.conflictDup 1 4 4 6)
theorem t202778_ok : checkTreeNode 11 72 13 [4,1,10,8,12,7,6,3,0,2] [] [] t202778 = true := by
  decide +kernel
def t202777 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t202777_ok : checkTreeNode 11 72 13 [4,1,10,8,0,7,6,3,0,2] [12] [] t202777 = true := by
  decide +kernel
def t202776 : CertTree := (.branch false t217462 [(3,t217463),(8,t217464)])
theorem t202776_ok : checkTreeNode 11 72 13 [4,1,7,0,11,10,6,3,0,2] [] [] t202776 = true := by
  dsimp only [t202776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217462_ok,t217463_ok,t217464_ok]
  decide +kernel
def t202775 : CertTree := (.branch false t217459 [(3,t217460),(8,t217461)])
theorem t202775_ok : checkTreeNode 11 72 13 [4,1,7,0,10,11,6,3,0,2] [] [] t202775 = true := by
  dsimp only [t202775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217459_ok,t217460_ok,t217461_ok]
  decide +kernel
def t176616 : CertTree := (.branch false t202831 [(2,t202832),(4,t202833)])
theorem t176616_ok : checkTreeNode 11 72 12 [6,1,0,4,0,10,9,8,3,2] [] [] t176616 = true := by
  dsimp only [t176616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202831_ok,t202832_ok,t202833_ok]
  decide +kernel
def t176615 : CertTree := (.branch false t202828 [(2,t202829),(5,t202830)])
theorem t176615_ok : checkTreeNode 11 72 12 [6,1,0,4,10,0,9,8,3,2] [] [] t176615 = true := by
  dsimp only [t176615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202828_ok,t202829_ok,t202830_ok]
  decide +kernel
def t176614 : CertTree := (.branch false t202825 [(2,t202826),(4,t202827)])
theorem t176614_ok : checkTreeNode 11 72 12 [6,1,0,4,0,9,10,8,3,2] [] [] t176614 = true := by
  dsimp only [t176614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202825_ok,t202826_ok,t202827_ok]
  decide +kernel
def t176613 : CertTree := (.branch false t202822 [(2,t202823),(6,t202824)])
theorem t176613_ok : checkTreeNode 11 72 12 [6,1,0,4,10,9,0,8,3,2] [] [] t176613 = true := by
  dsimp only [t176613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202822_ok,t202823_ok,t202824_ok]
  decide +kernel
def t176612 : CertTree := (.advance 7 9 t202821)
theorem t176612_ok : checkTreeNode 11 72 12 [6,1,0,4,11,10,8,9,3,2] [] [] t176612 = true := by
  dsimp only [t176612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202821_ok]
  decide +kernel
def t176611 : CertTree := (.conflictDup 1 3 7 9)
theorem t176611_ok : checkTreeNode 11 72 12 [6,1,11,4,0,10,8,9,3,2] [] [] t176611 = true := by
  decide +kernel
def t176610 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176610_ok : checkTreeNode 11 72 12 [6,1,0,4,0,10,8,9,3,2] [11] [] t176610 = true := by
  decide +kernel
def t176609 : CertTree := (.conflictDup 3 5 7 10)
theorem t176609_ok : checkTreeNode 11 72 12 [6,1,0,4,11,9,8,10,3,2] [] [] t176609 = true := by
  decide +kernel
def t176608 : CertTree := (.conflictDup 2 4 7 10)
theorem t176608_ok : checkTreeNode 11 72 12 [6,1,11,4,0,9,8,10,3,2] [] [] t176608 = true := by
  decide +kernel
def t176607 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176607_ok : checkTreeNode 11 72 12 [6,1,0,4,0,9,8,10,3,2] [11] [] t176607 = true := by
  decide +kernel
def t176606 : CertTree := (.conflictDup 3 5 7 9)
theorem t176606_ok : checkTreeNode 11 72 12 [6,1,0,4,10,9,8,11,3,2] [] [] t176606 = true := by
  decide +kernel
def t176605 : CertTree := (.advance 1 3 t202820)
theorem t176605_ok : checkTreeNode 11 72 12 [6,1,11,4,10,9,8,0,3,2] [] [] t176605 = true := by
  dsimp only [t176605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202820_ok]
  decide +kernel
def t176604 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176604_ok : checkTreeNode 11 72 12 [6,1,0,4,10,9,8,0,3,2] [11] [] t176604 = true := by
  decide +kernel
def t176603 : CertTree := (.conflictDup 4 6 6 8)
theorem t176603_ok : checkTreeNode 11 72 12 [6,1,0,4,9,10,8,11,3,2] [] [] t176603 = true := by
  decide +kernel
def t176602 : CertTree := (.conflictDup 0 3 5 7)
theorem t176602_ok : checkTreeNode 11 72 12 [6,1,11,4,9,10,8,0,3,2] [] [] t176602 = true := by
  decide +kernel
def t176601 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176601_ok : checkTreeNode 11 72 12 [6,1,0,4,9,10,8,0,3,2] [11] [] t176601 = true := by
  decide +kernel
def t176600 : CertTree := (.branch false t202817 [(5,t202818),(7,t202819)])
theorem t176600_ok : checkTreeNode 11 72 12 [6,1,10,4,9,0,8,0,3,2] [] [] t176600 = true := by
  dsimp only [t176600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202817_ok,t202818_ok,t202819_ok]
  decide +kernel
def t176599 : CertTree := (.conflictDup 4 6 6 8)
theorem t176599_ok : checkTreeNode 11 72 12 [6,1,0,4,11,8,10,9,3,2] [] [] t176599 = true := by
  decide +kernel
def t176598 : CertTree := (.conflictDup 1 3 7 9)
theorem t176598_ok : checkTreeNode 11 72 12 [6,1,11,4,0,8,10,9,3,2] [] [] t176598 = true := by
  decide +kernel
def t176597 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176597_ok : checkTreeNode 11 72 12 [6,1,0,4,0,8,10,9,3,2] [11] [] t176597 = true := by
  decide +kernel
def t176596 : CertTree := (.conflictDup 3 5 7 10)
theorem t176596_ok : checkTreeNode 11 72 12 [6,1,0,4,11,8,9,10,3,2] [] [] t176596 = true := by
  decide +kernel
def t176595 : CertTree := (.conflictDup 2 4 7 10)
theorem t176595_ok : checkTreeNode 11 72 12 [6,1,11,4,0,8,9,10,3,2] [] [] t176595 = true := by
  decide +kernel
def t176594 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176594_ok : checkTreeNode 11 72 12 [6,1,0,4,0,8,9,10,3,2] [11] [] t176594 = true := by
  decide +kernel
def t176593 : CertTree := (.conflictDup 3 5 7 9)
theorem t176593_ok : checkTreeNode 11 72 12 [6,1,0,4,10,8,9,11,3,2] [] [] t176593 = true := by
  decide +kernel
def t176592 : CertTree := (.conflictDup 0 3 4 6)
theorem t176592_ok : checkTreeNode 11 72 12 [6,1,11,4,10,8,9,0,3,2] [] [] t176592 = true := by
  decide +kernel
def t176591 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176591_ok : checkTreeNode 11 72 12 [6,1,0,4,10,8,9,0,3,2] [11] [] t176591 = true := by
  decide +kernel
def t176590 : CertTree := (.conflictDup 3 6 6 8)
theorem t176590_ok : checkTreeNode 11 72 12 [6,1,0,4,9,8,10,11,3,2] [] [] t176590 = true := by
  decide +kernel
def t176589 : CertTree := (.conflictDup 0 3 5 7)
theorem t176589_ok : checkTreeNode 11 72 12 [6,1,11,4,9,8,10,0,3,2] [] [] t176589 = true := by
  decide +kernel
def t176588 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176588_ok : checkTreeNode 11 72 12 [6,1,0,4,9,8,10,0,3,2] [11] [] t176588 = true := by
  decide +kernel
def t176587 : CertTree := (.conflictDup 4 6 6 8)
theorem t176587_ok : checkTreeNode 11 72 12 [6,1,0,4,8,11,9,10,3,2] [] [] t176587 = true := by
  decide +kernel
def t176586 : CertTree := (.conflictDup 2 4 7 10)
theorem t176586_ok : checkTreeNode 11 72 12 [6,1,11,4,8,0,9,10,3,2] [] [] t176586 = true := by
  decide +kernel
def t176585 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t176585_ok : checkTreeNode 11 72 12 [6,1,0,4,8,0,9,10,3,2] [11] [] t176585 = true := by
  decide +kernel
def t176584 : CertTree := (.advance 3 5 t202816)
theorem t176584_ok : checkTreeNode 11 72 12 [6,1,0,4,8,10,9,11,3,2] [] [] t176584 = true := by
  dsimp only [t176584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202816_ok]
  decide +kernel
def t176583 : CertTree := (.conflictDup 0 3 4 6)
theorem t176583_ok : checkTreeNode 11 72 12 [6,1,11,4,8,10,9,0,3,2] [] [] t176583 = true := by
  decide +kernel
def t176582 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176582_ok : checkTreeNode 11 72 12 [6,1,0,4,8,10,9,0,3,2] [11] [] t176582 = true := by
  decide +kernel
def t176581 : CertTree := (.conflictDup 3 6 6 8)
theorem t176581_ok : checkTreeNode 11 72 12 [6,1,0,4,8,9,11,10,3,2] [] [] t176581 = true := by
  decide +kernel
def t176580 : CertTree := (.conflictDup 2 4 7 10)
theorem t176580_ok : checkTreeNode 11 72 12 [6,1,11,4,8,9,0,10,3,2] [] [] t176580 = true := by
  decide +kernel
def t176579 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t176579_ok : checkTreeNode 11 72 12 [6,1,0,4,8,9,0,10,3,2] [11] [] t176579 = true := by
  decide +kernel
def t176578 : CertTree := (.conflictDup 3 6 6 8)
theorem t176578_ok : checkTreeNode 11 72 12 [6,1,0,4,8,9,10,11,3,2] [] [] t176578 = true := by
  decide +kernel
def t176577 : CertTree := (.conflictDup 1 3 3 5)
theorem t176577_ok : checkTreeNode 11 72 12 [6,1,11,4,8,9,10,0,3,2] [] [] t176577 = true := by
  decide +kernel
def t176576 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t176576_ok : checkTreeNode 11 72 12 [6,1,0,4,8,9,10,0,3,2] [11] [] t176576 = true := by
  decide +kernel
def t176541 : CertTree := (.conflictDup 5 7 8 10)
theorem t176541_ok : checkTreeNode 11 72 12 [4,1,0,10,8,7,6,3,11,2] [] [] t176541 = true := by
  decide +kernel
def t176540 : CertTree := (.conflictDup 0 3 5 8)
theorem t176540_ok : checkTreeNode 11 72 12 [4,1,11,10,8,7,6,3,0,2] [] [] t176540 = true := by
  decide +kernel
def t176539 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176539_ok : checkTreeNode 11 72 12 [4,1,0,10,8,7,6,3,0,2] [11] [] t176539 = true := by
  decide +kernel
def t176538 : CertTree := (.conflictDup 5 7 8 10)
theorem t176538_ok : checkTreeNode 11 72 12 [4,1,0,8,10,7,6,3,11,2] [] [] t176538 = true := by
  decide +kernel
def t176537 : CertTree := (.conflictDup 0 3 5 8)
theorem t176537_ok : checkTreeNode 11 72 12 [4,1,11,8,10,7,6,3,0,2] [] [] t176537 = true := by
  decide +kernel
def t176536 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176536_ok : checkTreeNode 11 72 12 [4,1,0,8,10,7,6,3,0,2] [11] [] t176536 = true := by
  decide +kernel
def t176535 : CertTree := (.branch false t202777 [(4,t202778),(8,t202779)])
theorem t176535_ok : checkTreeNode 11 72 12 [4,1,10,8,0,7,6,3,0,2] [] [] t176535 = true := by
  dsimp only [t176535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202777_ok,t202778_ok,t202779_ok]
  decide +kernel
def t176534 : CertTree := (.conflictDup 5 7 7 10)
theorem t176534_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,6,3,11,2] [] [] t176534 = true := by
  decide +kernel
def t176533 : CertTree := (.conflictDup 2 4 5 8)
theorem t176533_ok : checkTreeNode 11 72 12 [4,1,11,8,7,10,6,3,0,2] [] [] t176533 = true := by
  decide +kernel
def t176532 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176532_ok : checkTreeNode 11 72 12 [4,1,0,8,7,10,6,3,0,2] [11] [] t176532 = true := by
  decide +kernel
def t176531 : CertTree := (.conflictDup 4 6 6 9)
theorem t176531_ok : checkTreeNode 11 72 12 [4,1,0,7,11,8,6,3,10,2] [] [] t176531 = true := by
  decide +kernel
def t176530 : CertTree := (.conflictDup 1 3 8 10)
theorem t176530_ok : checkTreeNode 11 72 12 [4,1,11,7,0,8,6,3,10,2] [] [] t176530 = true := by
  decide +kernel
def t176529 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176529_ok : checkTreeNode 11 72 12 [4,1,0,7,0,8,6,3,10,2] [11] [] t176529 = true := by
  decide +kernel
def t176528 : CertTree := (.conflictDup 5 7 7 10)
theorem t176528_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,6,3,11,2] [] [] t176528 = true := by
  decide +kernel
def t176527 : CertTree := (.conflictDup 1 4 5 8)
theorem t176527_ok : checkTreeNode 11 72 12 [4,1,11,7,8,10,6,3,0,2] [] [] t176527 = true := by
  decide +kernel
def t176526 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t176526_ok : checkTreeNode 11 72 12 [4,1,0,7,8,10,6,3,0,2] [11] [] t176526 = true := by
  decide +kernel
def t176525 : CertTree := (.conflictDup 5 7 7 10)
theorem t176525_ok : checkTreeNode 11 72 12 [4,1,7,0,0,10,6,3,11,2] [] [] t176525 = true := by
  decide +kernel
def t176524 : CertTree := (.advance 0 3 t202776)
theorem t176524_ok : checkTreeNode 11 72 12 [4,1,7,0,11,10,6,3,0,2] [] [] t176524 = true := by
  dsimp only [t176524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202776_ok]
  decide +kernel
def t176523 : CertTree := (.conflictDup 1 4 5 8)
theorem t176523_ok : checkTreeNode 11 72 12 [4,1,7,11,0,10,6,3,0,2] [] [] t176523 = true := by
  decide +kernel
def t176522 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t176522_ok : checkTreeNode 11 72 12 [4,1,7,0,0,10,6,3,0,2] [11] [] t176522 = true := by
  decide +kernel
def t176521 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t176521_ok : checkTreeNode 11 72 12 [4,1,7,0,10,0,6,3,11,2] [] [] t176521 = true := by
  decide +kernel
def t176520 : CertTree := (.advance 0 3 t202775)
theorem t176520_ok : checkTreeNode 11 72 12 [4,1,7,0,10,11,6,3,0,2] [] [] t176520 = true := by
  dsimp only [t176520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202775_ok]
  decide +kernel
def t176519 : CertTree := (.dual 10002 [(1667,p 0x2a5250292722318a),(3333,p 0x318c)] [])
theorem t176519_ok : checkTreeNode 11 72 12 [4,1,7,11,10,0,6,3,0,2] [] [] t176519 = true := by
  decide +kernel
def t176518 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t176518_ok : checkTreeNode 11 72 12 [4,1,7,0,10,0,6,3,0,2] [11] [] t176518 = true := by
  decide +kernel
def t142245 : CertTree := (.advance 7 9 t176616)
theorem t142245_ok : checkTreeNode 11 72 11 [6,1,0,4,0,10,9,8,3,2] [] [] t142245 = true := by
  dsimp only [t142245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176616_ok]
  decide +kernel
def t142244 : CertTree := (.advance 7 9 t176615)
theorem t142244_ok : checkTreeNode 11 72 11 [6,1,0,4,10,0,9,8,3,2] [] [] t142244 = true := by
  dsimp only [t142244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176615_ok]
  decide +kernel
def t142243 : CertTree := (.conflictDup 1 3 7 9)
theorem t142243_ok : checkTreeNode 11 72 11 [6,1,10,4,0,0,9,8,3,2] [] [] t142243 = true := by
  decide +kernel
def t142242 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142242_ok : checkTreeNode 11 72 11 [6,1,0,4,0,0,9,8,3,2] [10] [] t142242 = true := by
  decide +kernel
def t142241 : CertTree := (.advance 7 9 t176614)
theorem t142241_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,10,8,3,2] [] [] t142241 = true := by
  dsimp only [t142241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176614_ok]
  decide +kernel
def t142240 : CertTree := (.advance 7 9 t176613)
theorem t142240_ok : checkTreeNode 11 72 11 [6,1,0,4,10,9,0,8,3,2] [] [] t142240 = true := by
  dsimp only [t142240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176613_ok]
  decide +kernel
def t142239 : CertTree := (.conflictDup 1 3 7 9)
theorem t142239_ok : checkTreeNode 11 72 11 [6,1,10,4,0,9,0,8,3,2] [] [] t142239 = true := by
  decide +kernel
def t142238 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142238_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,0,8,3,2] [10] [] t142238 = true := by
  decide +kernel
def t142237 : CertTree := (.branch false t176610 [(2,t176611),(4,t176612)])
theorem t142237_ok : checkTreeNode 11 72 11 [6,1,0,4,0,10,8,9,3,2] [] [] t142237 = true := by
  dsimp only [t142237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176610_ok,t176611_ok,t176612_ok]
  decide +kernel
def t142236 : CertTree := (.conflictDup 3 5 7 10)
theorem t142236_ok : checkTreeNode 11 72 11 [6,1,0,4,10,0,8,9,3,2] [] [] t142236 = true := by
  decide +kernel
def t142235 : CertTree := (.conflictDup 2 4 7 10)
theorem t142235_ok : checkTreeNode 11 72 11 [6,1,10,4,0,0,8,9,3,2] [] [] t142235 = true := by
  decide +kernel
def t142234 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142234_ok : checkTreeNode 11 72 11 [6,1,0,4,0,0,8,9,3,2] [10] [] t142234 = true := by
  decide +kernel
def t142233 : CertTree := (.branch false t176607 [(2,t176608),(4,t176609)])
theorem t142233_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,8,10,3,2] [] [] t142233 = true := by
  dsimp only [t142233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176607_ok,t176608_ok,t176609_ok]
  decide +kernel
def t142232 : CertTree := (.branch false t176604 [(2,t176605),(7,t176606)])
theorem t142232_ok : checkTreeNode 11 72 11 [6,1,0,4,10,9,8,0,3,2] [] [] t142232 = true := by
  dsimp only [t142232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176604_ok,t176605_ok,t176606_ok]
  decide +kernel
def t142231 : CertTree := (.conflictDup 0 3 5 7)
theorem t142231_ok : checkTreeNode 11 72 11 [6,1,10,4,0,9,8,0,3,2] [] [] t142231 = true := by
  decide +kernel
def t142230 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142230_ok : checkTreeNode 11 72 11 [6,1,0,4,0,9,8,0,3,2] [10] [] t142230 = true := by
  decide +kernel
def t142229 : CertTree := (.conflictDup 3 5 7 9)
theorem t142229_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,8,10,3,2] [] [] t142229 = true := by
  decide +kernel
def t142228 : CertTree := (.branch false t176601 [(2,t176602),(7,t176603)])
theorem t142228_ok : checkTreeNode 11 72 11 [6,1,0,4,9,10,8,0,3,2] [] [] t142228 = true := by
  dsimp only [t142228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176601_ok,t176602_ok,t176603_ok]
  decide +kernel
def t142227 : CertTree := (.advance 1 3 t176600)
theorem t142227_ok : checkTreeNode 11 72 11 [6,1,10,4,9,0,8,0,3,2] [] [] t142227 = true := by
  dsimp only [t142227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176600_ok]
  decide +kernel
def t142226 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142226_ok : checkTreeNode 11 72 11 [6,1,0,4,9,0,8,0,3,2] [10] [] t142226 = true := by
  decide +kernel
def t142225 : CertTree := (.branch false t176597 [(2,t176598),(4,t176599)])
theorem t142225_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,10,9,3,2] [] [] t142225 = true := by
  dsimp only [t142225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176597_ok,t176598_ok,t176599_ok]
  decide +kernel
def t142224 : CertTree := (.conflictDup 3 5 7 10)
theorem t142224_ok : checkTreeNode 11 72 11 [6,1,0,4,10,8,0,9,3,2] [] [] t142224 = true := by
  decide +kernel
def t142223 : CertTree := (.conflictDup 2 4 7 10)
theorem t142223_ok : checkTreeNode 11 72 11 [6,1,10,4,0,8,0,9,3,2] [] [] t142223 = true := by
  decide +kernel
def t142222 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142222_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,0,9,3,2] [10] [] t142222 = true := by
  decide +kernel
def t142221 : CertTree := (.branch false t176594 [(2,t176595),(4,t176596)])
theorem t142221_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,9,10,3,2] [] [] t142221 = true := by
  dsimp only [t142221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176594_ok,t176595_ok,t176596_ok]
  decide +kernel
def t142220 : CertTree := (.branch false t176591 [(2,t176592),(7,t176593)])
theorem t142220_ok : checkTreeNode 11 72 11 [6,1,0,4,10,8,9,0,3,2] [] [] t142220 = true := by
  dsimp only [t142220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176591_ok,t176592_ok,t176593_ok]
  decide +kernel
def t142219 : CertTree := (.conflictDup 0 3 5 7)
theorem t142219_ok : checkTreeNode 11 72 11 [6,1,10,4,0,8,9,0,3,2] [] [] t142219 = true := by
  decide +kernel
def t142218 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142218_ok : checkTreeNode 11 72 11 [6,1,0,4,0,8,9,0,3,2] [10] [] t142218 = true := by
  decide +kernel
def t142217 : CertTree := (.conflictDup 3 5 7 9)
theorem t142217_ok : checkTreeNode 11 72 11 [6,1,0,4,9,8,0,10,3,2] [] [] t142217 = true := by
  decide +kernel
def t142216 : CertTree := (.branch false t176588 [(2,t176589),(7,t176590)])
theorem t142216_ok : checkTreeNode 11 72 11 [6,1,0,4,9,8,10,0,3,2] [] [] t142216 = true := by
  dsimp only [t142216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176588_ok,t176589_ok,t176590_ok]
  decide +kernel
def t142215 : CertTree := (.conflictDup 0 3 4 6)
theorem t142215_ok : checkTreeNode 11 72 11 [6,1,10,4,9,8,0,0,3,2] [] [] t142215 = true := by
  decide +kernel
def t142214 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142214_ok : checkTreeNode 11 72 11 [6,1,0,4,9,8,0,0,3,2] [10] [] t142214 = true := by
  decide +kernel
def t142213 : CertTree := (.branch false t176585 [(2,t176586),(5,t176587)])
theorem t142213_ok : checkTreeNode 11 72 11 [6,1,0,4,8,0,9,10,3,2] [] [] t142213 = true := by
  dsimp only [t142213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176585_ok,t176586_ok,t176587_ok]
  decide +kernel
def t142212 : CertTree := (.branch false t176582 [(2,t176583),(7,t176584)])
theorem t142212_ok : checkTreeNode 11 72 11 [6,1,0,4,8,10,9,0,3,2] [] [] t142212 = true := by
  dsimp only [t142212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176582_ok,t176583_ok,t176584_ok]
  decide +kernel
def t142211 : CertTree := (.dual 8 [(1,p 0x2a520e3c73143188),(2,p 0x8420318c)] [])
theorem t142211_ok : checkTreeNode 11 72 11 [6,1,10,4,8,0,9,0,3,2] [] [] t142211 = true := by
  decide +kernel
def t142210 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142210_ok : checkTreeNode 11 72 11 [6,1,0,4,8,0,9,0,3,2] [10] [] t142210 = true := by
  decide +kernel
def t142209 : CertTree := (.branch false t176579 [(2,t176580),(6,t176581)])
theorem t142209_ok : checkTreeNode 11 72 11 [6,1,0,4,8,9,0,10,3,2] [] [] t142209 = true := by
  dsimp only [t142209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176579_ok,t176580_ok,t176581_ok]
  decide +kernel
def t142208 : CertTree := (.branch false t176576 [(2,t176577),(7,t176578)])
theorem t142208_ok : checkTreeNode 11 72 11 [6,1,0,4,8,9,10,0,3,2] [] [] t142208 = true := by
  dsimp only [t142208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176576_ok,t176577_ok,t176578_ok]
  decide +kernel
def t142207 : CertTree := (.conflictDup 0 3 4 6)
theorem t142207_ok : checkTreeNode 11 72 11 [6,1,10,4,8,9,0,0,3,2] [] [] t142207 = true := by
  decide +kernel
def t142206 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142206_ok : checkTreeNode 11 72 11 [6,1,0,4,8,9,0,0,3,2] [10] [] t142206 = true := by
  decide +kernel
def t142104 : CertTree := (.conflictDup 4 6 7 10)
theorem t142104_ok : checkTreeNode 11 72 11 [4,1,0,0,8,7,6,3,10,2] [] [] t142104 = true := by
  decide +kernel
def t142103 : CertTree := (.branch false t176539 [(2,t176540),(8,t176541)])
theorem t142103_ok : checkTreeNode 11 72 11 [4,1,0,10,8,7,6,3,0,2] [] [] t142103 = true := by
  dsimp only [t142103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176539_ok,t176540_ok,t176541_ok]
  decide +kernel
def t142102 : CertTree := (.conflictDup 0 3 4 6)
theorem t142102_ok : checkTreeNode 11 72 11 [4,1,10,0,8,7,6,3,0,2] [] [] t142102 = true := by
  decide +kernel
def t142101 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t142101_ok : checkTreeNode 11 72 11 [4,1,0,0,8,7,6,3,0,2] [10] [] t142101 = true := by
  decide +kernel
def t142100 : CertTree := (.conflictDup 5 7 7 9)
theorem t142100_ok : checkTreeNode 11 72 11 [4,1,0,8,0,7,6,3,10,2] [] [] t142100 = true := by
  decide +kernel
def t142099 : CertTree := (.branch false t176536 [(2,t176537),(8,t176538)])
theorem t142099_ok : checkTreeNode 11 72 11 [4,1,0,8,10,7,6,3,0,2] [] [] t142099 = true := by
  dsimp only [t142099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176536_ok,t176537_ok,t176538_ok]
  decide +kernel
def t142098 : CertTree := (.advance 1 3 t176535)
theorem t142098_ok : checkTreeNode 11 72 11 [4,1,10,8,0,7,6,3,0,2] [] [] t142098 = true := by
  dsimp only [t142098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176535_ok]
  decide +kernel
def t142097 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t142097_ok : checkTreeNode 11 72 11 [4,1,0,8,0,7,6,3,0,2] [10] [] t142097 = true := by
  decide +kernel
def t142096 : CertTree := (.conflictDup 4 6 7 10)
theorem t142096_ok : checkTreeNode 11 72 11 [4,1,0,0,7,8,6,3,10,2] [] [] t142096 = true := by
  decide +kernel
def t142095 : CertTree := (.conflictDup 3 5 5 8)
theorem t142095_ok : checkTreeNode 11 72 11 [4,1,0,10,7,8,6,3,0,2] [] [] t142095 = true := by
  decide +kernel
def t142094 : CertTree := (.conflictDup 0 3 4 6)
theorem t142094_ok : checkTreeNode 11 72 11 [4,1,10,0,7,8,6,3,0,2] [] [] t142094 = true := by
  decide +kernel
def t142093 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t142093_ok : checkTreeNode 11 72 11 [4,1,0,0,7,8,6,3,0,2] [10] [] t142093 = true := by
  decide +kernel
def t142092 : CertTree := (.conflictDup 3 5 7 10)
theorem t142092_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,6,3,10,2] [] [] t142092 = true := by
  decide +kernel
def t142091 : CertTree := (.branch false t176532 [(2,t176533),(8,t176534)])
theorem t142091_ok : checkTreeNode 11 72 11 [4,1,0,8,7,10,6,3,0,2] [] [] t142091 = true := by
  dsimp only [t142091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176532_ok,t176533_ok,t176534_ok]
  decide +kernel
def t142090 : CertTree := (.conflictDup 0 3 3 5)
theorem t142090_ok : checkTreeNode 11 72 11 [4,1,10,8,7,0,6,3,0,2] [] [] t142090 = true := by
  decide +kernel
def t142089 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142089_ok : checkTreeNode 11 72 11 [4,1,0,8,7,0,6,3,0,2] [10] [] t142089 = true := by
  decide +kernel
def t142088 : CertTree := (.branch false t176529 [(2,t176530),(4,t176531)])
theorem t142088_ok : checkTreeNode 11 72 11 [4,1,0,7,0,8,6,3,10,2] [] [] t142088 = true := by
  dsimp only [t142088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176529_ok,t176530_ok,t176531_ok]
  decide +kernel
def t142087 : CertTree := (.conflictDup 3 5 5 8)
theorem t142087_ok : checkTreeNode 11 72 11 [4,1,0,7,10,8,6,3,0,2] [] [] t142087 = true := by
  decide +kernel
def t142086 : CertTree := (.conflictDup 2 4 5 8)
theorem t142086_ok : checkTreeNode 11 72 11 [4,1,10,7,0,8,6,3,0,2] [] [] t142086 = true := by
  decide +kernel
def t142085 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t142085_ok : checkTreeNode 11 72 11 [4,1,0,7,0,8,6,3,0,2] [10] [] t142085 = true := by
  decide +kernel
def t142084 : CertTree := (.conflictDup 3 5 7 10)
theorem t142084_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,6,3,10,2] [] [] t142084 = true := by
  decide +kernel
def t142083 : CertTree := (.branch false t176526 [(2,t176527),(8,t176528)])
theorem t142083_ok : checkTreeNode 11 72 11 [4,1,0,7,8,10,6,3,0,2] [] [] t142083 = true := by
  dsimp only [t142083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176526_ok,t176527_ok,t176528_ok]
  decide +kernel
def t142082 : CertTree := (.conflictDup 0 3 3 5)
theorem t142082_ok : checkTreeNode 11 72 11 [4,1,10,7,8,0,6,3,0,2] [] [] t142082 = true := by
  decide +kernel
def t142081 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t142081_ok : checkTreeNode 11 72 11 [4,1,0,7,8,0,6,3,0,2] [10] [] t142081 = true := by
  decide +kernel
def t142080 : CertTree := (.conflictDup 0 3 8 10)
theorem t142080_ok : checkTreeNode 11 72 11 [4,1,7,0,0,0,6,3,10,2] [] [] t142080 = true := by
  decide +kernel
def t142079 : CertTree := (.branch false t176522 [(3,t176523),(4,t176524),(8,t176525)])
theorem t142079_ok : checkTreeNode 11 72 11 [4,1,7,0,0,10,6,3,0,2] [] [] t142079 = true := by
  dsimp only [t142079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176522_ok,t176523_ok,t176524_ok,t176525_ok]
  decide +kernel
def t142078 : CertTree := (.branch false t176518 [(3,t176519),(5,t176520),(8,t176521)])
theorem t142078_ok : checkTreeNode 11 72 11 [4,1,7,0,10,0,6,3,0,2] [] [] t142078 = true := by
  dsimp only [t142078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176518_ok,t176519_ok,t176520_ok,t176521_ok]
  decide +kernel
def t142077 : CertTree := (.dual 10002 [(1667,p 0xa94940a49c89a2948),(3333,p 0x1a294a)] [])
theorem t142077_ok : checkTreeNode 11 72 11 [4,1,7,10,0,0,6,3,0,2] [] [] t142077 = true := by
  decide +kernel
def t142076 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t142076_ok : checkTreeNode 11 72 11 [4,1,7,0,0,0,6,3,0,2] [10] [] t142076 = true := by
  decide +kernel
def t102820 : CertTree := (.branch false t142242 [(2,t142243),(4,t142244),(5,t142245)])
theorem t102820_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,9,8,3,2] [] [] t102820 = true := by
  dsimp only [t102820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142242_ok,t142243_ok,t142244_ok,t142245_ok]
  decide +kernel
def t102819 : CertTree := (.branch false t142238 [(2,t142239),(4,t142240),(6,t142241)])
theorem t102819_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,0,8,3,2] [] [] t102819 = true := by
  dsimp only [t102819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142238_ok,t142239_ok,t142240_ok,t142241_ok]
  decide +kernel
def t102818 : CertTree := (.conflictDup 3 5 7 10)
theorem t102818_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,0,8,3,2] [] [] t102818 = true := by
  decide +kernel
def t102817 : CertTree := (.conflictDup 2 4 7 10)
theorem t102817_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,0,8,3,2] [] [] t102817 = true := by
  decide +kernel
def t102816 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t102816_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,0,8,3,2] [9] [] t102816 = true := by
  decide +kernel
def t102815 : CertTree := (.branch false t142234 [(2,t142235),(4,t142236),(5,t142237)])
theorem t102815_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,8,9,3,2] [] [] t102815 = true := by
  dsimp only [t102815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142234_ok,t142235_ok,t142236_ok,t142237_ok]
  decide +kernel
def t102814 : CertTree := (.branch false t142230 [(2,t142231),(4,t142232),(7,t142233)])
theorem t102814_ok : checkTreeNode 11 72 10 [6,1,0,4,0,9,8,0,3,2] [] [] t102814 = true := by
  dsimp only [t102814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142230_ok,t142231_ok,t142232_ok,t142233_ok]
  decide +kernel
def t102813 : CertTree := (.branch false t142226 [(2,t142227),(5,t142228),(7,t142229)])
theorem t102813_ok : checkTreeNode 11 72 10 [6,1,0,4,9,0,8,0,3,2] [] [] t102813 = true := by
  dsimp only [t102813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142226_ok,t142227_ok,t142228_ok,t142229_ok]
  decide +kernel
def t102812 : CertTree := (.dual 3 [(1,p 0xa42079a2948)] [])
theorem t102812_ok : checkTreeNode 11 72 10 [6,1,9,4,0,0,8,0,3,2] [] [] t102812 = true := by
  decide +kernel
def t102811 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102811_ok : checkTreeNode 11 72 10 [6,1,0,4,0,0,8,0,3,2] [9] [] t102811 = true := by
  decide +kernel
def t102810 : CertTree := (.branch false t142222 [(2,t142223),(4,t142224),(6,t142225)])
theorem t102810_ok : checkTreeNode 11 72 10 [6,1,0,4,0,8,0,9,3,2] [] [] t102810 = true := by
  dsimp only [t102810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142222_ok,t142223_ok,t142224_ok,t142225_ok]
  decide +kernel
def t102809 : CertTree := (.branch false t142218 [(2,t142219),(4,t142220),(7,t142221)])
theorem t102809_ok : checkTreeNode 11 72 10 [6,1,0,4,0,8,9,0,3,2] [] [] t102809 = true := by
  dsimp only [t102809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142218_ok,t142219_ok,t142220_ok,t142221_ok]
  decide +kernel
def t102808 : CertTree := (.branch false t142214 [(2,t142215),(6,t142216),(7,t142217)])
theorem t102808_ok : checkTreeNode 11 72 10 [6,1,0,4,9,8,0,0,3,2] [] [] t102808 = true := by
  dsimp only [t102808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142214_ok,t142215_ok,t142216_ok,t142217_ok]
  decide +kernel
def t102807 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t102807_ok : checkTreeNode 11 72 10 [6,1,9,4,0,8,0,0,3,2] [] [] t102807 = true := by
  decide +kernel
def t102806 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102806_ok : checkTreeNode 11 72 10 [6,1,0,4,0,8,0,0,3,2] [9] [] t102806 = true := by
  decide +kernel
def t102805 : CertTree := (.conflictDup 3 5 7 9)
theorem t102805_ok : checkTreeNode 11 72 10 [6,1,0,4,8,0,0,9,3,2] [] [] t102805 = true := by
  decide +kernel
def t102804 : CertTree := (.branch false t142210 [(2,t142211),(5,t142212),(7,t142213)])
theorem t102804_ok : checkTreeNode 11 72 10 [6,1,0,4,8,0,9,0,3,2] [] [] t102804 = true := by
  dsimp only [t102804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142210_ok,t142211_ok,t142212_ok,t142213_ok]
  decide +kernel
def t102803 : CertTree := (.branch false t142206 [(2,t142207),(6,t142208),(7,t142209)])
theorem t102803_ok : checkTreeNode 11 72 10 [6,1,0,4,8,9,0,0,3,2] [] [] t102803 = true := by
  dsimp only [t102803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142206_ok,t142207_ok,t142208_ok,t142209_ok]
  decide +kernel
def t102802 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c)] [])
theorem t102802_ok : checkTreeNode 11 72 10 [6,1,9,4,8,0,0,0,3,2] [] [] t102802 = true := by
  decide +kernel
def t102801 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t102801_ok : checkTreeNode 11 72 10 [6,1,0,4,8,0,0,0,3,2] [9] [] t102801 = true := by
  decide +kernel
def t102644 : CertTree := (.branch false t142101 [(2,t142102),(3,t142103),(8,t142104)])
theorem t102644_ok : checkTreeNode 11 72 10 [4,1,0,0,8,7,6,3,0,2] [] [] t102644 = true := by
  dsimp only [t102644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142101_ok,t142102_ok,t142103_ok,t142104_ok]
  decide +kernel
def t102643 : CertTree := (.branch false t142097 [(2,t142098),(4,t142099),(8,t142100)])
theorem t102643_ok : checkTreeNode 11 72 10 [4,1,0,8,0,7,6,3,0,2] [] [] t102643 = true := by
  dsimp only [t102643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142097_ok,t142098_ok,t142099_ok,t142100_ok]
  decide +kernel
def t102642 : CertTree := (.branch false t142093 [(2,t142094),(3,t142095),(8,t142096)])
theorem t102642_ok : checkTreeNode 11 72 10 [4,1,0,0,7,8,6,3,0,2] [] [] t102642 = true := by
  dsimp only [t102642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142093_ok,t142094_ok,t142095_ok,t142096_ok]
  decide +kernel
def t102641 : CertTree := (.branch false t142089 [(2,t142090),(5,t142091),(8,t142092)])
theorem t102641_ok : checkTreeNode 11 72 10 [4,1,0,8,7,0,6,3,0,2] [] [] t102641 = true := by
  dsimp only [t102641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142089_ok,t142090_ok,t142091_ok,t142092_ok]
  decide +kernel
def t102640 : CertTree := (.branch false t142085 [(2,t142086),(4,t142087),(8,t142088)])
theorem t102640_ok : checkTreeNode 11 72 10 [4,1,0,7,0,8,6,3,0,2] [] [] t102640 = true := by
  dsimp only [t102640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142085_ok,t142086_ok,t142087_ok,t142088_ok]
  decide +kernel
def t102639 : CertTree := (.branch false t142081 [(2,t142082),(5,t142083),(8,t142084)])
theorem t102639_ok : checkTreeNode 11 72 10 [4,1,0,7,8,0,6,3,0,2] [] [] t102639 = true := by
  dsimp only [t102639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142081_ok,t142082_ok,t142083_ok,t142084_ok]
  decide +kernel
def t102638 : CertTree := (.branch false t142076 [(3,t142077),(4,t142078),(5,t142079),(8,t142080)])
theorem t102638_ok : checkTreeNode 11 72 10 [4,1,7,0,0,0,6,3,0,2] [] [] t102638 = true := by
  dsimp only [t102638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142076_ok,t142077_ok,t142078_ok,t142079_ok,t142080_ok]
  decide +kernel
def t63609 : CertTree := (.branch false t102816 [(2,t102817),(4,t102818),(5,t102819),(6,t102820)])
theorem t63609_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,0,8,3,2] [] [] t63609 = true := by
  dsimp only [t63609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102816_ok,t102817_ok,t102818_ok,t102819_ok,t102820_ok]
  decide +kernel
def t63608 : CertTree := (.branch false t102811 [(2,t102812),(4,t102813),(5,t102814),(7,t102815)])
theorem t63608_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,8,0,3,2] [] [] t63608 = true := by
  dsimp only [t63608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102811_ok,t102812_ok,t102813_ok,t102814_ok,t102815_ok]
  decide +kernel
def t63607 : CertTree := (.branch false t102806 [(2,t102807),(4,t102808),(6,t102809),(7,t102810)])
theorem t63607_ok : checkTreeNode 11 72 9 [6,1,0,4,0,8,0,0,3,2] [] [] t63607 = true := by
  dsimp only [t63607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102806_ok,t102807_ok,t102808_ok,t102809_ok,t102810_ok]
  decide +kernel
def t63606 : CertTree := (.branch false t102801 [(2,t102802),(5,t102803),(6,t102804),(7,t102805)])
theorem t63606_ok : checkTreeNode 11 72 9 [6,1,0,4,8,0,0,0,3,2] [] [] t63606 = true := by
  dsimp only [t63606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102801_ok,t102802_ok,t102803_ok,t102804_ok,t102805_ok]
  decide +kernel
def t63605 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t63605_ok : checkTreeNode 11 72 9 [6,1,8,4,0,0,0,0,3,2] [] [] t63605 = true := by
  decide +kernel
def t63604 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t63604_ok : checkTreeNode 11 72 9 [6,1,0,4,0,0,0,0,3,2] [8] [] t63604 = true := by
  decide +kernel
def t63476 : CertTree := (.conflictDup 5 7 7 10)
theorem t63476_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,6,3,8,2] [] [] t63476 = true := by
  decide +kernel
def t63475 : CertTree := (.advance 6 8 t102644)
theorem t63475_ok : checkTreeNode 11 72 9 [4,1,0,0,8,7,6,3,0,2] [] [] t63475 = true := by
  dsimp only [t63475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102644_ok]
  decide +kernel
def t63474 : CertTree := (.advance 6 8 t102643)
theorem t63474_ok : checkTreeNode 11 72 9 [4,1,0,8,0,7,6,3,0,2] [] [] t63474 = true := by
  dsimp only [t63474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102643_ok]
  decide +kernel
def t63473 : CertTree := (.conflictDup 1 3 6 8)
theorem t63473_ok : checkTreeNode 11 72 9 [4,1,8,0,0,7,6,3,0,2] [] [] t63473 = true := by
  decide +kernel
def t63472 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t63472_ok : checkTreeNode 11 72 9 [4,1,0,0,0,7,6,3,0,2] [8] [] t63472 = true := by
  decide +kernel
def t63471 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t63471_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,6,3,8,2] [] [] t63471 = true := by
  decide +kernel
def t63470 : CertTree := (.advance 6 8 t102642)
theorem t63470_ok : checkTreeNode 11 72 9 [4,1,0,0,7,8,6,3,0,2] [] [] t63470 = true := by
  dsimp only [t63470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102642_ok]
  decide +kernel
def t63469 : CertTree := (.advance 6 8 t102641)
theorem t63469_ok : checkTreeNode 11 72 9 [4,1,0,8,7,0,6,3,0,2] [] [] t63469 = true := by
  dsimp only [t63469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102641_ok]
  decide +kernel
def t63468 : CertTree := (.conflictDup 1 3 6 8)
theorem t63468_ok : checkTreeNode 11 72 9 [4,1,8,0,7,0,6,3,0,2] [] [] t63468 = true := by
  decide +kernel
def t63467 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t63467_ok : checkTreeNode 11 72 9 [4,1,0,0,7,0,6,3,0,2] [8] [] t63467 = true := by
  decide +kernel
def t63466 : CertTree := (.dual 5 [(1,p 0x79a294824418818c2),(2,p 0x1a294a)] [])
theorem t63466_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,6,3,8,2] [] [] t63466 = true := by
  decide +kernel
def t63465 : CertTree := (.advance 6 8 t102640)
theorem t63465_ok : checkTreeNode 11 72 9 [4,1,0,7,0,8,6,3,0,2] [] [] t63465 = true := by
  dsimp only [t63465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102640_ok]
  decide +kernel
def t63464 : CertTree := (.advance 6 8 t102639)
theorem t63464_ok : checkTreeNode 11 72 9 [4,1,0,7,8,0,6,3,0,2] [] [] t63464 = true := by
  dsimp only [t63464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102639_ok]
  decide +kernel
def t63463 : CertTree := (.conflictDup 1 3 6 8)
theorem t63463_ok : checkTreeNode 11 72 9 [4,1,8,7,0,0,6,3,0,2] [] [] t63463 = true := by
  decide +kernel
def t63462 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t63462_ok : checkTreeNode 11 72 9 [4,1,0,7,0,0,6,3,0,2] [8] [] t63462 = true := by
  decide +kernel
def t63461 : CertTree := (.advance 6 8 t102638)
theorem t63461_ok : checkTreeNode 11 72 9 [4,1,7,0,0,0,6,3,0,2] [] [] t63461 = true := by
  dsimp only [t63461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102638_ok]
  decide +kernel
def t32451 : CertTree := (.branch false t63604 [(2,t63605),(4,t63606),(5,t63607),(6,t63608),(7,t63609)])
theorem t32451_ok : checkTreeNode 11 72 8 [6,1,0,4,0,0,0,0,3,2] [] [] t32451 = true := by
  dsimp only [t32451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63604_ok,t63605_ok,t63606_ok,t63607_ok,t63608_ok,t63609_ok]
  decide +kernel
def t32373 : CertTree := (.conflictDup 6 8 8 10)
theorem t32373_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,6,3,7,2] [] [] t32373 = true := by
  decide +kernel
def t32372 : CertTree := (.branch false t63472 [(2,t63473),(3,t63474),(4,t63475),(8,t63476)])
theorem t32372_ok : checkTreeNode 11 72 8 [4,1,0,0,0,7,6,3,0,2] [] [] t32372 = true := by
  dsimp only [t32372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63472_ok,t63473_ok,t63474_ok,t63475_ok,t63476_ok]
  decide +kernel
def t32371 : CertTree := (.branch false t63467 [(2,t63468),(3,t63469),(5,t63470),(8,t63471)])
theorem t32371_ok : checkTreeNode 11 72 8 [4,1,0,0,7,0,6,3,0,2] [] [] t32371 = true := by
  dsimp only [t32371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63467_ok,t63468_ok,t63469_ok,t63470_ok,t63471_ok]
  decide +kernel
def t32370 : CertTree := (.branch false t63462 [(2,t63463),(4,t63464),(5,t63465),(8,t63466)])
theorem t32370_ok : checkTreeNode 11 72 8 [4,1,0,7,0,0,6,3,0,2] [] [] t32370 = true := by
  dsimp only [t32370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63462_ok,t63463_ok,t63464_ok,t63465_ok,t63466_ok]
  decide +kernel
def t32369 : CertTree := (.advance 1 3 t63461)
theorem t32369_ok : checkTreeNode 11 72 8 [4,1,7,0,0,0,6,3,0,2] [] [] t32369 = true := by
  dsimp only [t32369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63461_ok]
  decide +kernel
def t32368 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t32368_ok : checkTreeNode 11 72 8 [4,1,0,0,0,0,6,3,0,2] [7] [] t32368 = true := by
  decide +kernel
def t13774 : CertTree := (.dual 10000 [(294,p 0xaaa79e294814a30a5109),(1471,p 0x2a89e78a5207),(588,p 0xa9e78c5287),(294,p 0x99e68a5287),(882,p 0x1e68a5285)] [])
theorem t13774_ok : checkTreeNode 11 72 7 [0,1,6,4,0,0,0,0,3,2] [] [] t13774 = true := by
  decide +kernel
def t13773 : CertTree := (.advance 0 2 t32451)
theorem t13773_ok : checkTreeNode 11 72 7 [6,1,0,4,0,0,0,0,3,2] [] [] t13773 = true := by
  dsimp only [t13773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32451_ok]
  decide +kernel
def t13772 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t13772_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,0,0,3,2] [6] [] t13772 = true := by
  decide +kernel
def t13704 : CertTree := (.dual 1 [(1,p 0x79a59218c6)] [])
theorem t13704_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,0,3,6,2] [] [] t13704 = true := by
  decide +kernel
def t13703 : CertTree := (.branch false t32368 [(2,t32369),(3,t32370),(4,t32371),(5,t32372),(8,t32373)])
theorem t13703_ok : checkTreeNode 11 72 7 [4,1,0,0,0,0,6,3,0,2] [] [] t13703 = true := by
  dsimp only [t13703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32368_ok,t32369_ok,t32370_ok,t32371_ok,t32372_ok,t32373_ok]
  decide +kernel
end Pure11L72
