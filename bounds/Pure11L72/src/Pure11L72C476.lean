import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229079 : CertTree := (.conflictDup 3 5 7 10)
theorem t229079_ok : checkTreeNode 11 72 17 [1,5,3,16,4,10,12,7,11,2] [15] [] t229079 = true := by
  decide +kernel
def t229078 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229078_ok : checkTreeNode 11 72 17 [1,5,3,0,4,10,12,7,11,2] [16,15] [] t229078 = true := by
  decide +kernel
def t229077 : CertTree := (.conflictDup 0 4 7 10)
theorem t229077_ok : checkTreeNode 11 72 17 [1,5,3,16,4,10,7,12,11,2] [15] [] t229077 = true := by
  decide +kernel
def t229076 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229076_ok : checkTreeNode 11 72 17 [1,5,3,0,4,10,7,12,11,2] [16,15] [] t229076 = true := by
  decide +kernel
def t226873 : CertTree := (.conflictDup 2 4 7 9)
theorem t226873_ok : checkTreeNode 11 72 16 [1,5,3,15,4,10,12,7,11,2] [] [] t226873 = true := by
  decide +kernel
def t226872 : CertTree := (.branch false t229078 [(3,t229079)])
theorem t226872_ok : checkTreeNode 11 72 16 [1,5,3,0,4,10,12,7,11,2] [15] [] t226872 = true := by
  dsimp only [t226872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229078_ok,t229079_ok]
  decide +kernel
def t226871 : CertTree := (.conflictDup 1 4 7 9)
theorem t226871_ok : checkTreeNode 11 72 16 [1,5,3,15,4,10,7,12,11,2] [] [] t226871 = true := by
  decide +kernel
def t226870 : CertTree := (.branch false t229076 [(3,t229077)])
theorem t226870_ok : checkTreeNode 11 72 16 [1,5,3,0,4,10,7,12,11,2] [15] [] t226870 = true := by
  dsimp only [t226870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229076_ok,t229077_ok]
  decide +kernel
def t222670 : CertTree := (.conflictDup 2 4 7 9)
theorem t222670_ok : checkTreeNode 11 72 15 [1,5,3,14,4,11,13,7,10,2] [] [] t222670 = true := by
  decide +kernel
def t222669 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222669_ok : checkTreeNode 11 72 15 [1,5,3,0,4,11,13,7,10,2] [14] [] t222669 = true := by
  decide +kernel
def t222668 : CertTree := (.conflictDup 3 5 7 9)
theorem t222668_ok : checkTreeNode 11 72 15 [1,5,3,14,4,12,10,7,11,2] [] [] t222668 = true := by
  decide +kernel
def t222667 : CertTree := (.dual 9997 [(247,p 0x68a41852082902),(185,p 0x58a41852082902),(1049,p 0x58a41842082102)] [])
theorem t222667_ok : checkTreeNode 11 72 15 [1,5,3,0,4,12,10,7,11,2] [14] [] t222667 = true := by
  decide +kernel
def t222666 : CertTree := (.branch false t226872 [(3,t226873)])
theorem t222666_ok : checkTreeNode 11 72 15 [1,5,3,0,4,10,12,7,11,2] [] [] t222666 = true := by
  dsimp only [t222666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226872_ok,t226873_ok]
  decide +kernel
def t222665 : CertTree := (.conflictDup 0 4 7 10)
theorem t222665_ok : checkTreeNode 11 72 15 [1,5,3,14,4,13,7,11,10,2] [] [] t222665 = true := by
  decide +kernel
def t222664 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t222664_ok : checkTreeNode 11 72 15 [1,5,3,0,4,13,7,11,10,2] [14] [] t222664 = true := by
  decide +kernel
def t222663 : CertTree := (.conflictDup 0 4 7 9)
theorem t222663_ok : checkTreeNode 11 72 15 [1,5,3,14,4,11,7,13,10,2] [] [] t222663 = true := by
  decide +kernel
def t222662 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222662_ok : checkTreeNode 11 72 15 [1,5,3,0,4,11,7,13,10,2] [14] [] t222662 = true := by
  decide +kernel
def t222661 : CertTree := (.branch false t226870 [(3,t226871)])
theorem t222661_ok : checkTreeNode 11 72 15 [1,5,3,0,4,10,7,12,11,2] [] [] t222661 = true := by
  dsimp only [t222661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226870_ok,t226871_ok]
  decide +kernel
def t222660 : CertTree := (.conflictDup 0 5 7 10)
theorem t222660_ok : checkTreeNode 11 72 15 [1,5,3,14,4,7,10,12,13,2] [] [] t222660 = true := by
  decide +kernel
def t222659 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t222659_ok : checkTreeNode 11 72 15 [1,5,3,0,4,7,10,12,13,2] [14] [] t222659 = true := by
  decide +kernel
def t212871 : CertTree := (.conflictDup 4 6 7 9)
theorem t212871_ok : checkTreeNode 11 72 14 [1,5,3,0,4,13,11,7,10,2] [] [] t212871 = true := by
  decide +kernel
def t212870 : CertTree := (.conflictDup 3 5 7 9)
theorem t212870_ok : checkTreeNode 11 72 14 [1,5,3,13,4,0,11,7,10,2] [] [] t212870 = true := by
  decide +kernel
def t212869 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t212869_ok : checkTreeNode 11 72 14 [1,5,3,0,4,0,11,7,10,2] [13] [] t212869 = true := by
  decide +kernel
def t212868 : CertTree := (.branch false t222669 [(3,t222670)])
theorem t212868_ok : checkTreeNode 11 72 14 [1,5,3,0,4,11,13,7,10,2] [] [] t212868 = true := by
  dsimp only [t212868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222669_ok,t222670_ok]
  decide +kernel
def t212867 : CertTree := (.conflictDup 3 5 7 9)
theorem t212867_ok : checkTreeNode 11 72 14 [1,5,3,13,4,11,0,7,10,2] [] [] t212867 = true := by
  decide +kernel
def t212866 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t212866_ok : checkTreeNode 11 72 14 [1,5,3,0,4,11,0,7,10,2] [13] [] t212866 = true := by
  decide +kernel
def t212865 : CertTree := (.branch false t222667 [(3,t222668)])
theorem t212865_ok : checkTreeNode 11 72 14 [1,5,3,0,4,12,10,7,11,2] [] [] t212865 = true := by
  dsimp only [t212865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222667_ok,t222668_ok]
  decide +kernel
def t212864 : CertTree := (.advance 4 6 t222666)
theorem t212864_ok : checkTreeNode 11 72 14 [1,5,3,0,4,10,12,7,11,2] [] [] t212864 = true := by
  dsimp only [t212864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222666_ok]
  decide +kernel
def t212863 : CertTree := (.branch false t222664 [(3,t222665)])
theorem t212863_ok : checkTreeNode 11 72 14 [1,5,3,0,4,13,7,11,10,2] [] [] t212863 = true := by
  dsimp only [t212863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222664_ok,t222665_ok]
  decide +kernel
def t212862 : CertTree := (.conflictDup 1 4 7 9)
theorem t212862_ok : checkTreeNode 11 72 14 [1,5,3,13,4,0,7,11,10,2] [] [] t212862 = true := by
  decide +kernel
def t212861 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t212861_ok : checkTreeNode 11 72 14 [1,5,3,0,4,0,7,11,10,2] [13] [] t212861 = true := by
  decide +kernel
def t212860 : CertTree := (.branch false t222662 [(3,t222663)])
theorem t212860_ok : checkTreeNode 11 72 14 [1,5,3,0,4,11,7,13,10,2] [] [] t212860 = true := by
  dsimp only [t212860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222662_ok,t222663_ok]
  decide +kernel
def t212859 : CertTree := (.conflictDup 0 4 4 7)
theorem t212859_ok : checkTreeNode 11 72 14 [1,5,3,13,4,11,7,0,10,2] [] [] t212859 = true := by
  decide +kernel
def t212858 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t212858_ok : checkTreeNode 11 72 14 [1,5,3,0,4,11,7,0,10,2] [13] [] t212858 = true := by
  decide +kernel
def t212857 : CertTree := (.advance 4 6 t222661)
theorem t212857_ok : checkTreeNode 11 72 14 [1,5,3,0,4,10,7,12,11,2] [] [] t212857 = true := by
  dsimp only [t212857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222661_ok]
  decide +kernel
def t212856 : CertTree := (.conflictDup 4 7 7 9)
theorem t212856_ok : checkTreeNode 11 72 14 [1,5,3,0,4,7,12,10,13,2] [] [] t212856 = true := by
  decide +kernel
def t212855 : CertTree := (.conflictDup 0 4 6 8)
theorem t212855_ok : checkTreeNode 11 72 14 [1,5,3,13,4,7,12,10,0,2] [] [] t212855 = true := by
  decide +kernel
def t212854 : CertTree := (.dual 1 [] [])
theorem t212854_ok : checkTreeNode 11 72 14 [1,5,3,0,4,7,12,10,0,2] [13] [] t212854 = true := by
  decide +kernel
def t212853 : CertTree := (.branch false t222659 [(3,t222660)])
theorem t212853_ok : checkTreeNode 11 72 14 [1,5,3,0,4,7,10,12,13,2] [] [] t212853 = true := by
  dsimp only [t212853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222659_ok,t222660_ok]
  decide +kernel
def t212852 : CertTree := (.conflictDup 0 4 6 8)
theorem t212852_ok : checkTreeNode 11 72 14 [1,5,3,13,4,7,10,12,0,2] [] [] t212852 = true := by
  decide +kernel
def t212851 : CertTree := (.dual 1 [] [])
theorem t212851_ok : checkTreeNode 11 72 14 [1,5,3,0,4,7,10,12,0,2] [13] [] t212851 = true := by
  decide +kernel
def t211718 : CertTree := (.conflictDup 4 7 7 9)
theorem t211718_ok : checkTreeNode 11 72 14 [1,10,0,9,7,5,3,13,2,4] [] [] t211718 = true := by
  decide +kernel
def t211717 : CertTree := (.conflictDup 0 3 3 7)
theorem t211717_ok : checkTreeNode 11 72 14 [1,10,13,9,7,5,3,0,2,4] [] [] t211717 = true := by
  decide +kernel
def t211716 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211716_ok : checkTreeNode 11 72 14 [1,10,0,9,7,5,3,0,2,4] [13] [] t211716 = true := by
  decide +kernel
def t211715 : CertTree := (.conflictDup 1 3 7 10)
theorem t211715_ok : checkTreeNode 11 72 14 [1,10,9,0,7,5,3,13,2,4] [] [] t211715 = true := by
  decide +kernel
def t211714 : CertTree := (.conflictDup 0 3 3 5)
theorem t211714_ok : checkTreeNode 11 72 14 [1,10,9,13,7,5,3,0,2,4] [] [] t211714 = true := by
  decide +kernel
def t211713 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41852082902)] [])
theorem t211713_ok : checkTreeNode 11 72 14 [1,10,9,0,7,5,3,0,2,4] [13] [] t211713 = true := by
  decide +kernel
def t211712 : CertTree := (.conflictDup 4 7 7 9)
theorem t211712_ok : checkTreeNode 11 72 14 [1,9,0,11,7,5,3,13,2,4] [] [] t211712 = true := by
  decide +kernel
def t211711 : CertTree := (.conflictDup 0 3 3 6)
theorem t211711_ok : checkTreeNode 11 72 14 [1,9,13,11,7,5,3,0,2,4] [] [] t211711 = true := by
  decide +kernel
def t211710 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t211710_ok : checkTreeNode 11 72 14 [1,9,0,11,7,5,3,0,2,4] [13] [] t211710 = true := by
  decide +kernel
def t211709 : CertTree := (.conflictDup 4 7 7 9)
theorem t211709_ok : checkTreeNode 11 72 14 [1,9,11,0,7,5,3,13,2,4] [] [] t211709 = true := by
  decide +kernel
def t211708 : CertTree := (.conflictDup 1 3 3 5)
theorem t211708_ok : checkTreeNode 11 72 14 [1,9,11,13,7,5,3,0,2,4] [] [] t211708 = true := by
  decide +kernel
def t211707 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41852082902)] [])
theorem t211707_ok : checkTreeNode 11 72 14 [1,9,11,0,7,5,3,0,2,4] [13] [] t211707 = true := by
  decide +kernel
def t211706 : CertTree := (.conflictDup 2 4 7 10)
theorem t211706_ok : checkTreeNode 11 72 14 [1,10,12,7,9,5,3,13,2,4] [] [] t211706 = true := by
  decide +kernel
def t211705 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t211705_ok : checkTreeNode 11 72 14 [1,10,12,7,9,5,3,0,2,4] [13] [] t211705 = true := by
  decide +kernel
def t211704 : CertTree := (.conflictDup 4 6 7 9)
theorem t211704_ok : checkTreeNode 11 72 14 [1,11,9,7,10,5,3,13,2,4] [] [] t211704 = true := by
  decide +kernel
def t211703 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211703_ok : checkTreeNode 11 72 14 [1,11,9,7,10,5,3,0,2,4] [13] [] t211703 = true := by
  decide +kernel
def t193673 : CertTree := (.branch false t212869 [(3,t212870),(5,t212871)])
theorem t193673_ok : checkTreeNode 11 72 13 [1,5,3,0,4,0,11,7,10,2] [] [] t193673 = true := by
  dsimp only [t193673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212869_ok,t212870_ok,t212871_ok]
  decide +kernel
def t193672 : CertTree := (.branch false t212866 [(3,t212867),(6,t212868)])
theorem t193672_ok : checkTreeNode 11 72 13 [1,5,3,0,4,11,0,7,10,2] [] [] t193672 = true := by
  dsimp only [t193672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212866_ok,t212867_ok,t212868_ok]
  decide +kernel
def t193671 : CertTree := (.advance 8 10 t212865)
theorem t193671_ok : checkTreeNode 11 72 13 [1,5,3,0,4,12,10,7,11,2] [] [] t193671 = true := by
  dsimp only [t193671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212865_ok]
  decide +kernel
def t193670 : CertTree := (.conflictDup 1 4 7 10)
theorem t193670_ok : checkTreeNode 11 72 13 [1,5,3,12,4,0,10,7,11,2] [] [] t193670 = true := by
  decide +kernel
def t193669 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t193669_ok : checkTreeNode 11 72 13 [1,5,3,0,4,0,10,7,11,2] [12] [] t193669 = true := by
  decide +kernel
def t193668 : CertTree := (.conflictDup 5 7 7 10)
theorem t193668_ok : checkTreeNode 11 72 13 [1,5,3,0,4,11,10,7,12,2] [] [] t193668 = true := by
  decide +kernel
def t193667 : CertTree := (.conflictDup 0 4 5 7)
theorem t193667_ok : checkTreeNode 11 72 13 [1,5,3,12,4,11,10,7,0,2] [] [] t193667 = true := by
  decide +kernel
def t193666 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t193666_ok : checkTreeNode 11 72 13 [1,5,3,0,4,11,10,7,0,2] [12] [] t193666 = true := by
  decide +kernel
def t193665 : CertTree := (.advance 8 10 t212864)
theorem t193665_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,12,7,11,2] [] [] t193665 = true := by
  dsimp only [t193665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212864_ok]
  decide +kernel
def t193664 : CertTree := (.conflictDup 1 4 7 10)
theorem t193664_ok : checkTreeNode 11 72 13 [1,5,3,12,4,10,0,7,11,2] [] [] t193664 = true := by
  decide +kernel
def t193663 : CertTree := (.dual 10 [(1,p 0x890730839468c41852082902)] [])
theorem t193663_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,0,7,11,2] [12] [] t193663 = true := by
  decide +kernel
def t193662 : CertTree := (.conflictDup 4 6 8 10)
theorem t193662_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,11,7,12,2] [] [] t193662 = true := by
  decide +kernel
def t193661 : CertTree := (.conflictDup 0 4 5 7)
theorem t193661_ok : checkTreeNode 11 72 13 [1,5,3,12,4,10,11,7,0,2] [] [] t193661 = true := by
  decide +kernel
def t193660 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193660_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,11,7,0,2] [12] [] t193660 = true := by
  decide +kernel
def t193659 : CertTree := (.branch false t212861 [(3,t212862),(5,t212863)])
theorem t193659_ok : checkTreeNode 11 72 13 [1,5,3,0,4,0,7,11,10,2] [] [] t193659 = true := by
  dsimp only [t193659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212861_ok,t212862_ok,t212863_ok]
  decide +kernel
def t193658 : CertTree := (.branch false t212858 [(3,t212859),(7,t212860)])
theorem t193658_ok : checkTreeNode 11 72 13 [1,5,3,0,4,11,7,0,10,2] [] [] t193658 = true := by
  dsimp only [t193658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212858_ok,t212859_ok,t212860_ok]
  decide +kernel
def t193657 : CertTree := (.conflictDup 4 7 7 10)
theorem t193657_ok : checkTreeNode 11 72 13 [1,5,3,0,4,12,7,10,11,2] [] [] t193657 = true := by
  decide +kernel
def t193656 : CertTree := (.conflictDup 0 4 7 9)
theorem t193656_ok : checkTreeNode 11 72 13 [1,5,3,12,4,0,7,10,11,2] [] [] t193656 = true := by
  decide +kernel
def t193655 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t193655_ok : checkTreeNode 11 72 13 [1,5,3,0,4,0,7,10,11,2] [12] [] t193655 = true := by
  decide +kernel
def t193654 : CertTree := (.conflictDup 4 7 7 9)
theorem t193654_ok : checkTreeNode 11 72 13 [1,5,3,0,4,11,7,10,12,2] [] [] t193654 = true := by
  decide +kernel
def t193653 : CertTree := (.conflictDup 2 4 4 6)
theorem t193653_ok : checkTreeNode 11 72 13 [1,5,3,12,4,11,7,10,0,2] [] [] t193653 = true := by
  decide +kernel
def t193652 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t193652_ok : checkTreeNode 11 72 13 [1,5,3,0,4,11,7,10,0,2] [12] [] t193652 = true := by
  decide +kernel
def t193651 : CertTree := (.advance 8 10 t212857)
theorem t193651_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,7,12,11,2] [] [] t193651 = true := by
  dsimp only [t193651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212857_ok]
  decide +kernel
def t193650 : CertTree := (.conflictDup 0 4 4 7)
theorem t193650_ok : checkTreeNode 11 72 13 [1,5,3,12,4,10,7,0,11,2] [] [] t193650 = true := by
  decide +kernel
def t193649 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t193649_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,7,0,11,2] [12] [] t193649 = true := by
  decide +kernel
def t193648 : CertTree := (.conflictDup 4 6 8 10)
theorem t193648_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,7,11,12,2] [] [] t193648 = true := by
  decide +kernel
def t193647 : CertTree := (.conflictDup 0 4 4 7)
theorem t193647_ok : checkTreeNode 11 72 13 [1,5,3,12,4,10,7,11,0,2] [] [] t193647 = true := by
  decide +kernel
def t193646 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t193646_ok : checkTreeNode 11 72 13 [1,5,3,0,4,10,7,11,0,2] [12] [] t193646 = true := by
  decide +kernel
def t193645 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t193645_ok : checkTreeNode 11 72 13 [1,5,3,0,4,7,0,10,12,2] [] [] t193645 = true := by
  decide +kernel
def t193644 : CertTree := (.branch false t212854 [(3,t212855),(8,t212856)])
theorem t193644_ok : checkTreeNode 11 72 13 [1,5,3,0,4,7,12,10,0,2] [] [] t193644 = true := by
  dsimp only [t193644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212854_ok,t212855_ok,t212856_ok]
  decide +kernel
def t193643 : CertTree := (.dual 6 [(1,p 0x2a525044839841ca)] [])
theorem t193643_ok : checkTreeNode 11 72 13 [1,5,3,12,4,7,0,10,0,2] [] [] t193643 = true := by
  decide +kernel
def t193642 : CertTree := (.dual 10 [(1,p 0x54a4a0890730839468c41852082902)] [])
theorem t193642_ok : checkTreeNode 11 72 13 [1,5,3,0,4,7,0,10,0,2] [12] [] t193642 = true := by
  decide +kernel
def t193641 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t193641_ok : checkTreeNode 11 72 13 [1,5,3,0,4,7,10,0,12,2] [] [] t193641 = true := by
  decide +kernel
def t193640 : CertTree := (.branch false t212851 [(3,t212852),(8,t212853)])
theorem t193640_ok : checkTreeNode 11 72 13 [1,5,3,0,4,7,10,12,0,2] [] [] t193640 = true := by
  dsimp only [t193640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212851_ok,t212852_ok,t212853_ok]
  decide +kernel
def t193639 : CertTree := (.conflictDup 0 4 4 7)
theorem t193639_ok : checkTreeNode 11 72 13 [1,5,3,12,4,7,10,0,0,2] [] [] t193639 = true := by
  decide +kernel
def t193638 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t193638_ok : checkTreeNode 11 72 13 [1,5,3,0,4,7,10,0,0,2] [12] [] t193638 = true := by
  decide +kernel
def t191137 : CertTree := (.branch false t211716 [(2,t211717),(7,t211718)])
theorem t191137_ok : checkTreeNode 11 72 13 [1,10,0,9,7,5,3,0,2,4] [] [] t191137 = true := by
  dsimp only [t191137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211716_ok,t211717_ok,t211718_ok]
  decide +kernel
def t191136 : CertTree := (.branch false t211713 [(3,t211714),(7,t211715)])
theorem t191136_ok : checkTreeNode 11 72 13 [1,10,9,0,7,5,3,0,2,4] [] [] t191136 = true := by
  dsimp only [t191136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211713_ok,t211714_ok,t211715_ok]
  decide +kernel
def t191135 : CertTree := (.branch false t211710 [(2,t211711),(7,t211712)])
theorem t191135_ok : checkTreeNode 11 72 13 [1,9,0,11,7,5,3,0,2,4] [] [] t191135 = true := by
  dsimp only [t191135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211710_ok,t211711_ok,t211712_ok]
  decide +kernel
def t191134 : CertTree := (.branch false t211707 [(3,t211708),(7,t211709)])
theorem t191134_ok : checkTreeNode 11 72 13 [1,9,11,0,7,5,3,0,2,4] [] [] t191134 = true := by
  dsimp only [t191134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211707_ok,t211708_ok,t211709_ok]
  decide +kernel
def t191133 : CertTree := (.conflictDup 4 6 7 9)
theorem t191133_ok : checkTreeNode 11 72 13 [1,10,0,7,9,5,3,12,2,4] [] [] t191133 = true := by
  decide +kernel
def t191132 : CertTree := (.branch false t211705 [(7,t211706)])
theorem t191132_ok : checkTreeNode 11 72 13 [1,10,12,7,9,5,3,0,2,4] [] [] t191132 = true := by
  dsimp only [t191132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211705_ok,t211706_ok]
  decide +kernel
def t191131 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t191131_ok : checkTreeNode 11 72 13 [1,10,0,7,9,5,3,0,2,4] [12] [] t191131 = true := by
  decide +kernel
def t191130 : CertTree := (.branch false t211703 [(7,t211704)])
theorem t191130_ok : checkTreeNode 11 72 13 [1,11,9,7,10,5,3,0,2,4] [] [] t191130 = true := by
  dsimp only [t191130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211703_ok,t211704_ok]
  decide +kernel
def t191129 : CertTree := (.conflictDup 1 4 5 10)
theorem t191129_ok : checkTreeNode 11 72 13 [1,10,9,7,0,5,3,12,2,4] [] [] t191129 = true := by
  decide +kernel
def t191128 : CertTree := (.conflictDup 0 3 4 7)
theorem t191128_ok : checkTreeNode 11 72 13 [1,10,9,7,12,5,3,0,2,4] [] [] t191128 = true := by
  decide +kernel
def t191127 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191127_ok : checkTreeNode 11 72 13 [1,10,9,7,0,5,3,0,2,4] [12] [] t191127 = true := by
  decide +kernel
def t191126 : CertTree := (.conflictDup 3 5 7 10)
theorem t191126_ok : checkTreeNode 11 72 13 [1,9,0,7,11,5,3,12,2,4] [] [] t191126 = true := by
  decide +kernel
def t191125 : CertTree := (.conflictDup 2 4 4 7)
theorem t191125_ok : checkTreeNode 11 72 13 [1,9,12,7,11,5,3,0,2,4] [] [] t191125 = true := by
  decide +kernel
def t191124 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t191124_ok : checkTreeNode 11 72 13 [1,9,0,7,11,5,3,0,2,4] [12] [] t191124 = true := by
  decide +kernel
def t191123 : CertTree := (.conflictDup 2 4 7 10)
theorem t191123_ok : checkTreeNode 11 72 13 [1,9,11,7,0,5,3,12,2,4] [] [] t191123 = true := by
  decide +kernel
def t191122 : CertTree := (.conflictDup 1 3 4 7)
theorem t191122_ok : checkTreeNode 11 72 13 [1,9,11,7,12,5,3,0,2,4] [] [] t191122 = true := by
  decide +kernel
def t191121 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191121_ok : checkTreeNode 11 72 13 [1,9,11,7,0,5,3,0,2,4] [12] [] t191121 = true := by
  decide +kernel
def t191120 : CertTree := (.conflictDup 0 3 7 10)
theorem t191120_ok : checkTreeNode 11 72 13 [1,10,7,9,0,5,3,12,2,4] [] [] t191120 = true := by
  decide +kernel
def t191119 : CertTree := (.conflictDup 1 3 4 6)
theorem t191119_ok : checkTreeNode 11 72 13 [1,10,7,9,12,5,3,0,2,4] [] [] t191119 = true := by
  decide +kernel
def t191118 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191118_ok : checkTreeNode 11 72 13 [1,10,7,9,0,5,3,0,2,4] [12] [] t191118 = true := by
  decide +kernel
def t191117 : CertTree := (.conflictDup 2 4 7 10)
theorem t191117_ok : checkTreeNode 11 72 13 [1,9,7,11,0,5,3,12,2,4] [] [] t191117 = true := by
  decide +kernel
def t191116 : CertTree := (.conflictDup 0 3 4 6)
theorem t191116_ok : checkTreeNode 11 72 13 [1,9,7,11,12,5,3,0,2,4] [] [] t191116 = true := by
  decide +kernel
def t191115 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t191115_ok : checkTreeNode 11 72 13 [1,9,7,11,0,5,3,0,2,4] [12] [] t191115 = true := by
  decide +kernel
def t164660 : CertTree := (.advance 8 10 t193673)
theorem t164660_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,11,7,10,2] [] [] t164660 = true := by
  dsimp only [t164660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193673_ok]
  decide +kernel
def t164659 : CertTree := (.advance 8 10 t193672)
theorem t164659_ok : checkTreeNode 11 72 12 [1,5,3,0,4,11,0,7,10,2] [] [] t164659 = true := by
  dsimp only [t164659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193672_ok]
  decide +kernel
def t164658 : CertTree := (.conflictDup 1 4 7 10)
theorem t164658_ok : checkTreeNode 11 72 12 [1,5,3,11,4,0,0,7,10,2] [] [] t164658 = true := by
  decide +kernel
def t164657 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t164657_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,0,7,10,2] [11] [] t164657 = true := by
  decide +kernel
def t164656 : CertTree := (.branch false t193669 [(3,t193670),(5,t193671)])
theorem t164656_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,10,7,11,2] [] [] t164656 = true := by
  dsimp only [t164656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193669_ok,t193670_ok,t193671_ok]
  decide +kernel
def t164655 : CertTree := (.branch false t193666 [(3,t193667),(8,t193668)])
theorem t164655_ok : checkTreeNode 11 72 12 [1,5,3,0,4,11,10,7,0,2] [] [] t164655 = true := by
  dsimp only [t164655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193666_ok,t193667_ok,t193668_ok]
  decide +kernel
def t164654 : CertTree := (.dual 10000 [(1429,p 0x1529281e398a),(1428,p 0x1525281e318a)] [])
theorem t164654_ok : checkTreeNode 11 72 12 [1,5,3,11,4,0,10,7,0,2] [] [] t164654 = true := by
  decide +kernel
def t164653 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164653_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,10,7,0,2] [11] [] t164653 = true := by
  decide +kernel
def t164652 : CertTree := (.branch false t193663 [(3,t193664),(6,t193665)])
theorem t164652_ok : checkTreeNode 11 72 12 [1,5,3,0,4,10,0,7,11,2] [] [] t164652 = true := by
  dsimp only [t164652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193663_ok,t193664_ok,t193665_ok]
  decide +kernel
def t164651 : CertTree := (.branch false t193660 [(3,t193661),(8,t193662)])
theorem t164651_ok : checkTreeNode 11 72 12 [1,5,3,0,4,10,11,7,0,2] [] [] t164651 = true := by
  dsimp only [t164651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193660_ok,t193661_ok,t193662_ok]
  decide +kernel
def t164650 : CertTree := (.conflictDup 2 4 4 6)
theorem t164650_ok : checkTreeNode 11 72 12 [1,5,3,11,4,10,0,7,0,2] [] [] t164650 = true := by
  decide +kernel
def t164649 : CertTree := (.dual 10001 [(1667,p 0x2a525044739858841842082102),(1666,p 0x14948739c2108)] [])
theorem t164649_ok : checkTreeNode 11 72 12 [1,5,3,0,4,10,0,7,0,2] [11] [] t164649 = true := by
  decide +kernel
def t164648 : CertTree := (.advance 8 10 t193659)
theorem t164648_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,7,11,10,2] [] [] t164648 = true := by
  dsimp only [t164648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193659_ok]
  decide +kernel
def t164647 : CertTree := (.advance 8 10 t193658)
theorem t164647_ok : checkTreeNode 11 72 12 [1,5,3,0,4,11,7,0,10,2] [] [] t164647 = true := by
  dsimp only [t164647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193658_ok]
  decide +kernel
def t164646 : CertTree := (.dual 10000 [(294,p 0x1529071e398a),(1471,p 0x1521071e398a),(588,p 0x29081e318a),(294,p 0x9420318c),(882,p 0x318c)] [])
theorem t164646_ok : checkTreeNode 11 72 12 [1,5,3,11,4,0,7,0,10,2] [] [] t164646 = true := by
  decide +kernel
def t164645 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t164645_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,7,0,10,2] [11] [] t164645 = true := by
  decide +kernel
def t164644 : CertTree := (.branch false t193655 [(3,t193656),(5,t193657)])
theorem t164644_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,7,10,11,2] [] [] t164644 = true := by
  dsimp only [t164644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193655_ok,t193656_ok,t193657_ok]
  decide +kernel
def t164643 : CertTree := (.branch false t193652 [(3,t193653),(8,t193654)])
theorem t164643_ok : checkTreeNode 11 72 12 [1,5,3,0,4,11,7,10,0,2] [] [] t164643 = true := by
  dsimp only [t164643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193652_ok,t193653_ok,t193654_ok]
  decide +kernel
def t164642 : CertTree := (.dual 10000 [(1429,p 0x1529281e398a),(1428,p 0x1525281e318a)] [])
theorem t164642_ok : checkTreeNode 11 72 12 [1,5,3,11,4,0,7,10,0,2] [] [] t164642 = true := by
  decide +kernel
def t164641 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e44831468a41852082902),(2500,p 0x1494863182108)] [])
theorem t164641_ok : checkTreeNode 11 72 12 [1,5,3,0,4,0,7,10,0,2] [11] [] t164641 = true := by
  decide +kernel
def t164640 : CertTree := (.branch false t193649 [(3,t193650),(7,t193651)])
theorem t164640_ok : checkTreeNode 11 72 12 [1,5,3,0,4,10,7,0,11,2] [] [] t164640 = true := by
  dsimp only [t164640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193649_ok,t193650_ok,t193651_ok]
  decide +kernel
def t164639 : CertTree := (.branch false t193646 [(3,t193647),(8,t193648)])
theorem t164639_ok : checkTreeNode 11 72 12 [1,5,3,0,4,10,7,11,0,2] [] [] t164639 = true := by
  dsimp only [t164639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193646_ok,t193647_ok,t193648_ok]
  decide +kernel
def t164638 : CertTree := (.conflictDup 2 4 4 6)
theorem t164638_ok : checkTreeNode 11 72 12 [1,5,3,11,4,10,7,0,0,2] [] [] t164638 = true := by
  decide +kernel
def t164637 : CertTree := (.dual 10000 [(667,p 0x555290710830841468a41852082902),(666,p 0xaaa4a0e2c520c2904),(1334,p 0x2a4210)] [])
theorem t164637_ok : checkTreeNode 11 72 12 [1,5,3,0,4,10,7,0,0,2] [11] [] t164637 = true := by
  decide +kernel
def t164636 : CertTree := (.branch false t193642 [(3,t193643),(6,t193644),(8,t193645)])
theorem t164636_ok : checkTreeNode 11 72 12 [1,5,3,0,4,7,0,10,0,2] [] [] t164636 = true := by
  dsimp only [t164636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193642_ok,t193643_ok,t193644_ok,t193645_ok]
  decide +kernel
def t164635 : CertTree := (.branch false t193638 [(3,t193639),(7,t193640),(8,t193641)])
theorem t164635_ok : checkTreeNode 11 72 12 [1,5,3,0,4,7,10,0,0,2] [] [] t164635 = true := by
  dsimp only [t164635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193638_ok,t193639_ok,t193640_ok,t193641_ok]
  decide +kernel
def t161604 : CertTree := (.conflictDup 3 5 6 9)
theorem t161604_ok : checkTreeNode 11 72 12 [1,0,10,9,7,5,3,11,2,4] [] [] t161604 = true := by
  decide +kernel
def t161603 : CertTree := (.conflictDup 0 2 4 6)
theorem t161603_ok : checkTreeNode 11 72 12 [1,11,10,9,7,5,3,0,2,4] [] [] t161603 = true := by
  decide +kernel
def t161602 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161602_ok : checkTreeNode 11 72 12 [1,0,10,9,7,5,3,0,2,4] [11] [] t161602 = true := by
  decide +kernel
def t161601 : CertTree := (.advance 4 6 t191137)
theorem t161601_ok : checkTreeNode 11 72 12 [1,10,0,9,7,5,3,0,2,4] [] [] t161601 = true := by
  dsimp only [t161601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191137_ok]
  decide +kernel
def t161600 : CertTree := (.conflictDup 3 5 7 10)
theorem t161600_ok : checkTreeNode 11 72 12 [1,0,9,10,7,5,3,11,2,4] [] [] t161600 = true := by
  decide +kernel
def t161599 : CertTree := (.conflictDup 0 2 4 6)
theorem t161599_ok : checkTreeNode 11 72 12 [1,11,9,10,7,5,3,0,2,4] [] [] t161599 = true := by
  decide +kernel
def t161598 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161598_ok : checkTreeNode 11 72 12 [1,0,9,10,7,5,3,0,2,4] [11] [] t161598 = true := by
  decide +kernel
def t161597 : CertTree := (.advance 4 6 t191136)
theorem t161597_ok : checkTreeNode 11 72 12 [1,10,9,0,7,5,3,0,2,4] [] [] t161597 = true := by
  dsimp only [t161597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191136_ok]
  decide +kernel
def t161596 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t161596_ok : checkTreeNode 11 72 12 [1,9,0,0,7,5,3,11,2,4] [] [] t161596 = true := by
  decide +kernel
def t161595 : CertTree := (.advance 4 6 t191135)
theorem t161595_ok : checkTreeNode 11 72 12 [1,9,0,11,7,5,3,0,2,4] [] [] t161595 = true := by
  dsimp only [t161595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191135_ok]
  decide +kernel
def t161594 : CertTree := (.advance 4 6 t191134)
theorem t161594_ok : checkTreeNode 11 72 12 [1,9,11,0,7,5,3,0,2,4] [] [] t161594 = true := by
  dsimp only [t161594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191134_ok]
  decide +kernel
def t161593 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t161593_ok : checkTreeNode 11 72 12 [1,9,0,0,7,5,3,0,2,4] [11] [] t161593 = true := by
  decide +kernel
def t161592 : CertTree := (.branch false t191131 [(2,t191132),(7,t191133)])
theorem t161592_ok : checkTreeNode 11 72 12 [1,10,0,7,9,5,3,0,2,4] [] [] t161592 = true := by
  dsimp only [t161592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191131_ok,t191132_ok,t191133_ok]
  decide +kernel
def t161591 : CertTree := (.conflictDup 3 5 7 10)
theorem t161591_ok : checkTreeNode 11 72 12 [1,0,9,7,10,5,3,11,2,4] [] [] t161591 = true := by
  decide +kernel
def t161590 : CertTree := (.advance 0 2 t191130)
theorem t161590_ok : checkTreeNode 11 72 12 [1,11,9,7,10,5,3,0,2,4] [] [] t161590 = true := by
  dsimp only [t161590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191130_ok]
  decide +kernel
def t161589 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161589_ok : checkTreeNode 11 72 12 [1,0,9,7,10,5,3,0,2,4] [11] [] t161589 = true := by
  decide +kernel
def t161588 : CertTree := (.branch false t191127 [(4,t191128),(7,t191129)])
theorem t161588_ok : checkTreeNode 11 72 12 [1,10,9,7,0,5,3,0,2,4] [] [] t161588 = true := by
  dsimp only [t161588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191127_ok,t191128_ok,t191129_ok]
  decide +kernel
def t161587 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t161587_ok : checkTreeNode 11 72 12 [1,9,0,7,0,5,3,11,2,4] [] [] t161587 = true := by
  decide +kernel
def t161586 : CertTree := (.branch false t191124 [(2,t191125),(7,t191126)])
theorem t161586_ok : checkTreeNode 11 72 12 [1,9,0,7,11,5,3,0,2,4] [] [] t161586 = true := by
  dsimp only [t161586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191124_ok,t191125_ok,t191126_ok]
  decide +kernel
def t161585 : CertTree := (.branch false t191121 [(4,t191122),(7,t191123)])
theorem t161585_ok : checkTreeNode 11 72 12 [1,9,11,7,0,5,3,0,2,4] [] [] t161585 = true := by
  dsimp only [t161585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191121_ok,t191122_ok,t191123_ok]
  decide +kernel
def t161584 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161584_ok : checkTreeNode 11 72 12 [1,9,0,7,0,5,3,0,2,4] [11] [] t161584 = true := by
  decide +kernel
def t161583 : CertTree := (.conflictDup 2 4 6 9)
theorem t161583_ok : checkTreeNode 11 72 12 [1,0,7,9,10,5,3,11,2,4] [] [] t161583 = true := by
  decide +kernel
def t161582 : CertTree := (.conflictDup 1 3 4 7)
theorem t161582_ok : checkTreeNode 11 72 12 [1,11,7,9,10,5,3,0,2,4] [] [] t161582 = true := by
  decide +kernel
def t161581 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161581_ok : checkTreeNode 11 72 12 [1,0,7,9,10,5,3,0,2,4] [11] [] t161581 = true := by
  decide +kernel
def t161580 : CertTree := (.branch false t191118 [(4,t191119),(7,t191120)])
theorem t161580_ok : checkTreeNode 11 72 12 [1,10,7,9,0,5,3,0,2,4] [] [] t161580 = true := by
  dsimp only [t161580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191118_ok,t191119_ok,t191120_ok]
  decide +kernel
def t161579 : CertTree := (.conflictDup 0 3 7 10)
theorem t161579_ok : checkTreeNode 11 72 12 [1,9,7,0,0,5,3,11,2,4] [] [] t161579 = true := by
  decide +kernel
def t161578 : CertTree := (.conflictDup 1 3 4 6)
theorem t161578_ok : checkTreeNode 11 72 12 [1,9,7,0,11,5,3,0,2,4] [] [] t161578 = true := by
  decide +kernel
def t161577 : CertTree := (.branch false t191115 [(4,t191116),(7,t191117)])
theorem t161577_ok : checkTreeNode 11 72 12 [1,9,7,11,0,5,3,0,2,4] [] [] t161577 = true := by
  dsimp only [t161577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191115_ok,t191116_ok,t191117_ok]
  decide +kernel
def t161576 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t161576_ok : checkTreeNode 11 72 12 [1,9,7,0,0,5,3,0,2,4] [11] [] t161576 = true := by
  decide +kernel
def t128086 : CertTree := (.branch false t164657 [(3,t164658),(5,t164659),(6,t164660)])
theorem t128086_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,0,7,10,2] [] [] t128086 = true := by
  dsimp only [t128086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164657_ok,t164658_ok,t164659_ok,t164660_ok]
  decide +kernel
def t128085 : CertTree := (.branch false t164653 [(3,t164654),(5,t164655),(8,t164656)])
theorem t128085_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,10,7,0,2] [] [] t128085 = true := by
  dsimp only [t128085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164653_ok,t164654_ok,t164655_ok,t164656_ok]
  decide +kernel
def t128084 : CertTree := (.branch false t164649 [(3,t164650),(6,t164651),(8,t164652)])
theorem t128084_ok : checkTreeNode 11 72 11 [1,5,3,0,4,10,0,7,0,2] [] [] t128084 = true := by
  dsimp only [t128084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164649_ok,t164650_ok,t164651_ok,t164652_ok]
  decide +kernel
def t128083 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a)] [])
theorem t128083_ok : checkTreeNode 11 72 11 [1,5,3,10,4,0,0,7,0,2] [] [] t128083 = true := by
  decide +kernel
def t128082 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t128082_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,0,7,0,2] [10] [] t128082 = true := by
  decide +kernel
def t128081 : CertTree := (.branch false t164645 [(3,t164646),(5,t164647),(7,t164648)])
theorem t128081_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,7,0,10,2] [] [] t128081 = true := by
  dsimp only [t128081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164645_ok,t164646_ok,t164647_ok,t164648_ok]
  decide +kernel
def t128080 : CertTree := (.branch false t164641 [(3,t164642),(5,t164643),(8,t164644)])
theorem t128080_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,7,10,0,2] [] [] t128080 = true := by
  dsimp only [t128080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164641_ok,t164642_ok,t164643_ok,t164644_ok]
  decide +kernel
def t128079 : CertTree := (.branch false t164637 [(3,t164638),(7,t164639),(8,t164640)])
theorem t128079_ok : checkTreeNode 11 72 11 [1,5,3,0,4,10,7,0,0,2] [] [] t128079 = true := by
  dsimp only [t128079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164637_ok,t164638_ok,t164639_ok,t164640_ok]
  decide +kernel
def t128078 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t128078_ok : checkTreeNode 11 72 11 [1,5,3,10,4,0,7,0,0,2] [] [] t128078 = true := by
  decide +kernel
def t128077 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t128077_ok : checkTreeNode 11 72 11 [1,5,3,0,4,0,7,0,0,2] [10] [] t128077 = true := by
  decide +kernel
def t128076 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t128076_ok : checkTreeNode 11 72 11 [1,5,3,0,4,7,0,0,10,2] [] [] t128076 = true := by
  decide +kernel
def t128075 : CertTree := (.advance 4 6 t164636)
theorem t128075_ok : checkTreeNode 11 72 11 [1,5,3,0,4,7,0,10,0,2] [] [] t128075 = true := by
  dsimp only [t128075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164636_ok]
  decide +kernel
def t128074 : CertTree := (.advance 4 6 t164635)
theorem t128074_ok : checkTreeNode 11 72 11 [1,5,3,0,4,7,10,0,0,2] [] [] t128074 = true := by
  dsimp only [t128074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164635_ok]
  decide +kernel
def t128073 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t128073_ok : checkTreeNode 11 72 11 [1,5,3,10,4,7,0,0,0,2] [] [] t128073 = true := by
  decide +kernel
def t128072 : CertTree := (.dual 10000 [(667,p 0xaaaa90730839468a41852082902),(666,p 0x5554c739839ca2c520c2904),(1334,p 0xaa239ce)] [])
theorem t128072_ok : checkTreeNode 11 72 11 [1,5,3,0,4,7,0,0,0,2] [10] [] t128072 = true := by
  decide +kernel
def t125223 : CertTree := (.conflictDup 3 5 7 10)
theorem t125223_ok : checkTreeNode 11 72 11 [1,0,0,9,7,5,3,10,2,4] [] [] t125223 = true := by
  decide +kernel
def t125222 : CertTree := (.branch false t161602 [(1,t161603),(7,t161604)])
theorem t125222_ok : checkTreeNode 11 72 11 [1,0,10,9,7,5,3,0,2,4] [] [] t125222 = true := by
  dsimp only [t125222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161602_ok,t161603_ok,t161604_ok]
  decide +kernel
def t125221 : CertTree := (.advance 0 2 t161601)
theorem t125221_ok : checkTreeNode 11 72 11 [1,10,0,9,7,5,3,0,2,4] [] [] t125221 = true := by
  dsimp only [t125221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161601_ok]
  decide +kernel
def t125220 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t125220_ok : checkTreeNode 11 72 11 [1,0,0,9,7,5,3,0,2,4] [10] [] t125220 = true := by
  decide +kernel
def t125219 : CertTree := (.conflictDup 4 6 7 9)
theorem t125219_ok : checkTreeNode 11 72 11 [1,0,9,0,7,5,3,10,2,4] [] [] t125219 = true := by
  decide +kernel
def t125218 : CertTree := (.branch false t161598 [(1,t161599),(7,t161600)])
theorem t125218_ok : checkTreeNode 11 72 11 [1,0,9,10,7,5,3,0,2,4] [] [] t125218 = true := by
  dsimp only [t125218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161598_ok,t161599_ok,t161600_ok]
  decide +kernel
def t125217 : CertTree := (.advance 0 2 t161597)
theorem t125217_ok : checkTreeNode 11 72 11 [1,10,9,0,7,5,3,0,2,4] [] [] t125217 = true := by
  dsimp only [t125217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161597_ok]
  decide +kernel
def t125216 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t125216_ok : checkTreeNode 11 72 11 [1,0,9,0,7,5,3,0,2,4] [10] [] t125216 = true := by
  decide +kernel
def t125215 : CertTree := (.branch false t161593 [(2,t161594),(3,t161595),(7,t161596)])
theorem t125215_ok : checkTreeNode 11 72 11 [1,9,0,0,7,5,3,0,2,4] [] [] t125215 = true := by
  dsimp only [t125215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161593_ok,t161594_ok,t161595_ok,t161596_ok]
  decide +kernel
def t125214 : CertTree := (.conflictDup 3 5 7 10)
theorem t125214_ok : checkTreeNode 11 72 11 [1,0,0,7,9,5,3,10,2,4] [] [] t125214 = true := by
  decide +kernel
def t125213 : CertTree := (.conflictDup 2 4 4 7)
theorem t125213_ok : checkTreeNode 11 72 11 [1,0,10,7,9,5,3,0,2,4] [] [] t125213 = true := by
  decide +kernel
def t125212 : CertTree := (.advance 0 2 t161592)
theorem t125212_ok : checkTreeNode 11 72 11 [1,10,0,7,9,5,3,0,2,4] [] [] t125212 = true := by
  dsimp only [t125212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161592_ok]
  decide +kernel
def t125211 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t125211_ok : checkTreeNode 11 72 11 [1,0,0,7,9,5,3,0,2,4] [10] [] t125211 = true := by
  decide +kernel
def t125210 : CertTree := (.conflictDup 2 4 7 10)
theorem t125210_ok : checkTreeNode 11 72 11 [1,0,9,7,0,5,3,10,2,4] [] [] t125210 = true := by
  decide +kernel
def t125209 : CertTree := (.branch false t161589 [(1,t161590),(7,t161591)])
theorem t125209_ok : checkTreeNode 11 72 11 [1,0,9,7,10,5,3,0,2,4] [] [] t125209 = true := by
  dsimp only [t125209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161589_ok,t161590_ok,t161591_ok]
  decide +kernel
def t125208 : CertTree := (.advance 0 2 t161588)
theorem t125208_ok : checkTreeNode 11 72 11 [1,10,9,7,0,5,3,0,2,4] [] [] t125208 = true := by
  dsimp only [t125208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161588_ok]
  decide +kernel
def t125207 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t125207_ok : checkTreeNode 11 72 11 [1,0,9,7,0,5,3,0,2,4] [10] [] t125207 = true := by
  decide +kernel
def t125206 : CertTree := (.branch false t161584 [(2,t161585),(4,t161586),(7,t161587)])
theorem t125206_ok : checkTreeNode 11 72 11 [1,9,0,7,0,5,3,0,2,4] [] [] t125206 = true := by
  dsimp only [t125206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161584_ok,t161585_ok,t161586_ok,t161587_ok]
  decide +kernel
def t125205 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125205_ok : checkTreeNode 11 72 11 [1,0,7,0,9,5,3,10,2,4] [] [] t125205 = true := by
  decide +kernel
def t125204 : CertTree := (.conflictDup 2 4 4 7)
theorem t125204_ok : checkTreeNode 11 72 11 [1,0,7,10,9,5,3,0,2,4] [] [] t125204 = true := by
  decide +kernel
def t125203 : CertTree := (.conflictDup 1 3 4 7)
theorem t125203_ok : checkTreeNode 11 72 11 [1,10,7,0,9,5,3,0,2,4] [] [] t125203 = true := by
  decide +kernel
def t125202 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t125202_ok : checkTreeNode 11 72 11 [1,0,7,0,9,5,3,0,2,4] [10] [] t125202 = true := by
  decide +kernel
def t125201 : CertTree := (.conflictDup 2 4 7 10)
theorem t125201_ok : checkTreeNode 11 72 11 [1,0,7,9,0,5,3,10,2,4] [] [] t125201 = true := by
  decide +kernel
def t125200 : CertTree := (.branch false t161581 [(1,t161582),(7,t161583)])
theorem t125200_ok : checkTreeNode 11 72 11 [1,0,7,9,10,5,3,0,2,4] [] [] t125200 = true := by
  dsimp only [t125200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161581_ok,t161582_ok,t161583_ok]
  decide +kernel
def t125199 : CertTree := (.advance 0 2 t161580)
theorem t125199_ok : checkTreeNode 11 72 11 [1,10,7,9,0,5,3,0,2,4] [] [] t125199 = true := by
  dsimp only [t125199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161580_ok]
  decide +kernel
def t125198 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t125198_ok : checkTreeNode 11 72 11 [1,0,7,9,0,5,3,0,2,4] [10] [] t125198 = true := by
  decide +kernel
def t125197 : CertTree := (.branch false t161576 [(3,t161577),(4,t161578),(7,t161579)])
theorem t125197_ok : checkTreeNode 11 72 11 [1,9,7,0,0,5,3,0,2,4] [] [] t125197 = true := by
  dsimp only [t125197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161576_ok,t161577_ok,t161578_ok,t161579_ok]
  decide +kernel
def t88578 : CertTree := (.branch false t128082 [(3,t128083),(5,t128084),(6,t128085),(8,t128086)])
theorem t88578_ok : checkTreeNode 11 72 10 [1,5,3,0,4,0,0,7,0,2] [] [] t88578 = true := by
  dsimp only [t88578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128082_ok,t128083_ok,t128084_ok,t128085_ok,t128086_ok]
  decide +kernel
def t88577 : CertTree := (.branch false t128077 [(3,t128078),(5,t128079),(7,t128080),(8,t128081)])
theorem t88577_ok : checkTreeNode 11 72 10 [1,5,3,0,4,0,7,0,0,2] [] [] t88577 = true := by
  dsimp only [t88577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128077_ok,t128078_ok,t128079_ok,t128080_ok,t128081_ok]
  decide +kernel
def t88576 : CertTree := (.branch false t128072 [(3,t128073),(6,t128074),(7,t128075),(8,t128076)])
theorem t88576_ok : checkTreeNode 11 72 10 [1,5,3,0,4,7,0,0,0,2] [] [] t88576 = true := by
  dsimp only [t88576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128072_ok,t128073_ok,t128074_ok,t128075_ok,t128076_ok]
  decide +kernel
def t86313 : CertTree := (.conflictDup 4 7 7 10)
theorem t86313_ok : checkTreeNode 11 72 10 [1,0,0,0,7,5,3,9,2,4] [] [] t86313 = true := by
  decide +kernel
def t86312 : CertTree := (.branch false t125220 [(1,t125221),(2,t125222),(7,t125223)])
theorem t86312_ok : checkTreeNode 11 72 10 [1,0,0,9,7,5,3,0,2,4] [] [] t86312 = true := by
  dsimp only [t86312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125220_ok,t125221_ok,t125222_ok,t125223_ok]
  decide +kernel
def t86311 : CertTree := (.branch false t125216 [(1,t125217),(3,t125218),(7,t125219)])
theorem t86311_ok : checkTreeNode 11 72 10 [1,0,9,0,7,5,3,0,2,4] [] [] t86311 = true := by
  dsimp only [t86311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125216_ok,t125217_ok,t125218_ok,t125219_ok]
  decide +kernel
def t86310 : CertTree := (.advance 0 2 t125215)
theorem t86310_ok : checkTreeNode 11 72 10 [1,9,0,0,7,5,3,0,2,4] [] [] t86310 = true := by
  dsimp only [t86310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125215_ok]
  decide +kernel
def t86309 : CertTree := (.dual 8 [(1,p 0x2a520e21061a5922082),(1,p 0x21081238a1082)] [])
theorem t86309_ok : checkTreeNode 11 72 10 [1,0,0,0,7,5,3,0,2,4] [9] [] t86309 = true := by
  decide +kernel
def t86308 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t86308_ok : checkTreeNode 11 72 10 [1,0,0,7,0,5,3,9,2,4] [] [] t86308 = true := by
  decide +kernel
def t86307 : CertTree := (.branch false t125211 [(1,t125212),(2,t125213),(7,t125214)])
theorem t86307_ok : checkTreeNode 11 72 10 [1,0,0,7,9,5,3,0,2,4] [] [] t86307 = true := by
  dsimp only [t86307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125211_ok,t125212_ok,t125213_ok,t125214_ok]
  decide +kernel
def t86306 : CertTree := (.branch false t125207 [(1,t125208),(4,t125209),(7,t125210)])
theorem t86306_ok : checkTreeNode 11 72 10 [1,0,9,7,0,5,3,0,2,4] [] [] t86306 = true := by
  dsimp only [t86306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125207_ok,t125208_ok,t125209_ok,t125210_ok]
  decide +kernel
def t86305 : CertTree := (.advance 0 2 t125206)
theorem t86305_ok : checkTreeNode 11 72 10 [1,9,0,7,0,5,3,0,2,4] [] [] t86305 = true := by
  dsimp only [t86305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125206_ok]
  decide +kernel
def t86304 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t86304_ok : checkTreeNode 11 72 10 [1,0,0,7,0,5,3,0,2,4] [9] [] t86304 = true := by
  decide +kernel
def t86303 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t86303_ok : checkTreeNode 11 72 10 [1,0,7,0,0,5,3,9,2,4] [] [] t86303 = true := by
  decide +kernel
def t86302 : CertTree := (.branch false t125202 [(1,t125203),(3,t125204),(7,t125205)])
theorem t86302_ok : checkTreeNode 11 72 10 [1,0,7,0,9,5,3,0,2,4] [] [] t86302 = true := by
  dsimp only [t86302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125202_ok,t125203_ok,t125204_ok,t125205_ok]
  decide +kernel
def t86301 : CertTree := (.branch false t125198 [(1,t125199),(4,t125200),(7,t125201)])
theorem t86301_ok : checkTreeNode 11 72 10 [1,0,7,9,0,5,3,0,2,4] [] [] t86301 = true := by
  dsimp only [t86301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125198_ok,t125199_ok,t125200_ok,t125201_ok]
  decide +kernel
def t86300 : CertTree := (.advance 0 2 t125197)
theorem t86300_ok : checkTreeNode 11 72 10 [1,9,7,0,0,5,3,0,2,4] [] [] t86300 = true := by
  dsimp only [t86300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125197_ok]
  decide +kernel
def t86299 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cf1883122082),(682,p 0x4a1034910830e1882),(454,p 0x10840d10840a1082),(455,p 0x14a50a1082)] [])
theorem t86299_ok : checkTreeNode 11 72 10 [1,0,7,0,0,5,3,0,2,4] [9] [] t86299 = true := by
  decide +kernel
def t53070 : CertTree := (.advance 0 3 t88578)
theorem t53070_ok : checkTreeNode 11 72 9 [1,5,3,0,4,0,0,7,0,2] [] [] t53070 = true := by
  dsimp only [t53070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88578_ok]
  decide +kernel
def t53069 : CertTree := (.advance 0 3 t88577)
theorem t53069_ok : checkTreeNode 11 72 9 [1,5,3,0,4,0,7,0,0,2] [] [] t53069 = true := by
  dsimp only [t53069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88577_ok]
  decide +kernel
def t53068 : CertTree := (.advance 0 3 t88576)
theorem t53068_ok : checkTreeNode 11 72 9 [1,5,3,0,4,7,0,0,0,2] [] [] t53068 = true := by
  dsimp only [t53068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88576_ok]
  decide +kernel
def t51827 : CertTree := (.branch false t86309 [(1,t86310),(2,t86311),(3,t86312),(7,t86313)])
theorem t51827_ok : checkTreeNode 11 72 9 [1,0,0,0,7,5,3,0,2,4] [] [] t51827 = true := by
  dsimp only [t51827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86309_ok,t86310_ok,t86311_ok,t86312_ok,t86313_ok]
  decide +kernel
def t51826 : CertTree := (.branch false t86304 [(1,t86305),(2,t86306),(4,t86307),(7,t86308)])
theorem t51826_ok : checkTreeNode 11 72 9 [1,0,0,7,0,5,3,0,2,4] [] [] t51826 = true := by
  dsimp only [t51826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86304_ok,t86305_ok,t86306_ok,t86307_ok,t86308_ok]
  decide +kernel
def t51825 : CertTree := (.branch false t86299 [(1,t86300),(3,t86301),(4,t86302),(7,t86303)])
theorem t51825_ok : checkTreeNode 11 72 9 [1,0,7,0,0,5,3,0,2,4] [] [] t51825 = true := by
  dsimp only [t51825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86299_ok,t86300_ok,t86301_ok,t86302_ok,t86303_ok]
  decide +kernel
def t27088 : CertTree := (.conflictDup 0 3 8 10)
theorem t27088_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,0,0,7,2] [] [] t27088 = true := by
  decide +kernel
def t27087 : CertTree := (.advance 1 3 t53070)
theorem t27087_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,0,7,0,2] [] [] t27087 = true := by
  dsimp only [t27087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53070_ok]
  decide +kernel
def t27086 : CertTree := (.advance 1 3 t53069)
theorem t27086_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,7,0,0,2] [] [] t27086 = true := by
  dsimp only [t27086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53069_ok]
  decide +kernel
def t27085 : CertTree := (.advance 1 3 t53068)
theorem t27085_ok : checkTreeNode 11 72 8 [1,5,3,0,4,7,0,0,0,2] [] [] t27085 = true := by
  dsimp only [t27085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53068_ok]
  decide +kernel
def t27084 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t27084_ok : checkTreeNode 11 72 8 [1,5,3,7,4,0,0,0,0,2] [] [] t27084 = true := by
  decide +kernel
def t27083 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t27083_ok : checkTreeNode 11 72 8 [1,5,3,0,4,0,0,0,0,2] [7] [] t27083 = true := by
  decide +kernel
def t26841 : CertTree := (.dual 1 [(1,p 0x44f18c61218c6)] [])
theorem t26841_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,0,7,2] [5] [] t26841 = true := by
  decide +kernel
def t26840 : CertTree := (.dual 5001 [(278,p 0x1529282a890628f2c518828c2),(833,p 0x1529282278c628b1c318818c2),(278,p 0x63182108)] [])
theorem t26840_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,7,0,2] [5] [] t26840 = true := by
  decide +kernel
def t26839 : CertTree := (.dual 16 [(1,p 0x1554a41c890628f2c518828c2),(2,p 0x154c841c78c628b1c318818c2),(1,p 0x2a421018c61218c6),(1,p 0xa9084063182108)] [])
theorem t26839_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,7,0,0,2] [5] [] t26839 = true := by
  decide +kernel
def t26838 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t26838_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,0,0,0,2] [5] [] t26838 = true := by
  decide +kernel
def t26837 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t26837_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,0,0,0,2] [5] [] t26837 = true := by
  decide +kernel
def t26836 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t26836_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,0,0,0,2] [5] [] t26836 = true := by
  decide +kernel
def t26835 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t26835_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,0,0,2] [7,5] [] t26835 = true := by
  decide +kernel
def t26585 : CertTree := (.dual 30 [(1,p 0x89e6962882),(2,p 0x79a5922082),(2,p 0x69638e1882),(1,p 0xb10840a1082)] [])
theorem t26585_ok : checkTreeNode 11 72 8 [1,0,0,0,0,5,3,7,2,4] [] [] t26585 = true := by
  decide +kernel
def t26584 : CertTree := (.advance 5 7 t51827)
theorem t26584_ok : checkTreeNode 11 72 8 [1,0,0,0,7,5,3,0,2,4] [] [] t26584 = true := by
  dsimp only [t26584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51827_ok]
  decide +kernel
def t26583 : CertTree := (.advance 5 7 t51826)
theorem t26583_ok : checkTreeNode 11 72 8 [1,0,0,7,0,5,3,0,2,4] [] [] t26583 = true := by
  dsimp only [t26583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51826_ok]
  decide +kernel
def t26582 : CertTree := (.advance 5 7 t51825)
theorem t26582_ok : checkTreeNode 11 72 8 [1,0,7,0,0,5,3,0,2,4] [] [] t26582 = true := by
  dsimp only [t26582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51825_ok]
  decide +kernel
def t26581 : CertTree := (.conflictDup 0 2 5 7)
theorem t26581_ok : checkTreeNode 11 72 8 [1,7,0,0,0,5,3,0,2,4] [] [] t26581 = true := by
  decide +kernel
def t26580 : CertTree := (.dual 8 [(1,p 0xa94838841879a5922082),(1,p 0x842069238a1082)] [])
theorem t26580_ok : checkTreeNode 11 72 8 [1,0,0,0,0,5,3,0,2,4] [7] [] t26580 = true := by
  decide +kernel
def t11139 : CertTree := (.branch false t27083 [(3,t27084),(5,t27085),(6,t27086),(7,t27087),(8,t27088)])
theorem t11139_ok : checkTreeNode 11 72 7 [1,5,3,0,4,0,0,0,0,2] [] [] t11139 = true := by
  dsimp only [t11139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27083_ok,t27084_ok,t27085_ok,t27086_ok,t27087_ok,t27088_ok]
  decide +kernel
def t11058 : CertTree := (.dual 10 [(1,p 0x155513cd2c418820c2),(1,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t11058_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,0,6,2] [5] [] t11058 = true := by
  decide +kernel
def t11057 : CertTree := (.dual 10 [(1,p 0x2a52505513cd2c418820c2),(1,p 0x2a525044f34b1c318818c2),(1,p 0x6962108)] [])
theorem t11057_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,6,0,2] [5] [] t11057 = true := by
  decide +kernel
def t11056 : CertTree := (.dual 10 [(1,p 0x2aa9483913cd2c418820c2),(1,p 0x2a890838f34b1c318818c2),(1,p 0x5484206962108)] [])
theorem t11056_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,6,0,0,2] [5] [] t11056 = true := by
  decide +kernel
def t11055 : CertTree := (.dual 16 [(2,p 0x2aaa241cc3cd24418820c2),(1,p 0x2aaa239cc34b1c318818c2),(1,p 0x5513c739869218c6),(1,p 0x5511ce7162108)] [])
theorem t11055_ok : checkTreeNode 11 72 7 [1,3,0,0,0,6,0,0,0,2] [5] [] t11055 = true := by
  decide +kernel
def t11054 : CertTree := (.branch false t26835 [(2,t26836),(3,t26837),(5,t26838),(6,t26839),(7,t26840),(8,t26841)])
theorem t11054_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,0,0,2] [5] [] t11054 = true := by
  dsimp only [t11054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26835_ok,t26836_ok,t26837_ok,t26838_ok,t26839_ok,t26840_ok,t26841_ok]
  decide +kernel
def t11053 : CertTree := (.dual 10001 [(227,p 0x2aaaaaa2394834518828c2),(682,p 0x2aaaa89e31482c418820c2),(227,p 0x2aaa279e31482c418820c2),(228,p 0x2aaa279a314824418820c2),(1136,p 0xaa279a294a)] [])
theorem t11053_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,0,0,2] [5] [] t11053 = true := by
  decide +kernel
def t11052 : CertTree := (.dual 8 [(1,p 0x2aaaa89e68a41842082102),(1,p 0x2a89e69a2108)] [])
theorem t11052_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,0,0,0,2] [5] [] t11052 = true := by
  decide +kernel
def t11051 : CertTree := (.dual 30 [(1,p 0x55555544f34518828c2),(2,p 0x5555513cd2c418820c2),(2,p 0x5553cf34b1c318818c2),(1,p 0x29291e6962108)] [])
theorem t11051_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,0,0,0,2] [6,5] [] t11051 = true := by
  decide +kernel
def t10985 : CertTree := (.branch false t26580 [(1,t26581),(2,t26582),(3,t26583),(4,t26584),(7,t26585)])
theorem t10985_ok : checkTreeNode 11 72 7 [1,0,0,0,0,5,3,0,2,4] [] [] t10985 = true := by
  dsimp only [t10985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26580_ok,t26581_ok,t26582_ok,t26583_ok,t26584_ok,t26585_ok]
  decide +kernel
def t3547 : CertTree := (.advance 0 2 t11139)
theorem t3547_ok : checkTreeNode 11 72 6 [1,5,3,0,4,0,0,0,0,2] [] [] t3547 = true := by
  dsimp only [t3547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11139_ok]
  decide +kernel
def t3546 : CertTree := (.dual 10001 [(147,p 0x2aaaa990628d1883162882),(74,p 0x2aaaa88e628d1883162882),(147,p 0x2aaaa88e628d1883122082),(220,p 0x2aaaa88e628d1483122082),(221,p 0x2aaa278e628d1483122082),(1176,p 0x2aaa278e628b10830e1882)] [])
theorem t3546_ok : checkTreeNode 11 72 6 [1,0,3,0,4,0,0,0,0,2] [5] [] t3546 = true := by
  decide +kernel
def t3530 : CertTree := (.branch false t11051 [(2,t11052),(3,t11053),(4,t11054),(5,t11055),(6,t11056),(7,t11057),(8,t11058)])
theorem t3530_ok : checkTreeNode 11 72 6 [1,3,0,0,0,0,0,0,0,2] [5] [] t3530 = true := by
  dsimp only [t3530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11051_ok,t11052_ok,t11053_ok,t11054_ok,t11055_ok,t11056_ok,t11057_ok,t11058_ok]
  decide +kernel
def t3518 : CertTree := (.dual 40 [(1,p 0x2a79648e1882),(4,p 0x1e69648e1882),(1,p 0x1e69648a1082),(4,p 0x1e59648a1082),(5,p 0x1e59638a1082)] [])
theorem t3518_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,5,2,4] [] [] t3518 = true := by
  decide +kernel
def t3517 : CertTree := (.advance 8 10 t10985)
theorem t3517_ok : checkTreeNode 11 72 6 [1,0,0,0,0,5,3,0,2,4] [] [] t3517 = true := by
  dsimp only [t3517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10985_ok]
  decide +kernel
end Pure11L72
