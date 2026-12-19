import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227348 : CertTree := (.conflictDup 0 4 6 10)
theorem t227348_ok : checkTreeNode 11 72 16 [1,8,15,4,6,7,12,11,3,2] [] [] t227348 = true := by
  decide +kernel
def t227347 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227347_ok : checkTreeNode 11 72 16 [1,8,0,4,6,7,12,11,3,2] [15] [] t227347 = true := by
  decide +kernel
def t227346 : CertTree := (.conflictDup 0 4 6 10)
theorem t227346_ok : checkTreeNode 11 72 16 [1,7,15,4,6,11,13,9,3,2] [] [] t227346 = true := by
  decide +kernel
def t227345 : CertTree := (.dual 1 [] [])
theorem t227345_ok : checkTreeNode 11 72 16 [1,7,0,4,6,11,13,9,3,2] [15] [] t227345 = true := by
  decide +kernel
def t227344 : CertTree := (.conflictDup 2 5 6 10)
theorem t227344_ok : checkTreeNode 11 72 16 [1,7,15,4,6,12,9,11,3,2] [13] [] t227344 = true := by
  decide +kernel
def t227343 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227343_ok : checkTreeNode 11 72 16 [1,7,0,4,6,12,9,11,3,2] [15,13] [] t227343 = true := by
  decide +kernel
def t227342 : CertTree := (.conflictDup 5 7 7 10)
theorem t227342_ok : checkTreeNode 11 72 16 [1,7,6,4,12,11,9,15,3,2] [] [] t227342 = true := by
  decide +kernel
def t227341 : CertTree := (.dual 4 [(1,p 0x2a420e)] [])
theorem t227341_ok : checkTreeNode 11 72 16 [1,7,6,4,12,11,9,0,3,2] [15] [] t227341 = true := by
  decide +kernel
def t223682 : CertTree := (.branch false t227347 [(2,t227348)])
theorem t223682_ok : checkTreeNode 11 72 15 [1,8,0,4,6,7,12,11,3,2] [] [] t223682 = true := by
  dsimp only [t223682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227347_ok,t227348_ok]
  decide +kernel
def t223681 : CertTree := (.conflictDup 3 6 7 9)
theorem t223681_ok : checkTreeNode 11 72 15 [1,8,0,4,6,7,11,14,3,2] [12] [] t223681 = true := by
  decide +kernel
def t223680 : CertTree := (.conflictDup 2 4 5 7)
theorem t223680_ok : checkTreeNode 11 72 15 [1,8,14,4,6,7,11,0,3,2] [12] [] t223680 = true := by
  decide +kernel
def t223679 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223679_ok : checkTreeNode 11 72 15 [1,8,0,4,6,7,11,0,3,2] [14,12] [] t223679 = true := by
  decide +kernel
def t223678 : CertTree := (.branch false t227345 [(2,t227346)])
theorem t223678_ok : checkTreeNode 11 72 15 [1,7,0,4,6,11,13,9,3,2] [] [] t223678 = true := by
  dsimp only [t223678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227345_ok,t227346_ok]
  decide +kernel
def t223677 : CertTree := (.branch false t227343 [(2,t227344)])
theorem t223677_ok : checkTreeNode 11 72 15 [1,7,0,4,6,12,9,11,3,2] [13] [] t223677 = true := by
  dsimp only [t223677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227343_ok,t227344_ok]
  decide +kernel
def t223676 : CertTree := (.conflictDup 2 4 7 10)
theorem t223676_ok : checkTreeNode 11 72 15 [1,7,14,4,6,11,9,13,3,2] [12] [] t223676 = true := by
  decide +kernel
def t223675 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223675_ok : checkTreeNode 11 72 15 [1,7,0,4,6,11,9,13,3,2] [14,12] [] t223675 = true := by
  decide +kernel
def t223674 : CertTree := (.conflictDup 0 4 6 10)
theorem t223674_ok : checkTreeNode 11 72 15 [1,7,14,4,6,13,9,12,3,2] [11] [] t223674 = true := by
  decide +kernel
def t223673 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223673_ok : checkTreeNode 11 72 15 [1,7,0,4,6,13,9,12,3,2] [14,11] [] t223673 = true := by
  decide +kernel
def t223672 : CertTree := (.conflictDup 2 4 7 10)
theorem t223672_ok : checkTreeNode 11 72 15 [1,7,14,4,6,9,11,13,3,2] [12] [] t223672 = true := by
  decide +kernel
def t223671 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223671_ok : checkTreeNode 11 72 15 [1,7,0,4,6,9,11,13,3,2] [14,12] [] t223671 = true := by
  decide +kernel
def t223670 : CertTree := (.conflictDup 2 4 7 10)
theorem t223670_ok : checkTreeNode 11 72 15 [1,7,14,4,6,9,12,13,3,2] [11] [] t223670 = true := by
  decide +kernel
def t223669 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223669_ok : checkTreeNode 11 72 15 [1,7,0,4,6,9,12,13,3,2] [14,11] [] t223669 = true := by
  decide +kernel
def t223668 : CertTree := (.conflictDup 2 5 7 10)
theorem t223668_ok : checkTreeNode 11 72 15 [1,7,9,4,6,12,11,14,3,2] [] [] t223668 = true := by
  decide +kernel
def t223667 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223667_ok : checkTreeNode 11 72 15 [1,7,9,4,6,12,11,0,3,2] [14] [] t223667 = true := by
  decide +kernel
def t223666 : CertTree := (.conflictDup 2 5 7 10)
theorem t223666_ok : checkTreeNode 11 72 15 [1,11,6,4,9,7,8,14,3,2] [] [] t223666 = true := by
  decide +kernel
def t223665 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223665_ok : checkTreeNode 11 72 15 [1,11,6,4,9,7,8,0,3,2] [14] [] t223665 = true := by
  decide +kernel
def t223664 : CertTree := (.branch false t227341 [(7,t227342)])
theorem t223664_ok : checkTreeNode 11 72 15 [1,7,6,4,12,11,9,0,3,2] [] [] t223664 = true := by
  dsimp only [t223664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227341_ok,t227342_ok]
  decide +kernel
def t214878 : CertTree := (.conflictDup 3 6 6 10)
theorem t214878_ok : checkTreeNode 11 72 14 [1,8,0,4,6,13,7,11,3,2] [12] [] t214878 = true := by
  decide +kernel
def t214877 : CertTree := (.conflictDup 2 5 6 10)
theorem t214877_ok : checkTreeNode 11 72 14 [1,8,13,4,6,0,7,11,3,2] [12] [] t214877 = true := by
  decide +kernel
def t214876 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214876_ok : checkTreeNode 11 72 14 [1,8,0,4,6,0,7,11,3,2] [13,12] [] t214876 = true := by
  decide +kernel
def t214875 : CertTree := (.conflictDup 5 7 7 10)
theorem t214875_ok : checkTreeNode 11 72 14 [1,8,0,4,6,11,7,13,3,2] [12] [] t214875 = true := by
  decide +kernel
def t214874 : CertTree := (.conflictDup 2 4 4 6)
theorem t214874_ok : checkTreeNode 11 72 14 [1,8,13,4,6,11,7,0,3,2] [12] [] t214874 = true := by
  decide +kernel
def t214873 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214873_ok : checkTreeNode 11 72 14 [1,8,0,4,6,11,7,0,3,2] [13,12] [] t214873 = true := by
  decide +kernel
def t214872 : CertTree := (.conflictDup 4 6 6 8)
theorem t214872_ok : checkTreeNode 11 72 14 [1,8,0,4,6,13,7,12,3,2] [11] [] t214872 = true := by
  decide +kernel
def t214871 : CertTree := (.conflictDup 2 4 7 10)
theorem t214871_ok : checkTreeNode 11 72 14 [1,8,13,4,6,0,7,12,3,2] [11] [] t214871 = true := by
  decide +kernel
def t214870 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214870_ok : checkTreeNode 11 72 14 [1,8,0,4,6,0,7,12,3,2] [13,11] [] t214870 = true := by
  decide +kernel
def t214869 : CertTree := (.conflictDup 4 6 7 10)
theorem t214869_ok : checkTreeNode 11 72 14 [1,8,0,4,6,12,7,13,3,2] [11] [] t214869 = true := by
  decide +kernel
def t214868 : CertTree := (.conflictDup 1 4 4 7)
theorem t214868_ok : checkTreeNode 11 72 14 [1,8,13,4,6,12,7,0,3,2] [11] [] t214868 = true := by
  decide +kernel
def t214867 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214867_ok : checkTreeNode 11 72 14 [1,8,0,4,6,12,7,0,3,2] [13,11] [] t214867 = true := by
  decide +kernel
def t214866 : CertTree := (.advance 7 9 t223682)
theorem t214866_ok : checkTreeNode 11 72 14 [1,8,0,4,6,7,12,11,3,2] [] [] t214866 = true := by
  dsimp only [t214866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223682_ok]
  decide +kernel
def t214865 : CertTree := (.branch false t223679 [(2,t223680),(7,t223681)])
theorem t214865_ok : checkTreeNode 11 72 14 [1,8,0,4,6,7,11,0,3,2] [12] [] t214865 = true := by
  dsimp only [t214865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223679_ok,t223680_ok,t223681_ok]
  decide +kernel
def t214864 : CertTree := (.conflictDup 3 6 6 9)
theorem t214864_ok : checkTreeNode 11 72 14 [1,7,0,4,6,13,11,9,3,2] [] [] t214864 = true := by
  decide +kernel
def t214863 : CertTree := (.conflictDup 0 4 6 10)
theorem t214863_ok : checkTreeNode 11 72 14 [1,7,13,4,6,0,11,9,3,2] [] [] t214863 = true := by
  decide +kernel
def t214862 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t214862_ok : checkTreeNode 11 72 14 [1,7,0,4,6,0,11,9,3,2] [13] [] t214862 = true := by
  decide +kernel
def t214861 : CertTree := (.advance 7 10 t223678)
theorem t214861_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,13,9,3,2] [] [] t214861 = true := by
  dsimp only [t214861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223678_ok]
  decide +kernel
def t214860 : CertTree := (.conflictDup 2 4 4 6)
theorem t214860_ok : checkTreeNode 11 72 14 [1,7,13,4,6,11,0,9,3,2] [] [] t214860 = true := by
  decide +kernel
def t214859 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t214859_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,0,9,3,2] [13] [] t214859 = true := by
  decide +kernel
def t214858 : CertTree := (.conflictDup 0 4 6 10)
theorem t214858_ok : checkTreeNode 11 72 14 [1,7,13,4,6,12,9,11,3,2] [] [] t214858 = true := by
  decide +kernel
def t214857 : CertTree := (.advance 7 9 t223677)
theorem t214857_ok : checkTreeNode 11 72 14 [1,7,0,4,6,12,9,11,3,2] [13] [] t214857 = true := by
  dsimp only [t214857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223677_ok]
  decide +kernel
def t214856 : CertTree := (.conflictDup 3 6 6 9)
theorem t214856_ok : checkTreeNode 11 72 14 [1,7,0,4,6,13,9,11,3,2] [12] [] t214856 = true := by
  decide +kernel
def t214855 : CertTree := (.conflictDup 0 4 6 10)
theorem t214855_ok : checkTreeNode 11 72 14 [1,7,13,4,6,0,9,11,3,2] [12] [] t214855 = true := by
  decide +kernel
def t214854 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214854_ok : checkTreeNode 11 72 14 [1,7,0,4,6,0,9,11,3,2] [13,12] [] t214854 = true := by
  decide +kernel
def t214853 : CertTree := (.branch false t223675 [(2,t223676)])
theorem t214853_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,9,13,3,2] [12] [] t214853 = true := by
  dsimp only [t214853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223675_ok,t223676_ok]
  decide +kernel
def t214852 : CertTree := (.conflictDup 1 3 5 7)
theorem t214852_ok : checkTreeNode 11 72 14 [1,7,13,4,6,11,9,0,3,2] [12] [] t214852 = true := by
  decide +kernel
def t214851 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214851_ok : checkTreeNode 11 72 14 [1,7,0,4,6,11,9,0,3,2] [13,12] [] t214851 = true := by
  decide +kernel
def t214850 : CertTree := (.branch false t223673 [(2,t223674)])
theorem t214850_ok : checkTreeNode 11 72 14 [1,7,0,4,6,13,9,12,3,2] [11] [] t214850 = true := by
  dsimp only [t214850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223673_ok,t223674_ok]
  decide +kernel
def t214849 : CertTree := (.conflictDup 2 4 7 10)
theorem t214849_ok : checkTreeNode 11 72 14 [1,7,13,4,6,0,9,12,3,2] [11] [] t214849 = true := by
  decide +kernel
def t214848 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214848_ok : checkTreeNode 11 72 14 [1,7,0,4,6,0,9,12,3,2] [13,11] [] t214848 = true := by
  decide +kernel
def t214847 : CertTree := (.conflictDup 4 6 7 10)
theorem t214847_ok : checkTreeNode 11 72 14 [1,7,0,4,6,12,9,13,3,2] [11] [] t214847 = true := by
  decide +kernel
def t214846 : CertTree := (.conflictDup 0 3 5 7)
theorem t214846_ok : checkTreeNode 11 72 14 [1,7,13,4,6,12,9,0,3,2] [11] [] t214846 = true := by
  decide +kernel
def t214845 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214845_ok : checkTreeNode 11 72 14 [1,7,0,4,6,12,9,0,3,2] [13,11] [] t214845 = true := by
  decide +kernel
def t214844 : CertTree := (.conflictDup 2 5 6 8)
theorem t214844_ok : checkTreeNode 11 72 14 [1,7,13,4,6,9,12,11,3,2] [] [] t214844 = true := by
  decide +kernel
def t214843 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t214843_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,12,11,3,2] [13] [] t214843 = true := by
  decide +kernel
def t214842 : CertTree := (.branch false t223671 [(2,t223672)])
theorem t214842_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,11,13,3,2] [12] [] t214842 = true := by
  dsimp only [t214842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223671_ok,t223672_ok]
  decide +kernel
def t214841 : CertTree := (.conflictDup 1 3 5 7)
theorem t214841_ok : checkTreeNode 11 72 14 [1,7,13,4,6,9,11,0,3,2] [12] [] t214841 = true := by
  decide +kernel
def t214840 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214840_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,11,0,3,2] [13,12] [] t214840 = true := by
  decide +kernel
def t214839 : CertTree := (.branch false t223669 [(2,t223670)])
theorem t214839_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,12,13,3,2] [11] [] t214839 = true := by
  dsimp only [t214839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223669_ok,t223670_ok]
  decide +kernel
def t214838 : CertTree := (.conflictDup 0 3 5 7)
theorem t214838_ok : checkTreeNode 11 72 14 [1,7,13,4,6,9,12,0,3,2] [11] [] t214838 = true := by
  decide +kernel
def t214837 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214837_ok : checkTreeNode 11 72 14 [1,7,0,4,6,9,12,0,3,2] [13,11] [] t214837 = true := by
  decide +kernel
def t214836 : CertTree := (.branch false t223667 [(7,t223668)])
theorem t214836_ok : checkTreeNode 11 72 14 [1,7,9,4,6,12,11,0,3,2] [] [] t214836 = true := by
  dsimp only [t214836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223667_ok,t223668_ok]
  decide +kernel
def t214835 : CertTree := (.branch false t223665 [(7,t223666)])
theorem t214835_ok : checkTreeNode 11 72 14 [1,11,6,4,9,7,8,0,3,2] [] [] t214835 = true := by
  dsimp only [t214835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223665_ok,t223666_ok]
  decide +kernel
def t214834 : CertTree := (.conflictDup 2 6 6 9)
theorem t214834_ok : checkTreeNode 11 72 14 [1,0,6,4,7,8,13,9,3,2] [] [] t214834 = true := by
  decide +kernel
def t214833 : CertTree := (.conflictDup 0 2 7 10)
theorem t214833_ok : checkTreeNode 11 72 14 [1,13,6,4,7,8,0,9,3,2] [] [] t214833 = true := by
  decide +kernel
def t214832 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t214832_ok : checkTreeNode 11 72 14 [1,0,6,4,7,8,0,9,3,2] [13] [] t214832 = true := by
  decide +kernel
def t214831 : CertTree := (.advance 0 3 t223664)
theorem t214831_ok : checkTreeNode 11 72 14 [1,7,6,4,12,11,9,0,3,2] [] [] t214831 = true := by
  dsimp only [t214831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223664_ok]
  decide +kernel
def t196856 : CertTree := (.conflictDup 4 6 6 8)
theorem t196856_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,7,11,3,2] [] [] t196856 = true := by
  decide +kernel
def t196855 : CertTree := (.conflictDup 2 4 7 10)
theorem t196855_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,7,11,3,2] [] [] t196855 = true := by
  decide +kernel
def t196854 : CertTree := (.branch false t214876 [(2,t214877),(5,t214878)])
theorem t196854_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,7,11,3,2] [12] [] t196854 = true := by
  dsimp only [t196854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214876_ok,t214877_ok,t214878_ok]
  decide +kernel
def t196853 : CertTree := (.conflictDup 4 6 7 10)
theorem t196853_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,7,12,3,2] [] [] t196853 = true := by
  decide +kernel
def t196852 : CertTree := (.conflictDup 1 4 4 7)
theorem t196852_ok : checkTreeNode 11 72 13 [1,8,12,4,6,11,7,0,3,2] [] [] t196852 = true := by
  decide +kernel
def t196851 : CertTree := (.branch false t214873 [(2,t214874),(7,t214875)])
theorem t196851_ok : checkTreeNode 11 72 13 [1,8,0,4,6,11,7,0,3,2] [12] [] t196851 = true := by
  dsimp only [t196851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214873_ok,t214874_ok,t214875_ok]
  decide +kernel
def t196850 : CertTree := (.conflictDup 2 4 7 9)
theorem t196850_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,7,12,3,2] [] [] t196850 = true := by
  decide +kernel
def t196849 : CertTree := (.conflictDup 1 3 5 7)
theorem t196849_ok : checkTreeNode 11 72 13 [1,8,11,4,6,12,7,0,3,2] [] [] t196849 = true := by
  decide +kernel
def t196848 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t196848_ok : checkTreeNode 11 72 13 [1,8,11,4,6,0,7,0,3,2] [12] [] t196848 = true := by
  decide +kernel
def t196847 : CertTree := (.branch false t214870 [(2,t214871),(5,t214872)])
theorem t196847_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,7,12,3,2] [11] [] t196847 = true := by
  dsimp only [t196847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214870_ok,t214871_ok,t214872_ok]
  decide +kernel
def t196846 : CertTree := (.branch false t214867 [(2,t214868),(7,t214869)])
theorem t196846_ok : checkTreeNode 11 72 13 [1,8,0,4,6,12,7,0,3,2] [11] [] t196846 = true := by
  dsimp only [t196846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214867_ok,t214868_ok,t214869_ok]
  decide +kernel
def t196845 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t196845_ok : checkTreeNode 11 72 13 [1,8,12,4,6,0,7,0,3,2] [11] [] t196845 = true := by
  decide +kernel
def t196844 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t196844_ok : checkTreeNode 11 72 13 [1,8,0,4,6,0,7,0,3,2] [12,11] [] t196844 = true := by
  decide +kernel
def t196843 : CertTree := (.advance 4 6 t214866)
theorem t196843_ok : checkTreeNode 11 72 13 [1,8,0,4,6,7,12,11,3,2] [] [] t196843 = true := by
  dsimp only [t196843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214866_ok]
  decide +kernel
def t196842 : CertTree := (.conflictDup 2 4 7 10)
theorem t196842_ok : checkTreeNode 11 72 13 [1,8,12,4,6,7,0,11,3,2] [] [] t196842 = true := by
  decide +kernel
def t196841 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t196841_ok : checkTreeNode 11 72 13 [1,8,0,4,6,7,0,11,3,2] [12] [] t196841 = true := by
  decide +kernel
def t196840 : CertTree := (.conflictDup 3 6 7 10)
theorem t196840_ok : checkTreeNode 11 72 13 [1,8,0,4,6,7,11,12,3,2] [] [] t196840 = true := by
  decide +kernel
def t196839 : CertTree := (.conflictDup 1 4 4 7)
theorem t196839_ok : checkTreeNode 11 72 13 [1,8,12,4,6,7,11,0,3,2] [] [] t196839 = true := by
  decide +kernel
def t196838 : CertTree := (.advance 4 6 t214865)
theorem t196838_ok : checkTreeNode 11 72 13 [1,8,0,4,6,7,11,0,3,2] [12] [] t196838 = true := by
  dsimp only [t196838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214865_ok]
  decide +kernel
def t196837 : CertTree := (.conflictDup 3 6 7 10)
theorem t196837_ok : checkTreeNode 11 72 13 [1,8,11,4,6,7,0,12,3,2] [] [] t196837 = true := by
  decide +kernel
def t196836 : CertTree := (.conflictDup 1 3 5 7)
theorem t196836_ok : checkTreeNode 11 72 13 [1,8,11,4,6,7,12,0,3,2] [] [] t196836 = true := by
  decide +kernel
def t196835 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t196835_ok : checkTreeNode 11 72 13 [1,8,11,4,6,7,0,0,3,2] [12] [] t196835 = true := by
  decide +kernel
def t196834 : CertTree := (.branch false t214862 [(2,t214863),(5,t214864)])
theorem t196834_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,11,9,3,2] [] [] t196834 = true := by
  dsimp only [t196834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214862_ok,t214863_ok,t214864_ok]
  decide +kernel
def t196833 : CertTree := (.branch false t214859 [(2,t214860),(6,t214861)])
theorem t196833_ok : checkTreeNode 11 72 13 [1,7,0,4,6,11,0,9,3,2] [] [] t196833 = true := by
  dsimp only [t196833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214859_ok,t214860_ok,t214861_ok]
  decide +kernel
def t196832 : CertTree := (.branch false t214857 [(2,t214858)])
theorem t196832_ok : checkTreeNode 11 72 13 [1,7,0,4,6,12,9,11,3,2] [] [] t196832 = true := by
  dsimp only [t196832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214857_ok,t214858_ok]
  decide +kernel
def t196831 : CertTree := (.conflictDup 2 4 7 10)
theorem t196831_ok : checkTreeNode 11 72 13 [1,7,12,4,6,0,9,11,3,2] [] [] t196831 = true := by
  decide +kernel
def t196830 : CertTree := (.branch false t214854 [(2,t214855),(5,t214856)])
theorem t196830_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,9,11,3,2] [12] [] t196830 = true := by
  dsimp only [t196830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214854_ok,t214855_ok,t214856_ok]
  decide +kernel
def t196829 : CertTree := (.conflictDup 4 6 7 10)
theorem t196829_ok : checkTreeNode 11 72 13 [1,7,0,4,6,11,9,12,3,2] [] [] t196829 = true := by
  decide +kernel
def t196828 : CertTree := (.conflictDup 0 3 5 7)
theorem t196828_ok : checkTreeNode 11 72 13 [1,7,12,4,6,11,9,0,3,2] [] [] t196828 = true := by
  decide +kernel
def t196827 : CertTree := (.branch false t214851 [(2,t214852),(7,t214853)])
theorem t196827_ok : checkTreeNode 11 72 13 [1,7,0,4,6,11,9,0,3,2] [12] [] t196827 = true := by
  dsimp only [t196827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214851_ok,t214852_ok,t214853_ok]
  decide +kernel
def t196826 : CertTree := (.conflictDup 2 4 7 9)
theorem t196826_ok : checkTreeNode 11 72 13 [1,7,11,4,6,0,9,12,3,2] [] [] t196826 = true := by
  decide +kernel
def t196825 : CertTree := (.conflictDup 2 5 5 7)
theorem t196825_ok : checkTreeNode 11 72 13 [1,7,11,4,6,12,9,0,3,2] [] [] t196825 = true := by
  decide +kernel
def t196824 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c63143188),(3333,p 0x318c)] [])
theorem t196824_ok : checkTreeNode 11 72 13 [1,7,11,4,6,0,9,0,3,2] [12] [] t196824 = true := by
  decide +kernel
def t196823 : CertTree := (.branch false t214848 [(2,t214849),(5,t214850)])
theorem t196823_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,9,12,3,2] [11] [] t196823 = true := by
  dsimp only [t196823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214848_ok,t214849_ok,t214850_ok]
  decide +kernel
def t196822 : CertTree := (.branch false t214845 [(2,t214846),(7,t214847)])
theorem t196822_ok : checkTreeNode 11 72 13 [1,7,0,4,6,12,9,0,3,2] [11] [] t196822 = true := by
  dsimp only [t196822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214845_ok,t214846_ok,t214847_ok]
  decide +kernel
def t196821 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t196821_ok : checkTreeNode 11 72 13 [1,7,12,4,6,0,9,0,3,2] [11] [] t196821 = true := by
  decide +kernel
def t196820 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t196820_ok : checkTreeNode 11 72 13 [1,7,0,4,6,0,9,0,3,2] [12,11] [] t196820 = true := by
  decide +kernel
def t196819 : CertTree := (.branch false t214843 [(2,t214844)])
theorem t196819_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,12,11,3,2] [] [] t196819 = true := by
  dsimp only [t196819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214843_ok,t214844_ok]
  decide +kernel
def t196818 : CertTree := (.conflictDup 2 4 7 10)
theorem t196818_ok : checkTreeNode 11 72 13 [1,7,12,4,6,9,0,11,3,2] [] [] t196818 = true := by
  decide +kernel
def t196817 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t196817_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,0,11,3,2] [12] [] t196817 = true := by
  decide +kernel
def t196816 : CertTree := (.conflictDup 4 6 7 9)
theorem t196816_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,11,12,3,2] [] [] t196816 = true := by
  decide +kernel
def t196815 : CertTree := (.conflictDup 0 3 5 7)
theorem t196815_ok : checkTreeNode 11 72 13 [1,7,12,4,6,9,11,0,3,2] [] [] t196815 = true := by
  decide +kernel
def t196814 : CertTree := (.branch false t214840 [(2,t214841),(7,t214842)])
theorem t196814_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,11,0,3,2] [12] [] t196814 = true := by
  dsimp only [t196814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214840_ok,t214841_ok,t214842_ok]
  decide +kernel
def t196813 : CertTree := (.conflictDup 4 6 7 9)
theorem t196813_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,0,12,3,2] [11] [] t196813 = true := by
  decide +kernel
def t196812 : CertTree := (.branch false t214837 [(2,t214838),(7,t214839)])
theorem t196812_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,12,0,3,2] [11] [] t196812 = true := by
  dsimp only [t196812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214837_ok,t214838_ok,t214839_ok]
  decide +kernel
def t196811 : CertTree := (.conflictDup 1 3 3 6)
theorem t196811_ok : checkTreeNode 11 72 13 [1,7,12,4,6,9,0,0,3,2] [11] [] t196811 = true := by
  decide +kernel
def t196810 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t196810_ok : checkTreeNode 11 72 13 [1,7,0,4,6,9,0,0,3,2] [12,11] [] t196810 = true := by
  decide +kernel
def t196809 : CertTree := (.conflictDup 0 3 7 10)
theorem t196809_ok : checkTreeNode 11 72 13 [1,7,9,4,6,0,11,12,3,2] [] [] t196809 = true := by
  decide +kernel
def t196808 : CertTree := (.advance 2 4 t214836)
theorem t196808_ok : checkTreeNode 11 72 13 [1,7,9,4,6,12,11,0,3,2] [] [] t196808 = true := by
  dsimp only [t196808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214836_ok]
  decide +kernel
def t196807 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196807_ok : checkTreeNode 11 72 13 [1,7,9,4,6,0,11,0,3,2] [12] [] t196807 = true := by
  decide +kernel
def t196806 : CertTree := (.conflictDup 3 5 5 7)
theorem t196806_ok : checkTreeNode 11 72 13 [1,0,6,4,12,9,7,8,3,2] [] [] t196806 = true := by
  decide +kernel
def t196805 : CertTree := (.conflictDup 0 2 7 10)
theorem t196805_ok : checkTreeNode 11 72 13 [1,12,6,4,0,9,7,8,3,2] [] [] t196805 = true := by
  decide +kernel
def t196804 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196804_ok : checkTreeNode 11 72 13 [1,0,6,4,0,9,7,8,3,2] [12] [] t196804 = true := by
  decide +kernel
def t196803 : CertTree := (.conflictDup 2 5 6 10)
theorem t196803_ok : checkTreeNode 11 72 13 [1,0,6,4,12,7,9,8,3,2] [] [] t196803 = true := by
  decide +kernel
def t196802 : CertTree := (.conflictDup 0 2 7 10)
theorem t196802_ok : checkTreeNode 11 72 13 [1,12,6,4,0,7,9,8,3,2] [] [] t196802 = true := by
  decide +kernel
def t196801 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196801_ok : checkTreeNode 11 72 13 [1,0,6,4,0,7,9,8,3,2] [12] [] t196801 = true := by
  decide +kernel
def t196800 : CertTree := (.advance 3 5 t214835)
theorem t196800_ok : checkTreeNode 11 72 13 [1,11,6,4,9,7,8,0,3,2] [] [] t196800 = true := by
  dsimp only [t196800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214835_ok]
  decide +kernel
def t196799 : CertTree := (.branch false t214832 [(1,t214833),(6,t214834)])
theorem t196799_ok : checkTreeNode 11 72 13 [1,0,6,4,7,8,0,9,3,2] [] [] t196799 = true := by
  dsimp only [t196799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214832_ok,t214833_ok,t214834_ok]
  decide +kernel
def t196798 : CertTree := (.conflictDup 1 4 7 10)
theorem t196798_ok : checkTreeNode 11 72 13 [1,7,6,4,0,11,9,12,3,2] [] [] t196798 = true := by
  decide +kernel
def t196797 : CertTree := (.advance 1 3 t214831)
theorem t196797_ok : checkTreeNode 11 72 13 [1,7,6,4,12,11,9,0,3,2] [] [] t196797 = true := by
  dsimp only [t196797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214831_ok]
  decide +kernel
def t196796 : CertTree := (.dual 3 [(1,p 0xa4202948)] [])
theorem t196796_ok : checkTreeNode 11 72 13 [1,7,6,4,0,11,9,0,3,2] [12] [] t196796 = true := by
  decide +kernel
def t196795 : CertTree := (.conflictDup 1 4 7 10)
theorem t196795_ok : checkTreeNode 11 72 13 [1,7,6,4,11,0,9,12,3,2] [] [] t196795 = true := by
  decide +kernel
def t196794 : CertTree := (.conflictDup 2 5 5 7)
theorem t196794_ok : checkTreeNode 11 72 13 [1,7,6,4,11,12,9,0,3,2] [] [] t196794 = true := by
  decide +kernel
def t196793 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t196793_ok : checkTreeNode 11 72 13 [1,7,6,4,11,0,9,0,3,2] [12] [] t196793 = true := by
  decide +kernel
def t196792 : CertTree := (.conflictDup 1 4 7 10)
theorem t196792_ok : checkTreeNode 11 72 13 [1,7,6,4,0,9,11,12,3,2] [] [] t196792 = true := by
  decide +kernel
def t196791 : CertTree := (.dual 3 [(1,p 0x5210)] [])
theorem t196791_ok : checkTreeNode 11 72 13 [1,7,6,4,12,9,11,0,3,2] [] [] t196791 = true := by
  decide +kernel
def t196790 : CertTree := (.dual 3 [(1,p 0xa4202948)] [])
theorem t196790_ok : checkTreeNode 11 72 13 [1,7,6,4,0,9,11,0,3,2] [12] [] t196790 = true := by
  decide +kernel
def t168517 : CertTree := (.conflictDup 4 6 7 9)
theorem t168517_ok : checkTreeNode 11 72 12 [1,0,9,4,6,8,7,11,3,2] [] [] t168517 = true := by
  decide +kernel
def t168516 : CertTree := (.conflictDup 0 3 4 7)
theorem t168516_ok : checkTreeNode 11 72 12 [1,11,9,4,6,8,7,0,3,2] [] [] t168516 = true := by
  decide +kernel
def t168515 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168515_ok : checkTreeNode 11 72 12 [1,0,9,4,6,8,7,0,3,2] [11] [] t168515 = true := by
  decide +kernel
def t168514 : CertTree := (.conflictDup 5 7 7 10)
theorem t168514_ok : checkTreeNode 11 72 12 [1,0,8,4,6,9,7,11,3,2] [] [] t168514 = true := by
  decide +kernel
def t168513 : CertTree := (.conflictDup 1 3 3 6)
theorem t168513_ok : checkTreeNode 11 72 12 [1,11,8,4,6,9,7,0,3,2] [] [] t168513 = true := by
  decide +kernel
def t168512 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168512_ok : checkTreeNode 11 72 12 [1,0,8,4,6,9,7,0,3,2] [11] [] t168512 = true := by
  decide +kernel
def t168511 : CertTree := (.branch false t196854 [(2,t196855),(5,t196856)])
theorem t168511_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,7,11,3,2] [] [] t168511 = true := by
  dsimp only [t168511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196854_ok,t196855_ok,t196856_ok]
  decide +kernel
def t168510 : CertTree := (.branch false t196851 [(2,t196852),(7,t196853)])
theorem t168510_ok : checkTreeNode 11 72 12 [1,8,0,4,6,11,7,0,3,2] [] [] t168510 = true := by
  dsimp only [t168510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196851_ok,t196852_ok,t196853_ok]
  decide +kernel
def t168509 : CertTree := (.branch false t196848 [(5,t196849),(7,t196850)])
theorem t168509_ok : checkTreeNode 11 72 12 [1,8,11,4,6,0,7,0,3,2] [] [] t168509 = true := by
  dsimp only [t168509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196848_ok,t196849_ok,t196850_ok]
  decide +kernel
def t168508 : CertTree := (.branch false t196844 [(2,t196845),(5,t196846),(7,t196847)])
theorem t168508_ok : checkTreeNode 11 72 12 [1,8,0,4,6,0,7,0,3,2] [11] [] t168508 = true := by
  dsimp only [t168508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196844_ok,t196845_ok,t196846_ok,t196847_ok]
  decide +kernel
def t168507 : CertTree := (.conflictDup 5 7 7 10)
theorem t168507_ok : checkTreeNode 11 72 12 [1,0,8,4,6,7,9,11,3,2] [] [] t168507 = true := by
  decide +kernel
def t168506 : CertTree := (.conflictDup 0 2 2 4)
theorem t168506_ok : checkTreeNode 11 72 12 [1,11,8,4,6,7,9,0,3,2] [] [] t168506 = true := by
  decide +kernel
def t168505 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168505_ok : checkTreeNode 11 72 12 [1,0,8,4,6,7,9,0,3,2] [11] [] t168505 = true := by
  decide +kernel
def t168504 : CertTree := (.branch false t196841 [(2,t196842),(6,t196843)])
theorem t168504_ok : checkTreeNode 11 72 12 [1,8,0,4,6,7,0,11,3,2] [] [] t168504 = true := by
  dsimp only [t168504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196841_ok,t196842_ok,t196843_ok]
  decide +kernel
def t168503 : CertTree := (.branch false t196838 [(2,t196839),(7,t196840)])
theorem t168503_ok : checkTreeNode 11 72 12 [1,8,0,4,6,7,11,0,3,2] [] [] t168503 = true := by
  dsimp only [t168503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196838_ok,t196839_ok,t196840_ok]
  decide +kernel
def t168502 : CertTree := (.branch false t196835 [(6,t196836),(7,t196837)])
theorem t168502_ok : checkTreeNode 11 72 12 [1,8,11,4,6,7,0,0,3,2] [] [] t168502 = true := by
  dsimp only [t168502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196835_ok,t196836_ok,t196837_ok]
  decide +kernel
def t168501 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t168501_ok : checkTreeNode 11 72 12 [1,8,0,4,6,7,0,0,3,2] [11] [] t168501 = true := by
  decide +kernel
def t168500 : CertTree := (.advance 7 9 t196834)
theorem t168500_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,11,9,3,2] [] [] t168500 = true := by
  dsimp only [t168500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196834_ok]
  decide +kernel
def t168499 : CertTree := (.advance 7 9 t196833)
theorem t168499_ok : checkTreeNode 11 72 12 [1,7,0,4,6,11,0,9,3,2] [] [] t168499 = true := by
  dsimp only [t168499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196833_ok]
  decide +kernel
def t168498 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t168498_ok : checkTreeNode 11 72 12 [1,7,11,4,6,0,0,9,3,2] [] [] t168498 = true := by
  decide +kernel
def t168497 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t168497_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,0,9,3,2] [11] [] t168497 = true := by
  decide +kernel
def t168496 : CertTree := (.branch false t196830 [(2,t196831),(5,t196832)])
theorem t168496_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,9,11,3,2] [] [] t168496 = true := by
  dsimp only [t168496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196830_ok,t196831_ok,t196832_ok]
  decide +kernel
def t168495 : CertTree := (.branch false t196827 [(2,t196828),(7,t196829)])
theorem t168495_ok : checkTreeNode 11 72 12 [1,7,0,4,6,11,9,0,3,2] [] [] t168495 = true := by
  dsimp only [t168495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196827_ok,t196828_ok,t196829_ok]
  decide +kernel
def t168494 : CertTree := (.branch false t196824 [(5,t196825),(7,t196826)])
theorem t168494_ok : checkTreeNode 11 72 12 [1,7,11,4,6,0,9,0,3,2] [] [] t168494 = true := by
  dsimp only [t168494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196824_ok,t196825_ok,t196826_ok]
  decide +kernel
def t168493 : CertTree := (.branch false t196820 [(2,t196821),(5,t196822),(7,t196823)])
theorem t168493_ok : checkTreeNode 11 72 12 [1,7,0,4,6,0,9,0,3,2] [11] [] t168493 = true := by
  dsimp only [t168493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196820_ok,t196821_ok,t196822_ok,t196823_ok]
  decide +kernel
def t168492 : CertTree := (.branch false t196817 [(2,t196818),(6,t196819)])
theorem t168492_ok : checkTreeNode 11 72 12 [1,7,0,4,6,9,0,11,3,2] [] [] t168492 = true := by
  dsimp only [t168492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196817_ok,t196818_ok,t196819_ok]
  decide +kernel
def t168491 : CertTree := (.branch false t196814 [(2,t196815),(7,t196816)])
theorem t168491_ok : checkTreeNode 11 72 12 [1,7,0,4,6,9,11,0,3,2] [] [] t168491 = true := by
  dsimp only [t168491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196814_ok,t196815_ok,t196816_ok]
  decide +kernel
def t168490 : CertTree := (.conflictDup 2 4 4 6)
theorem t168490_ok : checkTreeNode 11 72 12 [1,7,11,4,6,9,0,0,3,2] [] [] t168490 = true := by
  decide +kernel
def t168489 : CertTree := (.branch false t196810 [(2,t196811),(6,t196812),(7,t196813)])
theorem t168489_ok : checkTreeNode 11 72 12 [1,7,0,4,6,9,0,0,3,2] [11] [] t168489 = true := by
  dsimp only [t168489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196810_ok,t196811_ok,t196812_ok,t196813_ok]
  decide +kernel
def t168488 : CertTree := (.conflictDup 1 3 7 10)
theorem t168488_ok : checkTreeNode 11 72 12 [1,7,9,4,6,0,0,11,3,2] [] [] t168488 = true := by
  decide +kernel
def t168487 : CertTree := (.branch false t196807 [(5,t196808),(7,t196809)])
theorem t168487_ok : checkTreeNode 11 72 12 [1,7,9,4,6,0,11,0,3,2] [] [] t168487 = true := by
  dsimp only [t168487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196807_ok,t196808_ok,t196809_ok]
  decide +kernel
def t168486 : CertTree := (.conflictDup 0 3 4 6)
theorem t168486_ok : checkTreeNode 11 72 12 [1,7,9,4,6,11,0,0,3,2] [] [] t168486 = true := by
  decide +kernel
def t168485 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t168485_ok : checkTreeNode 11 72 12 [1,7,9,4,6,0,0,0,3,2] [11] [] t168485 = true := by
  decide +kernel
def t168484 : CertTree := (.branch false t196804 [(1,t196805),(4,t196806)])
theorem t168484_ok : checkTreeNode 11 72 12 [1,0,6,4,0,9,7,8,3,2] [] [] t168484 = true := by
  dsimp only [t168484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196804_ok,t196805_ok,t196806_ok]
  decide +kernel
def t168483 : CertTree := (.conflictDup 2 5 6 10)
theorem t168483_ok : checkTreeNode 11 72 12 [1,0,6,4,11,8,7,9,3,2] [] [] t168483 = true := by
  decide +kernel
def t168482 : CertTree := (.conflictDup 0 2 7 9)
theorem t168482_ok : checkTreeNode 11 72 12 [1,11,6,4,0,8,7,9,3,2] [] [] t168482 = true := by
  decide +kernel
def t168481 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t168481_ok : checkTreeNode 11 72 12 [1,0,6,4,0,8,7,9,3,2] [11] [] t168481 = true := by
  decide +kernel
def t168480 : CertTree := (.conflictDup 3 6 6 9)
theorem t168480_ok : checkTreeNode 11 72 12 [1,0,6,4,9,8,7,11,3,2] [] [] t168480 = true := by
  decide +kernel
def t168479 : CertTree := (.conflictDup 1 3 4 6)
theorem t168479_ok : checkTreeNode 11 72 12 [1,11,6,4,9,8,7,0,3,2] [] [] t168479 = true := by
  decide +kernel
def t168478 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168478_ok : checkTreeNode 11 72 12 [1,0,6,4,9,8,7,0,3,2] [11] [] t168478 = true := by
  decide +kernel
def t168477 : CertTree := (.conflictDup 5 7 7 10)
theorem t168477_ok : checkTreeNode 11 72 12 [1,0,6,4,8,9,7,11,3,2] [] [] t168477 = true := by
  decide +kernel
def t168476 : CertTree := (.conflictDup 1 3 4 6)
theorem t168476_ok : checkTreeNode 11 72 12 [1,11,6,4,8,9,7,0,3,2] [] [] t168476 = true := by
  decide +kernel
def t168475 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168475_ok : checkTreeNode 11 72 12 [1,0,6,4,8,9,7,0,3,2] [11] [] t168475 = true := by
  decide +kernel
def t168474 : CertTree := (.conflictDup 1 3 7 9)
theorem t168474_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,7,11,3,2] [] [] t168474 = true := by
  decide +kernel
def t168473 : CertTree := (.conflictDup 1 4 5 7)
theorem t168473_ok : checkTreeNode 11 72 12 [1,8,6,4,0,11,7,0,3,2] [] [] t168473 = true := by
  decide +kernel
def t168472 : CertTree := (.conflictDup 0 3 3 5)
theorem t168472_ok : checkTreeNode 11 72 12 [1,8,6,4,11,0,7,0,3,2] [] [] t168472 = true := by
  decide +kernel
def t168471 : CertTree := (.dual 10000 [(294,p 0x1529071e78a520528c2944),(1471,p 0x54841c79e2948),(588,p 0x29081e314a),(294,p 0x25081a294a),(882,p 0x1a294a)] [])
theorem t168471_ok : checkTreeNode 11 72 12 [1,8,6,4,0,0,7,0,3,2] [11] [] t168471 = true := by
  decide +kernel
def t168470 : CertTree := (.branch false t196801 [(1,t196802),(4,t196803)])
theorem t168470_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,9,8,3,2] [] [] t168470 = true := by
  dsimp only [t168470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196801_ok,t196802_ok,t196803_ok]
  decide +kernel
def t168469 : CertTree := (.conflictDup 3 6 6 10)
theorem t168469_ok : checkTreeNode 11 72 12 [1,0,6,4,11,7,8,9,3,2] [] [] t168469 = true := by
  decide +kernel
def t168468 : CertTree := (.conflictDup 0 2 7 9)
theorem t168468_ok : checkTreeNode 11 72 12 [1,11,6,4,0,7,8,9,3,2] [] [] t168468 = true := by
  decide +kernel
def t168467 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t168467_ok : checkTreeNode 11 72 12 [1,0,6,4,0,7,8,9,3,2] [11] [] t168467 = true := by
  decide +kernel
def t168466 : CertTree := (.conflictDup 4 6 7 10)
theorem t168466_ok : checkTreeNode 11 72 12 [1,0,6,4,9,7,8,11,3,2] [] [] t168466 = true := by
  decide +kernel
def t168465 : CertTree := (.advance 0 2 t196800)
theorem t168465_ok : checkTreeNode 11 72 12 [1,11,6,4,9,7,8,0,3,2] [] [] t168465 = true := by
  dsimp only [t168465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196800_ok]
  decide +kernel
def t168464 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168464_ok : checkTreeNode 11 72 12 [1,0,6,4,9,7,8,0,3,2] [11] [] t168464 = true := by
  decide +kernel
def t168463 : CertTree := (.conflictDup 5 7 7 10)
theorem t168463_ok : checkTreeNode 11 72 12 [1,0,6,4,8,7,9,11,3,2] [] [] t168463 = true := by
  decide +kernel
def t168462 : CertTree := (.conflictDup 0 2 3 5)
theorem t168462_ok : checkTreeNode 11 72 12 [1,11,6,4,8,7,9,0,3,2] [] [] t168462 = true := by
  decide +kernel
def t168461 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t168461_ok : checkTreeNode 11 72 12 [1,0,6,4,8,7,9,0,3,2] [11] [] t168461 = true := by
  decide +kernel
def t168460 : CertTree := (.conflictDup 1 3 7 9)
theorem t168460_ok : checkTreeNode 11 72 12 [1,8,6,4,0,7,0,11,3,2] [] [] t168460 = true := by
  decide +kernel
def t168459 : CertTree := (.conflictDup 1 4 5 7)
theorem t168459_ok : checkTreeNode 11 72 12 [1,8,6,4,0,7,11,0,3,2] [] [] t168459 = true := by
  decide +kernel
def t168458 : CertTree := (.conflictDup 1 4 4 6)
theorem t168458_ok : checkTreeNode 11 72 12 [1,8,6,4,11,7,0,0,3,2] [] [] t168458 = true := by
  decide +kernel
def t168457 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t168457_ok : checkTreeNode 11 72 12 [1,8,6,4,0,7,0,0,3,2] [11] [] t168457 = true := by
  decide +kernel
def t168456 : CertTree := (.advance 7 9 t196799)
theorem t168456_ok : checkTreeNode 11 72 12 [1,0,6,4,7,8,0,9,3,2] [] [] t168456 = true := by
  dsimp only [t168456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196799_ok]
  decide +kernel
def t168455 : CertTree := (.conflictDup 0 3 7 9)
theorem t168455_ok : checkTreeNode 11 72 12 [1,7,6,4,0,0,9,11,3,2] [] [] t168455 = true := by
  decide +kernel
def t168454 : CertTree := (.branch false t196796 [(4,t196797),(7,t196798)])
theorem t168454_ok : checkTreeNode 11 72 12 [1,7,6,4,0,11,9,0,3,2] [] [] t168454 = true := by
  dsimp only [t168454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196796_ok,t196797_ok,t196798_ok]
  decide +kernel
def t168453 : CertTree := (.branch false t196793 [(5,t196794),(7,t196795)])
theorem t168453_ok : checkTreeNode 11 72 12 [1,7,6,4,11,0,9,0,3,2] [] [] t168453 = true := by
  dsimp only [t168453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196793_ok,t196794_ok,t196795_ok]
  decide +kernel
def t168452 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t168452_ok : checkTreeNode 11 72 12 [1,7,6,4,0,0,9,0,3,2] [11] [] t168452 = true := by
  decide +kernel
def t168451 : CertTree := (.conflictDup 0 3 7 9)
theorem t168451_ok : checkTreeNode 11 72 12 [1,7,6,4,0,9,0,11,3,2] [] [] t168451 = true := by
  decide +kernel
def t168450 : CertTree := (.branch false t196790 [(4,t196791),(7,t196792)])
theorem t168450_ok : checkTreeNode 11 72 12 [1,7,6,4,0,9,11,0,3,2] [] [] t168450 = true := by
  dsimp only [t168450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196790_ok,t196791_ok,t196792_ok]
  decide +kernel
def t168449 : CertTree := (.dual 9 [(1,p 0xa9e39cc),(2,p 0x2a39ce)] [])
theorem t168449_ok : checkTreeNode 11 72 12 [1,7,6,4,11,9,0,0,3,2] [] [] t168449 = true := by
  decide +kernel
def t168448 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t168448_ok : checkTreeNode 11 72 12 [1,7,6,4,0,9,0,0,3,2] [11] [] t168448 = true := by
  decide +kernel
def t131949 : CertTree := (.branch false t168515 [(1,t168516),(7,t168517)])
theorem t131949_ok : checkTreeNode 11 72 11 [1,0,9,4,6,8,7,0,3,2] [] [] t131949 = true := by
  dsimp only [t131949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168515_ok,t168516_ok,t168517_ok]
  decide +kernel
def t131948 : CertTree := (.branch false t168512 [(1,t168513),(7,t168514)])
theorem t131948_ok : checkTreeNode 11 72 11 [1,0,8,4,6,9,7,0,3,2] [] [] t131948 = true := by
  dsimp only [t131948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168512_ok,t168513_ok,t168514_ok]
  decide +kernel
def t131947 : CertTree := (.branch false t168508 [(2,t168509),(5,t168510),(7,t168511)])
theorem t131947_ok : checkTreeNode 11 72 11 [1,8,0,4,6,0,7,0,3,2] [] [] t131947 = true := by
  dsimp only [t131947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168508_ok,t168509_ok,t168510_ok,t168511_ok]
  decide +kernel
def t131946 : CertTree := (.branch false t168505 [(1,t168506),(7,t168507)])
theorem t131946_ok : checkTreeNode 11 72 11 [1,0,8,4,6,7,9,0,3,2] [] [] t131946 = true := by
  dsimp only [t131946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168505_ok,t168506_ok,t168507_ok]
  decide +kernel
def t131945 : CertTree := (.branch false t168501 [(2,t168502),(6,t168503),(7,t168504)])
theorem t131945_ok : checkTreeNode 11 72 11 [1,8,0,4,6,7,0,0,3,2] [] [] t131945 = true := by
  dsimp only [t131945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168501_ok,t168502_ok,t168503_ok,t168504_ok]
  decide +kernel
def t131944 : CertTree := (.branch false t168497 [(2,t168498),(5,t168499),(6,t168500)])
theorem t131944_ok : checkTreeNode 11 72 11 [1,7,0,4,6,0,0,9,3,2] [] [] t131944 = true := by
  dsimp only [t131944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168497_ok,t168498_ok,t168499_ok,t168500_ok]
  decide +kernel
def t131943 : CertTree := (.branch false t168493 [(2,t168494),(5,t168495),(7,t168496)])
theorem t131943_ok : checkTreeNode 11 72 11 [1,7,0,4,6,0,9,0,3,2] [] [] t131943 = true := by
  dsimp only [t131943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168493_ok,t168494_ok,t168495_ok,t168496_ok]
  decide +kernel
def t131942 : CertTree := (.branch false t168489 [(2,t168490),(6,t168491),(7,t168492)])
theorem t131942_ok : checkTreeNode 11 72 11 [1,7,0,4,6,9,0,0,3,2] [] [] t131942 = true := by
  dsimp only [t131942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168489_ok,t168490_ok,t168491_ok,t168492_ok]
  decide +kernel
def t131941 : CertTree := (.branch false t168485 [(5,t168486),(6,t168487),(7,t168488)])
theorem t131941_ok : checkTreeNode 11 72 11 [1,7,9,4,6,0,0,0,3,2] [] [] t131941 = true := by
  dsimp only [t131941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168485_ok,t168486_ok,t168487_ok,t168488_ok]
  decide +kernel
def t131940 : CertTree := (.advance 7 9 t168484)
theorem t131940_ok : checkTreeNode 11 72 11 [1,0,6,4,0,9,7,8,3,2] [] [] t131940 = true := by
  dsimp only [t131940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168484_ok]
  decide +kernel
def t131939 : CertTree := (.branch false t168481 [(1,t168482),(4,t168483)])
theorem t131939_ok : checkTreeNode 11 72 11 [1,0,6,4,0,8,7,9,3,2] [] [] t131939 = true := by
  dsimp only [t131939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168481_ok,t168482_ok,t168483_ok]
  decide +kernel
def t131938 : CertTree := (.branch false t168478 [(1,t168479),(7,t168480)])
theorem t131938_ok : checkTreeNode 11 72 11 [1,0,6,4,9,8,7,0,3,2] [] [] t131938 = true := by
  dsimp only [t131938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168478_ok,t168479_ok,t168480_ok]
  decide +kernel
def t131937 : CertTree := (.branch false t168475 [(1,t168476),(7,t168477)])
theorem t131937_ok : checkTreeNode 11 72 11 [1,0,6,4,8,9,7,0,3,2] [] [] t131937 = true := by
  dsimp only [t131937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168475_ok,t168476_ok,t168477_ok]
  decide +kernel
def t131936 : CertTree := (.branch false t168471 [(4,t168472),(5,t168473),(7,t168474)])
theorem t131936_ok : checkTreeNode 11 72 11 [1,8,6,4,0,0,7,0,3,2] [] [] t131936 = true := by
  dsimp only [t131936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168471_ok,t168472_ok,t168473_ok,t168474_ok]
  decide +kernel
def t131935 : CertTree := (.advance 7 9 t168470)
theorem t131935_ok : checkTreeNode 11 72 11 [1,0,6,4,0,7,9,8,3,2] [] [] t131935 = true := by
  dsimp only [t131935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168470_ok]
  decide +kernel
def t131934 : CertTree := (.branch false t168467 [(1,t168468),(4,t168469)])
theorem t131934_ok : checkTreeNode 11 72 11 [1,0,6,4,0,7,8,9,3,2] [] [] t131934 = true := by
  dsimp only [t131934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168467_ok,t168468_ok,t168469_ok]
  decide +kernel
def t131933 : CertTree := (.branch false t168464 [(1,t168465),(7,t168466)])
theorem t131933_ok : checkTreeNode 11 72 11 [1,0,6,4,9,7,8,0,3,2] [] [] t131933 = true := by
  dsimp only [t131933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168464_ok,t168465_ok,t168466_ok]
  decide +kernel
def t131932 : CertTree := (.branch false t168461 [(1,t168462),(7,t168463)])
theorem t131932_ok : checkTreeNode 11 72 11 [1,0,6,4,8,7,9,0,3,2] [] [] t131932 = true := by
  dsimp only [t131932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168461_ok,t168462_ok,t168463_ok]
  decide +kernel
def t131931 : CertTree := (.branch false t168457 [(4,t168458),(6,t168459),(7,t168460)])
theorem t131931_ok : checkTreeNode 11 72 11 [1,8,6,4,0,7,0,0,3,2] [] [] t131931 = true := by
  dsimp only [t131931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168457_ok,t168458_ok,t168459_ok,t168460_ok]
  decide +kernel
def t131930 : CertTree := (.advance 3 5 t168456)
theorem t131930_ok : checkTreeNode 11 72 11 [1,0,6,4,7,8,0,9,3,2] [] [] t131930 = true := by
  dsimp only [t131930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168456_ok]
  decide +kernel
def t131929 : CertTree := (.branch false t168452 [(4,t168453),(5,t168454),(7,t168455)])
theorem t131929_ok : checkTreeNode 11 72 11 [1,7,6,4,0,0,9,0,3,2] [] [] t131929 = true := by
  dsimp only [t131929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168452_ok,t168453_ok,t168454_ok,t168455_ok]
  decide +kernel
def t131928 : CertTree := (.branch false t168448 [(4,t168449),(6,t168450),(7,t168451)])
theorem t131928_ok : checkTreeNode 11 72 11 [1,7,6,4,0,9,0,0,3,2] [] [] t131928 = true := by
  dsimp only [t131928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168448_ok,t168449_ok,t168450_ok,t168451_ok]
  decide +kernel
def t92318 : CertTree := (.conflictDup 4 6 6 8)
theorem t92318_ok : checkTreeNode 11 72 10 [1,0,0,4,6,9,7,8,3,2] [] [] t92318 = true := by
  decide +kernel
def t92317 : CertTree := (.conflictDup 2 4 7 10)
theorem t92317_ok : checkTreeNode 11 72 10 [1,0,9,4,6,0,7,8,3,2] [] [] t92317 = true := by
  decide +kernel
def t92316 : CertTree := (.conflictDup 0 2 3 5)
theorem t92316_ok : checkTreeNode 11 72 10 [1,9,0,4,6,0,7,8,3,2] [] [] t92316 = true := by
  decide +kernel
def t92315 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t92315_ok : checkTreeNode 11 72 10 [1,0,0,4,6,0,7,8,3,2] [9] [] t92315 = true := by
  decide +kernel
def t92314 : CertTree := (.conflictDup 4 6 7 10)
theorem t92314_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,7,9,3,2] [] [] t92314 = true := by
  decide +kernel
def t92313 : CertTree := (.advance 3 5 t131949)
theorem t92313_ok : checkTreeNode 11 72 10 [1,0,9,4,6,8,7,0,3,2] [] [] t92313 = true := by
  dsimp only [t92313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131949_ok]
  decide +kernel
def t92312 : CertTree := (.conflictDup 0 2 3 5)
theorem t92312_ok : checkTreeNode 11 72 10 [1,9,0,4,6,8,7,0,3,2] [] [] t92312 = true := by
  decide +kernel
def t92311 : CertTree := (.dual 10002 [(833,p 0x54a41c5922082),(834,p 0x54a41c58e1882),(833,p 0xa1082)] [])
theorem t92311_ok : checkTreeNode 11 72 10 [1,0,0,4,6,8,7,0,3,2] [9] [] t92311 = true := by
  decide +kernel
def t92310 : CertTree := (.conflictDup 2 4 7 9)
theorem t92310_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,7,9,3,2] [] [] t92310 = true := by
  decide +kernel
def t92309 : CertTree := (.advance 3 5 t131948)
theorem t92309_ok : checkTreeNode 11 72 10 [1,0,8,4,6,9,7,0,3,2] [] [] t92309 = true := by
  dsimp only [t92309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131948_ok]
  decide +kernel
def t92308 : CertTree := (.conflictDup 0 2 3 5)
theorem t92308_ok : checkTreeNode 11 72 10 [1,9,8,4,6,0,7,0,3,2] [] [] t92308 = true := by
  decide +kernel
def t92307 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t92307_ok : checkTreeNode 11 72 10 [1,0,8,4,6,0,7,0,3,2] [9] [] t92307 = true := by
  decide +kernel
def t92306 : CertTree := (.advance 3 5 t131947)
theorem t92306_ok : checkTreeNode 11 72 10 [1,8,0,4,6,0,7,0,3,2] [] [] t92306 = true := by
  dsimp only [t92306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131947_ok]
  decide +kernel
def t92305 : CertTree := (.conflictDup 3 6 6 8)
theorem t92305_ok : checkTreeNode 11 72 10 [1,0,0,4,6,7,8,9,3,2] [] [] t92305 = true := by
  decide +kernel
def t92304 : CertTree := (.conflictDup 2 4 4 6)
theorem t92304_ok : checkTreeNode 11 72 10 [1,0,9,4,6,7,8,0,3,2] [] [] t92304 = true := by
  decide +kernel
def t92303 : CertTree := (.conflictDup 0 2 3 5)
theorem t92303_ok : checkTreeNode 11 72 10 [1,9,0,4,6,7,8,0,3,2] [] [] t92303 = true := by
  decide +kernel
def t92302 : CertTree := (.dual 16 [(1,p 0xa9483884186962882),(3,p 0xa42048a1082),(1,p 0xa1082)] [])
theorem t92302_ok : checkTreeNode 11 72 10 [1,0,0,4,6,7,8,0,3,2] [9] [] t92302 = true := by
  decide +kernel
def t92301 : CertTree := (.conflictDup 2 4 7 9)
theorem t92301_ok : checkTreeNode 11 72 10 [1,0,8,4,6,7,0,9,3,2] [] [] t92301 = true := by
  decide +kernel
def t92300 : CertTree := (.advance 3 5 t131946)
theorem t92300_ok : checkTreeNode 11 72 10 [1,0,8,4,6,7,9,0,3,2] [] [] t92300 = true := by
  dsimp only [t92300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131946_ok]
  decide +kernel
def t92299 : CertTree := (.conflictDup 1 3 3 6)
theorem t92299_ok : checkTreeNode 11 72 10 [1,9,8,4,6,7,0,0,3,2] [] [] t92299 = true := by
  decide +kernel
def t92298 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92298_ok : checkTreeNode 11 72 10 [1,0,8,4,6,7,0,0,3,2] [9] [] t92298 = true := by
  decide +kernel
def t92297 : CertTree := (.advance 3 5 t131945)
theorem t92297_ok : checkTreeNode 11 72 10 [1,8,0,4,6,7,0,0,3,2] [] [] t92297 = true := by
  dsimp only [t92297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131945_ok]
  decide +kernel
def t92296 : CertTree := (.conflictDup 2 5 6 8)
theorem t92296_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,8,9,3,2] [] [] t92296 = true := by
  decide +kernel
def t92295 : CertTree := (.conflictDup 2 5 5 7)
theorem t92295_ok : checkTreeNode 11 72 10 [1,0,7,4,6,9,8,0,3,2] [] [] t92295 = true := by
  decide +kernel
def t92294 : CertTree := (.conflictDup 0 2 3 5)
theorem t92294_ok : checkTreeNode 11 72 10 [1,9,7,4,6,0,8,0,3,2] [] [] t92294 = true := by
  decide +kernel
def t92293 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t92293_ok : checkTreeNode 11 72 10 [1,0,7,4,6,0,8,0,3,2] [9] [] t92293 = true := by
  decide +kernel
def t92292 : CertTree := (.conflictDup 4 6 7 10)
theorem t92292_ok : checkTreeNode 11 72 10 [1,0,7,4,6,8,0,9,3,2] [] [] t92292 = true := by
  decide +kernel
def t92291 : CertTree := (.conflictDup 2 5 5 7)
theorem t92291_ok : checkTreeNode 11 72 10 [1,0,7,4,6,8,9,0,3,2] [] [] t92291 = true := by
  decide +kernel
def t92290 : CertTree := (.conflictDup 0 2 3 5)
theorem t92290_ok : checkTreeNode 11 72 10 [1,9,7,4,6,8,0,0,3,2] [] [] t92290 = true := by
  decide +kernel
def t92289 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92289_ok : checkTreeNode 11 72 10 [1,0,7,4,6,8,0,0,3,2] [9] [] t92289 = true := by
  decide +kernel
def t92288 : CertTree := (.advance 3 5 t131944)
theorem t92288_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,9,3,2] [] [] t92288 = true := by
  dsimp only [t92288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131944_ok]
  decide +kernel
def t92287 : CertTree := (.advance 3 5 t131943)
theorem t92287_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,9,0,3,2] [] [] t92287 = true := by
  dsimp only [t92287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131943_ok]
  decide +kernel
def t92286 : CertTree := (.advance 3 5 t131942)
theorem t92286_ok : checkTreeNode 11 72 10 [1,7,0,4,6,9,0,0,3,2] [] [] t92286 = true := by
  dsimp only [t92286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131942_ok]
  decide +kernel
def t92285 : CertTree := (.advance 3 5 t131941)
theorem t92285_ok : checkTreeNode 11 72 10 [1,7,9,4,6,0,0,0,3,2] [] [] t92285 = true := by
  dsimp only [t92285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131941_ok]
  decide +kernel
def t92284 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t92284_ok : checkTreeNode 11 72 10 [1,7,0,4,6,0,0,0,3,2] [9] [] t92284 = true := by
  decide +kernel
def t92283 : CertTree := (.advance 2 4 t131940)
theorem t92283_ok : checkTreeNode 11 72 10 [1,0,6,4,0,9,7,8,3,2] [] [] t92283 = true := by
  dsimp only [t92283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131940_ok]
  decide +kernel
def t92282 : CertTree := (.conflictDup 3 5 7 10)
theorem t92282_ok : checkTreeNode 11 72 10 [1,0,6,4,9,0,7,8,3,2] [] [] t92282 = true := by
  decide +kernel
def t92281 : CertTree := (.conflictDup 0 4 6 10)
theorem t92281_ok : checkTreeNode 11 72 10 [1,9,6,4,0,0,7,8,3,2] [] [] t92281 = true := by
  decide +kernel
def t92280 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t92280_ok : checkTreeNode 11 72 10 [1,0,6,4,0,0,7,8,3,2] [9] [] t92280 = true := by
  decide +kernel
def t92279 : CertTree := (.advance 2 4 t131939)
theorem t92279_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,7,9,3,2] [] [] t92279 = true := by
  dsimp only [t92279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131939_ok]
  decide +kernel
def t92278 : CertTree := (.advance 2 4 t131938)
theorem t92278_ok : checkTreeNode 11 72 10 [1,0,6,4,9,8,7,0,3,2] [] [] t92278 = true := by
  dsimp only [t92278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131938_ok]
  decide +kernel
def t92277 : CertTree := (.conflictDup 1 3 5 7)
theorem t92277_ok : checkTreeNode 11 72 10 [1,9,6,4,0,8,7,0,3,2] [] [] t92277 = true := by
  decide +kernel
def t92276 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92276_ok : checkTreeNode 11 72 10 [1,0,6,4,0,8,7,0,3,2] [9] [] t92276 = true := by
  decide +kernel
def t92275 : CertTree := (.conflictDup 3 5 7 9)
theorem t92275_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,7,9,3,2] [] [] t92275 = true := by
  decide +kernel
def t92274 : CertTree := (.advance 2 4 t131937)
theorem t92274_ok : checkTreeNode 11 72 10 [1,0,6,4,8,9,7,0,3,2] [] [] t92274 = true := by
  dsimp only [t92274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131937_ok]
  decide +kernel
def t92273 : CertTree := (.conflictDup 0 2 2 4)
theorem t92273_ok : checkTreeNode 11 72 10 [1,9,6,4,8,0,7,0,3,2] [] [] t92273 = true := by
  decide +kernel
def t92272 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t92272_ok : checkTreeNode 11 72 10 [1,0,6,4,8,0,7,0,3,2] [9] [] t92272 = true := by
  decide +kernel
def t92271 : CertTree := (.advance 2 4 t131936)
theorem t92271_ok : checkTreeNode 11 72 10 [1,8,6,4,0,0,7,0,3,2] [] [] t92271 = true := by
  dsimp only [t92271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131936_ok]
  decide +kernel
def t92270 : CertTree := (.advance 2 4 t131935)
theorem t92270_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,9,8,3,2] [] [] t92270 = true := by
  dsimp only [t92270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131935_ok]
  decide +kernel
def t92269 : CertTree := (.conflictDup 3 5 7 10)
theorem t92269_ok : checkTreeNode 11 72 10 [1,0,6,4,9,7,0,8,3,2] [] [] t92269 = true := by
  decide +kernel
def t92268 : CertTree := (.conflictDup 0 2 2 4)
theorem t92268_ok : checkTreeNode 11 72 10 [1,9,6,4,0,7,0,8,3,2] [] [] t92268 = true := by
  decide +kernel
def t92267 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t92267_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,0,8,3,2] [9] [] t92267 = true := by
  decide +kernel
def t92266 : CertTree := (.advance 2 4 t131934)
theorem t92266_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,8,9,3,2] [] [] t92266 = true := by
  dsimp only [t92266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131934_ok]
  decide +kernel
def t92265 : CertTree := (.advance 2 4 t131933)
theorem t92265_ok : checkTreeNode 11 72 10 [1,0,6,4,9,7,8,0,3,2] [] [] t92265 = true := by
  dsimp only [t92265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131933_ok]
  decide +kernel
def t92264 : CertTree := (.conflictDup 1 3 5 7)
theorem t92264_ok : checkTreeNode 11 72 10 [1,9,6,4,0,7,8,0,3,2] [] [] t92264 = true := by
  decide +kernel
def t92263 : CertTree := (.dual 10003 [(714,p 0x2a520e21061e314818a3122082),(715,p 0x2a520e21061e314814a3122082),(714,p 0x14a50a1082)] [])
theorem t92263_ok : checkTreeNode 11 72 10 [1,0,6,4,0,7,8,0,3,2] [9] [] t92263 = true := by
  decide +kernel
def t92262 : CertTree := (.conflictDup 3 5 7 9)
theorem t92262_ok : checkTreeNode 11 72 10 [1,0,6,4,8,7,0,9,3,2] [] [] t92262 = true := by
  decide +kernel
def t92261 : CertTree := (.advance 2 4 t131932)
theorem t92261_ok : checkTreeNode 11 72 10 [1,0,6,4,8,7,9,0,3,2] [] [] t92261 = true := by
  dsimp only [t92261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131932_ok]
  decide +kernel
def t92260 : CertTree := (.conflictDup 1 3 4 6)
theorem t92260_ok : checkTreeNode 11 72 10 [1,9,6,4,8,7,0,0,3,2] [] [] t92260 = true := by
  decide +kernel
def t92259 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92259_ok : checkTreeNode 11 72 10 [1,0,6,4,8,7,0,0,3,2] [9] [] t92259 = true := by
  decide +kernel
def t92258 : CertTree := (.advance 2 4 t131931)
theorem t92258_ok : checkTreeNode 11 72 10 [1,8,6,4,0,7,0,0,3,2] [] [] t92258 = true := by
  dsimp only [t92258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131931_ok]
  decide +kernel
def t92257 : CertTree := (.conflictDup 2 5 6 8)
theorem t92257_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,8,9,3,2] [] [] t92257 = true := by
  decide +kernel
def t92256 : CertTree := (.conflictDup 2 5 5 7)
theorem t92256_ok : checkTreeNode 11 72 10 [1,0,6,4,7,9,8,0,3,2] [] [] t92256 = true := by
  decide +kernel
def t92255 : CertTree := (.conflictDup 0 2 2 4)
theorem t92255_ok : checkTreeNode 11 72 10 [1,9,6,4,7,0,8,0,3,2] [] [] t92255 = true := by
  decide +kernel
def t92254 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t92254_ok : checkTreeNode 11 72 10 [1,0,6,4,7,0,8,0,3,2] [9] [] t92254 = true := by
  decide +kernel
def t92253 : CertTree := (.advance 2 4 t131930)
theorem t92253_ok : checkTreeNode 11 72 10 [1,0,6,4,7,8,0,9,3,2] [] [] t92253 = true := by
  dsimp only [t92253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131930_ok]
  decide +kernel
def t92252 : CertTree := (.conflictDup 2 5 5 7)
theorem t92252_ok : checkTreeNode 11 72 10 [1,0,6,4,7,8,9,0,3,2] [] [] t92252 = true := by
  decide +kernel
def t92251 : CertTree := (.conflictDup 1 3 4 6)
theorem t92251_ok : checkTreeNode 11 72 10 [1,9,6,4,7,8,0,0,3,2] [] [] t92251 = true := by
  decide +kernel
def t92250 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t92250_ok : checkTreeNode 11 72 10 [1,0,6,4,7,8,0,0,3,2] [9] [] t92250 = true := by
  decide +kernel
def t92249 : CertTree := (.conflictDup 0 3 7 10)
theorem t92249_ok : checkTreeNode 11 72 10 [1,7,6,4,0,0,0,9,3,2] [] [] t92249 = true := by
  decide +kernel
def t92248 : CertTree := (.advance 2 4 t131929)
theorem t92248_ok : checkTreeNode 11 72 10 [1,7,6,4,0,0,9,0,3,2] [] [] t92248 = true := by
  dsimp only [t92248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131929_ok]
  decide +kernel
def t92247 : CertTree := (.advance 2 4 t131928)
theorem t92247_ok : checkTreeNode 11 72 10 [1,7,6,4,0,9,0,0,3,2] [] [] t92247 = true := by
  dsimp only [t92247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131928_ok]
  decide +kernel
def t92246 : CertTree := (.conflictDup 1 3 3 5)
theorem t92246_ok : checkTreeNode 11 72 10 [1,7,6,4,9,0,0,0,3,2] [] [] t92246 = true := by
  decide +kernel
def t92245 : CertTree := (.dual 30 [(1,p 0x5555511ca40c51852882942),(2,p 0x155513c62902946),(2,p 0xa9e79a2948),(1,p 0x79a294a)] [])
theorem t92245_ok : checkTreeNode 11 72 10 [1,7,6,4,0,0,0,0,3,2] [9] [] t92245 = true := by
  decide +kernel
def t55864 : CertTree := (.branch false t92315 [(1,t92316),(2,t92317),(5,t92318)])
theorem t55864_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,7,8,3,2] [] [] t55864 = true := by
  dsimp only [t55864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92315_ok,t92316_ok,t92317_ok,t92318_ok]
  decide +kernel
def t55863 : CertTree := (.branch false t92311 [(1,t92312),(2,t92313),(7,t92314)])
theorem t55863_ok : checkTreeNode 11 72 9 [1,0,0,4,6,8,7,0,3,2] [] [] t55863 = true := by
  dsimp only [t55863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92311_ok,t92312_ok,t92313_ok,t92314_ok]
  decide +kernel
def t55862 : CertTree := (.branch false t92307 [(1,t92308),(5,t92309),(7,t92310)])
theorem t55862_ok : checkTreeNode 11 72 9 [1,0,8,4,6,0,7,0,3,2] [] [] t55862 = true := by
  dsimp only [t55862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92307_ok,t92308_ok,t92309_ok,t92310_ok]
  decide +kernel
def t55861 : CertTree := (.advance 0 2 t92306)
theorem t55861_ok : checkTreeNode 11 72 9 [1,8,0,4,6,0,7,0,3,2] [] [] t55861 = true := by
  dsimp only [t55861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92306_ok]
  decide +kernel
def t55860 : CertTree := (.dual 80 [(2,p 0x54a41c88e62873105922082),(8,p 0x54a41c78e62873105922082),(2,p 0x54a41c78e628731058e1882),(3,p 0x4a1018c60a1082),(3,p 0x18c60a1082)] [])
theorem t55860_ok : checkTreeNode 11 72 9 [1,0,0,4,6,0,7,0,3,2] [8] [] t55860 = true := by
  decide +kernel
def t55859 : CertTree := (.conflictDup 4 6 7 10)
theorem t55859_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,0,8,3,2] [] [] t55859 = true := by
  decide +kernel
def t55858 : CertTree := (.branch false t92302 [(1,t92303),(2,t92304),(7,t92305)])
theorem t55858_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,8,0,3,2] [] [] t55858 = true := by
  dsimp only [t55858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92302_ok,t92303_ok,t92304_ok,t92305_ok]
  decide +kernel
def t55857 : CertTree := (.branch false t92298 [(1,t92299),(6,t92300),(7,t92301)])
theorem t55857_ok : checkTreeNode 11 72 9 [1,0,8,4,6,7,0,0,3,2] [] [] t55857 = true := by
  dsimp only [t55857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92298_ok,t92299_ok,t92300_ok,t92301_ok]
  decide +kernel
def t55856 : CertTree := (.advance 0 2 t92297)
theorem t55856_ok : checkTreeNode 11 72 9 [1,8,0,4,6,7,0,0,3,2] [] [] t55856 = true := by
  dsimp only [t55856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92297_ok]
  decide +kernel
def t55855 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t55855_ok : checkTreeNode 11 72 9 [1,0,0,4,6,7,0,0,3,2] [8] [] t55855 = true := by
  decide +kernel
def t55854 : CertTree := (.conflictDup 2 4 7 9)
theorem t55854_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,0,8,3,2] [] [] t55854 = true := by
  decide +kernel
def t55853 : CertTree := (.branch false t92293 [(1,t92294),(5,t92295),(7,t92296)])
theorem t55853_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,8,0,3,2] [] [] t55853 = true := by
  dsimp only [t55853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92293_ok,t92294_ok,t92295_ok,t92296_ok]
  decide +kernel
def t55852 : CertTree := (.branch false t92289 [(1,t92290),(6,t92291),(7,t92292)])
theorem t55852_ok : checkTreeNode 11 72 9 [1,0,7,4,6,8,0,0,3,2] [] [] t55852 = true := by
  dsimp only [t55852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92289_ok,t92290_ok,t92291_ok,t92292_ok]
  decide +kernel
def t55851 : CertTree := (.dual 10000 [(3333,p 0x2a79a318a),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t55851_ok : checkTreeNode 11 72 9 [1,8,7,4,6,0,0,0,3,2] [] [] t55851 = true := by
  decide +kernel
def t55850 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t55850_ok : checkTreeNode 11 72 9 [1,0,7,4,6,0,0,0,3,2] [8] [] t55850 = true := by
  decide +kernel
def t55849 : CertTree := (.branch false t92284 [(2,t92285),(5,t92286),(6,t92287),(7,t92288)])
theorem t55849_ok : checkTreeNode 11 72 9 [1,7,0,4,6,0,0,0,3,2] [] [] t55849 = true := by
  dsimp only [t55849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92284_ok,t92285_ok,t92286_ok,t92287_ok,t92288_ok]
  decide +kernel
def t55848 : CertTree := (.branch false t92280 [(1,t92281),(4,t92282),(5,t92283)])
theorem t55848_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,7,8,3,2] [] [] t55848 = true := by
  dsimp only [t55848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92280_ok,t92281_ok,t92282_ok,t92283_ok]
  decide +kernel
def t55847 : CertTree := (.branch false t92276 [(1,t92277),(4,t92278),(7,t92279)])
theorem t55847_ok : checkTreeNode 11 72 9 [1,0,6,4,0,8,7,0,3,2] [] [] t55847 = true := by
  dsimp only [t55847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92276_ok,t92277_ok,t92278_ok,t92279_ok]
  decide +kernel
def t55846 : CertTree := (.branch false t92272 [(1,t92273),(5,t92274),(7,t92275)])
theorem t55846_ok : checkTreeNode 11 72 9 [1,0,6,4,8,0,7,0,3,2] [] [] t55846 = true := by
  dsimp only [t55846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92272_ok,t92273_ok,t92274_ok,t92275_ok]
  decide +kernel
def t55845 : CertTree := (.advance 0 2 t92271)
theorem t55845_ok : checkTreeNode 11 72 9 [1,8,6,4,0,0,7,0,3,2] [] [] t55845 = true := by
  dsimp only [t55845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92271_ok]
  decide +kernel
def t55844 : CertTree := (.dual 10000 [(385,p 0x54a41c99e39481ca3162882),(1153,p 0x54941c89a314814a3122082),(385,p 0x318c)] [])
theorem t55844_ok : checkTreeNode 11 72 9 [1,0,6,4,0,0,7,0,3,2] [8] [] t55844 = true := by
  decide +kernel
def t55843 : CertTree := (.branch false t92267 [(1,t92268),(4,t92269),(6,t92270)])
theorem t55843_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,0,8,3,2] [] [] t55843 = true := by
  dsimp only [t55843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92267_ok,t92268_ok,t92269_ok,t92270_ok]
  decide +kernel
def t55842 : CertTree := (.branch false t92263 [(1,t92264),(4,t92265),(7,t92266)])
theorem t55842_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,8,0,3,2] [] [] t55842 = true := by
  dsimp only [t55842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92263_ok,t92264_ok,t92265_ok,t92266_ok]
  decide +kernel
def t55841 : CertTree := (.branch false t92259 [(1,t92260),(6,t92261),(7,t92262)])
theorem t55841_ok : checkTreeNode 11 72 9 [1,0,6,4,8,7,0,0,3,2] [] [] t55841 = true := by
  dsimp only [t55841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92259_ok,t92260_ok,t92261_ok,t92262_ok]
  decide +kernel
def t55840 : CertTree := (.advance 0 2 t92258)
theorem t55840_ok : checkTreeNode 11 72 9 [1,8,6,4,0,7,0,0,3,2] [] [] t55840 = true := by
  dsimp only [t55840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92258_ok]
  decide +kernel
def t55839 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t55839_ok : checkTreeNode 11 72 9 [1,0,6,4,0,7,0,0,3,2] [8] [] t55839 = true := by
  decide +kernel
def t55838 : CertTree := (.conflictDup 3 5 7 9)
theorem t55838_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,0,8,3,2] [] [] t55838 = true := by
  decide +kernel
def t55837 : CertTree := (.branch false t92254 [(1,t92255),(5,t92256),(7,t92257)])
theorem t55837_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,8,0,3,2] [] [] t55837 = true := by
  dsimp only [t55837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92254_ok,t92255_ok,t92256_ok,t92257_ok]
  decide +kernel
def t55836 : CertTree := (.branch false t92250 [(1,t92251),(6,t92252),(7,t92253)])
theorem t55836_ok : checkTreeNode 11 72 9 [1,0,6,4,7,8,0,0,3,2] [] [] t55836 = true := by
  dsimp only [t55836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92250_ok,t92251_ok,t92252_ok,t92253_ok]
  decide +kernel
def t55835 : CertTree := (.dual 1 [(1,p 0x89e318c)] [])
theorem t55835_ok : checkTreeNode 11 72 9 [1,8,6,4,7,0,0,0,3,2] [] [] t55835 = true := by
  decide +kernel
def t55834 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t55834_ok : checkTreeNode 11 72 9 [1,0,6,4,7,0,0,0,3,2] [8] [] t55834 = true := by
  decide +kernel
def t55833 : CertTree := (.branch false t92245 [(4,t92246),(5,t92247),(6,t92248),(7,t92249)])
theorem t55833_ok : checkTreeNode 11 72 9 [1,7,6,4,0,0,0,0,3,2] [] [] t55833 = true := by
  dsimp only [t55833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92245_ok,t92246_ok,t92247_ok,t92248_ok,t92249_ok]
  decide +kernel
def t28844 : CertTree := (.conflictDup 3 5 7 9)
theorem t28844_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,7,3,2] [] [] t28844 = true := by
  decide +kernel
def t28843 : CertTree := (.branch false t55860 [(1,t55861),(2,t55862),(5,t55863),(7,t55864)])
theorem t28843_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,7,0,3,2] [] [] t28843 = true := by
  dsimp only [t28843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55860_ok,t55861_ok,t55862_ok,t55863_ok,t55864_ok]
  decide +kernel
def t28842 : CertTree := (.branch false t55855 [(1,t55856),(2,t55857),(6,t55858),(7,t55859)])
theorem t28842_ok : checkTreeNode 11 72 8 [1,0,0,4,6,7,0,0,3,2] [] [] t28842 = true := by
  dsimp only [t28842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55855_ok,t55856_ok,t55857_ok,t55858_ok,t55859_ok]
  decide +kernel
def t28841 : CertTree := (.branch false t55850 [(1,t55851),(5,t55852),(6,t55853),(7,t55854)])
theorem t28841_ok : checkTreeNode 11 72 8 [1,0,7,4,6,0,0,0,3,2] [] [] t28841 = true := by
  dsimp only [t28841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55850_ok,t55851_ok,t55852_ok,t55853_ok,t55854_ok]
  decide +kernel
def t28840 : CertTree := (.advance 0 2 t55849)
theorem t28840_ok : checkTreeNode 11 72 8 [1,7,0,4,6,0,0,0,3,2] [] [] t28840 = true := by
  dsimp only [t28840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55849_ok]
  decide +kernel
def t28839 : CertTree := (.dual 10002 [(556,p 0xaaa88e62873105922082),(555,p 0xaaa78e62863105922082),(556,p 0xa9e78c628631048a1082),(1111,p 0x113c631838a1082)] [])
theorem t28839_ok : checkTreeNode 11 72 8 [1,0,0,4,6,0,0,0,3,2] [7] [] t28839 = true := by
  decide +kernel
def t28838 : CertTree := (.conflictDup 2 4 7 9)
theorem t28838_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,0,7,3,2] [] [] t28838 = true := by
  decide +kernel
def t28837 : CertTree := (.branch false t55844 [(1,t55845),(4,t55846),(5,t55847),(7,t55848)])
theorem t28837_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,7,0,3,2] [] [] t28837 = true := by
  dsimp only [t28837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55844_ok,t55845_ok,t55846_ok,t55847_ok,t55848_ok]
  decide +kernel
def t28836 : CertTree := (.branch false t55839 [(1,t55840),(4,t55841),(6,t55842),(7,t55843)])
theorem t28836_ok : checkTreeNode 11 72 8 [1,0,6,4,0,7,0,0,3,2] [] [] t28836 = true := by
  dsimp only [t28836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55839_ok,t55840_ok,t55841_ok,t55842_ok,t55843_ok]
  decide +kernel
def t28835 : CertTree := (.branch false t55834 [(1,t55835),(5,t55836),(6,t55837),(7,t55838)])
theorem t28835_ok : checkTreeNode 11 72 8 [1,0,6,4,7,0,0,0,3,2] [] [] t28835 = true := by
  dsimp only [t28835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55834_ok,t55835_ok,t55836_ok,t55837_ok,t55838_ok]
  decide +kernel
def t28834 : CertTree := (.advance 0 2 t55833)
theorem t28834_ok : checkTreeNode 11 72 8 [1,7,6,4,0,0,0,0,3,2] [] [] t28834 = true := by
  dsimp only [t28834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55833_ok]
  decide +kernel
def t28833 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t28833_ok : checkTreeNode 11 72 8 [1,0,6,4,0,0,0,0,3,2] [7] [] t28833 = true := by
  decide +kernel
def t12056 : CertTree := (.branch false t28839 [(1,t28840),(2,t28841),(5,t28842),(6,t28843),(7,t28844)])
theorem t12056_ok : checkTreeNode 11 72 7 [1,0,0,4,6,0,0,0,3,2] [] [] t12056 = true := by
  dsimp only [t12056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28839_ok,t28840_ok,t28841_ok,t28842_ok,t28843_ok,t28844_ok]
  decide +kernel
def t12055 : CertTree := (.branch false t28833 [(1,t28834),(4,t28835),(5,t28836),(6,t28837),(7,t28838)])
theorem t12055_ok : checkTreeNode 11 72 7 [1,0,6,4,0,0,0,0,3,2] [] [] t12055 = true := by
  dsimp only [t12055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28833_ok,t28834_ok,t28835_ok,t28836_ok,t28837_ok,t28838_ok]
  decide +kernel
end Pure11L72
