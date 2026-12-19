import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228922 : CertTree := (.conflictDup 1 3 7 10)
theorem t228922_ok : checkTreeNode 11 72 17 [1,9,13,7,5,3,11,16,2,4] [] [] t228922 = true := by
  decide +kernel
def t228921 : CertTree := (.dual 1 [] [])
theorem t228921_ok : checkTreeNode 11 72 17 [1,9,13,7,5,3,11,0,2,4] [16] [] t228921 = true := by
  decide +kernel
def t228920 : CertTree := (.conflictDup 2 6 6 9)
theorem t228920_ok : checkTreeNode 11 72 17 [1,8,14,5,7,3,16,11,2,4] [] [] t228920 = true := by
  decide +kernel
def t228919 : CertTree := (.dual 1 [] [])
theorem t228919_ok : checkTreeNode 11 72 17 [1,8,14,5,7,3,0,11,2,4] [16] [] t228919 = true := by
  decide +kernel
def t226604 : CertTree := (.branch false t228921 [(7,t228922)])
theorem t226604_ok : checkTreeNode 11 72 16 [1,9,13,7,5,3,11,0,2,4] [] [] t226604 = true := by
  dsimp only [t226604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228921_ok,t228922_ok]
  decide +kernel
def t226603 : CertTree := (.branch false t228919 [(6,t228920)])
theorem t226603_ok : checkTreeNode 11 72 16 [1,8,14,5,7,3,0,11,2,4] [] [] t226603 = true := by
  dsimp only [t226603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228919_ok,t228920_ok]
  decide +kernel
def t226602 : CertTree := (.conflictDup 3 6 7 9)
theorem t226602_ok : checkTreeNode 11 72 16 [1,7,11,5,9,3,10,15,2,4] [] [] t226602 = true := by
  decide +kernel
def t226601 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226601_ok : checkTreeNode 11 72 16 [1,7,11,5,9,3,10,0,2,4] [15] [] t226601 = true := by
  decide +kernel
def t222098 : CertTree := (.conflictDup 2 4 7 10)
theorem t222098_ok : checkTreeNode 11 72 15 [1,12,9,11,5,3,7,14,2,4] [] [] t222098 = true := by
  decide +kernel
def t222097 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222097_ok : checkTreeNode 11 72 15 [1,12,9,11,5,3,7,0,2,4] [14] [] t222097 = true := by
  decide +kernel
def t222096 : CertTree := (.advance 3 6 t226604)
theorem t222096_ok : checkTreeNode 11 72 15 [1,9,13,7,5,3,11,0,2,4] [] [] t222096 = true := by
  dsimp only [t222096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226604_ok]
  decide +kernel
def t222095 : CertTree := (.conflictDup 5 7 7 10)
theorem t222095_ok : checkTreeNode 11 72 15 [1,8,0,5,7,3,14,11,2,4] [] [] t222095 = true := by
  decide +kernel
def t222094 : CertTree := (.advance 3 6 t226603)
theorem t222094_ok : checkTreeNode 11 72 15 [1,8,14,5,7,3,0,11,2,4] [] [] t222094 = true := by
  dsimp only [t222094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226603_ok]
  decide +kernel
def t222093 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222093_ok : checkTreeNode 11 72 15 [1,8,0,5,7,3,0,11,2,4] [14] [] t222093 = true := by
  decide +kernel
def t222092 : CertTree := (.branch false t226601 [(7,t226602)])
theorem t222092_ok : checkTreeNode 11 72 15 [1,7,11,5,9,3,10,0,2,4] [] [] t222092 = true := by
  dsimp only [t222092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226601_ok,t226602_ok]
  decide +kernel
def t211585 : CertTree := (.conflictDup 4 7 7 9)
theorem t211585_ok : checkTreeNode 11 72 14 [1,11,0,9,5,3,7,13,2,4] [] [] t211585 = true := by
  decide +kernel
def t211584 : CertTree := (.conflictDup 1 3 3 7)
theorem t211584_ok : checkTreeNode 11 72 14 [1,11,13,9,5,3,7,0,2,4] [] [] t211584 = true := by
  decide +kernel
def t211583 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211583_ok : checkTreeNode 11 72 14 [1,11,0,9,5,3,7,0,2,4] [13] [] t211583 = true := by
  decide +kernel
def t211582 : CertTree := (.branch false t222097 [(7,t222098)])
theorem t211582_ok : checkTreeNode 11 72 14 [1,12,9,11,5,3,7,0,2,4] [] [] t211582 = true := by
  dsimp only [t211582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222097_ok,t222098_ok]
  decide +kernel
def t211581 : CertTree := (.conflictDup 4 7 7 9)
theorem t211581_ok : checkTreeNode 11 72 14 [1,11,9,0,5,3,7,13,2,4] [] [] t211581 = true := by
  decide +kernel
def t211580 : CertTree := (.conflictDup 0 3 3 6)
theorem t211580_ok : checkTreeNode 11 72 14 [1,11,9,13,5,3,7,0,2,4] [] [] t211580 = true := by
  decide +kernel
def t211579 : CertTree := (.dual 12 [(1,p 0x15290714830a41478c41852082902)] [])
theorem t211579_ok : checkTreeNode 11 72 14 [1,11,9,0,5,3,7,0,2,4] [13] [] t211579 = true := by
  decide +kernel
def t211578 : CertTree := (.conflictDup 1 3 7 10)
theorem t211578_ok : checkTreeNode 11 72 14 [1,10,9,7,5,3,0,13,2,4] [] [] t211578 = true := by
  decide +kernel
def t211577 : CertTree := (.conflictDup 2 4 5 7)
theorem t211577_ok : checkTreeNode 11 72 14 [1,10,9,7,5,3,13,0,2,4] [] [] t211577 = true := by
  decide +kernel
def t211576 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211576_ok : checkTreeNode 11 72 14 [1,10,9,7,5,3,0,0,2,4] [13] [] t211576 = true := by
  decide +kernel
def t211575 : CertTree := (.conflictDup 4 7 7 10)
theorem t211575_ok : checkTreeNode 11 72 14 [1,9,0,7,5,3,11,13,2,4] [] [] t211575 = true := by
  decide +kernel
def t211574 : CertTree := (.advance 5 7 t222096)
theorem t211574_ok : checkTreeNode 11 72 14 [1,9,13,7,5,3,11,0,2,4] [] [] t211574 = true := by
  dsimp only [t211574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222096_ok]
  decide +kernel
def t211573 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211573_ok : checkTreeNode 11 72 14 [1,9,0,7,5,3,11,0,2,4] [13] [] t211573 = true := by
  decide +kernel
def t211572 : CertTree := (.conflictDup 3 6 7 9)
theorem t211572_ok : checkTreeNode 11 72 14 [1,9,11,7,5,3,0,13,2,4] [] [] t211572 = true := by
  decide +kernel
def t211571 : CertTree := (.conflictDup 0 3 4 7)
theorem t211571_ok : checkTreeNode 11 72 14 [1,9,11,7,5,3,13,0,2,4] [] [] t211571 = true := by
  decide +kernel
def t211570 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t211570_ok : checkTreeNode 11 72 14 [1,9,11,7,5,3,0,0,2,4] [13] [] t211570 = true := by
  decide +kernel
def t211569 : CertTree := (.conflictDup 3 6 7 9)
theorem t211569_ok : checkTreeNode 11 72 14 [1,0,9,5,7,3,8,13,2,4] [] [] t211569 = true := by
  decide +kernel
def t211568 : CertTree := (.conflictDup 0 3 3 7)
theorem t211568_ok : checkTreeNode 11 72 14 [1,13,9,5,7,3,8,0,2,4] [] [] t211568 = true := by
  decide +kernel
def t211567 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t211567_ok : checkTreeNode 11 72 14 [1,0,9,5,7,3,8,0,2,4] [13] [] t211567 = true := by
  decide +kernel
def t211566 : CertTree := (.branch false t222093 [(2,t222094),(6,t222095)])
theorem t211566_ok : checkTreeNode 11 72 14 [1,8,0,5,7,3,0,11,2,4] [] [] t211566 = true := by
  dsimp only [t211566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222093_ok,t222094_ok,t222095_ok]
  decide +kernel
def t211565 : CertTree := (.conflictDup 3 6 7 9)
theorem t211565_ok : checkTreeNode 11 72 14 [1,8,0,5,7,3,11,13,2,4] [] [] t211565 = true := by
  decide +kernel
def t211564 : CertTree := (.conflictDup 1 3 4 7)
theorem t211564_ok : checkTreeNode 11 72 14 [1,8,13,5,7,3,11,0,2,4] [] [] t211564 = true := by
  decide +kernel
def t211563 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t211563_ok : checkTreeNode 11 72 14 [1,8,0,5,7,3,11,0,2,4] [13] [] t211563 = true := by
  decide +kernel
def t211562 : CertTree := (.conflictDup 1 3 7 10)
theorem t211562_ok : checkTreeNode 11 72 14 [1,8,11,5,7,3,0,13,2,4] [] [] t211562 = true := by
  decide +kernel
def t211561 : CertTree := (.conflictDup 2 4 5 7)
theorem t211561_ok : checkTreeNode 11 72 14 [1,8,11,5,7,3,13,0,2,4] [] [] t211561 = true := by
  decide +kernel
def t211560 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t211560_ok : checkTreeNode 11 72 14 [1,8,11,5,7,3,0,0,2,4] [13] [] t211560 = true := by
  decide +kernel
def t211559 : CertTree := (.conflictDup 1 4 6 8)
theorem t211559_ok : checkTreeNode 11 72 14 [1,9,7,5,0,3,8,13,2,4] [] [] t211559 = true := by
  decide +kernel
def t211558 : CertTree := (.conflictDup 1 3 4 6)
theorem t211558_ok : checkTreeNode 11 72 14 [1,9,7,5,13,3,8,0,2,4] [] [] t211558 = true := by
  decide +kernel
def t211557 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t211557_ok : checkTreeNode 11 72 14 [1,9,7,5,0,3,8,0,2,4] [13] [] t211557 = true := by
  decide +kernel
def t211556 : CertTree := (.advance 3 5 t222092)
theorem t211556_ok : checkTreeNode 11 72 14 [1,7,11,5,9,3,10,0,2,4] [] [] t211556 = true := by
  dsimp only [t211556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222092_ok]
  decide +kernel
def t190904 : CertTree := (.conflictDup 2 4 6 9)
theorem t190904_ok : checkTreeNode 11 72 13 [1,0,11,10,5,3,12,7,2,4] [] [] t190904 = true := by
  decide +kernel
def t190903 : CertTree := (.conflictDup 0 2 7 10)
theorem t190903_ok : checkTreeNode 11 72 13 [1,12,11,10,5,3,0,7,2,4] [] [] t190903 = true := by
  decide +kernel
def t190902 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t190902_ok : checkTreeNode 11 72 13 [1,0,11,10,5,3,0,7,2,4] [12] [] t190902 = true := by
  decide +kernel
def t190901 : CertTree := (.conflictDup 2 4 6 9)
theorem t190901_ok : checkTreeNode 11 72 13 [1,0,10,11,5,3,12,7,2,4] [] [] t190901 = true := by
  decide +kernel
def t190900 : CertTree := (.conflictDup 0 2 7 10)
theorem t190900_ok : checkTreeNode 11 72 13 [1,12,10,11,5,3,0,7,2,4] [] [] t190900 = true := by
  decide +kernel
def t190899 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t190899_ok : checkTreeNode 11 72 13 [1,0,10,11,5,3,0,7,2,4] [12] [] t190899 = true := by
  decide +kernel
def t190898 : CertTree := (.conflictDup 3 5 7 9)
theorem t190898_ok : checkTreeNode 11 72 13 [1,0,11,9,5,3,7,12,2,4] [] [] t190898 = true := by
  decide +kernel
def t190897 : CertTree := (.conflictDup 0 3 3 7)
theorem t190897_ok : checkTreeNode 11 72 13 [1,12,11,9,5,3,7,0,2,4] [] [] t190897 = true := by
  decide +kernel
def t190896 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190896_ok : checkTreeNode 11 72 13 [1,0,11,9,5,3,7,0,2,4] [12] [] t190896 = true := by
  decide +kernel
def t190895 : CertTree := (.branch false t211583 [(2,t211584),(7,t211585)])
theorem t190895_ok : checkTreeNode 11 72 13 [1,11,0,9,5,3,7,0,2,4] [] [] t190895 = true := by
  dsimp only [t190895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211583_ok,t211584_ok,t211585_ok]
  decide +kernel
def t190894 : CertTree := (.conflictDup 2 5 6 10)
theorem t190894_ok : checkTreeNode 11 72 13 [1,0,9,11,5,3,7,12,2,4] [] [] t190894 = true := by
  decide +kernel
def t190893 : CertTree := (.advance 0 2 t211582)
theorem t190893_ok : checkTreeNode 11 72 13 [1,12,9,11,5,3,7,0,2,4] [] [] t190893 = true := by
  dsimp only [t190893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211582_ok]
  decide +kernel
def t190892 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190892_ok : checkTreeNode 11 72 13 [1,0,9,11,5,3,7,0,2,4] [12] [] t190892 = true := by
  decide +kernel
def t190891 : CertTree := (.branch false t211579 [(3,t211580),(7,t211581)])
theorem t190891_ok : checkTreeNode 11 72 13 [1,11,9,0,5,3,7,0,2,4] [] [] t190891 = true := by
  dsimp only [t190891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211579_ok,t211580_ok,t211581_ok]
  decide +kernel
def t190890 : CertTree := (.branch false t211576 [(6,t211577),(7,t211578)])
theorem t190890_ok : checkTreeNode 11 72 13 [1,10,9,7,5,3,0,0,2,4] [] [] t190890 = true := by
  dsimp only [t190890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211576_ok,t211577_ok,t211578_ok]
  decide +kernel
def t190889 : CertTree := (.branch false t211573 [(2,t211574),(7,t211575)])
theorem t190889_ok : checkTreeNode 11 72 13 [1,9,0,7,5,3,11,0,2,4] [] [] t190889 = true := by
  dsimp only [t190889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211573_ok,t211574_ok,t211575_ok]
  decide +kernel
def t190888 : CertTree := (.branch false t211570 [(6,t211571),(7,t211572)])
theorem t190888_ok : checkTreeNode 11 72 13 [1,9,11,7,5,3,0,0,2,4] [] [] t190888 = true := by
  dsimp only [t190888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211570_ok,t211571_ok,t211572_ok]
  decide +kernel
def t190887 : CertTree := (.conflictDup 5 7 7 9)
theorem t190887_ok : checkTreeNode 11 72 13 [1,9,7,0,5,3,11,12,2,4] [] [] t190887 = true := by
  decide +kernel
def t190886 : CertTree := (.conflictDup 2 4 4 7)
theorem t190886_ok : checkTreeNode 11 72 13 [1,9,7,12,5,3,11,0,2,4] [] [] t190886 = true := by
  decide +kernel
def t190885 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t190885_ok : checkTreeNode 11 72 13 [1,9,7,0,5,3,11,0,2,4] [12] [] t190885 = true := by
  decide +kernel
def t190884 : CertTree := (.conflictDup 4 7 7 10)
theorem t190884_ok : checkTreeNode 11 72 13 [1,0,9,5,8,3,7,12,2,4] [] [] t190884 = true := by
  decide +kernel
def t190883 : CertTree := (.conflictDup 0 2 3 5)
theorem t190883_ok : checkTreeNode 11 72 13 [1,12,9,5,8,3,7,0,2,4] [] [] t190883 = true := by
  decide +kernel
def t190882 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190882_ok : checkTreeNode 11 72 13 [1,0,9,5,8,3,7,0,2,4] [12] [] t190882 = true := by
  decide +kernel
def t190881 : CertTree := (.conflictDup 3 5 7 10)
theorem t190881_ok : checkTreeNode 11 72 13 [1,8,0,5,12,3,7,11,2,4] [] [] t190881 = true := by
  decide +kernel
def t190880 : CertTree := (.conflictDup 2 4 7 10)
theorem t190880_ok : checkTreeNode 11 72 13 [1,8,12,5,0,3,7,11,2,4] [] [] t190880 = true := by
  decide +kernel
def t190879 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190879_ok : checkTreeNode 11 72 13 [1,8,0,5,0,3,7,11,2,4] [12] [] t190879 = true := by
  decide +kernel
def t190878 : CertTree := (.conflictDup 4 6 7 9)
theorem t190878_ok : checkTreeNode 11 72 13 [1,8,0,5,11,3,7,12,2,4] [] [] t190878 = true := by
  decide +kernel
def t190877 : CertTree := (.conflictDup 0 3 4 7)
theorem t190877_ok : checkTreeNode 11 72 13 [1,8,12,5,11,3,7,0,2,4] [] [] t190877 = true := by
  decide +kernel
def t190876 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t190876_ok : checkTreeNode 11 72 13 [1,8,0,5,11,3,7,0,2,4] [12] [] t190876 = true := by
  decide +kernel
def t190875 : CertTree := (.conflictDup 0 4 6 10)
theorem t190875_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,7,12,2,4] [] [] t190875 = true := by
  decide +kernel
def t190874 : CertTree := (.conflictDup 0 3 3 6)
theorem t190874_ok : checkTreeNode 11 72 13 [1,8,11,5,12,3,7,0,2,4] [] [] t190874 = true := by
  decide +kernel
def t190873 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190873_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,7,0,2,4] [12] [] t190873 = true := by
  decide +kernel
def t190872 : CertTree := (.branch false t211567 [(1,t211568),(7,t211569)])
theorem t190872_ok : checkTreeNode 11 72 13 [1,0,9,5,7,3,8,0,2,4] [] [] t190872 = true := by
  dsimp only [t190872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211567_ok,t211568_ok,t211569_ok]
  decide +kernel
def t190871 : CertTree := (.advance 7 9 t211566)
theorem t190871_ok : checkTreeNode 11 72 13 [1,8,0,5,7,3,0,11,2,4] [] [] t190871 = true := by
  dsimp only [t190871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211566_ok]
  decide +kernel
def t190870 : CertTree := (.branch false t211563 [(2,t211564),(7,t211565)])
theorem t190870_ok : checkTreeNode 11 72 13 [1,8,0,5,7,3,11,0,2,4] [] [] t190870 = true := by
  dsimp only [t190870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211563_ok,t211564_ok,t211565_ok]
  decide +kernel
def t190869 : CertTree := (.branch false t211560 [(6,t211561),(7,t211562)])
theorem t190869_ok : checkTreeNode 11 72 13 [1,8,11,5,7,3,0,0,2,4] [] [] t190869 = true := by
  dsimp only [t190869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211560_ok,t211561_ok,t211562_ok]
  decide +kernel
def t190868 : CertTree := (.branch false t211557 [(4,t211558),(7,t211559)])
theorem t190868_ok : checkTreeNode 11 72 13 [1,9,7,5,0,3,8,0,2,4] [] [] t190868 = true := by
  dsimp only [t190868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211557_ok,t211558_ok,t211559_ok]
  decide +kernel
def t190867 : CertTree := (.conflictDup 4 6 7 10)
theorem t190867_ok : checkTreeNode 11 72 13 [1,7,0,5,12,3,10,9,2,4] [] [] t190867 = true := by
  decide +kernel
def t190866 : CertTree := (.conflictDup 0 4 6 10)
theorem t190866_ok : checkTreeNode 11 72 13 [1,7,12,5,0,3,10,9,2,4] [] [] t190866 = true := by
  decide +kernel
def t190865 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t190865_ok : checkTreeNode 11 72 13 [1,7,0,5,0,3,10,9,2,4] [12] [] t190865 = true := by
  decide +kernel
def t190864 : CertTree := (.advance 5 7 t211556)
theorem t190864_ok : checkTreeNode 11 72 13 [1,7,11,5,9,3,10,0,2,4] [] [] t190864 = true := by
  dsimp only [t190864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211556_ok]
  decide +kernel
def t161244 : CertTree := (.conflictDup 3 6 6 8)
theorem t161244_ok : checkTreeNode 11 72 12 [1,0,0,10,5,3,11,7,2,4] [] [] t161244 = true := by
  decide +kernel
def t161243 : CertTree := (.branch false t190902 [(1,t190903),(6,t190904)])
theorem t161243_ok : checkTreeNode 11 72 12 [1,0,11,10,5,3,0,7,2,4] [] [] t161243 = true := by
  dsimp only [t161243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190902_ok,t190903_ok,t190904_ok]
  decide +kernel
def t161242 : CertTree := (.dual 2 [(1,p 0x3c739818c6),(1,p 0x18c6)] [])
theorem t161242_ok : checkTreeNode 11 72 12 [1,11,0,10,5,3,0,7,2,4] [] [] t161242 = true := by
  decide +kernel
def t161241 : CertTree := (.dual 20 [(1,p 0x1528e61472883906962882),(6,p 0x739c38a1082)] [])
theorem t161241_ok : checkTreeNode 11 72 12 [1,0,0,10,5,3,0,7,2,4] [11] [] t161241 = true := by
  decide +kernel
def t161240 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t161240_ok : checkTreeNode 11 72 12 [1,0,10,0,5,3,11,7,2,4] [] [] t161240 = true := by
  decide +kernel
def t161239 : CertTree := (.branch false t190899 [(1,t190900),(6,t190901)])
theorem t161239_ok : checkTreeNode 11 72 12 [1,0,10,11,5,3,0,7,2,4] [] [] t161239 = true := by
  dsimp only [t161239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190899_ok,t190900_ok,t190901_ok]
  decide +kernel
def t161238 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t161238_ok : checkTreeNode 11 72 12 [1,11,10,0,5,3,0,7,2,4] [] [] t161238 = true := by
  decide +kernel
def t161237 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t161237_ok : checkTreeNode 11 72 12 [1,0,10,0,5,3,0,7,2,4] [11] [] t161237 = true := by
  decide +kernel
def t161236 : CertTree := (.conflictDup 3 6 7 10)
theorem t161236_ok : checkTreeNode 11 72 12 [1,0,0,9,5,3,7,11,2,4] [] [] t161236 = true := by
  decide +kernel
def t161235 : CertTree := (.branch false t190896 [(1,t190897),(7,t190898)])
theorem t161235_ok : checkTreeNode 11 72 12 [1,0,11,9,5,3,7,0,2,4] [] [] t161235 = true := by
  dsimp only [t161235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190896_ok,t190897_ok,t190898_ok]
  decide +kernel
def t161234 : CertTree := (.advance 0 2 t190895)
theorem t161234_ok : checkTreeNode 11 72 12 [1,11,0,9,5,3,7,0,2,4] [] [] t161234 = true := by
  dsimp only [t161234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190895_ok]
  decide +kernel
def t161233 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t161233_ok : checkTreeNode 11 72 12 [1,0,0,9,5,3,7,0,2,4] [11] [] t161233 = true := by
  decide +kernel
def t161232 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t161232_ok : checkTreeNode 11 72 12 [1,0,9,0,5,3,7,11,2,4] [] [] t161232 = true := by
  decide +kernel
def t161231 : CertTree := (.branch false t190892 [(1,t190893),(7,t190894)])
theorem t161231_ok : checkTreeNode 11 72 12 [1,0,9,11,5,3,7,0,2,4] [] [] t161231 = true := by
  dsimp only [t161231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190892_ok,t190893_ok,t190894_ok]
  decide +kernel
def t161230 : CertTree := (.advance 0 2 t190891)
theorem t161230_ok : checkTreeNode 11 72 12 [1,11,9,0,5,3,7,0,2,4] [] [] t161230 = true := by
  dsimp only [t161230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190891_ok]
  decide +kernel
def t161229 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t161229_ok : checkTreeNode 11 72 12 [1,0,9,0,5,3,7,0,2,4] [11] [] t161229 = true := by
  decide +kernel
def t161228 : CertTree := (.conflictDup 5 7 7 9)
theorem t161228_ok : checkTreeNode 11 72 12 [1,0,9,7,5,3,10,11,2,4] [] [] t161228 = true := by
  decide +kernel
def t161227 : CertTree := (.conflictDup 0 2 3 5)
theorem t161227_ok : checkTreeNode 11 72 12 [1,11,9,7,5,3,10,0,2,4] [] [] t161227 = true := by
  decide +kernel
def t161226 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161226_ok : checkTreeNode 11 72 12 [1,0,9,7,5,3,10,0,2,4] [11] [] t161226 = true := by
  decide +kernel
def t161225 : CertTree := (.advance 3 5 t190890)
theorem t161225_ok : checkTreeNode 11 72 12 [1,10,9,7,5,3,0,0,2,4] [] [] t161225 = true := by
  dsimp only [t161225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190890_ok]
  decide +kernel
def t161224 : CertTree := (.dual 2 [(1,p 0x3c739818c6),(1,p 0x18c6)] [])
theorem t161224_ok : checkTreeNode 11 72 12 [1,9,0,7,5,3,0,11,2,4] [] [] t161224 = true := by
  decide +kernel
def t161223 : CertTree := (.advance 3 5 t190889)
theorem t161223_ok : checkTreeNode 11 72 12 [1,9,0,7,5,3,11,0,2,4] [] [] t161223 = true := by
  dsimp only [t161223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190889_ok]
  decide +kernel
def t161222 : CertTree := (.advance 3 5 t190888)
theorem t161222_ok : checkTreeNode 11 72 12 [1,9,11,7,5,3,0,0,2,4] [] [] t161222 = true := by
  dsimp only [t161222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190888_ok]
  decide +kernel
def t161221 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t161221_ok : checkTreeNode 11 72 12 [1,9,0,7,5,3,0,0,2,4] [11] [] t161221 = true := by
  decide +kernel
def t161220 : CertTree := (.conflictDup 3 6 7 10)
theorem t161220_ok : checkTreeNode 11 72 12 [1,0,7,9,5,3,10,11,2,4] [] [] t161220 = true := by
  decide +kernel
def t161219 : CertTree := (.conflictDup 1 3 4 7)
theorem t161219_ok : checkTreeNode 11 72 12 [1,11,7,9,5,3,10,0,2,4] [] [] t161219 = true := by
  decide +kernel
def t161218 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161218_ok : checkTreeNode 11 72 12 [1,0,7,9,5,3,10,0,2,4] [11] [] t161218 = true := by
  decide +kernel
def t161217 : CertTree := (.conflictDup 0 3 7 10)
theorem t161217_ok : checkTreeNode 11 72 12 [1,9,7,0,5,3,0,11,2,4] [] [] t161217 = true := by
  decide +kernel
def t161216 : CertTree := (.branch false t190885 [(3,t190886),(7,t190887)])
theorem t161216_ok : checkTreeNode 11 72 12 [1,9,7,0,5,3,11,0,2,4] [] [] t161216 = true := by
  dsimp only [t161216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190885_ok,t190886_ok,t190887_ok]
  decide +kernel
def t161215 : CertTree := (.conflictDup 1 3 3 5)
theorem t161215_ok : checkTreeNode 11 72 12 [1,9,7,11,5,3,0,0,2,4] [] [] t161215 = true := by
  decide +kernel
def t161214 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t161214_ok : checkTreeNode 11 72 12 [1,9,7,0,5,3,0,0,2,4] [11] [] t161214 = true := by
  decide +kernel
def t161213 : CertTree := (.branch false t190882 [(1,t190883),(7,t190884)])
theorem t161213_ok : checkTreeNode 11 72 12 [1,0,9,5,8,3,7,0,2,4] [] [] t161213 = true := by
  dsimp only [t161213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190882_ok,t190883_ok,t190884_ok]
  decide +kernel
def t161212 : CertTree := (.conflictDup 3 6 7 10)
theorem t161212_ok : checkTreeNode 11 72 12 [1,0,8,5,9,3,7,11,2,4] [] [] t161212 = true := by
  decide +kernel
def t161211 : CertTree := (.conflictDup 1 3 4 7)
theorem t161211_ok : checkTreeNode 11 72 12 [1,11,8,5,9,3,7,0,2,4] [] [] t161211 = true := by
  decide +kernel
def t161210 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161210_ok : checkTreeNode 11 72 12 [1,0,8,5,9,3,7,0,2,4] [11] [] t161210 = true := by
  decide +kernel
def t161209 : CertTree := (.branch false t190879 [(2,t190880),(4,t190881)])
theorem t161209_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,7,11,2,4] [] [] t161209 = true := by
  dsimp only [t161209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190879_ok,t190880_ok,t190881_ok]
  decide +kernel
def t161208 : CertTree := (.branch false t190876 [(2,t190877),(7,t190878)])
theorem t161208_ok : checkTreeNode 11 72 12 [1,8,0,5,11,3,7,0,2,4] [] [] t161208 = true := by
  dsimp only [t161208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190876_ok,t190877_ok,t190878_ok]
  decide +kernel
def t161207 : CertTree := (.branch false t190873 [(4,t190874),(7,t190875)])
theorem t161207_ok : checkTreeNode 11 72 12 [1,8,11,5,0,3,7,0,2,4] [] [] t161207 = true := by
  dsimp only [t161207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190873_ok,t190874_ok,t190875_ok]
  decide +kernel
def t161206 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t161206_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,7,0,2,4] [11] [] t161206 = true := by
  decide +kernel
def t161205 : CertTree := (.advance 3 5 t190872)
theorem t161205_ok : checkTreeNode 11 72 12 [1,0,9,5,7,3,8,0,2,4] [] [] t161205 = true := by
  dsimp only [t161205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190872_ok]
  decide +kernel
def t161204 : CertTree := (.advance 3 5 t190871)
theorem t161204_ok : checkTreeNode 11 72 12 [1,8,0,5,7,3,0,11,2,4] [] [] t161204 = true := by
  dsimp only [t161204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190871_ok]
  decide +kernel
def t161203 : CertTree := (.advance 3 5 t190870)
theorem t161203_ok : checkTreeNode 11 72 12 [1,8,0,5,7,3,11,0,2,4] [] [] t161203 = true := by
  dsimp only [t161203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190870_ok]
  decide +kernel
def t161202 : CertTree := (.advance 3 5 t190869)
theorem t161202_ok : checkTreeNode 11 72 12 [1,8,11,5,7,3,0,0,2,4] [] [] t161202 = true := by
  dsimp only [t161202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190869_ok]
  decide +kernel
def t161201 : CertTree := (.dual 2 [(1,p 0x133c739820c6)] [])
theorem t161201_ok : checkTreeNode 11 72 12 [1,8,0,5,7,3,0,0,2,4] [11] [] t161201 = true := by
  decide +kernel
def t161200 : CertTree := (.advance 2 4 t190868)
theorem t161200_ok : checkTreeNode 11 72 12 [1,9,7,5,0,3,8,0,2,4] [] [] t161200 = true := by
  dsimp only [t161200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190868_ok]
  decide +kernel
def t161199 : CertTree := (.conflictDup 5 7 7 9)
theorem t161199_ok : checkTreeNode 11 72 12 [1,8,7,5,0,3,10,11,2,4] [] [] t161199 = true := by
  decide +kernel
def t161198 : CertTree := (.conflictDup 0 3 3 5)
theorem t161198_ok : checkTreeNode 11 72 12 [1,8,7,5,11,3,10,0,2,4] [] [] t161198 = true := by
  decide +kernel
def t161197 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t161197_ok : checkTreeNode 11 72 12 [1,8,7,5,0,3,10,0,2,4] [11] [] t161197 = true := by
  decide +kernel
def t161196 : CertTree := (.branch false t190865 [(2,t190866),(4,t190867)])
theorem t161196_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,10,9,2,4] [] [] t161196 = true := by
  dsimp only [t161196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190865_ok,t190866_ok,t190867_ok]
  decide +kernel
def t161195 : CertTree := (.conflictDup 4 6 7 9)
theorem t161195_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,9,11,2,4] [] [] t161195 = true := by
  decide +kernel
def t161194 : CertTree := (.conflictDup 1 3 3 6)
theorem t161194_ok : checkTreeNode 11 72 12 [1,7,11,5,10,3,9,0,2,4] [] [] t161194 = true := by
  decide +kernel
def t161193 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t161193_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,9,0,2,4] [11] [] t161193 = true := by
  decide +kernel
def t161192 : CertTree := (.conflictDup 1 3 7 10)
theorem t161192_ok : checkTreeNode 11 72 12 [1,7,10,5,0,3,9,11,2,4] [] [] t161192 = true := by
  decide +kernel
def t161191 : CertTree := (.conflictDup 0 4 4 7)
theorem t161191_ok : checkTreeNode 11 72 12 [1,7,10,5,11,3,9,0,2,4] [] [] t161191 = true := by
  decide +kernel
def t161190 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72903146)] [])
theorem t161190_ok : checkTreeNode 11 72 12 [1,7,10,5,0,3,9,0,2,4] [11] [] t161190 = true := by
  decide +kernel
def t161189 : CertTree := (.conflictDup 3 6 7 10)
theorem t161189_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,10,11,2,4] [] [] t161189 = true := by
  decide +kernel
def t161188 : CertTree := (.advance 4 6 t190864)
theorem t161188_ok : checkTreeNode 11 72 12 [1,7,11,5,9,3,10,0,2,4] [] [] t161188 = true := by
  dsimp only [t161188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190864_ok]
  decide +kernel
def t161187 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t161187_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,10,0,2,4] [11] [] t161187 = true := by
  decide +kernel
def t161186 : CertTree := (.conflictDup 0 3 7 10)
theorem t161186_ok : checkTreeNode 11 72 12 [1,7,9,5,0,3,10,11,2,4] [] [] t161186 = true := by
  decide +kernel
def t161185 : CertTree := (.conflictDup 2 4 4 6)
theorem t161185_ok : checkTreeNode 11 72 12 [1,7,9,5,11,3,10,0,2,4] [] [] t161185 = true := by
  decide +kernel
def t161184 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t161184_ok : checkTreeNode 11 72 12 [1,7,9,5,0,3,10,0,2,4] [11] [] t161184 = true := by
  decide +kernel
def t161183 : CertTree := (.conflictDup 0 3 7 10)
theorem t161183_ok : checkTreeNode 11 72 12 [1,7,9,5,10,3,0,11,2,4] [] [] t161183 = true := by
  decide +kernel
def t161182 : CertTree := (.conflictDup 2 4 5 7)
theorem t161182_ok : checkTreeNode 11 72 12 [1,7,9,5,10,3,11,0,2,4] [] [] t161182 = true := by
  decide +kernel
def t161181 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t161181_ok : checkTreeNode 11 72 12 [1,7,9,5,10,3,0,0,2,4] [11] [] t161181 = true := by
  decide +kernel
def t124887 : CertTree := (.conflictDup 5 7 7 10)
theorem t124887_ok : checkTreeNode 11 72 11 [1,0,0,0,5,3,10,7,2,4] [] [] t124887 = true := by
  decide +kernel
def t124886 : CertTree := (.branch false t161241 [(1,t161242),(2,t161243),(6,t161244)])
theorem t124886_ok : checkTreeNode 11 72 11 [1,0,0,10,5,3,0,7,2,4] [] [] t124886 = true := by
  dsimp only [t124886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161241_ok,t161242_ok,t161243_ok,t161244_ok]
  decide +kernel
def t124885 : CertTree := (.branch false t161237 [(1,t161238),(3,t161239),(6,t161240)])
theorem t124885_ok : checkTreeNode 11 72 11 [1,0,10,0,5,3,0,7,2,4] [] [] t124885 = true := by
  dsimp only [t124885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161237_ok,t161238_ok,t161239_ok,t161240_ok]
  decide +kernel
def t124884 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t124884_ok : checkTreeNode 11 72 11 [1,10,0,0,5,3,0,7,2,4] [] [] t124884 = true := by
  decide +kernel
def t124883 : CertTree := (.dual 8 [(1,p 0x2a41cc1ce51a5922082),(1,p 0x1ce71238a1082)] [])
theorem t124883_ok : checkTreeNode 11 72 11 [1,0,0,0,5,3,0,7,2,4] [10] [] t124883 = true := by
  decide +kernel
def t124882 : CertTree := (.branch false t161233 [(1,t161234),(2,t161235),(7,t161236)])
theorem t124882_ok : checkTreeNode 11 72 11 [1,0,0,9,5,3,7,0,2,4] [] [] t124882 = true := by
  dsimp only [t124882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161233_ok,t161234_ok,t161235_ok,t161236_ok]
  decide +kernel
def t124881 : CertTree := (.branch false t161229 [(1,t161230),(3,t161231),(7,t161232)])
theorem t124881_ok : checkTreeNode 11 72 11 [1,0,9,0,5,3,7,0,2,4] [] [] t124881 = true := by
  dsimp only [t124881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161229_ok,t161230_ok,t161231_ok,t161232_ok]
  decide +kernel
def t124880 : CertTree := (.conflictDup 2 4 7 10)
theorem t124880_ok : checkTreeNode 11 72 11 [1,0,9,7,5,3,0,10,2,4] [] [] t124880 = true := by
  decide +kernel
def t124879 : CertTree := (.branch false t161226 [(1,t161227),(7,t161228)])
theorem t124879_ok : checkTreeNode 11 72 11 [1,0,9,7,5,3,10,0,2,4] [] [] t124879 = true := by
  dsimp only [t124879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161226_ok,t161227_ok,t161228_ok]
  decide +kernel
def t124878 : CertTree := (.advance 0 2 t161225)
theorem t124878_ok : checkTreeNode 11 72 11 [1,10,9,7,5,3,0,0,2,4] [] [] t124878 = true := by
  dsimp only [t124878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161225_ok]
  decide +kernel
def t124877 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t124877_ok : checkTreeNode 11 72 11 [1,0,9,7,5,3,0,0,2,4] [10] [] t124877 = true := by
  decide +kernel
def t124876 : CertTree := (.branch false t161221 [(2,t161222),(6,t161223),(7,t161224)])
theorem t124876_ok : checkTreeNode 11 72 11 [1,9,0,7,5,3,0,0,2,4] [] [] t124876 = true := by
  dsimp only [t124876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161221_ok,t161222_ok,t161223_ok,t161224_ok]
  decide +kernel
def t124875 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(2142,p 0xa1082)] [])
theorem t124875_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,10,9,2,4] [] [] t124875 = true := by
  decide +kernel
def t124874 : CertTree := (.conflictDup 3 5 7 10)
theorem t124874_ok : checkTreeNode 11 72 11 [1,0,7,10,5,3,0,9,2,4] [] [] t124874 = true := by
  decide +kernel
def t124873 : CertTree := (.conflictDup 0 2 7 9)
theorem t124873_ok : checkTreeNode 11 72 11 [1,10,7,0,5,3,0,9,2,4] [] [] t124873 = true := by
  decide +kernel
def t124872 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t124872_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,0,9,2,4] [10] [] t124872 = true := by
  decide +kernel
def t124871 : CertTree := (.conflictDup 5 7 7 9)
theorem t124871_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,9,10,2,4] [] [] t124871 = true := by
  decide +kernel
def t124870 : CertTree := (.conflictDup 2 4 4 7)
theorem t124870_ok : checkTreeNode 11 72 11 [1,0,7,10,5,3,9,0,2,4] [] [] t124870 = true := by
  decide +kernel
def t124869 : CertTree := (.conflictDup 1 3 4 7)
theorem t124869_ok : checkTreeNode 11 72 11 [1,10,7,0,5,3,9,0,2,4] [] [] t124869 = true := by
  decide +kernel
def t124868 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t124868_ok : checkTreeNode 11 72 11 [1,0,7,0,5,3,9,0,2,4] [10] [] t124868 = true := by
  decide +kernel
def t124867 : CertTree := (.conflictDup 2 4 7 10)
theorem t124867_ok : checkTreeNode 11 72 11 [1,0,7,9,5,3,0,10,2,4] [] [] t124867 = true := by
  decide +kernel
def t124866 : CertTree := (.branch false t161218 [(1,t161219),(7,t161220)])
theorem t124866_ok : checkTreeNode 11 72 11 [1,0,7,9,5,3,10,0,2,4] [] [] t124866 = true := by
  dsimp only [t124866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161218_ok,t161219_ok,t161220_ok]
  decide +kernel
def t124865 : CertTree := (.conflictDup 1 3 3 6)
theorem t124865_ok : checkTreeNode 11 72 11 [1,10,7,9,5,3,0,0,2,4] [] [] t124865 = true := by
  decide +kernel
def t124864 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t124864_ok : checkTreeNode 11 72 11 [1,0,7,9,5,3,0,0,2,4] [10] [] t124864 = true := by
  decide +kernel
def t124863 : CertTree := (.branch false t161214 [(3,t161215),(6,t161216),(7,t161217)])
theorem t124863_ok : checkTreeNode 11 72 11 [1,9,7,0,5,3,0,0,2,4] [] [] t124863 = true := by
  dsimp only [t124863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161214_ok,t161215_ok,t161216_ok,t161217_ok]
  decide +kernel
def t124862 : CertTree := (.advance 4 6 t161213)
theorem t124862_ok : checkTreeNode 11 72 11 [1,0,9,5,8,3,7,0,2,4] [] [] t124862 = true := by
  dsimp only [t124862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161213_ok]
  decide +kernel
def t124861 : CertTree := (.branch false t161210 [(1,t161211),(7,t161212)])
theorem t124861_ok : checkTreeNode 11 72 11 [1,0,8,5,9,3,7,0,2,4] [] [] t124861 = true := by
  dsimp only [t124861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161210_ok,t161211_ok,t161212_ok]
  decide +kernel
def t124860 : CertTree := (.branch false t161206 [(2,t161207),(4,t161208),(7,t161209)])
theorem t124860_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,7,0,2,4] [] [] t124860 = true := by
  dsimp only [t124860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161206_ok,t161207_ok,t161208_ok,t161209_ok]
  decide +kernel
def t124859 : CertTree := (.advance 5 7 t161205)
theorem t124859_ok : checkTreeNode 11 72 11 [1,0,9,5,7,3,8,0,2,4] [] [] t124859 = true := by
  dsimp only [t124859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161205_ok]
  decide +kernel
def t124858 : CertTree := (.branch false t161201 [(2,t161202),(6,t161203),(7,t161204)])
theorem t124858_ok : checkTreeNode 11 72 11 [1,8,0,5,7,3,0,0,2,4] [] [] t124858 = true := by
  dsimp only [t124858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161201_ok,t161202_ok,t161203_ok,t161204_ok]
  decide +kernel
def t124857 : CertTree := (.advance 5 7 t161200)
theorem t124857_ok : checkTreeNode 11 72 11 [1,9,7,5,0,3,8,0,2,4] [] [] t124857 = true := by
  dsimp only [t124857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161200_ok]
  decide +kernel
def t124856 : CertTree := (.conflictDup 0 3 7 10)
theorem t124856_ok : checkTreeNode 11 72 11 [1,8,7,5,0,3,0,10,2,4] [] [] t124856 = true := by
  decide +kernel
def t124855 : CertTree := (.branch false t161197 [(4,t161198),(7,t161199)])
theorem t124855_ok : checkTreeNode 11 72 11 [1,8,7,5,0,3,10,0,2,4] [] [] t124855 = true := by
  dsimp only [t124855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161197_ok,t161198_ok,t161199_ok]
  decide +kernel
def t124854 : CertTree := (.conflictDup 1 3 3 5)
theorem t124854_ok : checkTreeNode 11 72 11 [1,8,7,5,10,3,0,0,2,4] [] [] t124854 = true := by
  decide +kernel
def t124853 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t124853_ok : checkTreeNode 11 72 11 [1,8,7,5,0,3,0,0,2,4] [10] [] t124853 = true := by
  decide +kernel
def t124852 : CertTree := (.advance 7 9 t161196)
theorem t124852_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,10,9,2,4] [] [] t124852 = true := by
  dsimp only [t124852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161196_ok]
  decide +kernel
def t124851 : CertTree := (.conflictDup 3 5 7 10)
theorem t124851_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,0,9,2,4] [] [] t124851 = true := by
  decide +kernel
def t124850 : CertTree := (.conflictDup 2 4 7 10)
theorem t124850_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,0,9,2,4] [] [] t124850 = true := by
  decide +kernel
def t124849 : CertTree := (.dual 10000 [(571,p 0x1528e61e31482c418820c2),(1429,p 0x111ce61a314824318818c2),(286,p 0x1e39cc34529018c6)] [])
theorem t124849_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,0,9,2,4] [10] [] t124849 = true := by
  decide +kernel
def t124848 : CertTree := (.conflictDup 5 7 7 9)
theorem t124848_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,9,10,2,4] [] [] t124848 = true := by
  decide +kernel
def t124847 : CertTree := (.branch false t161193 [(2,t161194),(7,t161195)])
theorem t124847_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,9,0,2,4] [] [] t124847 = true := by
  dsimp only [t124847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161193_ok,t161194_ok,t161195_ok]
  decide +kernel
def t124846 : CertTree := (.branch false t161190 [(4,t161191),(7,t161192)])
theorem t124846_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,9,0,2,4] [] [] t124846 = true := by
  dsimp only [t124846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161190_ok,t161191_ok,t161192_ok]
  decide +kernel
def t124845 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t124845_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,9,0,2,4] [10] [] t124845 = true := by
  decide +kernel
def t124844 : CertTree := (.conflictDup 4 6 7 9)
theorem t124844_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,0,10,2,4] [] [] t124844 = true := by
  decide +kernel
def t124843 : CertTree := (.branch false t161187 [(2,t161188),(7,t161189)])
theorem t124843_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,10,0,2,4] [] [] t124843 = true := by
  dsimp only [t124843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161187_ok,t161188_ok,t161189_ok]
  decide +kernel
def t124842 : CertTree := (.conflictDup 1 3 3 6)
theorem t124842_ok : checkTreeNode 11 72 11 [1,7,10,5,9,3,0,0,2,4] [] [] t124842 = true := by
  decide +kernel
def t124841 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x133c739818c6)] [])
theorem t124841_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,0,0,2,4] [10] [] t124841 = true := by
  decide +kernel
def t124840 : CertTree := (.conflictDup 1 3 7 10)
theorem t124840_ok : checkTreeNode 11 72 11 [1,7,9,5,0,3,0,10,2,4] [] [] t124840 = true := by
  decide +kernel
def t124839 : CertTree := (.branch false t161184 [(4,t161185),(7,t161186)])
theorem t124839_ok : checkTreeNode 11 72 11 [1,7,9,5,0,3,10,0,2,4] [] [] t124839 = true := by
  dsimp only [t124839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161184_ok,t161185_ok,t161186_ok]
  decide +kernel
def t124838 : CertTree := (.branch false t161181 [(6,t161182),(7,t161183)])
theorem t124838_ok : checkTreeNode 11 72 11 [1,7,9,5,10,3,0,0,2,4] [] [] t124838 = true := by
  dsimp only [t124838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161181_ok,t161182_ok,t161183_ok]
  decide +kernel
def t124837 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t124837_ok : checkTreeNode 11 72 11 [1,7,9,5,0,3,0,0,2,4] [10] [] t124837 = true := by
  decide +kernel
def t85986 : CertTree := (.branch false t124883 [(1,t124884),(2,t124885),(3,t124886),(6,t124887)])
theorem t85986_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,0,7,2,4] [] [] t85986 = true := by
  dsimp only [t85986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124883_ok,t124884_ok,t124885_ok,t124886_ok,t124887_ok]
  decide +kernel
def t85985 : CertTree := (.conflictDup 4 7 7 10)
theorem t85985_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,7,9,2,4] [] [] t85985 = true := by
  decide +kernel
def t85984 : CertTree := (.advance 5 7 t124882)
theorem t85984_ok : checkTreeNode 11 72 10 [1,0,0,9,5,3,7,0,2,4] [] [] t85984 = true := by
  dsimp only [t85984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124882_ok]
  decide +kernel
def t85983 : CertTree := (.advance 5 7 t124881)
theorem t85983_ok : checkTreeNode 11 72 10 [1,0,9,0,5,3,7,0,2,4] [] [] t85983 = true := by
  dsimp only [t85983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124881_ok]
  decide +kernel
def t85982 : CertTree := (.conflictDup 0 2 5 7)
theorem t85982_ok : checkTreeNode 11 72 10 [1,9,0,0,5,3,7,0,2,4] [] [] t85982 = true := by
  decide +kernel
def t85981 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t85981_ok : checkTreeNode 11 72 10 [1,0,0,0,5,3,7,0,2,4] [9] [] t85981 = true := by
  decide +kernel
def t85980 : CertTree := (.conflictDup 3 6 7 10)
theorem t85980_ok : checkTreeNode 11 72 10 [1,0,0,7,5,3,0,9,2,4] [] [] t85980 = true := by
  decide +kernel
def t85979 : CertTree := (.conflictDup 3 5 5 7)
theorem t85979_ok : checkTreeNode 11 72 10 [1,0,0,7,5,3,9,0,2,4] [] [] t85979 = true := by
  decide +kernel
def t85978 : CertTree := (.branch false t124877 [(1,t124878),(6,t124879),(7,t124880)])
theorem t85978_ok : checkTreeNode 11 72 10 [1,0,9,7,5,3,0,0,2,4] [] [] t85978 = true := by
  dsimp only [t85978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124877_ok,t124878_ok,t124879_ok,t124880_ok]
  decide +kernel
def t85977 : CertTree := (.advance 0 2 t124876)
theorem t85977_ok : checkTreeNode 11 72 10 [1,9,0,7,5,3,0,0,2,4] [] [] t85977 = true := by
  dsimp only [t85977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124876_ok]
  decide +kernel
def t85976 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t85976_ok : checkTreeNode 11 72 10 [1,0,0,7,5,3,0,0,2,4] [9] [] t85976 = true := by
  decide +kernel
def t85975 : CertTree := (.branch false t124872 [(1,t124873),(3,t124874),(6,t124875)])
theorem t85975_ok : checkTreeNode 11 72 10 [1,0,7,0,5,3,0,9,2,4] [] [] t85975 = true := by
  dsimp only [t85975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124872_ok,t124873_ok,t124874_ok,t124875_ok]
  decide +kernel
def t85974 : CertTree := (.branch false t124868 [(1,t124869),(3,t124870),(7,t124871)])
theorem t85974_ok : checkTreeNode 11 72 10 [1,0,7,0,5,3,9,0,2,4] [] [] t85974 = true := by
  dsimp only [t85974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124868_ok,t124869_ok,t124870_ok,t124871_ok]
  decide +kernel
def t85973 : CertTree := (.branch false t124864 [(1,t124865),(6,t124866),(7,t124867)])
theorem t85973_ok : checkTreeNode 11 72 10 [1,0,7,9,5,3,0,0,2,4] [] [] t85973 = true := by
  dsimp only [t85973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124864_ok,t124865_ok,t124866_ok,t124867_ok]
  decide +kernel
def t85972 : CertTree := (.advance 0 2 t124863)
theorem t85972_ok : checkTreeNode 11 72 10 [1,9,7,0,5,3,0,0,2,4] [] [] t85972 = true := by
  dsimp only [t85972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124863_ok]
  decide +kernel
def t85971 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t85971_ok : checkTreeNode 11 72 10 [1,0,7,0,5,3,0,0,2,4] [9] [] t85971 = true := by
  decide +kernel
def t85970 : CertTree := (.conflictDup 4 6 7 9)
theorem t85970_ok : checkTreeNode 11 72 10 [1,0,0,5,8,3,7,9,2,4] [] [] t85970 = true := by
  decide +kernel
def t85969 : CertTree := (.advance 5 7 t124862)
theorem t85969_ok : checkTreeNode 11 72 10 [1,0,9,5,8,3,7,0,2,4] [] [] t85969 = true := by
  dsimp only [t85969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124862_ok]
  decide +kernel
def t85968 : CertTree := (.conflictDup 0 2 5 7)
theorem t85968_ok : checkTreeNode 11 72 10 [1,9,0,5,8,3,7,0,2,4] [] [] t85968 = true := by
  decide +kernel
def t85967 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85967_ok : checkTreeNode 11 72 10 [1,0,0,5,8,3,7,0,2,4] [9] [] t85967 = true := by
  decide +kernel
def t85966 : CertTree := (.dual 10002 [(556,p 0x1e394814a3122082),(555,p 0x1e314814a3122082),(556,p 0xf18a40e1882)] [])
theorem t85966_ok : checkTreeNode 11 72 10 [1,0,8,5,0,3,7,9,2,4] [] [] t85966 = true := by
  decide +kernel
def t85965 : CertTree := (.advance 5 7 t124861)
theorem t85965_ok : checkTreeNode 11 72 10 [1,0,8,5,9,3,7,0,2,4] [] [] t85965 = true := by
  dsimp only [t85965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124861_ok]
  decide +kernel
def t85964 : CertTree := (.conflictDup 0 2 5 7)
theorem t85964_ok : checkTreeNode 11 72 10 [1,9,8,5,0,3,7,0,2,4] [] [] t85964 = true := by
  decide +kernel
def t85963 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85963_ok : checkTreeNode 11 72 10 [1,0,8,5,0,3,7,0,2,4] [9] [] t85963 = true := by
  decide +kernel
def t85962 : CertTree := (.advance 5 7 t124860)
theorem t85962_ok : checkTreeNode 11 72 10 [1,8,0,5,0,3,7,0,2,4] [] [] t85962 = true := by
  dsimp only [t85962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124860_ok]
  decide +kernel
def t85961 : CertTree := (.conflictDup 3 6 7 10)
theorem t85961_ok : checkTreeNode 11 72 10 [1,0,0,5,7,3,8,9,2,4] [] [] t85961 = true := by
  decide +kernel
def t85960 : CertTree := (.advance 4 6 t124859)
theorem t85960_ok : checkTreeNode 11 72 10 [1,0,9,5,7,3,8,0,2,4] [] [] t85960 = true := by
  dsimp only [t85960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124859_ok]
  decide +kernel
def t85959 : CertTree := (.conflictDup 0 2 4 6)
theorem t85959_ok : checkTreeNode 11 72 10 [1,9,0,5,7,3,8,0,2,4] [] [] t85959 = true := by
  decide +kernel
def t85958 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t85958_ok : checkTreeNode 11 72 10 [1,0,0,5,7,3,8,0,2,4] [9] [] t85958 = true := by
  decide +kernel
def t85957 : CertTree := (.conflictDup 3 6 7 10)
theorem t85957_ok : checkTreeNode 11 72 10 [1,0,8,5,7,3,0,9,2,4] [] [] t85957 = true := by
  decide +kernel
def t85956 : CertTree := (.conflictDup 3 5 5 7)
theorem t85956_ok : checkTreeNode 11 72 10 [1,0,8,5,7,3,9,0,2,4] [] [] t85956 = true := by
  decide +kernel
def t85955 : CertTree := (.conflictDup 0 2 4 6)
theorem t85955_ok : checkTreeNode 11 72 10 [1,9,8,5,7,3,0,0,2,4] [] [] t85955 = true := by
  decide +kernel
def t85954 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85954_ok : checkTreeNode 11 72 10 [1,0,8,5,7,3,0,0,2,4] [9] [] t85954 = true := by
  decide +kernel
def t85953 : CertTree := (.advance 4 6 t124858)
theorem t85953_ok : checkTreeNode 11 72 10 [1,8,0,5,7,3,0,0,2,4] [] [] t85953 = true := by
  dsimp only [t85953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124858_ok]
  decide +kernel
def t85952 : CertTree := (.conflictDup 2 4 5 7)
theorem t85952_ok : checkTreeNode 11 72 10 [1,0,7,5,0,3,9,8,2,4] [] [] t85952 = true := by
  decide +kernel
def t85951 : CertTree := (.conflictDup 3 5 7 10)
theorem t85951_ok : checkTreeNode 11 72 10 [1,0,7,5,9,3,0,8,2,4] [] [] t85951 = true := by
  decide +kernel
def t85950 : CertTree := (.conflictDup 0 2 7 9)
theorem t85950_ok : checkTreeNode 11 72 10 [1,9,7,5,0,3,0,8,2,4] [] [] t85950 = true := by
  decide +kernel
def t85949 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85949_ok : checkTreeNode 11 72 10 [1,0,7,5,0,3,0,8,2,4] [9] [] t85949 = true := by
  decide +kernel
def t85948 : CertTree := (.conflictDup 5 7 7 9)
theorem t85948_ok : checkTreeNode 11 72 10 [1,0,7,5,0,3,8,9,2,4] [] [] t85948 = true := by
  decide +kernel
def t85947 : CertTree := (.conflictDup 2 4 4 6)
theorem t85947_ok : checkTreeNode 11 72 10 [1,0,7,5,9,3,8,0,2,4] [] [] t85947 = true := by
  decide +kernel
def t85946 : CertTree := (.advance 0 2 t124857)
theorem t85946_ok : checkTreeNode 11 72 10 [1,9,7,5,0,3,8,0,2,4] [] [] t85946 = true := by
  dsimp only [t85946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124857_ok]
  decide +kernel
def t85945 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85945_ok : checkTreeNode 11 72 10 [1,0,7,5,0,3,8,0,2,4] [9] [] t85945 = true := by
  decide +kernel
def t85944 : CertTree := (.conflictDup 4 6 7 9)
theorem t85944_ok : checkTreeNode 11 72 10 [1,0,7,5,8,3,0,9,2,4] [] [] t85944 = true := by
  decide +kernel
def t85943 : CertTree := (.conflictDup 2 4 5 7)
theorem t85943_ok : checkTreeNode 11 72 10 [1,0,7,5,8,3,9,0,2,4] [] [] t85943 = true := by
  decide +kernel
def t85942 : CertTree := (.conflictDup 1 3 3 6)
theorem t85942_ok : checkTreeNode 11 72 10 [1,9,7,5,8,3,0,0,2,4] [] [] t85942 = true := by
  decide +kernel
def t85941 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85941_ok : checkTreeNode 11 72 10 [1,0,7,5,8,3,0,0,2,4] [9] [] t85941 = true := by
  decide +kernel
def t85940 : CertTree := (.branch false t124853 [(4,t124854),(6,t124855),(7,t124856)])
theorem t85940_ok : checkTreeNode 11 72 10 [1,8,7,5,0,3,0,0,2,4] [] [] t85940 = true := by
  dsimp only [t85940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124853_ok,t124854_ok,t124855_ok,t124856_ok]
  decide +kernel
def t85939 : CertTree := (.branch false t124849 [(2,t124850),(4,t124851),(6,t124852)])
theorem t85939_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,9,2,4] [] [] t85939 = true := by
  dsimp only [t85939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124849_ok,t124850_ok,t124851_ok,t124852_ok]
  decide +kernel
def t85938 : CertTree := (.branch false t124845 [(2,t124846),(4,t124847),(7,t124848)])
theorem t85938_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,9,0,2,4] [] [] t85938 = true := by
  dsimp only [t85938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124845_ok,t124846_ok,t124847_ok,t124848_ok]
  decide +kernel
def t85937 : CertTree := (.branch false t124841 [(2,t124842),(6,t124843),(7,t124844)])
theorem t85937_ok : checkTreeNode 11 72 10 [1,7,0,5,9,3,0,0,2,4] [] [] t85937 = true := by
  dsimp only [t85937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124841_ok,t124842_ok,t124843_ok,t124844_ok]
  decide +kernel
def t85936 : CertTree := (.branch false t124837 [(4,t124838),(6,t124839),(7,t124840)])
theorem t85936_ok : checkTreeNode 11 72 10 [1,7,9,5,0,3,0,0,2,4] [] [] t85936 = true := by
  dsimp only [t85936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124837_ok,t124838_ok,t124839_ok,t124840_ok]
  decide +kernel
def t85935 : CertTree := (.dual 11 [(1,p 0x55524e61e39482c418820c2),(1,p 0x54f1ce61a314824318818c2)] [])
theorem t85935_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,0,2,4] [9] [] t85935 = true := by
  decide +kernel
def t51581 : CertTree := (.advance 7 9 t85986)
theorem t51581_ok : checkTreeNode 11 72 9 [1,0,0,0,5,3,0,7,2,4] [] [] t51581 = true := by
  dsimp only [t51581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85986_ok]
  decide +kernel
def t51580 : CertTree := (.branch false t85981 [(1,t85982),(2,t85983),(3,t85984),(7,t85985)])
theorem t51580_ok : checkTreeNode 11 72 9 [1,0,0,0,5,3,7,0,2,4] [] [] t51580 = true := by
  dsimp only [t51580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85981_ok,t85982_ok,t85983_ok,t85984_ok,t85985_ok]
  decide +kernel
def t51579 : CertTree := (.branch false t85976 [(1,t85977),(2,t85978),(6,t85979),(7,t85980)])
theorem t51579_ok : checkTreeNode 11 72 9 [1,0,0,7,5,3,0,0,2,4] [] [] t51579 = true := by
  dsimp only [t51579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85976_ok,t85977_ok,t85978_ok,t85979_ok,t85980_ok]
  decide +kernel
def t51578 : CertTree := (.branch false t85971 [(1,t85972),(3,t85973),(6,t85974),(7,t85975)])
theorem t51578_ok : checkTreeNode 11 72 9 [1,0,7,0,5,3,0,0,2,4] [] [] t51578 = true := by
  dsimp only [t51578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85971_ok,t85972_ok,t85973_ok,t85974_ok,t85975_ok]
  decide +kernel
def t51577 : CertTree := (.dual 8 [(1,p 0x3c62905922082),(1,p 0x629438a1082)] [])
theorem t51577_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,8,7,2,4] [] [] t51577 = true := by
  decide +kernel
def t51576 : CertTree := (.conflictDup 3 5 7 10)
theorem t51576_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,0,7,2,4] [] [] t51576 = true := by
  decide +kernel
def t51575 : CertTree := (.conflictDup 2 4 7 10)
theorem t51575_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,0,7,2,4] [] [] t51575 = true := by
  decide +kernel
def t51574 : CertTree := (.conflictDup 0 2 7 9)
theorem t51574_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,0,7,2,4] [] [] t51574 = true := by
  decide +kernel
def t51573 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t51573_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,0,7,2,4] [8] [] t51573 = true := by
  decide +kernel
def t51572 : CertTree := (.conflictDup 5 7 7 9)
theorem t51572_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,7,8,2,4] [] [] t51572 = true := by
  decide +kernel
def t51571 : CertTree := (.branch false t85967 [(1,t85968),(2,t85969),(7,t85970)])
theorem t51571_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,7,0,2,4] [] [] t51571 = true := by
  dsimp only [t51571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85967_ok,t85968_ok,t85969_ok,t85970_ok]
  decide +kernel
def t51570 : CertTree := (.branch false t85963 [(1,t85964),(4,t85965),(7,t85966)])
theorem t51570_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,7,0,2,4] [] [] t51570 = true := by
  dsimp only [t51570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85963_ok,t85964_ok,t85965_ok,t85966_ok]
  decide +kernel
def t51569 : CertTree := (.advance 0 2 t85962)
theorem t51569_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,7,0,2,4] [] [] t51569 = true := by
  dsimp only [t51569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85962_ok]
  decide +kernel
def t51568 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t51568_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,7,0,2,4] [8] [] t51568 = true := by
  decide +kernel
def t51567 : CertTree := (.conflictDup 4 6 7 9)
theorem t51567_ok : checkTreeNode 11 72 9 [1,0,0,5,7,3,0,8,2,4] [] [] t51567 = true := by
  decide +kernel
def t51566 : CertTree := (.branch false t85958 [(1,t85959),(2,t85960),(7,t85961)])
theorem t51566_ok : checkTreeNode 11 72 9 [1,0,0,5,7,3,8,0,2,4] [] [] t51566 = true := by
  dsimp only [t51566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85958_ok,t85959_ok,t85960_ok,t85961_ok]
  decide +kernel
def t51565 : CertTree := (.branch false t85954 [(1,t85955),(6,t85956),(7,t85957)])
theorem t51565_ok : checkTreeNode 11 72 9 [1,0,8,5,7,3,0,0,2,4] [] [] t51565 = true := by
  dsimp only [t51565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85954_ok,t85955_ok,t85956_ok,t85957_ok]
  decide +kernel
def t51564 : CertTree := (.advance 0 2 t85953)
theorem t51564_ok : checkTreeNode 11 72 9 [1,8,0,5,7,3,0,0,2,4] [] [] t51564 = true := by
  dsimp only [t51564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85953_ok]
  decide +kernel
def t51563 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t51563_ok : checkTreeNode 11 72 9 [1,0,0,5,7,3,0,0,2,4] [8] [] t51563 = true := by
  decide +kernel
def t51562 : CertTree := (.branch false t85949 [(1,t85950),(4,t85951),(6,t85952)])
theorem t51562_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,0,8,2,4] [] [] t51562 = true := by
  dsimp only [t51562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85949_ok,t85950_ok,t85951_ok,t85952_ok]
  decide +kernel
def t51561 : CertTree := (.branch false t85945 [(1,t85946),(4,t85947),(7,t85948)])
theorem t51561_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,8,0,2,4] [] [] t51561 = true := by
  dsimp only [t51561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85945_ok,t85946_ok,t85947_ok,t85948_ok]
  decide +kernel
def t51560 : CertTree := (.branch false t85941 [(1,t85942),(6,t85943),(7,t85944)])
theorem t51560_ok : checkTreeNode 11 72 9 [1,0,7,5,8,3,0,0,2,4] [] [] t51560 = true := by
  dsimp only [t51560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85941_ok,t85942_ok,t85943_ok,t85944_ok]
  decide +kernel
def t51559 : CertTree := (.advance 0 2 t85940)
theorem t51559_ok : checkTreeNode 11 72 9 [1,8,7,5,0,3,0,0,2,4] [] [] t51559 = true := by
  dsimp only [t51559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85940_ok]
  decide +kernel
def t51558 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51558_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,0,0,2,4] [8] [] t51558 = true := by
  decide +kernel
def t51557 : CertTree := (.branch false t85935 [(2,t85936),(4,t85937),(6,t85938),(7,t85939)])
theorem t51557_ok : checkTreeNode 11 72 9 [1,7,0,5,0,3,0,0,2,4] [] [] t51557 = true := by
  dsimp only [t51557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85935_ok,t85936_ok,t85937_ok,t85938_ok,t85939_ok]
  decide +kernel
def t26450 : CertTree := (.advance 4 6 t51581)
theorem t26450_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,7,2,4] [] [] t26450 = true := by
  dsimp only [t26450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51581_ok]
  decide +kernel
def t26449 : CertTree := (.advance 4 6 t51580)
theorem t26449_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,7,0,2,4] [] [] t26449 = true := by
  dsimp only [t26449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51580_ok]
  decide +kernel
def t26448 : CertTree := (.advance 4 6 t51579)
theorem t26448_ok : checkTreeNode 11 72 8 [1,0,0,7,5,3,0,0,2,4] [] [] t26448 = true := by
  dsimp only [t26448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51579_ok]
  decide +kernel
def t26447 : CertTree := (.advance 4 6 t51578)
theorem t26447_ok : checkTreeNode 11 72 8 [1,0,7,0,5,3,0,0,2,4] [] [] t26447 = true := by
  dsimp only [t26447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51578_ok]
  decide +kernel
def t26446 : CertTree := (.conflictDup 0 2 4 6)
theorem t26446_ok : checkTreeNode 11 72 8 [1,7,0,0,5,3,0,0,2,4] [] [] t26446 = true := by
  decide +kernel
def t26445 : CertTree := (.dual 10005 [(556,p 0xaaa51cc28e51e69a3082),(555,p 0xa9e39cc1ce51a38e1882),(556,p 0x54f1ce61638e1882)] [])
theorem t26445_ok : checkTreeNode 11 72 8 [1,0,0,0,5,3,0,0,2,4] [7] [] t26445 = true := by
  decide +kernel
def t26444 : CertTree := (.branch false t51573 [(1,t51574),(2,t51575),(4,t51576),(6,t51577)])
theorem t26444_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,7,2,4] [] [] t26444 = true := by
  dsimp only [t26444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51573_ok,t51574_ok,t51575_ok,t51576_ok,t51577_ok]
  decide +kernel
def t26443 : CertTree := (.branch false t51568 [(1,t51569),(2,t51570),(4,t51571),(7,t51572)])
theorem t26443_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,7,0,2,4] [] [] t26443 = true := by
  dsimp only [t26443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51568_ok,t51569_ok,t51570_ok,t51571_ok,t51572_ok]
  decide +kernel
def t26442 : CertTree := (.branch false t51563 [(1,t51564),(2,t51565),(6,t51566),(7,t51567)])
theorem t26442_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,0,0,2,4] [] [] t26442 = true := by
  dsimp only [t26442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51563_ok,t51564_ok,t51565_ok,t51566_ok,t51567_ok]
  decide +kernel
def t26441 : CertTree := (.branch false t51558 [(1,t51559),(4,t51560),(6,t51561),(7,t51562)])
theorem t26441_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,0,0,2,4] [] [] t26441 = true := by
  dsimp only [t26441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51558_ok,t51559_ok,t51560_ok,t51561_ok,t51562_ok]
  decide +kernel
def t26440 : CertTree := (.advance 0 2 t51557)
theorem t26440_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,0,0,2,4] [] [] t26440 = true := by
  dsimp only [t26440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51557_ok]
  decide +kernel
def t26439 : CertTree := (.dual 20 [(2,p 0xaaa49cc3c72906922082),(1,p 0xa9e39cc34629048e1882)] [])
theorem t26439_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,0,2,4] [7] [] t26439 = true := by
  decide +kernel
def t10890 : CertTree := (.branch false t26445 [(1,t26446),(2,t26447),(3,t26448),(6,t26449),(7,t26450)])
theorem t10890_ok : checkTreeNode 11 72 7 [1,0,0,0,5,3,0,0,2,4] [] [] t10890 = true := by
  dsimp only [t10890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26445_ok,t26446_ok,t26447_ok,t26448_ok,t26449_ok,t26450_ok]
  decide +kernel
def t10889 : CertTree := (.branch false t26439 [(1,t26440),(2,t26441),(4,t26442),(6,t26443),(7,t26444)])
theorem t10889_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,0,2,4] [] [] t10889 = true := by
  dsimp only [t10889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26439_ok,t26440_ok,t26441_ok,t26442_ok,t26443_ok,t26444_ok]
  decide +kernel
def t3480 : CertTree := (.advance 8 10 t10890)
theorem t3480_ok : checkTreeNode 11 72 6 [1,0,0,0,5,3,0,0,2,4] [] [] t3480 = true := by
  dsimp only [t3480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10890_ok]
  decide +kernel
def t3479 : CertTree := (.advance 8 10 t10889)
theorem t3479_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,0,0,2,4] [] [] t3479 = true := by
  dsimp only [t3479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10889_ok]
  decide +kernel
end Pure11L72
