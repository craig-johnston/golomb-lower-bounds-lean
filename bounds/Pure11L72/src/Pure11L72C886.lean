import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230517 : CertTree := (.conflictDup 4 7 7 10)
theorem t230517_ok : checkTreeNode 11 72 19 [8,1,11,4,10,7,6,18,3,2] [] [] t230517 = true := by
  decide +kernel
def t230516 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230516_ok : checkTreeNode 11 72 19 [8,1,11,4,10,7,6,0,3,2] [18] [] t230516 = true := by
  decide +kernel
def t230207 : CertTree := (.branch false t230516 [(7,t230517)])
theorem t230207_ok : checkTreeNode 11 72 18 [8,1,11,4,10,7,6,0,3,2] [] [] t230207 = true := by
  dsimp only [t230207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230516_ok,t230517_ok]
  decide +kernel
def t230206 : CertTree := (.conflictDup 3 6 7 10)
theorem t230206_ok : checkTreeNode 11 72 18 [8,1,10,4,12,6,7,17,3,2] [] [] t230206 = true := by
  decide +kernel
def t230205 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230205_ok : checkTreeNode 11 72 18 [8,1,10,4,12,6,7,0,3,2] [17] [] t230205 = true := by
  decide +kernel
def t229561 : CertTree := (.advance 4 6 t230207)
theorem t229561_ok : checkTreeNode 11 72 17 [8,1,11,4,10,7,6,0,3,2] [] [] t229561 = true := by
  dsimp only [t229561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230207_ok]
  decide +kernel
def t229560 : CertTree := (.branch false t230205 [(7,t230206)])
theorem t229560_ok : checkTreeNode 11 72 17 [8,1,10,4,12,6,7,0,3,2] [] [] t229560 = true := by
  dsimp only [t229560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230205_ok,t230206_ok]
  decide +kernel
def t227903 : CertTree := (.advance 1 4 t229561)
theorem t227903_ok : checkTreeNode 11 72 16 [8,1,11,4,10,7,6,0,3,2] [] [] t227903 = true := by
  dsimp only [t227903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229561_ok]
  decide +kernel
def t227902 : CertTree := (.advance 3 5 t229560)
theorem t227902_ok : checkTreeNode 11 72 16 [8,1,10,4,12,6,7,0,3,2] [] [] t227902 = true := by
  dsimp only [t227902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229560_ok]
  decide +kernel
def t227901 : CertTree := (.conflictDup 1 3 7 10)
theorem t227901_ok : checkTreeNode 11 72 16 [8,1,15,4,6,7,12,11,3,2] [] [] t227901 = true := by
  decide +kernel
def t227900 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227900_ok : checkTreeNode 11 72 16 [8,1,0,4,6,7,12,11,3,2] [15] [] t227900 = true := by
  decide +kernel
def t227899 : CertTree := (.conflictDup 0 4 6 10)
theorem t227899_ok : checkTreeNode 11 72 16 [7,1,15,4,6,11,13,9,3,2] [] [] t227899 = true := by
  decide +kernel
def t227898 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227898_ok : checkTreeNode 11 72 16 [7,1,0,4,6,11,13,9,3,2] [15] [] t227898 = true := by
  decide +kernel
def t224726 : CertTree := (.advance 2 4 t227903)
theorem t224726_ok : checkTreeNode 11 72 15 [8,1,11,4,10,7,6,0,3,2] [] [] t224726 = true := by
  dsimp only [t224726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227903_ok]
  decide +kernel
def t224725 : CertTree := (.conflictDup 0 3 6 9)
theorem t224725_ok : checkTreeNode 11 72 15 [8,1,14,4,11,6,13,7,3,2] [] [] t224725 = true := by
  decide +kernel
def t224724 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224724_ok : checkTreeNode 11 72 15 [8,1,0,4,11,6,13,7,3,2] [14] [] t224724 = true := by
  decide +kernel
def t224723 : CertTree := (.advance 1 4 t227902)
theorem t224723_ok : checkTreeNode 11 72 15 [8,1,10,4,12,6,7,0,3,2] [] [] t224723 = true := by
  dsimp only [t224723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227902_ok]
  decide +kernel
def t224722 : CertTree := (.branch false t227900 [(2,t227901)])
theorem t224722_ok : checkTreeNode 11 72 15 [8,1,0,4,6,7,12,11,3,2] [] [] t224722 = true := by
  dsimp only [t224722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227900_ok,t227901_ok]
  decide +kernel
def t224721 : CertTree := (.branch false t227898 [(2,t227899)])
theorem t224721_ok : checkTreeNode 11 72 15 [7,1,0,4,6,11,13,9,3,2] [] [] t224721 = true := by
  dsimp only [t224721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227898_ok,t227899_ok]
  decide +kernel
def t217515 : CertTree := (.advance 3 5 t224726)
theorem t217515_ok : checkTreeNode 11 72 14 [8,1,11,4,10,7,6,0,3,2] [] [] t217515 = true := by
  dsimp only [t217515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224726_ok]
  decide +kernel
def t217514 : CertTree := (.conflictDup 3 6 6 10)
theorem t217514_ok : checkTreeNode 11 72 14 [8,1,0,4,13,6,11,7,3,2] [] [] t217514 = true := by
  decide +kernel
def t217513 : CertTree := (.conflictDup 1 4 6 8)
theorem t217513_ok : checkTreeNode 11 72 14 [8,1,13,4,0,6,11,7,3,2] [] [] t217513 = true := by
  decide +kernel
def t217512 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t217512_ok : checkTreeNode 11 72 14 [8,1,0,4,0,6,11,7,3,2] [13] [] t217512 = true := by
  decide +kernel
def t217511 : CertTree := (.branch false t224724 [(2,t224725)])
theorem t217511_ok : checkTreeNode 11 72 14 [8,1,0,4,11,6,13,7,3,2] [] [] t217511 = true := by
  dsimp only [t217511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224724_ok,t224725_ok]
  decide +kernel
def t217510 : CertTree := (.conflictDup 2 4 4 6)
theorem t217510_ok : checkTreeNode 11 72 14 [8,1,13,4,11,6,0,7,3,2] [] [] t217510 = true := by
  decide +kernel
def t217509 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t217509_ok : checkTreeNode 11 72 14 [8,1,0,4,11,6,0,7,3,2] [13] [] t217509 = true := by
  decide +kernel
def t217508 : CertTree := (.advance 2 4 t224723)
theorem t217508_ok : checkTreeNode 11 72 14 [8,1,10,4,12,6,7,0,3,2] [] [] t217508 = true := by
  dsimp only [t217508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224723_ok]
  decide +kernel
def t217507 : CertTree := (.conflictDup 1 3 7 10)
theorem t217507_ok : checkTreeNode 11 72 14 [7,1,13,4,11,6,10,9,3,2] [] [] t217507 = true := by
  decide +kernel
def t217506 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217506_ok : checkTreeNode 11 72 14 [7,1,0,4,11,6,10,9,3,2] [13] [] t217506 = true := by
  decide +kernel
def t217505 : CertTree := (.advance 7 9 t224722)
theorem t217505_ok : checkTreeNode 11 72 14 [8,1,0,4,6,7,12,11,3,2] [] [] t217505 = true := by
  dsimp only [t217505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224722_ok]
  decide +kernel
def t217504 : CertTree := (.conflictDup 3 6 6 9)
theorem t217504_ok : checkTreeNode 11 72 14 [7,1,0,4,6,13,11,9,3,2] [] [] t217504 = true := by
  decide +kernel
def t217503 : CertTree := (.conflictDup 1 3 7 10)
theorem t217503_ok : checkTreeNode 11 72 14 [7,1,13,4,6,0,11,9,3,2] [] [] t217503 = true := by
  decide +kernel
def t217502 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t217502_ok : checkTreeNode 11 72 14 [7,1,0,4,6,0,11,9,3,2] [13] [] t217502 = true := by
  decide +kernel
def t217501 : CertTree := (.advance 7 10 t224721)
theorem t217501_ok : checkTreeNode 11 72 14 [7,1,0,4,6,11,13,9,3,2] [] [] t217501 = true := by
  dsimp only [t217501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224721_ok]
  decide +kernel
def t217500 : CertTree := (.conflictDup 1 3 7 10)
theorem t217500_ok : checkTreeNode 11 72 14 [7,1,13,4,6,11,0,9,3,2] [] [] t217500 = true := by
  decide +kernel
def t217499 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t217499_ok : checkTreeNode 11 72 14 [7,1,0,4,6,11,0,9,3,2] [13] [] t217499 = true := by
  decide +kernel
def t217498 : CertTree := (.conflictDup 1 3 7 9)
theorem t217498_ok : checkTreeNode 11 72 14 [7,1,13,4,6,12,9,11,3,2] [] [] t217498 = true := by
  decide +kernel
def t217497 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217497_ok : checkTreeNode 11 72 14 [7,1,0,4,6,12,9,11,3,2] [13] [] t217497 = true := by
  decide +kernel
def t217496 : CertTree := (.conflictDup 1 3 7 9)
theorem t217496_ok : checkTreeNode 11 72 14 [7,1,13,4,6,9,12,11,3,2] [] [] t217496 = true := by
  decide +kernel
def t217495 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217495_ok : checkTreeNode 11 72 14 [7,1,0,4,6,9,12,11,3,2] [13] [] t217495 = true := by
  decide +kernel
def t202884 : CertTree := (.advance 5 7 t217515)
theorem t202884_ok : checkTreeNode 11 72 13 [8,1,11,4,10,7,6,0,3,2] [] [] t202884 = true := by
  dsimp only [t202884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217515_ok]
  decide +kernel
def t202883 : CertTree := (.conflictDup 1 4 7 9)
theorem t202883_ok : checkTreeNode 11 72 13 [8,1,10,4,0,7,6,12,3,2] [] [] t202883 = true := by
  decide +kernel
def t202882 : CertTree := (.conflictDup 0 3 4 6)
theorem t202882_ok : checkTreeNode 11 72 13 [8,1,10,4,12,7,6,0,3,2] [] [] t202882 = true := by
  decide +kernel
def t202881 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202881_ok : checkTreeNode 11 72 13 [8,1,10,4,0,7,6,0,3,2] [12] [] t202881 = true := by
  decide +kernel
def t202880 : CertTree := (.conflictDup 4 6 7 9)
theorem t202880_ok : checkTreeNode 11 72 13 [9,1,0,4,7,8,6,12,3,2] [] [] t202880 = true := by
  decide +kernel
def t202879 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t202879_ok : checkTreeNode 11 72 13 [9,1,12,4,7,8,6,0,3,2] [] [] t202879 = true := by
  decide +kernel
def t202878 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202878_ok : checkTreeNode 11 72 13 [9,1,0,4,7,8,6,0,3,2] [12] [] t202878 = true := by
  decide +kernel
def t202877 : CertTree := (.conflictDup 4 6 6 9)
theorem t202877_ok : checkTreeNode 11 72 13 [8,1,0,4,7,12,6,10,3,2] [] [] t202877 = true := by
  decide +kernel
def t202876 : CertTree := (.conflictDup 1 3 7 9)
theorem t202876_ok : checkTreeNode 11 72 13 [8,1,12,4,7,0,6,10,3,2] [] [] t202876 = true := by
  decide +kernel
def t202875 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202875_ok : checkTreeNode 11 72 13 [8,1,0,4,7,0,6,10,3,2] [12] [] t202875 = true := by
  decide +kernel
def t202874 : CertTree := (.conflictDup 4 6 7 10)
theorem t202874_ok : checkTreeNode 11 72 13 [8,1,0,4,7,10,6,12,3,2] [] [] t202874 = true := by
  decide +kernel
def t202873 : CertTree := (.conflictDup 2 4 5 7)
theorem t202873_ok : checkTreeNode 11 72 13 [8,1,12,4,7,10,6,0,3,2] [] [] t202873 = true := by
  decide +kernel
def t202872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202872_ok : checkTreeNode 11 72 13 [8,1,0,4,7,10,6,0,3,2] [12] [] t202872 = true := by
  decide +kernel
def t202871 : CertTree := (.branch false t217512 [(2,t217513),(4,t217514)])
theorem t202871_ok : checkTreeNode 11 72 13 [8,1,0,4,0,6,11,7,3,2] [] [] t202871 = true := by
  dsimp only [t202871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217512_ok,t217513_ok,t217514_ok]
  decide +kernel
def t202870 : CertTree := (.branch false t217509 [(2,t217510),(6,t217511)])
theorem t202870_ok : checkTreeNode 11 72 13 [8,1,0,4,11,6,0,7,3,2] [] [] t202870 = true := by
  dsimp only [t202870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217509_ok,t217510_ok,t217511_ok]
  decide +kernel
def t202869 : CertTree := (.conflictDup 1 4 7 9)
theorem t202869_ok : checkTreeNode 11 72 13 [8,1,10,4,0,6,7,12,3,2] [] [] t202869 = true := by
  decide +kernel
def t202868 : CertTree := (.advance 5 7 t217508)
theorem t202868_ok : checkTreeNode 11 72 13 [8,1,10,4,12,6,7,0,3,2] [] [] t202868 = true := by
  dsimp only [t202868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217508_ok]
  decide +kernel
def t202867 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t202867_ok : checkTreeNode 11 72 13 [8,1,10,4,0,6,7,0,3,2] [12] [] t202867 = true := by
  decide +kernel
def t202866 : CertTree := (.conflictDup 3 6 7 10)
theorem t202866_ok : checkTreeNode 11 72 13 [9,1,0,4,7,6,8,12,3,2] [] [] t202866 = true := by
  decide +kernel
def t202865 : CertTree := (.conflictDup 1 3 4 6)
theorem t202865_ok : checkTreeNode 11 72 13 [9,1,12,4,7,6,8,0,3,2] [] [] t202865 = true := by
  decide +kernel
def t202864 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202864_ok : checkTreeNode 11 72 13 [9,1,0,4,7,6,8,0,3,2] [12] [] t202864 = true := by
  decide +kernel
def t202863 : CertTree := (.conflictDup 3 6 7 10)
theorem t202863_ok : checkTreeNode 11 72 13 [8,1,0,4,7,6,10,12,3,2] [] [] t202863 = true := by
  decide +kernel
def t202862 : CertTree := (.conflictDup 2 4 5 7)
theorem t202862_ok : checkTreeNode 11 72 13 [8,1,12,4,7,6,10,0,3,2] [] [] t202862 = true := by
  decide +kernel
def t202861 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202861_ok : checkTreeNode 11 72 13 [8,1,0,4,7,6,10,0,3,2] [12] [] t202861 = true := by
  decide +kernel
def t202860 : CertTree := (.branch false t217506 [(2,t217507)])
theorem t202860_ok : checkTreeNode 11 72 13 [7,1,0,4,11,6,10,9,3,2] [] [] t202860 = true := by
  dsimp only [t202860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217506_ok,t217507_ok]
  decide +kernel
def t202859 : CertTree := (.conflictDup 4 6 6 8)
theorem t202859_ok : checkTreeNode 11 72 13 [8,1,0,4,6,12,7,11,3,2] [] [] t202859 = true := by
  decide +kernel
def t202858 : CertTree := (.conflictDup 2 4 7 10)
theorem t202858_ok : checkTreeNode 11 72 13 [8,1,12,4,6,0,7,11,3,2] [] [] t202858 = true := by
  decide +kernel
def t202857 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202857_ok : checkTreeNode 11 72 13 [8,1,0,4,6,0,7,11,3,2] [12] [] t202857 = true := by
  decide +kernel
def t202856 : CertTree := (.conflictDup 4 6 7 10)
theorem t202856_ok : checkTreeNode 11 72 13 [8,1,0,4,6,11,7,12,3,2] [] [] t202856 = true := by
  decide +kernel
def t202855 : CertTree := (.conflictDup 1 4 4 6)
theorem t202855_ok : checkTreeNode 11 72 13 [8,1,12,4,6,11,7,0,3,2] [] [] t202855 = true := by
  decide +kernel
def t202854 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202854_ok : checkTreeNode 11 72 13 [8,1,0,4,6,11,7,0,3,2] [12] [] t202854 = true := by
  decide +kernel
def t202853 : CertTree := (.advance 4 6 t217505)
theorem t202853_ok : checkTreeNode 11 72 13 [8,1,0,4,6,7,12,11,3,2] [] [] t202853 = true := by
  dsimp only [t202853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217505_ok]
  decide +kernel
def t202852 : CertTree := (.conflictDup 2 4 7 10)
theorem t202852_ok : checkTreeNode 11 72 13 [8,1,12,4,6,7,0,11,3,2] [] [] t202852 = true := by
  decide +kernel
def t202851 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t202851_ok : checkTreeNode 11 72 13 [8,1,0,4,6,7,0,11,3,2] [12] [] t202851 = true := by
  decide +kernel
def t202850 : CertTree := (.conflictDup 3 6 7 10)
theorem t202850_ok : checkTreeNode 11 72 13 [8,1,0,4,6,7,11,12,3,2] [] [] t202850 = true := by
  decide +kernel
def t202849 : CertTree := (.conflictDup 1 3 4 6)
theorem t202849_ok : checkTreeNode 11 72 13 [8,1,12,4,6,7,11,0,3,2] [] [] t202849 = true := by
  decide +kernel
def t202848 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202848_ok : checkTreeNode 11 72 13 [8,1,0,4,6,7,11,0,3,2] [12] [] t202848 = true := by
  decide +kernel
def t202847 : CertTree := (.branch false t217502 [(2,t217503),(5,t217504)])
theorem t202847_ok : checkTreeNode 11 72 13 [7,1,0,4,6,0,11,9,3,2] [] [] t202847 = true := by
  dsimp only [t202847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217502_ok,t217503_ok,t217504_ok]
  decide +kernel
def t202846 : CertTree := (.branch false t217499 [(2,t217500),(6,t217501)])
theorem t202846_ok : checkTreeNode 11 72 13 [7,1,0,4,6,11,0,9,3,2] [] [] t202846 = true := by
  dsimp only [t202846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217499_ok,t217500_ok,t217501_ok]
  decide +kernel
def t202845 : CertTree := (.branch false t217497 [(2,t217498)])
theorem t202845_ok : checkTreeNode 11 72 13 [7,1,0,4,6,12,9,11,3,2] [] [] t202845 = true := by
  dsimp only [t202845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217497_ok,t217498_ok]
  decide +kernel
def t202844 : CertTree := (.conflictDup 2 4 7 10)
theorem t202844_ok : checkTreeNode 11 72 13 [7,1,12,4,6,0,9,11,3,2] [] [] t202844 = true := by
  decide +kernel
def t202843 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202843_ok : checkTreeNode 11 72 13 [7,1,0,4,6,0,9,11,3,2] [12] [] t202843 = true := by
  decide +kernel
def t202842 : CertTree := (.conflictDup 4 6 7 10)
theorem t202842_ok : checkTreeNode 11 72 13 [7,1,0,4,6,11,9,12,3,2] [] [] t202842 = true := by
  decide +kernel
def t202841 : CertTree := (.conflictDup 0 3 5 7)
theorem t202841_ok : checkTreeNode 11 72 13 [7,1,12,4,6,11,9,0,3,2] [] [] t202841 = true := by
  decide +kernel
def t202840 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202840_ok : checkTreeNode 11 72 13 [7,1,0,4,6,11,9,0,3,2] [12] [] t202840 = true := by
  decide +kernel
def t202839 : CertTree := (.branch false t217495 [(2,t217496)])
theorem t202839_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,12,11,3,2] [] [] t202839 = true := by
  dsimp only [t202839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217495_ok,t217496_ok]
  decide +kernel
def t202838 : CertTree := (.conflictDup 2 4 7 10)
theorem t202838_ok : checkTreeNode 11 72 13 [7,1,12,4,6,9,0,11,3,2] [] [] t202838 = true := by
  decide +kernel
def t202837 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t202837_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,0,11,3,2] [12] [] t202837 = true := by
  decide +kernel
def t202836 : CertTree := (.conflictDup 4 6 7 9)
theorem t202836_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,11,12,3,2] [] [] t202836 = true := by
  decide +kernel
def t202835 : CertTree := (.conflictDup 0 3 5 7)
theorem t202835_ok : checkTreeNode 11 72 13 [7,1,12,4,6,9,11,0,3,2] [] [] t202835 = true := by
  decide +kernel
def t202834 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202834_ok : checkTreeNode 11 72 13 [7,1,0,4,6,9,11,0,3,2] [12] [] t202834 = true := by
  decide +kernel
def t176681 : CertTree := (.dual 9 [(1,p 0x24418818c2),(2,p 0xe18c4)] [])
theorem t176681_ok : checkTreeNode 11 72 12 [9,1,0,4,8,7,6,11,3,2] [] [] t176681 = true := by
  decide +kernel
def t176680 : CertTree := (.conflictDup 0 3 4 7)
theorem t176680_ok : checkTreeNode 11 72 12 [9,1,11,4,8,7,6,0,3,2] [] [] t176680 = true := by
  decide +kernel
def t176679 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176679_ok : checkTreeNode 11 72 12 [9,1,0,4,8,7,6,0,3,2] [11] [] t176679 = true := by
  decide +kernel
def t176678 : CertTree := (.conflictDup 3 5 7 9)
theorem t176678_ok : checkTreeNode 11 72 12 [8,1,0,4,10,7,6,11,3,2] [] [] t176678 = true := by
  decide +kernel
def t176677 : CertTree := (.advance 1 3 t202884)
theorem t176677_ok : checkTreeNode 11 72 12 [8,1,11,4,10,7,6,0,3,2] [] [] t176677 = true := by
  dsimp only [t176677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202884_ok]
  decide +kernel
def t176676 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176676_ok : checkTreeNode 11 72 12 [8,1,0,4,10,7,6,0,3,2] [11] [] t176676 = true := by
  decide +kernel
def t176675 : CertTree := (.branch false t202881 [(4,t202882),(7,t202883)])
theorem t176675_ok : checkTreeNode 11 72 12 [8,1,10,4,0,7,6,0,3,2] [] [] t176675 = true := by
  dsimp only [t176675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202881_ok,t202882_ok,t202883_ok]
  decide +kernel
def t176674 : CertTree := (.branch false t202878 [(2,t202879),(7,t202880)])
theorem t176674_ok : checkTreeNode 11 72 12 [9,1,0,4,7,8,6,0,3,2] [] [] t176674 = true := by
  dsimp only [t176674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202878_ok,t202879_ok,t202880_ok]
  decide +kernel
def t176673 : CertTree := (.branch false t202875 [(2,t202876),(5,t202877)])
theorem t176673_ok : checkTreeNode 11 72 12 [8,1,0,4,7,0,6,10,3,2] [] [] t176673 = true := by
  dsimp only [t176673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202875_ok,t202876_ok,t202877_ok]
  decide +kernel
def t176672 : CertTree := (.branch false t202872 [(2,t202873),(7,t202874)])
theorem t176672_ok : checkTreeNode 11 72 12 [8,1,0,4,7,10,6,0,3,2] [] [] t176672 = true := by
  dsimp only [t176672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202872_ok,t202873_ok,t202874_ok]
  decide +kernel
def t176671 : CertTree := (.conflictDup 3 5 6 8)
theorem t176671_ok : checkTreeNode 11 72 12 [7,1,0,4,11,10,6,9,3,2] [] [] t176671 = true := by
  decide +kernel
def t176670 : CertTree := (.conflictDup 1 3 7 9)
theorem t176670_ok : checkTreeNode 11 72 12 [7,1,11,4,0,10,6,9,3,2] [] [] t176670 = true := by
  decide +kernel
def t176669 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176669_ok : checkTreeNode 11 72 12 [7,1,0,4,0,10,6,9,3,2] [11] [] t176669 = true := by
  decide +kernel
def t176668 : CertTree := (.conflictDup 3 5 7 9)
theorem t176668_ok : checkTreeNode 11 72 12 [7,1,0,4,10,9,6,11,3,2] [] [] t176668 = true := by
  decide +kernel
def t176667 : CertTree := (.conflictDup 2 4 5 7)
theorem t176667_ok : checkTreeNode 11 72 12 [7,1,11,4,10,9,6,0,3,2] [] [] t176667 = true := by
  decide +kernel
def t176666 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176666_ok : checkTreeNode 11 72 12 [7,1,0,4,10,9,6,0,3,2] [11] [] t176666 = true := by
  decide +kernel
def t176665 : CertTree := (.conflictDup 5 7 7 10)
theorem t176665_ok : checkTreeNode 11 72 12 [7,1,0,4,9,10,6,11,3,2] [] [] t176665 = true := by
  decide +kernel
def t176664 : CertTree := (.conflictDup 1 4 5 7)
theorem t176664_ok : checkTreeNode 11 72 12 [7,1,11,4,9,10,6,0,3,2] [] [] t176664 = true := by
  decide +kernel
def t176663 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176663_ok : checkTreeNode 11 72 12 [7,1,0,4,9,10,6,0,3,2] [11] [] t176663 = true := by
  decide +kernel
def t176662 : CertTree := (.conflictDup 1 4 7 9)
theorem t176662_ok : checkTreeNode 11 72 12 [7,1,9,4,0,0,6,11,3,2] [] [] t176662 = true := by
  decide +kernel
def t176661 : CertTree := (.conflictDup 0 3 5 7)
theorem t176661_ok : checkTreeNode 11 72 12 [7,1,9,4,0,11,6,0,3,2] [] [] t176661 = true := by
  decide +kernel
def t176660 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t176660_ok : checkTreeNode 11 72 12 [7,1,9,4,11,0,6,0,3,2] [] [] t176660 = true := by
  decide +kernel
def t176659 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t176659_ok : checkTreeNode 11 72 12 [7,1,9,4,0,0,6,0,3,2] [11] [] t176659 = true := by
  decide +kernel
def t176658 : CertTree := (.advance 7 10 t202871)
theorem t176658_ok : checkTreeNode 11 72 12 [8,1,0,4,0,6,11,7,3,2] [] [] t176658 = true := by
  dsimp only [t176658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202871_ok]
  decide +kernel
def t176657 : CertTree := (.advance 7 10 t202870)
theorem t176657_ok : checkTreeNode 11 72 12 [8,1,0,4,11,6,0,7,3,2] [] [] t176657 = true := by
  dsimp only [t176657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202870_ok]
  decide +kernel
def t176656 : CertTree := (.conflictDup 1 3 7 10)
theorem t176656_ok : checkTreeNode 11 72 12 [8,1,11,4,0,6,0,7,3,2] [] [] t176656 = true := by
  decide +kernel
def t176655 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t176655_ok : checkTreeNode 11 72 12 [8,1,0,4,0,6,0,7,3,2] [11] [] t176655 = true := by
  decide +kernel
def t176654 : CertTree := (.conflictDup 4 6 7 9)
theorem t176654_ok : checkTreeNode 11 72 12 [9,1,0,4,8,6,7,11,3,2] [] [] t176654 = true := by
  decide +kernel
def t176653 : CertTree := (.conflictDup 0 3 4 7)
theorem t176653_ok : checkTreeNode 11 72 12 [9,1,11,4,8,6,7,0,3,2] [] [] t176653 = true := by
  decide +kernel
def t176652 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176652_ok : checkTreeNode 11 72 12 [9,1,0,4,8,6,7,0,3,2] [11] [] t176652 = true := by
  decide +kernel
def t176651 : CertTree := (.conflictDup 4 6 7 10)
theorem t176651_ok : checkTreeNode 11 72 12 [8,1,0,4,10,6,7,11,3,2] [] [] t176651 = true := by
  decide +kernel
def t176650 : CertTree := (.conflictDup 1 4 4 6)
theorem t176650_ok : checkTreeNode 11 72 12 [8,1,11,4,10,6,7,0,3,2] [] [] t176650 = true := by
  decide +kernel
def t176649 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176649_ok : checkTreeNode 11 72 12 [8,1,0,4,10,6,7,0,3,2] [11] [] t176649 = true := by
  decide +kernel
def t176648 : CertTree := (.branch false t202867 [(4,t202868),(7,t202869)])
theorem t176648_ok : checkTreeNode 11 72 12 [8,1,10,4,0,6,7,0,3,2] [] [] t176648 = true := by
  dsimp only [t176648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202867_ok,t202868_ok,t202869_ok]
  decide +kernel
def t176647 : CertTree := (.branch false t202864 [(2,t202865),(7,t202866)])
theorem t176647_ok : checkTreeNode 11 72 12 [9,1,0,4,7,6,8,0,3,2] [] [] t176647 = true := by
  dsimp only [t176647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202864_ok,t202865_ok,t202866_ok]
  decide +kernel
def t176646 : CertTree := (.branch false t202861 [(2,t202862),(7,t202863)])
theorem t176646_ok : checkTreeNode 11 72 12 [8,1,0,4,7,6,10,0,3,2] [] [] t176646 = true := by
  dsimp only [t176646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202861_ok,t202862_ok,t202863_ok]
  decide +kernel
def t176645 : CertTree := (.advance 7 9 t202860)
theorem t176645_ok : checkTreeNode 11 72 12 [7,1,0,4,11,6,10,9,3,2] [] [] t176645 = true := by
  dsimp only [t176645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202860_ok]
  decide +kernel
def t176644 : CertTree := (.conflictDup 1 3 7 9)
theorem t176644_ok : checkTreeNode 11 72 12 [7,1,11,4,0,6,10,9,3,2] [] [] t176644 = true := by
  decide +kernel
def t176643 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t176643_ok : checkTreeNode 11 72 12 [7,1,0,4,0,6,10,9,3,2] [11] [] t176643 = true := by
  decide +kernel
def t176642 : CertTree := (.conflictDup 4 6 7 10)
theorem t176642_ok : checkTreeNode 11 72 12 [7,1,0,4,10,6,9,11,3,2] [] [] t176642 = true := by
  decide +kernel
def t176641 : CertTree := (.conflictDup 2 4 5 7)
theorem t176641_ok : checkTreeNode 11 72 12 [7,1,11,4,10,6,9,0,3,2] [] [] t176641 = true := by
  decide +kernel
def t176640 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176640_ok : checkTreeNode 11 72 12 [7,1,0,4,10,6,9,0,3,2] [11] [] t176640 = true := by
  decide +kernel
def t176639 : CertTree := (.conflictDup 5 7 7 10)
theorem t176639_ok : checkTreeNode 11 72 12 [7,1,0,4,9,6,10,11,3,2] [] [] t176639 = true := by
  decide +kernel
def t176638 : CertTree := (.conflictDup 1 4 5 7)
theorem t176638_ok : checkTreeNode 11 72 12 [7,1,11,4,9,6,10,0,3,2] [] [] t176638 = true := by
  decide +kernel
def t176637 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t176637_ok : checkTreeNode 11 72 12 [7,1,0,4,9,6,10,0,3,2] [11] [] t176637 = true := by
  decide +kernel
def t176636 : CertTree := (.branch false t202857 [(2,t202858),(5,t202859)])
theorem t176636_ok : checkTreeNode 11 72 12 [8,1,0,4,6,0,7,11,3,2] [] [] t176636 = true := by
  dsimp only [t176636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202857_ok,t202858_ok,t202859_ok]
  decide +kernel
def t176635 : CertTree := (.branch false t202854 [(2,t202855),(7,t202856)])
theorem t176635_ok : checkTreeNode 11 72 12 [8,1,0,4,6,11,7,0,3,2] [] [] t176635 = true := by
  dsimp only [t176635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202854_ok,t202855_ok,t202856_ok]
  decide +kernel
def t176634 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t176634_ok : checkTreeNode 11 72 12 [8,1,11,4,6,0,7,0,3,2] [] [] t176634 = true := by
  decide +kernel
def t176633 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t176633_ok : checkTreeNode 11 72 12 [8,1,0,4,6,0,7,0,3,2] [11] [] t176633 = true := by
  decide +kernel
def t176632 : CertTree := (.branch false t202851 [(2,t202852),(6,t202853)])
theorem t176632_ok : checkTreeNode 11 72 12 [8,1,0,4,6,7,0,11,3,2] [] [] t176632 = true := by
  dsimp only [t176632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202851_ok,t202852_ok,t202853_ok]
  decide +kernel
def t176631 : CertTree := (.branch false t202848 [(2,t202849),(7,t202850)])
theorem t176631_ok : checkTreeNode 11 72 12 [8,1,0,4,6,7,11,0,3,2] [] [] t176631 = true := by
  dsimp only [t176631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202848_ok,t202849_ok,t202850_ok]
  decide +kernel
def t176630 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t176630_ok : checkTreeNode 11 72 12 [8,1,11,4,6,7,0,0,3,2] [] [] t176630 = true := by
  decide +kernel
def t176629 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176629_ok : checkTreeNode 11 72 12 [8,1,0,4,6,7,0,0,3,2] [11] [] t176629 = true := by
  decide +kernel
def t176628 : CertTree := (.advance 7 9 t202847)
theorem t176628_ok : checkTreeNode 11 72 12 [7,1,0,4,6,0,11,9,3,2] [] [] t176628 = true := by
  dsimp only [t176628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202847_ok]
  decide +kernel
def t176627 : CertTree := (.advance 7 9 t202846)
theorem t176627_ok : checkTreeNode 11 72 12 [7,1,0,4,6,11,0,9,3,2] [] [] t176627 = true := by
  dsimp only [t176627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202846_ok]
  decide +kernel
def t176626 : CertTree := (.conflictDup 1 3 7 9)
theorem t176626_ok : checkTreeNode 11 72 12 [7,1,11,4,6,0,0,9,3,2] [] [] t176626 = true := by
  decide +kernel
def t176625 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t176625_ok : checkTreeNode 11 72 12 [7,1,0,4,6,0,0,9,3,2] [11] [] t176625 = true := by
  decide +kernel
def t176624 : CertTree := (.branch false t202843 [(2,t202844),(5,t202845)])
theorem t176624_ok : checkTreeNode 11 72 12 [7,1,0,4,6,0,9,11,3,2] [] [] t176624 = true := by
  dsimp only [t176624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202843_ok,t202844_ok,t202845_ok]
  decide +kernel
def t176623 : CertTree := (.branch false t202840 [(2,t202841),(7,t202842)])
theorem t176623_ok : checkTreeNode 11 72 12 [7,1,0,4,6,11,9,0,3,2] [] [] t176623 = true := by
  dsimp only [t176623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202840_ok,t202841_ok,t202842_ok]
  decide +kernel
def t176622 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t176622_ok : checkTreeNode 11 72 12 [7,1,11,4,6,0,9,0,3,2] [] [] t176622 = true := by
  decide +kernel
def t176621 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t176621_ok : checkTreeNode 11 72 12 [7,1,0,4,6,0,9,0,3,2] [11] [] t176621 = true := by
  decide +kernel
def t176620 : CertTree := (.branch false t202837 [(2,t202838),(6,t202839)])
theorem t176620_ok : checkTreeNode 11 72 12 [7,1,0,4,6,9,0,11,3,2] [] [] t176620 = true := by
  dsimp only [t176620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202837_ok,t202838_ok,t202839_ok]
  decide +kernel
def t176619 : CertTree := (.branch false t202834 [(2,t202835),(7,t202836)])
theorem t176619_ok : checkTreeNode 11 72 12 [7,1,0,4,6,9,11,0,3,2] [] [] t176619 = true := by
  dsimp only [t176619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202834_ok,t202835_ok,t202836_ok]
  decide +kernel
def t176618 : CertTree := (.conflictDup 2 4 4 6)
theorem t176618_ok : checkTreeNode 11 72 12 [7,1,11,4,6,9,0,0,3,2] [] [] t176618 = true := by
  decide +kernel
def t176617 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t176617_ok : checkTreeNode 11 72 12 [7,1,0,4,6,9,0,0,3,2] [11] [] t176617 = true := by
  decide +kernel
def t142296 : CertTree := (.branch false t176679 [(2,t176680),(7,t176681)])
theorem t142296_ok : checkTreeNode 11 72 11 [9,1,0,4,8,7,6,0,3,2] [] [] t142296 = true := by
  dsimp only [t142296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176679_ok,t176680_ok,t176681_ok]
  decide +kernel
def t142295 : CertTree := (.conflictDup 5 7 7 9)
theorem t142295_ok : checkTreeNode 11 72 11 [8,1,0,4,0,7,6,10,3,2] [] [] t142295 = true := by
  decide +kernel
def t142294 : CertTree := (.branch false t176676 [(2,t176677),(7,t176678)])
theorem t142294_ok : checkTreeNode 11 72 11 [8,1,0,4,10,7,6,0,3,2] [] [] t142294 = true := by
  dsimp only [t142294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176676_ok,t176677_ok,t176678_ok]
  decide +kernel
def t142293 : CertTree := (.advance 1 3 t176675)
theorem t142293_ok : checkTreeNode 11 72 11 [8,1,10,4,0,7,6,0,3,2] [] [] t142293 = true := by
  dsimp only [t142293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176675_ok]
  decide +kernel
def t142292 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142292_ok : checkTreeNode 11 72 11 [8,1,0,4,0,7,6,0,3,2] [10] [] t142292 = true := by
  decide +kernel
def t142291 : CertTree := (.advance 3 5 t176674)
theorem t142291_ok : checkTreeNode 11 72 11 [9,1,0,4,7,8,6,0,3,2] [] [] t142291 = true := by
  dsimp only [t142291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176674_ok]
  decide +kernel
def t142290 : CertTree := (.advance 3 5 t176673)
theorem t142290_ok : checkTreeNode 11 72 11 [8,1,0,4,7,0,6,10,3,2] [] [] t142290 = true := by
  dsimp only [t142290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176673_ok]
  decide +kernel
def t142289 : CertTree := (.advance 3 5 t176672)
theorem t142289_ok : checkTreeNode 11 72 11 [8,1,0,4,7,10,6,0,3,2] [] [] t142289 = true := by
  dsimp only [t142289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176672_ok]
  decide +kernel
def t142288 : CertTree := (.conflictDup 1 3 3 5)
theorem t142288_ok : checkTreeNode 11 72 11 [8,1,10,4,7,0,6,0,3,2] [] [] t142288 = true := by
  decide +kernel
def t142287 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142287_ok : checkTreeNode 11 72 11 [8,1,0,4,7,0,6,0,3,2] [10] [] t142287 = true := by
  decide +kernel
def t142286 : CertTree := (.branch false t176669 [(2,t176670),(4,t176671)])
theorem t142286_ok : checkTreeNode 11 72 11 [7,1,0,4,0,10,6,9,3,2] [] [] t142286 = true := by
  dsimp only [t142286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176669_ok,t176670_ok,t176671_ok]
  decide +kernel
def t142285 : CertTree := (.conflictDup 3 5 7 10)
theorem t142285_ok : checkTreeNode 11 72 11 [7,1,0,4,10,0,6,9,3,2] [] [] t142285 = true := by
  decide +kernel
def t142284 : CertTree := (.conflictDup 2 4 7 10)
theorem t142284_ok : checkTreeNode 11 72 11 [7,1,10,4,0,0,6,9,3,2] [] [] t142284 = true := by
  decide +kernel
def t142283 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142283_ok : checkTreeNode 11 72 11 [7,1,0,4,0,0,6,9,3,2] [10] [] t142283 = true := by
  decide +kernel
def t142282 : CertTree := (.conflictDup 5 7 7 10)
theorem t142282_ok : checkTreeNode 11 72 11 [7,1,0,4,0,9,6,10,3,2] [] [] t142282 = true := by
  decide +kernel
def t142281 : CertTree := (.branch false t176666 [(2,t176667),(7,t176668)])
theorem t142281_ok : checkTreeNode 11 72 11 [7,1,0,4,10,9,6,0,3,2] [] [] t142281 = true := by
  dsimp only [t142281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176666_ok,t176667_ok,t176668_ok]
  decide +kernel
def t142280 : CertTree := (.conflictDup 1 4 5 7)
theorem t142280_ok : checkTreeNode 11 72 11 [7,1,10,4,0,9,6,0,3,2] [] [] t142280 = true := by
  decide +kernel
def t142279 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142279_ok : checkTreeNode 11 72 11 [7,1,0,4,0,9,6,0,3,2] [10] [] t142279 = true := by
  decide +kernel
def t142278 : CertTree := (.conflictDup 3 5 7 9)
theorem t142278_ok : checkTreeNode 11 72 11 [7,1,0,4,9,0,6,10,3,2] [] [] t142278 = true := by
  decide +kernel
def t142277 : CertTree := (.branch false t176663 [(2,t176664),(7,t176665)])
theorem t142277_ok : checkTreeNode 11 72 11 [7,1,0,4,9,10,6,0,3,2] [] [] t142277 = true := by
  dsimp only [t142277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176663_ok,t176664_ok,t176665_ok]
  decide +kernel
def t142276 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142276_ok : checkTreeNode 11 72 11 [7,1,10,4,9,0,6,0,3,2] [] [] t142276 = true := by
  decide +kernel
def t142275 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t142275_ok : checkTreeNode 11 72 11 [7,1,0,4,9,0,6,0,3,2] [10] [] t142275 = true := by
  decide +kernel
def t142274 : CertTree := (.branch false t176659 [(4,t176660),(5,t176661),(7,t176662)])
theorem t142274_ok : checkTreeNode 11 72 11 [7,1,9,4,0,0,6,0,3,2] [] [] t142274 = true := by
  dsimp only [t142274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176659_ok,t176660_ok,t176661_ok,t176662_ok]
  decide +kernel
def t142273 : CertTree := (.branch false t176655 [(2,t176656),(4,t176657),(6,t176658)])
theorem t142273_ok : checkTreeNode 11 72 11 [8,1,0,4,0,6,0,7,3,2] [] [] t142273 = true := by
  dsimp only [t142273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176655_ok,t176656_ok,t176657_ok,t176658_ok]
  decide +kernel
def t142272 : CertTree := (.branch false t176652 [(2,t176653),(7,t176654)])
theorem t142272_ok : checkTreeNode 11 72 11 [9,1,0,4,8,6,7,0,3,2] [] [] t142272 = true := by
  dsimp only [t142272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176652_ok,t176653_ok,t176654_ok]
  decide +kernel
def t142271 : CertTree := (.conflictDup 5 7 7 9)
theorem t142271_ok : checkTreeNode 11 72 11 [8,1,0,4,0,6,7,10,3,2] [] [] t142271 = true := by
  decide +kernel
def t142270 : CertTree := (.branch false t176649 [(2,t176650),(7,t176651)])
theorem t142270_ok : checkTreeNode 11 72 11 [8,1,0,4,10,6,7,0,3,2] [] [] t142270 = true := by
  dsimp only [t142270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176649_ok,t176650_ok,t176651_ok]
  decide +kernel
def t142269 : CertTree := (.advance 1 3 t176648)
theorem t142269_ok : checkTreeNode 11 72 11 [8,1,10,4,0,6,7,0,3,2] [] [] t142269 = true := by
  dsimp only [t142269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176648_ok]
  decide +kernel
def t142268 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142268_ok : checkTreeNode 11 72 11 [8,1,0,4,0,6,7,0,3,2] [10] [] t142268 = true := by
  decide +kernel
def t142267 : CertTree := (.advance 3 5 t176647)
theorem t142267_ok : checkTreeNode 11 72 11 [9,1,0,4,7,6,8,0,3,2] [] [] t142267 = true := by
  dsimp only [t142267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176647_ok]
  decide +kernel
def t142266 : CertTree := (.conflictDup 4 6 7 9)
theorem t142266_ok : checkTreeNode 11 72 11 [8,1,0,4,7,6,0,10,3,2] [] [] t142266 = true := by
  decide +kernel
def t142265 : CertTree := (.advance 3 5 t176646)
theorem t142265_ok : checkTreeNode 11 72 11 [8,1,0,4,7,6,10,0,3,2] [] [] t142265 = true := by
  dsimp only [t142265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176646_ok]
  decide +kernel
def t142264 : CertTree := (.conflictDup 1 3 3 5)
theorem t142264_ok : checkTreeNode 11 72 11 [8,1,10,4,7,6,0,0,3,2] [] [] t142264 = true := by
  decide +kernel
def t142263 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142263_ok : checkTreeNode 11 72 11 [8,1,0,4,7,6,0,0,3,2] [10] [] t142263 = true := by
  decide +kernel
def t142262 : CertTree := (.branch false t176643 [(2,t176644),(4,t176645)])
theorem t142262_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,10,9,3,2] [] [] t142262 = true := by
  dsimp only [t142262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176643_ok,t176644_ok,t176645_ok]
  decide +kernel
def t142261 : CertTree := (.conflictDup 3 5 7 10)
theorem t142261_ok : checkTreeNode 11 72 11 [7,1,0,4,10,6,0,9,3,2] [] [] t142261 = true := by
  decide +kernel
def t142260 : CertTree := (.conflictDup 2 4 7 10)
theorem t142260_ok : checkTreeNode 11 72 11 [7,1,10,4,0,6,0,9,3,2] [] [] t142260 = true := by
  decide +kernel
def t142259 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142259_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,0,9,3,2] [10] [] t142259 = true := by
  decide +kernel
def t142258 : CertTree := (.conflictDup 5 7 7 10)
theorem t142258_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,9,10,3,2] [] [] t142258 = true := by
  decide +kernel
def t142257 : CertTree := (.branch false t176640 [(2,t176641),(7,t176642)])
theorem t142257_ok : checkTreeNode 11 72 11 [7,1,0,4,10,6,9,0,3,2] [] [] t142257 = true := by
  dsimp only [t142257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176640_ok,t176641_ok,t176642_ok]
  decide +kernel
def t142256 : CertTree := (.conflictDup 1 4 5 7)
theorem t142256_ok : checkTreeNode 11 72 11 [7,1,10,4,0,6,9,0,3,2] [] [] t142256 = true := by
  decide +kernel
def t142255 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t142255_ok : checkTreeNode 11 72 11 [7,1,0,4,0,6,9,0,3,2] [10] [] t142255 = true := by
  decide +kernel
def t142254 : CertTree := (.conflictDup 4 6 7 10)
theorem t142254_ok : checkTreeNode 11 72 11 [7,1,0,4,9,6,0,10,3,2] [] [] t142254 = true := by
  decide +kernel
def t142253 : CertTree := (.branch false t176637 [(2,t176638),(7,t176639)])
theorem t142253_ok : checkTreeNode 11 72 11 [7,1,0,4,9,6,10,0,3,2] [] [] t142253 = true := by
  dsimp only [t142253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176637_ok,t176638_ok,t176639_ok]
  decide +kernel
def t142252 : CertTree := (.conflictDup 1 4 4 6)
theorem t142252_ok : checkTreeNode 11 72 11 [7,1,10,4,9,6,0,0,3,2] [] [] t142252 = true := by
  decide +kernel
def t142251 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t142251_ok : checkTreeNode 11 72 11 [7,1,0,4,9,6,0,0,3,2] [10] [] t142251 = true := by
  decide +kernel
def t142250 : CertTree := (.branch false t176633 [(2,t176634),(5,t176635),(7,t176636)])
theorem t142250_ok : checkTreeNode 11 72 11 [8,1,0,4,6,0,7,0,3,2] [] [] t142250 = true := by
  dsimp only [t142250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176633_ok,t176634_ok,t176635_ok,t176636_ok]
  decide +kernel
def t142249 : CertTree := (.branch false t176629 [(2,t176630),(6,t176631),(7,t176632)])
theorem t142249_ok : checkTreeNode 11 72 11 [8,1,0,4,6,7,0,0,3,2] [] [] t142249 = true := by
  dsimp only [t142249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176629_ok,t176630_ok,t176631_ok,t176632_ok]
  decide +kernel
def t142248 : CertTree := (.branch false t176625 [(2,t176626),(5,t176627),(6,t176628)])
theorem t142248_ok : checkTreeNode 11 72 11 [7,1,0,4,6,0,0,9,3,2] [] [] t142248 = true := by
  dsimp only [t142248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176625_ok,t176626_ok,t176627_ok,t176628_ok]
  decide +kernel
def t142247 : CertTree := (.branch false t176621 [(2,t176622),(5,t176623),(7,t176624)])
theorem t142247_ok : checkTreeNode 11 72 11 [7,1,0,4,6,0,9,0,3,2] [] [] t142247 = true := by
  dsimp only [t142247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176621_ok,t176622_ok,t176623_ok,t176624_ok]
  decide +kernel
def t142246 : CertTree := (.branch false t176617 [(2,t176618),(6,t176619),(7,t176620)])
theorem t142246_ok : checkTreeNode 11 72 11 [7,1,0,4,6,9,0,0,3,2] [] [] t142246 = true := by
  dsimp only [t142246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176617_ok,t176618_ok,t176619_ok,t176620_ok]
  decide +kernel
def t102866 : CertTree := (.conflictDup 3 5 7 9)
theorem t102866_ok : checkTreeNode 11 72 10 [0,1,0,4,8,7,6,9,3,2] [] [] t102866 = true := by
  decide +kernel
def t102865 : CertTree := (.conflictDup 2 4 5 7)
theorem t102865_ok : checkTreeNode 11 72 10 [0,1,9,4,8,7,6,0,3,2] [] [] t102865 = true := by
  decide +kernel
def t102864 : CertTree := (.advance 0 2 t142296)
theorem t102864_ok : checkTreeNode 11 72 10 [9,1,0,4,8,7,6,0,3,2] [] [] t102864 = true := by
  dsimp only [t102864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142296_ok]
  decide +kernel
def t102863 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102863_ok : checkTreeNode 11 72 10 [0,1,0,4,8,7,6,0,3,2] [9] [] t102863 = true := by
  decide +kernel
def t102862 : CertTree := (.branch false t142292 [(2,t142293),(4,t142294),(7,t142295)])
theorem t102862_ok : checkTreeNode 11 72 10 [8,1,0,4,0,7,6,0,3,2] [] [] t102862 = true := by
  dsimp only [t102862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142292_ok,t142293_ok,t142294_ok,t142295_ok]
  decide +kernel
def t102861 : CertTree := (.conflictDup 5 7 7 10)
theorem t102861_ok : checkTreeNode 11 72 10 [0,1,0,4,7,8,6,9,3,2] [] [] t102861 = true := by
  decide +kernel
def t102860 : CertTree := (.conflictDup 1 4 5 7)
theorem t102860_ok : checkTreeNode 11 72 10 [0,1,9,4,7,8,6,0,3,2] [] [] t102860 = true := by
  decide +kernel
def t102859 : CertTree := (.advance 0 2 t142291)
theorem t102859_ok : checkTreeNode 11 72 10 [9,1,0,4,7,8,6,0,3,2] [] [] t102859 = true := by
  dsimp only [t102859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142291_ok]
  decide +kernel
def t102858 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102858_ok : checkTreeNode 11 72 10 [0,1,0,4,7,8,6,0,3,2] [9] [] t102858 = true := by
  decide +kernel
def t102857 : CertTree := (.branch false t142287 [(2,t142288),(5,t142289),(7,t142290)])
theorem t102857_ok : checkTreeNode 11 72 10 [8,1,0,4,7,0,6,0,3,2] [] [] t102857 = true := by
  dsimp only [t102857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142287_ok,t142288_ok,t142289_ok,t142290_ok]
  decide +kernel
def t102856 : CertTree := (.branch false t142283 [(2,t142284),(4,t142285),(5,t142286)])
theorem t102856_ok : checkTreeNode 11 72 10 [7,1,0,4,0,0,6,9,3,2] [] [] t102856 = true := by
  dsimp only [t102856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142283_ok,t142284_ok,t142285_ok,t142286_ok]
  decide +kernel
def t102855 : CertTree := (.branch false t142279 [(2,t142280),(4,t142281),(7,t142282)])
theorem t102855_ok : checkTreeNode 11 72 10 [7,1,0,4,0,9,6,0,3,2] [] [] t102855 = true := by
  dsimp only [t102855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142279_ok,t142280_ok,t142281_ok,t142282_ok]
  decide +kernel
def t102854 : CertTree := (.branch false t142275 [(2,t142276),(5,t142277),(7,t142278)])
theorem t102854_ok : checkTreeNode 11 72 10 [7,1,0,4,9,0,6,0,3,2] [] [] t102854 = true := by
  dsimp only [t102854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142275_ok,t142276_ok,t142277_ok,t142278_ok]
  decide +kernel
def t102853 : CertTree := (.advance 1 3 t142274)
theorem t102853_ok : checkTreeNode 11 72 10 [7,1,9,4,0,0,6,0,3,2] [] [] t102853 = true := by
  dsimp only [t102853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142274_ok]
  decide +kernel
def t102852 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102852_ok : checkTreeNode 11 72 10 [7,1,0,4,0,0,6,0,3,2] [9] [] t102852 = true := by
  decide +kernel
def t102851 : CertTree := (.advance 7 9 t142273)
theorem t102851_ok : checkTreeNode 11 72 10 [8,1,0,4,0,6,0,7,3,2] [] [] t102851 = true := by
  dsimp only [t102851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142273_ok]
  decide +kernel
def t102850 : CertTree := (.conflictDup 4 6 7 10)
theorem t102850_ok : checkTreeNode 11 72 10 [0,1,0,4,8,6,7,9,3,2] [] [] t102850 = true := by
  decide +kernel
def t102849 : CertTree := (.conflictDup 2 4 5 7)
theorem t102849_ok : checkTreeNode 11 72 10 [0,1,9,4,8,6,7,0,3,2] [] [] t102849 = true := by
  decide +kernel
def t102848 : CertTree := (.advance 0 2 t142272)
theorem t102848_ok : checkTreeNode 11 72 10 [9,1,0,4,8,6,7,0,3,2] [] [] t102848 = true := by
  dsimp only [t102848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142272_ok]
  decide +kernel
def t102847 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102847_ok : checkTreeNode 11 72 10 [0,1,0,4,8,6,7,0,3,2] [9] [] t102847 = true := by
  decide +kernel
def t102846 : CertTree := (.branch false t142268 [(2,t142269),(4,t142270),(7,t142271)])
theorem t102846_ok : checkTreeNode 11 72 10 [8,1,0,4,0,6,7,0,3,2] [] [] t102846 = true := by
  dsimp only [t102846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142268_ok,t142269_ok,t142270_ok,t142271_ok]
  decide +kernel
def t102845 : CertTree := (.conflictDup 5 7 7 10)
theorem t102845_ok : checkTreeNode 11 72 10 [0,1,0,4,7,6,8,9,3,2] [] [] t102845 = true := by
  decide +kernel
def t102844 : CertTree := (.conflictDup 1 4 5 7)
theorem t102844_ok : checkTreeNode 11 72 10 [0,1,9,4,7,6,8,0,3,2] [] [] t102844 = true := by
  decide +kernel
def t102843 : CertTree := (.advance 0 2 t142267)
theorem t102843_ok : checkTreeNode 11 72 10 [9,1,0,4,7,6,8,0,3,2] [] [] t102843 = true := by
  dsimp only [t102843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142267_ok]
  decide +kernel
def t102842 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102842_ok : checkTreeNode 11 72 10 [0,1,0,4,7,6,8,0,3,2] [9] [] t102842 = true := by
  decide +kernel
def t102841 : CertTree := (.branch false t142263 [(2,t142264),(6,t142265),(7,t142266)])
theorem t102841_ok : checkTreeNode 11 72 10 [8,1,0,4,7,6,0,0,3,2] [] [] t102841 = true := by
  dsimp only [t102841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142263_ok,t142264_ok,t142265_ok,t142266_ok]
  decide +kernel
def t102840 : CertTree := (.branch false t142259 [(2,t142260),(4,t142261),(6,t142262)])
theorem t102840_ok : checkTreeNode 11 72 10 [7,1,0,4,0,6,0,9,3,2] [] [] t102840 = true := by
  dsimp only [t102840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142259_ok,t142260_ok,t142261_ok,t142262_ok]
  decide +kernel
def t102839 : CertTree := (.branch false t142255 [(2,t142256),(4,t142257),(7,t142258)])
theorem t102839_ok : checkTreeNode 11 72 10 [7,1,0,4,0,6,9,0,3,2] [] [] t102839 = true := by
  dsimp only [t102839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142255_ok,t142256_ok,t142257_ok,t142258_ok]
  decide +kernel
def t102838 : CertTree := (.branch false t142251 [(2,t142252),(6,t142253),(7,t142254)])
theorem t102838_ok : checkTreeNode 11 72 10 [7,1,0,4,9,6,0,0,3,2] [] [] t102838 = true := by
  dsimp only [t102838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142251_ok,t142252_ok,t142253_ok,t142254_ok]
  decide +kernel
def t102837 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t102837_ok : checkTreeNode 11 72 10 [7,1,9,4,0,6,0,0,3,2] [] [] t102837 = true := by
  decide +kernel
def t102836 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t102836_ok : checkTreeNode 11 72 10 [7,1,0,4,0,6,0,0,3,2] [9] [] t102836 = true := by
  decide +kernel
def t102835 : CertTree := (.conflictDup 4 6 7 10)
theorem t102835_ok : checkTreeNode 11 72 10 [0,1,0,4,6,8,7,9,3,2] [] [] t102835 = true := by
  decide +kernel
def t102834 : CertTree := (.conflictDup 1 4 4 6)
theorem t102834_ok : checkTreeNode 11 72 10 [0,1,9,4,6,8,7,0,3,2] [] [] t102834 = true := by
  decide +kernel
def t102833 : CertTree := (.conflictDup 0 2 3 5)
theorem t102833_ok : checkTreeNode 11 72 10 [9,1,0,4,6,8,7,0,3,2] [] [] t102833 = true := by
  decide +kernel
def t102832 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102832_ok : checkTreeNode 11 72 10 [0,1,0,4,6,8,7,0,3,2] [9] [] t102832 = true := by
  decide +kernel
def t102831 : CertTree := (.advance 3 5 t142250)
theorem t102831_ok : checkTreeNode 11 72 10 [8,1,0,4,6,0,7,0,3,2] [] [] t102831 = true := by
  dsimp only [t102831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142250_ok]
  decide +kernel
def t102830 : CertTree := (.conflictDup 3 6 6 8)
theorem t102830_ok : checkTreeNode 11 72 10 [0,1,0,4,6,7,8,9,3,2] [] [] t102830 = true := by
  decide +kernel
def t102829 : CertTree := (.conflictDup 2 4 4 6)
theorem t102829_ok : checkTreeNode 11 72 10 [0,1,9,4,6,7,8,0,3,2] [] [] t102829 = true := by
  decide +kernel
def t102828 : CertTree := (.conflictDup 0 2 3 5)
theorem t102828_ok : checkTreeNode 11 72 10 [9,1,0,4,6,7,8,0,3,2] [] [] t102828 = true := by
  decide +kernel
def t102827 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t102827_ok : checkTreeNode 11 72 10 [0,1,0,4,6,7,8,0,3,2] [9] [] t102827 = true := by
  decide +kernel
def t102826 : CertTree := (.advance 3 5 t142249)
theorem t102826_ok : checkTreeNode 11 72 10 [8,1,0,4,6,7,0,0,3,2] [] [] t102826 = true := by
  dsimp only [t102826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142249_ok]
  decide +kernel
def t102825 : CertTree := (.advance 3 5 t142248)
theorem t102825_ok : checkTreeNode 11 72 10 [7,1,0,4,6,0,0,9,3,2] [] [] t102825 = true := by
  dsimp only [t102825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142248_ok]
  decide +kernel
def t102824 : CertTree := (.advance 3 5 t142247)
theorem t102824_ok : checkTreeNode 11 72 10 [7,1,0,4,6,0,9,0,3,2] [] [] t102824 = true := by
  dsimp only [t102824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142247_ok]
  decide +kernel
def t102823 : CertTree := (.advance 3 5 t142246)
theorem t102823_ok : checkTreeNode 11 72 10 [7,1,0,4,6,9,0,0,3,2] [] [] t102823 = true := by
  dsimp only [t102823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142246_ok]
  decide +kernel
def t102822 : CertTree := (.conflictDup 1 3 3 5)
theorem t102822_ok : checkTreeNode 11 72 10 [7,1,9,4,6,0,0,0,3,2] [] [] t102822 = true := by
  decide +kernel
def t102821 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t102821_ok : checkTreeNode 11 72 10 [7,1,0,4,6,0,0,0,3,2] [9] [] t102821 = true := by
  decide +kernel
def t63652 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63652_ok : checkTreeNode 11 72 9 [0,1,0,4,0,7,8,6,3,2] [] [] t63652 = true := by
  decide +kernel
def t63651 : CertTree := (.dual 10001 [(1667,p 0x4c73984883105),(1666,p 0x739c3863105),(1667,p 0xe7385)] [])
theorem t63651_ok : checkTreeNode 11 72 9 [0,1,0,4,8,7,0,6,3,2] [] [] t63651 = true := by
  decide +kernel
def t63650 : CertTree := (.conflictDup 1 3 7 9)
theorem t63650_ok : checkTreeNode 11 72 9 [0,1,8,4,0,7,0,6,3,2] [] [] t63650 = true := by
  decide +kernel
def t63649 : CertTree := (.conflictDup 0 2 7 9)
theorem t63649_ok : checkTreeNode 11 72 9 [8,1,0,4,0,7,0,6,3,2] [] [] t63649 = true := by
  decide +kernel
def t63648 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63648_ok : checkTreeNode 11 72 9 [0,1,0,4,0,7,0,6,3,2] [8] [] t63648 = true := by
  decide +kernel
def t63647 : CertTree := (.conflictDup 5 7 7 10)
theorem t63647_ok : checkTreeNode 11 72 9 [0,1,0,4,0,7,6,8,3,2] [] [] t63647 = true := by
  decide +kernel
def t63646 : CertTree := (.branch false t102863 [(0,t102864),(2,t102865),(7,t102866)])
theorem t63646_ok : checkTreeNode 11 72 9 [0,1,0,4,8,7,6,0,3,2] [] [] t63646 = true := by
  dsimp only [t63646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102863_ok,t102864_ok,t102865_ok,t102866_ok]
  decide +kernel
def t63645 : CertTree := (.conflictDup 1 4 5 7)
theorem t63645_ok : checkTreeNode 11 72 9 [0,1,8,4,0,7,6,0,3,2] [] [] t63645 = true := by
  decide +kernel
def t63644 : CertTree := (.advance 0 2 t102862)
theorem t63644_ok : checkTreeNode 11 72 9 [8,1,0,4,0,7,6,0,3,2] [] [] t63644 = true := by
  dsimp only [t63644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102862_ok]
  decide +kernel
def t63643 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63643_ok : checkTreeNode 11 72 9 [0,1,0,4,0,7,6,0,3,2] [8] [] t63643 = true := by
  decide +kernel
def t63642 : CertTree := (.conflictDup 3 5 7 9)
theorem t63642_ok : checkTreeNode 11 72 9 [0,1,0,4,7,0,6,8,3,2] [] [] t63642 = true := by
  decide +kernel
def t63641 : CertTree := (.branch false t102858 [(0,t102859),(2,t102860),(7,t102861)])
theorem t63641_ok : checkTreeNode 11 72 9 [0,1,0,4,7,8,6,0,3,2] [] [] t63641 = true := by
  dsimp only [t63641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102858_ok,t102859_ok,t102860_ok,t102861_ok]
  decide +kernel
def t63640 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63640_ok : checkTreeNode 11 72 9 [0,1,8,4,7,0,6,0,3,2] [] [] t63640 = true := by
  decide +kernel
def t63639 : CertTree := (.advance 0 2 t102857)
theorem t63639_ok : checkTreeNode 11 72 9 [8,1,0,4,7,0,6,0,3,2] [] [] t63639 = true := by
  dsimp only [t63639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102857_ok]
  decide +kernel
def t63638 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63638_ok : checkTreeNode 11 72 9 [0,1,0,4,7,0,6,0,3,2] [8] [] t63638 = true := by
  decide +kernel
def t63637 : CertTree := (.branch false t102852 [(2,t102853),(4,t102854),(5,t102855),(7,t102856)])
theorem t63637_ok : checkTreeNode 11 72 9 [7,1,0,4,0,0,6,0,3,2] [] [] t63637 = true := by
  dsimp only [t63637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102852_ok,t102853_ok,t102854_ok,t102855_ok,t102856_ok]
  decide +kernel
def t63636 : CertTree := (.dual 10004 [(78,p 0x4c929068c310b),(310,p 0x3c62905883109),(930,p 0x3462905883109),(232,p 0xd18a4083185),(698,p 0x58a5205),(1861,p 0x3)] [])
theorem t63636_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,8,7,3,2] [] [] t63636 = true := by
  decide +kernel
def t63635 : CertTree := (.conflictDup 3 5 7 10)
theorem t63635_ok : checkTreeNode 11 72 9 [0,1,0,4,8,6,0,7,3,2] [] [] t63635 = true := by
  decide +kernel
def t63634 : CertTree := (.conflictDup 2 4 7 10)
theorem t63634_ok : checkTreeNode 11 72 9 [0,1,8,4,0,6,0,7,3,2] [] [] t63634 = true := by
  decide +kernel
def t63633 : CertTree := (.advance 0 2 t102851)
theorem t63633_ok : checkTreeNode 11 72 9 [8,1,0,4,0,6,0,7,3,2] [] [] t63633 = true := by
  dsimp only [t63633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102851_ok]
  decide +kernel
def t63632 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t63632_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,0,7,3,2] [8] [] t63632 = true := by
  decide +kernel
def t63631 : CertTree := (.conflictDup 5 7 7 10)
theorem t63631_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,7,8,3,2] [] [] t63631 = true := by
  decide +kernel
def t63630 : CertTree := (.branch false t102847 [(0,t102848),(2,t102849),(7,t102850)])
theorem t63630_ok : checkTreeNode 11 72 9 [0,1,0,4,8,6,7,0,3,2] [] [] t63630 = true := by
  dsimp only [t63630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102847_ok,t102848_ok,t102849_ok,t102850_ok]
  decide +kernel
def t63629 : CertTree := (.conflictDup 1 4 5 7)
theorem t63629_ok : checkTreeNode 11 72 9 [0,1,8,4,0,6,7,0,3,2] [] [] t63629 = true := by
  decide +kernel
def t63628 : CertTree := (.advance 0 2 t102846)
theorem t63628_ok : checkTreeNode 11 72 9 [8,1,0,4,0,6,7,0,3,2] [] [] t63628 = true := by
  dsimp only [t63628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102846_ok]
  decide +kernel
def t63627 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t63627_ok : checkTreeNode 11 72 9 [0,1,0,4,0,6,7,0,3,2] [8] [] t63627 = true := by
  decide +kernel
def t63626 : CertTree := (.conflictDup 4 6 7 10)
theorem t63626_ok : checkTreeNode 11 72 9 [0,1,0,4,7,6,0,8,3,2] [] [] t63626 = true := by
  decide +kernel
def t63625 : CertTree := (.branch false t102842 [(0,t102843),(2,t102844),(7,t102845)])
theorem t63625_ok : checkTreeNode 11 72 9 [0,1,0,4,7,6,8,0,3,2] [] [] t63625 = true := by
  dsimp only [t63625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102842_ok,t102843_ok,t102844_ok,t102845_ok]
  decide +kernel
def t63624 : CertTree := (.conflictDup 1 4 4 6)
theorem t63624_ok : checkTreeNode 11 72 9 [0,1,8,4,7,6,0,0,3,2] [] [] t63624 = true := by
  decide +kernel
def t63623 : CertTree := (.advance 0 2 t102841)
theorem t63623_ok : checkTreeNode 11 72 9 [8,1,0,4,7,6,0,0,3,2] [] [] t63623 = true := by
  dsimp only [t63623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102841_ok]
  decide +kernel
def t63622 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63622_ok : checkTreeNode 11 72 9 [0,1,0,4,7,6,0,0,3,2] [8] [] t63622 = true := by
  decide +kernel
def t63621 : CertTree := (.branch false t102836 [(2,t102837),(4,t102838),(6,t102839),(7,t102840)])
theorem t63621_ok : checkTreeNode 11 72 9 [7,1,0,4,0,6,0,0,3,2] [] [] t63621 = true := by
  dsimp only [t63621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102836_ok,t102837_ok,t102838_ok,t102839_ok,t102840_ok]
  decide +kernel
def t63620 : CertTree := (.dual 9 [(1,p 0x88e628631058a3107),(1,p 0x3c63143863105),(2,p 0x5)] [])
theorem t63620_ok : checkTreeNode 11 72 9 [0,1,0,4,6,0,7,8,3,2] [] [] t63620 = true := by
  decide +kernel
def t63619 : CertTree := (.branch false t102832 [(0,t102833),(2,t102834),(7,t102835)])
theorem t63619_ok : checkTreeNode 11 72 9 [0,1,0,4,6,8,7,0,3,2] [] [] t63619 = true := by
  dsimp only [t63619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102832_ok,t102833_ok,t102834_ok,t102835_ok]
  decide +kernel
def t63618 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63618_ok : checkTreeNode 11 72 9 [0,1,8,4,6,0,7,0,3,2] [] [] t63618 = true := by
  decide +kernel
def t63617 : CertTree := (.advance 0 2 t102831)
theorem t63617_ok : checkTreeNode 11 72 9 [8,1,0,4,6,0,7,0,3,2] [] [] t63617 = true := by
  dsimp only [t63617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102831_ok]
  decide +kernel
def t63616 : CertTree := (.dual 30 [(1,p 0x54a41ca90628731068a310b),(2,p 0x54a41c88e62863105883109),(2,p 0x52103c63143863107),(1,p 0xc6305),(9,p 0x3)] [])
theorem t63616_ok : checkTreeNode 11 72 9 [0,1,0,4,6,0,7,0,3,2] [8] [] t63616 = true := by
  decide +kernel
def t63615 : CertTree := (.conflictDup 4 6 7 10)
theorem t63615_ok : checkTreeNode 11 72 9 [0,1,0,4,6,7,0,8,3,2] [] [] t63615 = true := by
  decide +kernel
def t63614 : CertTree := (.branch false t102827 [(0,t102828),(2,t102829),(7,t102830)])
theorem t63614_ok : checkTreeNode 11 72 9 [0,1,0,4,6,7,8,0,3,2] [] [] t63614 = true := by
  dsimp only [t63614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102827_ok,t102828_ok,t102829_ok,t102830_ok]
  decide +kernel
def t63613 : CertTree := (.conflictDup 1 4 4 6)
theorem t63613_ok : checkTreeNode 11 72 9 [0,1,8,4,6,7,0,0,3,2] [] [] t63613 = true := by
  decide +kernel
def t63612 : CertTree := (.advance 0 2 t102826)
theorem t63612_ok : checkTreeNode 11 72 9 [8,1,0,4,6,7,0,0,3,2] [] [] t63612 = true := by
  dsimp only [t63612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102826_ok]
  decide +kernel
def t63611 : CertTree := (.dual 30 [(1,p 0x55528e610728739068a310b),(2,p 0x2aa9073073945883109),(2,p 0x153c73983863107),(1,p 0xe7385),(9,p 0x3)] [])
theorem t63611_ok : checkTreeNode 11 72 9 [0,1,0,4,6,7,0,0,3,2] [8] [] t63611 = true := by
  decide +kernel
def t63610 : CertTree := (.branch false t102821 [(2,t102822),(5,t102823),(6,t102824),(7,t102825)])
theorem t63610_ok : checkTreeNode 11 72 9 [7,1,0,4,6,0,0,0,3,2] [] [] t63610 = true := by
  dsimp only [t63610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102821_ok,t102822_ok,t102823_ok,t102824_ok,t102825_ok]
  decide +kernel
def t32475 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t32475_ok : checkTreeNode 11 72 8 [0,1,0,4,0,0,7,6,3,2] [] [] t32475 = true := by
  decide +kernel
def t32474 : CertTree := (.branch false t63648 [(0,t63649),(2,t63650),(4,t63651),(6,t63652)])
theorem t32474_ok : checkTreeNode 11 72 8 [0,1,0,4,0,7,0,6,3,2] [] [] t32474 = true := by
  dsimp only [t32474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63648_ok,t63649_ok,t63650_ok,t63651_ok,t63652_ok]
  decide +kernel
def t32473 : CertTree := (.conflictDup 3 5 7 10)
theorem t32473_ok : checkTreeNode 11 72 8 [0,1,0,4,7,0,0,6,3,2] [] [] t32473 = true := by
  decide +kernel
def t32472 : CertTree := (.conflictDup 2 4 7 10)
theorem t32472_ok : checkTreeNode 11 72 8 [0,1,7,4,0,0,0,6,3,2] [] [] t32472 = true := by
  decide +kernel
def t32471 : CertTree := (.dual 10 [(1,p 0x2a79a314824418820c2),(1,p 0xf34b14a41220c4),(4,p 0x79a294a),(1,p 0x318c)] [])
theorem t32471_ok : checkTreeNode 11 72 8 [7,1,0,4,0,0,0,6,3,2] [] [] t32471 = true := by
  decide +kernel
def t32470 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t32470_ok : checkTreeNode 11 72 8 [0,1,0,4,0,0,0,6,3,2] [7] [] t32470 = true := by
  decide +kernel
def t32469 : CertTree := (.dual 4 [(1,p 0x112c52904883105),(1,p 0x68a5285)] [])
theorem t32469_ok : checkTreeNode 11 72 8 [0,1,0,4,0,0,6,7,3,2] [] [] t32469 = true := by
  decide +kernel
def t32468 : CertTree := (.branch false t63643 [(0,t63644),(2,t63645),(4,t63646),(7,t63647)])
theorem t32468_ok : checkTreeNode 11 72 8 [0,1,0,4,0,7,6,0,3,2] [] [] t32468 = true := by
  dsimp only [t32468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63643_ok,t63644_ok,t63645_ok,t63646_ok,t63647_ok]
  decide +kernel
def t32467 : CertTree := (.branch false t63638 [(0,t63639),(2,t63640),(5,t63641),(7,t63642)])
theorem t32467_ok : checkTreeNode 11 72 8 [0,1,0,4,7,0,6,0,3,2] [] [] t32467 = true := by
  dsimp only [t32467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63638_ok,t63639_ok,t63640_ok,t63641_ok,t63642_ok]
  decide +kernel
def t32466 : CertTree := (.dual 10001 [(882,p 0x54a41c99e314814a30a5109),(589,p 0x1525071e68a5209),(2058,p 0x68a5285)] [])
theorem t32466_ok : checkTreeNode 11 72 8 [0,1,7,4,0,0,6,0,3,2] [] [] t32466 = true := by
  decide +kernel
def t32465 : CertTree := (.advance 0 2 t63637)
theorem t32465_ok : checkTreeNode 11 72 8 [7,1,0,4,0,0,6,0,3,2] [] [] t32465 = true := by
  dsimp only [t32465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63637_ok]
  decide +kernel
def t32464 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t32464_ok : checkTreeNode 11 72 8 [0,1,0,4,0,0,6,0,3,2] [7] [] t32464 = true := by
  decide +kernel
def t32463 : CertTree := (.branch false t63632 [(0,t63633),(2,t63634),(4,t63635),(6,t63636)])
theorem t32463_ok : checkTreeNode 11 72 8 [0,1,0,4,0,6,0,7,3,2] [] [] t32463 = true := by
  dsimp only [t32463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63632_ok,t63633_ok,t63634_ok,t63635_ok,t63636_ok]
  decide +kernel
def t32462 : CertTree := (.branch false t63627 [(0,t63628),(2,t63629),(4,t63630),(7,t63631)])
theorem t32462_ok : checkTreeNode 11 72 8 [0,1,0,4,0,6,7,0,3,2] [] [] t32462 = true := by
  dsimp only [t32462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63627_ok,t63628_ok,t63629_ok,t63630_ok,t63631_ok]
  decide +kernel
def t32461 : CertTree := (.branch false t63622 [(0,t63623),(2,t63624),(6,t63625),(7,t63626)])
theorem t32461_ok : checkTreeNode 11 72 8 [0,1,0,4,7,6,0,0,3,2] [] [] t32461 = true := by
  dsimp only [t32461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63622_ok,t63623_ok,t63624_ok,t63625_ok,t63626_ok]
  decide +kernel
def t32460 : CertTree := (.dual 3 [(1,p 0x153c739868a5207)] [])
theorem t32460_ok : checkTreeNode 11 72 8 [0,1,7,4,0,6,0,0,3,2] [] [] t32460 = true := by
  decide +kernel
def t32459 : CertTree := (.advance 0 2 t63621)
theorem t32459_ok : checkTreeNode 11 72 8 [7,1,0,4,0,6,0,0,3,2] [] [] t32459 = true := by
  dsimp only [t32459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63621_ok]
  decide +kernel
def t32458 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32458_ok : checkTreeNode 11 72 8 [0,1,0,4,0,6,0,0,3,2] [7] [] t32458 = true := by
  decide +kernel
def t32457 : CertTree := (.conflictDup 3 5 7 9)
theorem t32457_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,0,7,3,2] [] [] t32457 = true := by
  decide +kernel
def t32456 : CertTree := (.branch false t63616 [(0,t63617),(2,t63618),(5,t63619),(7,t63620)])
theorem t32456_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,7,0,3,2] [] [] t32456 = true := by
  dsimp only [t32456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63616_ok,t63617_ok,t63618_ok,t63619_ok,t63620_ok]
  decide +kernel
def t32455 : CertTree := (.branch false t63611 [(0,t63612),(2,t63613),(6,t63614),(7,t63615)])
theorem t32455_ok : checkTreeNode 11 72 8 [0,1,0,4,6,7,0,0,3,2] [] [] t32455 = true := by
  dsimp only [t32455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63611_ok,t63612_ok,t63613_ok,t63614_ok,t63615_ok]
  decide +kernel
def t32454 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32454_ok : checkTreeNode 11 72 8 [0,1,7,4,6,0,0,0,3,2] [] [] t32454 = true := by
  decide +kernel
def t32453 : CertTree := (.advance 0 2 t63610)
theorem t32453_ok : checkTreeNode 11 72 8 [7,1,0,4,6,0,0,0,3,2] [] [] t32453 = true := by
  dsimp only [t32453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63610_ok]
  decide +kernel
def t32452 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32452_ok : checkTreeNode 11 72 8 [0,1,0,4,6,0,0,0,3,2] [7] [] t32452 = true := by
  decide +kernel
def t13779 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t13779_ok : checkTreeNode 11 72 7 [0,1,0,0,4,0,0,0,3,2] [6] [] t13779 = true := by
  decide +kernel
def t13778 : CertTree := (.branch false t32470 [(0,t32471),(2,t32472),(4,t32473),(5,t32474),(6,t32475)])
theorem t13778_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,0,6,3,2] [] [] t13778 = true := by
  dsimp only [t13778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32470_ok,t32471_ok,t32472_ok,t32473_ok,t32474_ok,t32475_ok]
  decide +kernel
def t13777 : CertTree := (.branch false t32464 [(0,t32465),(2,t32466),(4,t32467),(5,t32468),(7,t32469)])
theorem t13777_ok : checkTreeNode 11 72 7 [0,1,0,4,0,0,6,0,3,2] [] [] t13777 = true := by
  dsimp only [t13777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32464_ok,t32465_ok,t32466_ok,t32467_ok,t32468_ok,t32469_ok]
  decide +kernel
def t13776 : CertTree := (.branch false t32458 [(0,t32459),(2,t32460),(4,t32461),(6,t32462),(7,t32463)])
theorem t13776_ok : checkTreeNode 11 72 7 [0,1,0,4,0,6,0,0,3,2] [] [] t13776 = true := by
  dsimp only [t13776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32458_ok,t32459_ok,t32460_ok,t32461_ok,t32462_ok,t32463_ok]
  decide +kernel
def t13775 : CertTree := (.branch false t32452 [(0,t32453),(2,t32454),(5,t32455),(6,t32456),(7,t32457)])
theorem t13775_ok : checkTreeNode 11 72 7 [0,1,0,4,6,0,0,0,3,2] [] [] t13775 = true := by
  dsimp only [t13775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32452_ok,t32453_ok,t32454_ok,t32455_ok,t32456_ok,t32457_ok]
  decide +kernel
end Pure11L72
