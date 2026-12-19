import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226168 : CertTree := (.conflictDup 1 3 7 9)
theorem t226168_ok : checkTreeNode 11 72 16 [1,3,15,5,9,2,8,12,6,7] [] [] t226168 = true := by
  decide +kernel
def t226167 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226167_ok : checkTreeNode 11 72 16 [1,3,0,5,9,2,8,12,6,7] [15] [] t226167 = true := by
  decide +kernel
def t221100 : CertTree := (.branch false t226167 [(2,t226168)])
theorem t221100_ok : checkTreeNode 11 72 15 [1,3,0,5,9,2,8,12,6,7] [] [] t221100 = true := by
  dsimp only [t221100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226167_ok,t226168_ok]
  decide +kernel
def t209395 : CertTree := (.advance 3 5 t221100)
theorem t209395_ok : checkTreeNode 11 72 14 [1,3,0,5,9,2,8,12,6,7] [] [] t209395 = true := by
  dsimp only [t209395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221100_ok]
  decide +kernel
def t187017 : CertTree := (.conflictDup 4 7 7 9)
theorem t187017_ok : checkTreeNode 11 72 13 [1,3,0,5,9,2,8,12,7,6] [] [] t187017 = true := by
  decide +kernel
def t187016 : CertTree := (.conflictDup 0 3 3 6)
theorem t187016_ok : checkTreeNode 11 72 13 [1,3,12,5,9,2,8,0,7,6] [] [] t187016 = true := by
  decide +kernel
def t187015 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187015_ok : checkTreeNode 11 72 13 [1,3,0,5,9,2,8,0,7,6] [12] [] t187015 = true := by
  decide +kernel
def t187014 : CertTree := (.advance 8 10 t209395)
theorem t187014_ok : checkTreeNode 11 72 13 [1,3,0,5,9,2,8,12,6,7] [] [] t187014 = true := by
  dsimp only [t187014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209395_ok]
  decide +kernel
def t187013 : CertTree := (.conflictDup 0 3 3 6)
theorem t187013_ok : checkTreeNode 11 72 13 [1,3,12,5,9,2,8,0,6,7] [] [] t187013 = true := by
  decide +kernel
def t187012 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187012_ok : checkTreeNode 11 72 13 [1,3,0,5,9,2,8,0,6,7] [12] [] t187012 = true := by
  decide +kernel
def t155850 : CertTree := (.conflictDup 4 6 8 10)
theorem t155850_ok : checkTreeNode 11 72 12 [1,3,0,5,11,2,8,9,7,6] [] [] t155850 = true := by
  decide +kernel
def t155849 : CertTree := (.conflictDup 2 4 7 9)
theorem t155849_ok : checkTreeNode 11 72 12 [1,3,11,5,0,2,8,9,7,6] [] [] t155849 = true := by
  decide +kernel
def t155848 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155848_ok : checkTreeNode 11 72 12 [1,3,0,5,0,2,8,9,7,6] [11] [] t155848 = true := by
  decide +kernel
def t155847 : CertTree := (.branch false t187015 [(2,t187016),(7,t187017)])
theorem t155847_ok : checkTreeNode 11 72 12 [1,3,0,5,9,2,8,0,7,6] [] [] t155847 = true := by
  dsimp only [t155847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187015_ok,t187016_ok,t187017_ok]
  decide +kernel
def t155846 : CertTree := (.conflictDup 3 6 7 9)
theorem t155846_ok : checkTreeNode 11 72 12 [1,3,0,5,11,2,7,10,8,6] [] [] t155846 = true := by
  decide +kernel
def t155845 : CertTree := (.conflictDup 1 3 8 10)
theorem t155845_ok : checkTreeNode 11 72 12 [1,3,11,5,0,2,7,10,8,6] [] [] t155845 = true := by
  decide +kernel
def t155844 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155844_ok : checkTreeNode 11 72 12 [1,3,0,5,0,2,7,10,8,6] [11] [] t155844 = true := by
  decide +kernel
def t155843 : CertTree := (.conflictDup 4 7 7 9)
theorem t155843_ok : checkTreeNode 11 72 12 [1,3,0,5,10,2,7,11,8,6] [] [] t155843 = true := by
  decide +kernel
def t155842 : CertTree := (.conflictDup 1 3 8 10)
theorem t155842_ok : checkTreeNode 11 72 12 [1,3,11,5,10,2,7,0,8,6] [] [] t155842 = true := by
  decide +kernel
def t155841 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155841_ok : checkTreeNode 11 72 12 [1,3,0,5,10,2,7,0,8,6] [11] [] t155841 = true := by
  decide +kernel
def t155840 : CertTree := (.conflictDup 3 5 8 10)
theorem t155840_ok : checkTreeNode 11 72 12 [1,3,0,5,11,2,7,8,10,6] [] [] t155840 = true := by
  decide +kernel
def t155839 : CertTree := (.conflictDup 2 4 8 10)
theorem t155839_ok : checkTreeNode 11 72 12 [1,3,11,5,0,2,7,8,10,6] [] [] t155839 = true := by
  decide +kernel
def t155838 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155838_ok : checkTreeNode 11 72 12 [1,3,0,5,0,2,7,8,10,6] [11] [] t155838 = true := by
  decide +kernel
def t155837 : CertTree := (.conflictDup 4 6 8 10)
theorem t155837_ok : checkTreeNode 11 72 12 [1,3,0,5,11,2,8,9,6,7] [] [] t155837 = true := by
  decide +kernel
def t155836 : CertTree := (.conflictDup 0 3 7 9)
theorem t155836_ok : checkTreeNode 11 72 12 [1,3,11,5,0,2,8,9,6,7] [] [] t155836 = true := by
  decide +kernel
def t155835 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155835_ok : checkTreeNode 11 72 12 [1,3,0,5,0,2,8,9,6,7] [11] [] t155835 = true := by
  decide +kernel
def t155834 : CertTree := (.branch false t187012 [(2,t187013),(7,t187014)])
theorem t155834_ok : checkTreeNode 11 72 12 [1,3,0,5,9,2,8,0,6,7] [] [] t155834 = true := by
  dsimp only [t155834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187012_ok,t187013_ok,t187014_ok]
  decide +kernel
def t118461 : CertTree := (.conflictDup 4 7 7 10)
theorem t118461_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,9,8,7,6] [] [] t118461 = true := by
  decide +kernel
def t118460 : CertTree := (.conflictDup 1 3 8 10)
theorem t118460_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,9,8,7,6] [] [] t118460 = true := by
  decide +kernel
def t118459 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118459_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,9,8,7,6] [10] [] t118459 = true := by
  decide +kernel
def t118458 : CertTree := (.conflictDup 4 7 7 10)
theorem t118458_ok : checkTreeNode 11 72 11 [1,3,0,5,9,2,10,8,7,6] [] [] t118458 = true := by
  decide +kernel
def t118457 : CertTree := (.conflictDup 1 3 8 10)
theorem t118457_ok : checkTreeNode 11 72 11 [1,3,10,5,9,2,0,8,7,6] [] [] t118457 = true := by
  decide +kernel
def t118456 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118456_ok : checkTreeNode 11 72 11 [1,3,0,5,9,2,0,8,7,6] [10] [] t118456 = true := by
  decide +kernel
def t118455 : CertTree := (.branch false t155848 [(2,t155849),(4,t155850)])
theorem t118455_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,8,9,7,6] [] [] t118455 = true := by
  dsimp only [t118455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155848_ok,t155849_ok,t155850_ok]
  decide +kernel
def t118454 : CertTree := (.advance 4 6 t155847)
theorem t118454_ok : checkTreeNode 11 72 11 [1,3,0,5,9,2,8,0,7,6] [] [] t118454 = true := by
  dsimp only [t118454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155847_ok]
  decide +kernel
def t118453 : CertTree := (.conflictDup 4 7 7 10)
theorem t118453_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,9,7,8,6] [] [] t118453 = true := by
  decide +kernel
def t118452 : CertTree := (.conflictDup 0 3 8 10)
theorem t118452_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,9,7,8,6] [] [] t118452 = true := by
  decide +kernel
def t118451 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118451_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,9,7,8,6] [10] [] t118451 = true := by
  decide +kernel
def t118450 : CertTree := (.branch false t155844 [(2,t155845),(4,t155846)])
theorem t118450_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,7,10,8,6] [] [] t118450 = true := by
  dsimp only [t118450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155844_ok,t155845_ok,t155846_ok]
  decide +kernel
def t118449 : CertTree := (.branch false t155841 [(2,t155842),(7,t155843)])
theorem t118449_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,7,0,8,6] [] [] t118449 = true := by
  dsimp only [t118449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155841_ok,t155842_ok,t155843_ok]
  decide +kernel
def t118448 : CertTree := (.conflictDup 0 3 8 10)
theorem t118448_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,7,0,8,6] [] [] t118448 = true := by
  decide +kernel
def t118447 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118447_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,7,0,8,6] [10] [] t118447 = true := by
  decide +kernel
def t118446 : CertTree := (.branch false t155838 [(2,t155839),(4,t155840)])
theorem t118446_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,7,8,10,6] [] [] t118446 = true := by
  dsimp only [t118446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155838_ok,t155839_ok,t155840_ok]
  decide +kernel
def t118445 : CertTree := (.conflictDup 3 5 6 8)
theorem t118445_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,7,8,0,6] [] [] t118445 = true := by
  decide +kernel
def t118444 : CertTree := (.conflictDup 2 4 6 8)
theorem t118444_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,7,8,0,6] [] [] t118444 = true := by
  decide +kernel
def t118443 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118443_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,7,8,0,6] [10] [] t118443 = true := by
  decide +kernel
def t118442 : CertTree := (.conflictDup 4 7 7 10)
theorem t118442_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,9,8,6,7] [] [] t118442 = true := by
  decide +kernel
def t118441 : CertTree := (.conflictDup 1 3 8 10)
theorem t118441_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,9,8,6,7] [] [] t118441 = true := by
  decide +kernel
def t118440 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118440_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,9,8,6,7] [10] [] t118440 = true := by
  decide +kernel
def t118439 : CertTree := (.branch false t155835 [(2,t155836),(4,t155837)])
theorem t118439_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,8,9,6,7] [] [] t118439 = true := by
  dsimp only [t118439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155835_ok,t155836_ok,t155837_ok]
  decide +kernel
def t118438 : CertTree := (.advance 4 6 t155834)
theorem t118438_ok : checkTreeNode 11 72 11 [1,3,0,5,9,2,8,0,6,7] [] [] t118438 = true := by
  dsimp only [t118438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155834_ok]
  decide +kernel
def t118437 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t118437_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,7,10,6,8] [] [] t118437 = true := by
  decide +kernel
def t118436 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t118436_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,7,0,6,8] [] [] t118436 = true := by
  decide +kernel
def t118435 : CertTree := (.conflictDup 0 3 8 10)
theorem t118435_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,7,0,6,8] [] [] t118435 = true := by
  decide +kernel
def t118434 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t118434_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,7,0,6,8] [10] [] t118434 = true := by
  decide +kernel
def t118433 : CertTree := (.conflictDup 4 7 7 10)
theorem t118433_ok : checkTreeNode 11 72 11 [1,3,0,5,9,2,10,6,7,8] [] [] t118433 = true := by
  decide +kernel
def t118432 : CertTree := (.conflictDup 2 4 8 10)
theorem t118432_ok : checkTreeNode 11 72 11 [1,3,10,5,9,2,0,6,7,8] [] [] t118432 = true := by
  decide +kernel
def t118431 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118431_ok : checkTreeNode 11 72 11 [1,3,0,5,9,2,0,6,7,8] [10] [] t118431 = true := by
  decide +kernel
def t118430 : CertTree := (.conflictDup 6 8 8 10)
theorem t118430_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,6,10,9,7] [] [] t118430 = true := by
  decide +kernel
def t118429 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t118429_ok : checkTreeNode 11 72 11 [1,3,0,5,10,2,6,0,9,7] [] [] t118429 = true := by
  decide +kernel
def t118428 : CertTree := (.dual 5 [(1,p 0x264a0e21061e3148)] [])
theorem t118428_ok : checkTreeNode 11 72 11 [1,3,10,5,0,2,6,0,9,7] [] [] t118428 = true := by
  decide +kernel
def t118427 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t118427_ok : checkTreeNode 11 72 11 [1,3,0,5,0,2,6,0,9,7] [10] [] t118427 = true := by
  decide +kernel
def t79901 : CertTree := (.branch false t118459 [(2,t118460),(4,t118461)])
theorem t79901_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,9,8,7,6] [] [] t79901 = true := by
  dsimp only [t79901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118459_ok,t118460_ok,t118461_ok]
  decide +kernel
def t79900 : CertTree := (.branch false t118456 [(2,t118457),(6,t118458)])
theorem t79900_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,0,8,7,6] [] [] t79900 = true := by
  dsimp only [t79900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118456_ok,t118457_ok,t118458_ok]
  decide +kernel
def t79899 : CertTree := (.conflictDup 0 3 8 10)
theorem t79899_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,0,8,7,6] [] [] t79899 = true := by
  decide +kernel
def t79898 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79898_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,0,8,7,6] [9] [] t79898 = true := by
  decide +kernel
def t79897 : CertTree := (.advance 5 7 t118455)
theorem t79897_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,8,9,7,6] [] [] t79897 = true := by
  dsimp only [t79897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118455_ok]
  decide +kernel
def t79896 : CertTree := (.advance 5 7 t118454)
theorem t79896_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,8,0,7,6] [] [] t79896 = true := by
  dsimp only [t79896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118454_ok]
  decide +kernel
def t79895 : CertTree := (.conflictDup 0 3 8 10)
theorem t79895_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,8,0,7,6] [] [] t79895 = true := by
  decide +kernel
def t79894 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t79894_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,8,0,7,6] [9] [] t79894 = true := by
  decide +kernel
def t79893 : CertTree := (.branch false t118451 [(2,t118452),(4,t118453)])
theorem t79893_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,9,7,8,6] [] [] t79893 = true := by
  dsimp only [t79893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118451_ok,t118452_ok,t118453_ok]
  decide +kernel
def t79892 : CertTree := (.conflictDup 3 5 8 10)
theorem t79892_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,0,7,8,6] [] [] t79892 = true := by
  decide +kernel
def t79891 : CertTree := (.conflictDup 2 4 8 10)
theorem t79891_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,0,7,8,6] [] [] t79891 = true := by
  decide +kernel
def t79890 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79890_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,0,7,8,6] [9] [] t79890 = true := by
  decide +kernel
def t79889 : CertTree := (.conflictDup 6 8 8 10)
theorem t79889_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,8,7,9,6] [] [] t79889 = true := by
  decide +kernel
def t79888 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t79888_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,8,7,0,6] [] [] t79888 = true := by
  decide +kernel
def t79887 : CertTree := (.conflictDup 1 4 5 8)
theorem t79887_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,8,7,0,6] [] [] t79887 = true := by
  decide +kernel
def t79886 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t79886_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,8,7,0,6] [9] [] t79886 = true := by
  decide +kernel
def t79885 : CertTree := (.conflictDup 3 6 8 10)
theorem t79885_ok : checkTreeNode 11 72 10 [1,3,0,5,8,2,0,7,9,6] [] [] t79885 = true := by
  decide +kernel
def t79884 : CertTree := (.dual 9997 [(833,p 0x15292814938a4984a4a34618830c2),(2500,p 0x4a52)] [])
theorem t79884_ok : checkTreeNode 11 72 10 [1,3,0,5,8,2,9,7,0,6] [] [] t79884 = true := by
  decide +kernel
def t79883 : CertTree := (.conflictDup 0 3 3 5)
theorem t79883_ok : checkTreeNode 11 72 10 [1,3,9,5,8,2,0,7,0,6] [] [] t79883 = true := by
  decide +kernel
def t79882 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t79882_ok : checkTreeNode 11 72 10 [1,3,0,5,8,2,0,7,0,6] [9] [] t79882 = true := by
  decide +kernel
def t79881 : CertTree := (.branch false t118447 [(2,t118448),(4,t118449),(7,t118450)])
theorem t79881_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,7,0,8,6] [] [] t79881 = true := by
  dsimp only [t79881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118447_ok,t118448_ok,t118449_ok,t118450_ok]
  decide +kernel
def t79880 : CertTree := (.branch false t118443 [(2,t118444),(4,t118445),(8,t118446)])
theorem t79880_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,7,8,0,6] [] [] t79880 = true := by
  dsimp only [t79880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118443_ok,t118444_ok,t118445_ok,t118446_ok]
  decide +kernel
def t79879 : CertTree := (.branch false t118440 [(2,t118441),(4,t118442)])
theorem t79879_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,9,8,6,7] [] [] t79879 = true := by
  dsimp only [t79879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118440_ok,t118441_ok,t118442_ok]
  decide +kernel
def t79878 : CertTree := (.conflictDup 3 5 7 9)
theorem t79878_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,0,8,6,7] [] [] t79878 = true := by
  decide +kernel
def t79877 : CertTree := (.conflictDup 0 3 8 10)
theorem t79877_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,0,8,6,7] [] [] t79877 = true := by
  decide +kernel
def t79876 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79876_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,0,8,6,7] [9] [] t79876 = true := by
  decide +kernel
def t79875 : CertTree := (.advance 5 7 t118439)
theorem t79875_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,8,9,6,7] [] [] t79875 = true := by
  dsimp only [t79875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118439_ok]
  decide +kernel
def t79874 : CertTree := (.advance 5 7 t118438)
theorem t79874_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,8,0,6,7] [] [] t79874 = true := by
  dsimp only [t79874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118438_ok]
  decide +kernel
def t79873 : CertTree := (.conflictDup 0 3 8 10)
theorem t79873_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,8,0,6,7] [] [] t79873 = true := by
  decide +kernel
def t79872 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t79872_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,8,0,6,7] [9] [] t79872 = true := by
  decide +kernel
def t79871 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t79871_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,9,7,6,8] [] [] t79871 = true := by
  decide +kernel
def t79870 : CertTree := (.conflictDup 3 5 8 10)
theorem t79870_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,0,7,6,8] [] [] t79870 = true := by
  decide +kernel
def t79869 : CertTree := (.conflictDup 2 4 8 10)
theorem t79869_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,0,7,6,8] [] [] t79869 = true := by
  decide +kernel
def t79868 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79868_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,0,7,6,8] [9] [] t79868 = true := by
  decide +kernel
def t79867 : CertTree := (.branch false t118434 [(2,t118435),(4,t118436),(7,t118437)])
theorem t79867_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,7,0,6,8] [] [] t79867 = true := by
  dsimp only [t79867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118434_ok,t118435_ok,t118436_ok,t118437_ok]
  decide +kernel
def t79866 : CertTree := (.conflictDup 6 8 8 10)
theorem t79866_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,9,6,8,7] [] [] t79866 = true := by
  decide +kernel
def t79865 : CertTree := (.conflictDup 3 5 7 9)
theorem t79865_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,0,6,8,7] [] [] t79865 = true := by
  decide +kernel
def t79864 : CertTree := (.conflictDup 2 4 7 9)
theorem t79864_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,0,6,8,7] [] [] t79864 = true := by
  decide +kernel
def t79863 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79863_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,0,6,8,7] [9] [] t79863 = true := by
  decide +kernel
def t79862 : CertTree := (.conflictDup 6 8 8 10)
theorem t79862_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,9,6,7,8] [] [] t79862 = true := by
  decide +kernel
def t79861 : CertTree := (.branch false t118431 [(2,t118432),(6,t118433)])
theorem t79861_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,0,6,7,8] [] [] t79861 = true := by
  dsimp only [t79861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118431_ok,t118432_ok,t118433_ok]
  decide +kernel
def t79860 : CertTree := (.conflictDup 0 3 7 9)
theorem t79860_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,0,6,7,8] [] [] t79860 = true := by
  decide +kernel
def t79859 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79859_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,0,6,7,8] [9] [] t79859 = true := by
  decide +kernel
def t79858 : CertTree := (.branch false t118427 [(2,t118428),(4,t118429),(7,t118430)])
theorem t79858_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,6,0,9,7] [] [] t79858 = true := by
  dsimp only [t79858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118427_ok,t118428_ok,t118429_ok,t118430_ok]
  decide +kernel
def t79857 : CertTree := (.dual 10002 [(833,p 0x54a4a04a4e252622394824418820c2),(834,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t79857_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,6,9,0,7] [] [] t79857 = true := by
  decide +kernel
def t79856 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t79856_ok : checkTreeNode 11 72 10 [1,3,0,5,9,2,6,0,0,7] [] [] t79856 = true := by
  decide +kernel
def t79855 : CertTree := (.dual 5 [(1,p 0xaa64a0e21061e3148)] [])
theorem t79855_ok : checkTreeNode 11 72 10 [1,3,9,5,0,2,6,0,0,7] [] [] t79855 = true := by
  decide +kernel
def t79854 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t79854_ok : checkTreeNode 11 72 10 [1,3,0,5,0,2,6,0,0,7] [9] [] t79854 = true := by
  decide +kernel
def t46349 : CertTree := (.branch false t79898 [(2,t79899),(4,t79900),(6,t79901)])
theorem t46349_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,8,7,6] [] [] t46349 = true := by
  dsimp only [t46349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79898_ok,t79899_ok,t79900_ok,t79901_ok]
  decide +kernel
def t46348 : CertTree := (.branch false t79894 [(2,t79895),(4,t79896),(7,t79897)])
theorem t46348_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,8,0,7,6] [] [] t46348 = true := by
  dsimp only [t46348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79894_ok,t79895_ok,t79896_ok,t79897_ok]
  decide +kernel
def t46347 : CertTree := (.conflictDup 3 5 8 10)
theorem t46347_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,0,0,7,6] [] [] t46347 = true := by
  decide +kernel
def t46346 : CertTree := (.conflictDup 2 4 8 10)
theorem t46346_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,0,0,7,6] [] [] t46346 = true := by
  decide +kernel
def t46345 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46345_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,0,7,6] [8] [] t46345 = true := by
  decide +kernel
def t46344 : CertTree := (.branch false t79890 [(2,t79891),(4,t79892),(6,t79893)])
theorem t46344_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,7,8,6] [] [] t46344 = true := by
  dsimp only [t46344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79890_ok,t79891_ok,t79892_ok,t79893_ok]
  decide +kernel
def t46343 : CertTree := (.branch false t79886 [(2,t79887),(4,t79888),(8,t79889)])
theorem t46343_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,8,7,0,6] [] [] t46343 = true := by
  dsimp only [t46343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79886_ok,t79887_ok,t79888_ok,t79889_ok]
  decide +kernel
def t46342 : CertTree := (.branch false t79882 [(2,t79883),(6,t79884),(8,t79885)])
theorem t46342_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,0,7,0,6] [] [] t46342 = true := by
  dsimp only [t46342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79882_ok,t79883_ok,t79884_ok,t79885_ok]
  decide +kernel
def t46341 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46341_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,0,7,0,6] [] [] t46341 = true := by
  decide +kernel
def t46340 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46340_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,7,0,6] [8] [] t46340 = true := by
  decide +kernel
def t46339 : CertTree := (.advance 5 7 t79881)
theorem t46339_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,7,0,8,6] [] [] t46339 = true := by
  dsimp only [t46339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79881_ok]
  decide +kernel
def t46338 : CertTree := (.advance 5 7 t79880)
theorem t46338_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,7,8,0,6] [] [] t46338 = true := by
  dsimp only [t46338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79880_ok]
  decide +kernel
def t46337 : CertTree := (.dual 9998 [(769,p 0x555290712830941442083c618830c2),(1539,p 0x264210),(2307,p 0x4a52)] [])
theorem t46337_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,7,0,0,6] [] [] t46337 = true := by
  decide +kernel
def t46336 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t46336_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,7,0,0,6] [] [] t46336 = true := by
  decide +kernel
def t46335 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t46335_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,7,0,0,6] [8] [] t46335 = true := by
  decide +kernel
def t46334 : CertTree := (.conflictDup 3 6 8 10)
theorem t46334_ok : checkTreeNode 11 72 9 [1,3,0,5,7,2,0,0,8,6] [] [] t46334 = true := by
  decide +kernel
def t46333 : CertTree := (.dual 10000 [(556,p 0x54a4a0a94730939441c834618830c2),(277,p 0x54a4a0992730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t46333_ok : checkTreeNode 11 72 9 [1,3,0,5,7,2,0,8,0,6] [] [] t46333 = true := by
  decide +kernel
def t46332 : CertTree := (.dual 9998 [(526,p 0x555290714830a41442083c718838c2),(527,p 0x1544841c18c6),(1579,p 0x54842018c6),(526,p 0x264210)] [])
theorem t46332_ok : checkTreeNode 11 72 9 [1,3,0,5,7,2,8,0,0,6] [] [] t46332 = true := by
  decide +kernel
def t46331 : CertTree := (.conflictDup 0 3 3 5)
theorem t46331_ok : checkTreeNode 11 72 9 [1,3,8,5,7,2,0,0,0,6] [] [] t46331 = true := by
  decide +kernel
def t46330 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t46330_ok : checkTreeNode 11 72 9 [1,3,0,5,7,2,0,0,0,6] [8] [] t46330 = true := by
  decide +kernel
def t46329 : CertTree := (.branch false t79876 [(2,t79877),(4,t79878),(6,t79879)])
theorem t46329_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,8,6,7] [] [] t46329 = true := by
  dsimp only [t46329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79876_ok,t79877_ok,t79878_ok,t79879_ok]
  decide +kernel
def t46328 : CertTree := (.branch false t79872 [(2,t79873),(4,t79874),(7,t79875)])
theorem t46328_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,8,0,6,7] [] [] t46328 = true := by
  dsimp only [t46328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79872_ok,t79873_ok,t79874_ok,t79875_ok]
  decide +kernel
def t46327 : CertTree := (.conflictDup 3 5 8 10)
theorem t46327_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,0,0,6,7] [] [] t46327 = true := by
  decide +kernel
def t46326 : CertTree := (.conflictDup 2 4 8 10)
theorem t46326_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,0,0,6,7] [] [] t46326 = true := by
  decide +kernel
def t46325 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46325_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,0,6,7] [8] [] t46325 = true := by
  decide +kernel
def t46324 : CertTree := (.branch false t79868 [(2,t79869),(4,t79870),(6,t79871)])
theorem t46324_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,7,6,8] [] [] t46324 = true := by
  dsimp only [t46324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79868_ok,t79869_ok,t79870_ok,t79871_ok]
  decide +kernel
def t46323 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46323_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,8,7,6,0] [] [] t46323 = true := by
  decide +kernel
def t46322 : CertTree := (.conflictDup 3 5 7 9)
theorem t46322_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,0,7,6,0] [] [] t46322 = true := by
  decide +kernel
def t46321 : CertTree := (.conflictDup 2 4 7 9)
theorem t46321_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,0,7,6,0] [] [] t46321 = true := by
  decide +kernel
def t46320 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46320_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,7,6,0] [8] [] t46320 = true := by
  decide +kernel
def t46319 : CertTree := (.advance 5 7 t79867)
theorem t46319_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,7,0,6,8] [] [] t46319 = true := by
  dsimp only [t46319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79867_ok]
  decide +kernel
def t46318 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46318_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,7,8,6,0] [] [] t46318 = true := by
  decide +kernel
def t46317 : CertTree := (.dual 10002 [(667,p 0x54a524a94838a4184a0a34618830c2),(666,p 0x15294926420e1c318818c2)] [])
theorem t46317_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,7,0,6,0] [] [] t46317 = true := by
  decide +kernel
def t46316 : CertTree := (.dual 10000 [(385,p 0xa94a495290712830f1ca40e51852882942),(1153,p 0x2a529254941c420c3462902946),(5000,p 0x5294)] [])
theorem t46316_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,7,0,6,0] [] [] t46316 = true := by
  decide +kernel
def t46315 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t46315_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,7,0,6,0] [8] [] t46315 = true := by
  decide +kernel
def t46314 : CertTree := (.branch false t79863 [(2,t79864),(4,t79865),(6,t79866)])
theorem t46314_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,6,8,7] [] [] t46314 = true := by
  dsimp only [t46314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79863_ok,t79864_ok,t79865_ok,t79866_ok]
  decide +kernel
def t46313 : CertTree := (.dual 6 [(1,p 0x54a4a04a4e25261e394824418820c2)] [])
theorem t46313_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,8,6,0,7] [] [] t46313 = true := by
  decide +kernel
def t46312 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t46312_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,0,6,0,7] [] [] t46312 = true := by
  decide +kernel
def t46311 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t46311_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,0,6,0,7] [] [] t46311 = true := by
  decide +kernel
def t46310 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t46310_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,6,0,7] [8] [] t46310 = true := by
  decide +kernel
def t46309 : CertTree := (.branch false t79859 [(2,t79860),(4,t79861),(6,t79862)])
theorem t46309_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,6,7,8] [] [] t46309 = true := by
  dsimp only [t46309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79859_ok,t79860_ok,t79861_ok,t79862_ok]
  decide +kernel
def t46308 : CertTree := (.dual 13 [(1,p 0x54a524529029472239482c418820c2),(1,p 0x54a524529029471e314824418820c2)] [])
theorem t46308_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,8,6,7,0] [] [] t46308 = true := by
  decide +kernel
def t46307 : CertTree := (.conflictDup 3 5 7 9)
theorem t46307_ok : checkTreeNode 11 72 9 [1,3,0,5,8,2,0,6,7,0] [] [] t46307 = true := by
  decide +kernel
def t46306 : CertTree := (.conflictDup 2 4 7 9)
theorem t46306_ok : checkTreeNode 11 72 9 [1,3,8,5,0,2,0,6,7,0] [] [] t46306 = true := by
  decide +kernel
def t46305 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t46305_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,0,6,7,0] [8] [] t46305 = true := by
  decide +kernel
def t46304 : CertTree := (.branch false t79854 [(2,t79855),(4,t79856),(7,t79857),(8,t79858)])
theorem t46304_ok : checkTreeNode 11 72 9 [1,3,0,5,0,2,6,0,0,7] [] [] t46304 = true := by
  dsimp only [t46304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79854_ok,t79855_ok,t79856_ok,t79857_ok,t79858_ok]
  decide +kernel
def t23040 : CertTree := (.branch false t46345 [(2,t46346),(4,t46347),(6,t46348),(7,t46349)])
theorem t23040_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,0,7,6] [] [] t23040 = true := by
  dsimp only [t23040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46345_ok,t46346_ok,t46347_ok,t46348_ok,t46349_ok]
  decide +kernel
def t23039 : CertTree := (.branch false t46340 [(2,t46341),(4,t46342),(6,t46343),(8,t46344)])
theorem t23039_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,7,0,6] [] [] t23039 = true := by
  dsimp only [t23039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46340_ok,t46341_ok,t46342_ok,t46343_ok,t46344_ok]
  decide +kernel
def t23038 : CertTree := (.branch false t46335 [(2,t46336),(4,t46337),(7,t46338),(8,t46339)])
theorem t23038_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,7,0,0,6] [] [] t23038 = true := by
  dsimp only [t23038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46335_ok,t46336_ok,t46337_ok,t46338_ok,t46339_ok]
  decide +kernel
def t23037 : CertTree := (.branch false t46330 [(2,t46331),(6,t46332),(7,t46333),(8,t46334)])
theorem t23037_ok : checkTreeNode 11 72 8 [1,3,0,5,7,2,0,0,0,6] [] [] t23037 = true := by
  dsimp only [t23037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46330_ok,t46331_ok,t46332_ok,t46333_ok,t46334_ok]
  decide +kernel
def t23036 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t23036_ok : checkTreeNode 11 72 8 [1,3,7,5,0,2,0,0,0,6] [] [] t23036 = true := by
  decide +kernel
def t23035 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t23035_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,0,0,6] [7] [] t23035 = true := by
  decide +kernel
def t23034 : CertTree := (.branch false t46325 [(2,t46326),(4,t46327),(6,t46328),(7,t46329)])
theorem t23034_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,0,6,7] [] [] t23034 = true := by
  dsimp only [t23034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46325_ok,t46326_ok,t46327_ok,t46328_ok,t46329_ok]
  decide +kernel
def t23033 : CertTree := (.branch false t46320 [(2,t46321),(4,t46322),(6,t46323),(9,t46324)])
theorem t23033_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,7,6,0] [] [] t23033 = true := by
  dsimp only [t23033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46320_ok,t46321_ok,t46322_ok,t46323_ok,t46324_ok]
  decide +kernel
def t23032 : CertTree := (.branch false t46315 [(2,t46316),(4,t46317),(7,t46318),(9,t46319)])
theorem t23032_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,7,0,6,0] [] [] t23032 = true := by
  dsimp only [t23032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46315_ok,t46316_ok,t46317_ok,t46318_ok,t46319_ok]
  decide +kernel
def t23031 : CertTree := (.dual 9998 [(625,p 0x1529492aa94730939441c834618830c2),(208,p 0x1529492a992730839439c834618830c2),(834,p 0xa5284210)] [])
theorem t23031_ok : checkTreeNode 11 72 8 [1,3,0,5,7,2,0,0,6,0] [] [] t23031 = true := by
  decide +kernel
def t23030 : CertTree := (.dual 16 [(1,p 0xa94a4954c939878c520628c3144),(1,p 0xa94a495448398394a),(1,p 0xa94a4953c7398314a),(1,p 0xa94a4913c7398314a),(5,p 0x5294)] [])
theorem t23030_ok : checkTreeNode 11 72 8 [1,3,7,5,0,2,0,0,6,0] [] [] t23030 = true := by
  decide +kernel
def t23029 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t23029_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,0,6,0] [7] [] t23029 = true := by
  decide +kernel
def t23028 : CertTree := (.branch false t46310 [(2,t46311),(4,t46312),(6,t46313),(8,t46314)])
theorem t23028_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,6,0,7] [] [] t23028 = true := by
  dsimp only [t23028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46310_ok,t46311_ok,t46312_ok,t46313_ok,t46314_ok]
  decide +kernel
def t23027 : CertTree := (.branch false t46305 [(2,t46306),(4,t46307),(6,t46308),(9,t46309)])
theorem t23027_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,6,7,0] [] [] t23027 = true := by
  dsimp only [t23027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46305_ok,t46306_ok,t46307_ok,t46308_ok,t46309_ok]
  decide +kernel
def t23026 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t23026_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,7,6,0,0] [] [] t23026 = true := by
  decide +kernel
def t23025 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t23025_ok : checkTreeNode 11 72 8 [1,3,0,5,7,2,0,6,0,0] [] [] t23025 = true := by
  decide +kernel
def t23024 : CertTree := (.dual 16 [(1,p 0xaaa52504c939878c520628c3144),(1,p 0xaaa5250448398394a),(1,p 0xaaa52503c7398314a),(1,p 0x2a52523c7398314a),(5,p 0x5294)] [])
theorem t23024_ok : checkTreeNode 11 72 8 [1,3,7,5,0,2,0,6,0,0] [] [] t23024 = true := by
  decide +kernel
def t23023 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23023_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,0,6,0,0] [7] [] t23023 = true := by
  decide +kernel
def t23022 : CertTree := (.advance 5 7 t46304)
theorem t23022_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,6,0,0,7] [] [] t23022 = true := by
  dsimp only [t23022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46304_ok]
  decide +kernel
def t23021 : CertTree := (.dual 10002 [(233,p 0x1529492a520e29062239483c618830c2),(930,p 0x1529492a4a0e25061e394824418820c2),(232,p 0x152949264a0e21061e314824418820c2),(5582,p 0x5294)] [])
theorem t23021_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,6,0,7,0] [] [] t23021 = true := by
  decide +kernel
def t23020 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t23020_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,6,7,0,0] [] [] t23020 = true := by
  decide +kernel
def t23019 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t23019_ok : checkTreeNode 11 72 8 [1,3,0,5,7,2,6,0,0,0] [] [] t23019 = true := by
  decide +kernel
def t23018 : CertTree := (.dual 9999 [(667,p 0xaaaa94838941878e520528c2944),(666,p 0x55554a41c420c3c72902946),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t23018_ok : checkTreeNode 11 72 8 [1,3,7,5,0,2,6,0,0,0] [] [] t23018 = true := by
  decide +kernel
def t23017 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t23017_ok : checkTreeNode 11 72 8 [1,3,0,5,0,2,6,0,0,0] [7] [] t23017 = true := by
  decide +kernel
def t8904 : CertTree := (.branch false t23035 [(2,t23036),(4,t23037),(6,t23038),(7,t23039),(8,t23040)])
theorem t8904_ok : checkTreeNode 11 72 7 [1,3,0,5,0,2,0,0,0,6] [] [] t8904 = true := by
  dsimp only [t8904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23035_ok,t23036_ok,t23037_ok,t23038_ok,t23039_ok,t23040_ok]
  decide +kernel
def t8903 : CertTree := (.branch false t23029 [(2,t23030),(4,t23031),(6,t23032),(7,t23033),(9,t23034)])
theorem t8903_ok : checkTreeNode 11 72 7 [1,3,0,5,0,2,0,0,6,0] [] [] t8903 = true := by
  dsimp only [t8903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23029_ok,t23030_ok,t23031_ok,t23032_ok,t23033_ok,t23034_ok]
  decide +kernel
def t8902 : CertTree := (.branch false t23023 [(2,t23024),(4,t23025),(6,t23026),(8,t23027),(9,t23028)])
theorem t8902_ok : checkTreeNode 11 72 7 [1,3,0,5,0,2,0,6,0,0] [] [] t8902 = true := by
  dsimp only [t8902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23023_ok,t23024_ok,t23025_ok,t23026_ok,t23027_ok,t23028_ok]
  decide +kernel
def t8901 : CertTree := (.branch false t23017 [(2,t23018),(4,t23019),(7,t23020),(8,t23021),(9,t23022)])
theorem t8901_ok : checkTreeNode 11 72 7 [1,3,0,5,0,2,6,0,0,0] [] [] t8901 = true := by
  dsimp only [t8901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23017_ok,t23018_ok,t23019_ok,t23020_ok,t23021_ok,t23022_ok]
  decide +kernel
def t8900 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t8900_ok : checkTreeNode 11 72 7 [1,3,0,5,6,2,0,0,0,0] [] [] t8900 = true := by
  decide +kernel
def t8899 : CertTree := (.dual 16 [(1,p 0x155554c939878c520628c3144),(1,p 0x15555448398394a),(1,p 0x155553c7398314a),(1,p 0x155513c7398314a),(5,p 0x5294)] [])
theorem t8899_ok : checkTreeNode 11 72 7 [1,3,6,5,0,2,0,0,0,0] [] [] t8899 = true := by
  decide +kernel
def t8898 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t8898_ok : checkTreeNode 11 72 7 [1,3,0,5,0,2,0,0,0,0] [6] [] t8898 = true := by
  decide +kernel
def t2686 : CertTree := (.branch false t8898 [(2,t8899),(4,t8900),(6,t8901),(7,t8902),(8,t8903),(9,t8904)])
theorem t2686_ok : checkTreeNode 11 72 6 [1,3,0,5,0,2,0,0,0,0] [] [] t2686 = true := by
  dsimp only [t2686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8898_ok,t8899_ok,t8900_ok,t8901_ok,t8902_ok,t8903_ok,t8904_ok]
  decide +kernel
end Pure11L72
