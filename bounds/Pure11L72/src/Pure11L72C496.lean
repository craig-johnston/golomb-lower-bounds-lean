import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230074 : CertTree := (.conflictDup 2 6 6 10)
theorem t230074_ok : checkTreeNode 11 72 18 [1,5,8,17,3,4,11,9,10,2] [16] [] t230074 = true := by
  decide +kernel
def t230073 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230073_ok : checkTreeNode 11 72 18 [1,5,8,0,3,4,11,9,10,2] [17,16] [] t230073 = true := by
  decide +kernel
def t229170 : CertTree := (.conflictDup 3 5 7 9)
theorem t229170_ok : checkTreeNode 11 72 17 [1,5,8,16,3,4,11,9,10,2] [] [] t229170 = true := by
  decide +kernel
def t229169 : CertTree := (.branch false t230073 [(3,t230074)])
theorem t229169_ok : checkTreeNode 11 72 17 [1,5,8,0,3,4,11,9,10,2] [16] [] t229169 = true := by
  dsimp only [t229169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230073_ok,t230074_ok]
  decide +kernel
def t227059 : CertTree := (.conflictDup 1 3 7 9)
theorem t227059_ok : checkTreeNode 11 72 16 [1,5,15,11,3,4,9,12,8,2] [] [] t227059 = true := by
  decide +kernel
def t227058 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t227058_ok : checkTreeNode 11 72 16 [1,5,0,11,3,4,9,12,8,2] [15] [] t227058 = true := by
  decide +kernel
def t227057 : CertTree := (.conflictDup 0 3 7 10)
theorem t227057_ok : checkTreeNode 11 72 16 [1,5,15,9,3,4,13,11,8,2] [14] [] t227057 = true := by
  decide +kernel
def t227056 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227056_ok : checkTreeNode 11 72 16 [1,5,0,9,3,4,13,11,8,2] [15,14] [] t227056 = true := by
  decide +kernel
def t227055 : CertTree := (.conflictDup 0 3 7 10)
theorem t227055_ok : checkTreeNode 11 72 16 [1,5,15,9,3,4,10,8,11,2] [] [] t227055 = true := by
  decide +kernel
def t227054 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227054_ok : checkTreeNode 11 72 16 [1,5,0,9,3,4,10,8,11,2] [15] [] t227054 = true := by
  decide +kernel
def t227053 : CertTree := (.branch false t229169 [(3,t229170)])
theorem t227053_ok : checkTreeNode 11 72 16 [1,5,8,0,3,4,11,9,10,2] [] [] t227053 = true := by
  dsimp only [t227053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229169_ok,t229170_ok]
  decide +kernel
def t223051 : CertTree := (.conflictDup 3 6 7 10)
theorem t223051_ok : checkTreeNode 11 72 15 [1,5,12,14,3,4,9,11,8,2] [] [] t223051 = true := by
  decide +kernel
def t223050 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t223050_ok : checkTreeNode 11 72 15 [1,5,12,0,3,4,9,11,8,2] [14] [] t223050 = true := by
  decide +kernel
def t223049 : CertTree := (.branch false t227058 [(2,t227059)])
theorem t223049_ok : checkTreeNode 11 72 15 [1,5,0,11,3,4,9,12,8,2] [] [] t223049 = true := by
  dsimp only [t223049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227058_ok,t227059_ok]
  decide +kernel
def t223048 : CertTree := (.conflictDup 1 3 7 9)
theorem t223048_ok : checkTreeNode 11 72 15 [1,5,14,9,3,4,13,11,8,2] [] [] t223048 = true := by
  decide +kernel
def t223047 : CertTree := (.branch false t227056 [(2,t227057)])
theorem t223047_ok : checkTreeNode 11 72 15 [1,5,0,9,3,4,13,11,8,2] [14] [] t223047 = true := by
  dsimp only [t223047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227056_ok,t227057_ok]
  decide +kernel
def t223046 : CertTree := (.conflictDup 2 4 7 10)
theorem t223046_ok : checkTreeNode 11 72 15 [1,5,14,9,3,4,11,13,8,2] [] [] t223046 = true := by
  decide +kernel
def t223045 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t223045_ok : checkTreeNode 11 72 15 [1,5,0,9,3,4,11,13,8,2] [14] [] t223045 = true := by
  decide +kernel
def t223044 : CertTree := (.branch false t227054 [(2,t227055)])
theorem t223044_ok : checkTreeNode 11 72 15 [1,5,0,9,3,4,10,8,11,2] [] [] t223044 = true := by
  dsimp only [t223044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227054_ok,t227055_ok]
  decide +kernel
def t223043 : CertTree := (.conflictDup 1 3 7 9)
theorem t223043_ok : checkTreeNode 11 72 15 [1,5,14,13,3,4,8,10,9,2] [] [] t223043 = true := by
  decide +kernel
def t223042 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223042_ok : checkTreeNode 11 72 15 [1,5,0,13,3,4,8,10,9,2] [14] [] t223042 = true := by
  decide +kernel
def t223041 : CertTree := (.conflictDup 1 3 7 9)
theorem t223041_ok : checkTreeNode 11 72 15 [1,5,14,8,3,4,13,9,10,2] [] [] t223041 = true := by
  decide +kernel
def t223040 : CertTree := (.dual 13 [(1,p 0x3c618830c2)] [])
theorem t223040_ok : checkTreeNode 11 72 15 [1,5,0,8,3,4,13,9,10,2] [14] [] t223040 = true := by
  decide +kernel
def t223039 : CertTree := (.advance 5 7 t227053)
theorem t223039_ok : checkTreeNode 11 72 15 [1,5,8,0,3,4,11,9,10,2] [] [] t223039 = true := by
  dsimp only [t223039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227053_ok]
  decide +kernel
def t223038 : CertTree := (.conflictDup 4 6 6 8)
theorem t223038_ok : checkTreeNode 11 72 15 [1,9,0,4,3,14,12,5,6,2] [] [] t223038 = true := by
  decide +kernel
def t223037 : CertTree := (.conflictDup 1 3 6 9)
theorem t223037_ok : checkTreeNode 11 72 15 [1,9,14,4,3,0,12,5,6,2] [] [] t223037 = true := by
  decide +kernel
def t223036 : CertTree := (.dual 1 [] [])
theorem t223036_ok : checkTreeNode 11 72 15 [1,9,0,4,3,0,12,5,6,2] [14] [] t223036 = true := by
  decide +kernel
def t223035 : CertTree := (.conflictDup 1 4 6 9)
theorem t223035_ok : checkTreeNode 11 72 15 [1,9,12,4,3,0,14,5,6,2] [] [] t223035 = true := by
  decide +kernel
def t223034 : CertTree := (.conflictDup 1 3 3 6)
theorem t223034_ok : checkTreeNode 11 72 15 [1,9,12,4,3,14,0,5,6,2] [] [] t223034 = true := by
  decide +kernel
def t223033 : CertTree := (.dual 1 [] [])
theorem t223033_ok : checkTreeNode 11 72 15 [1,9,12,4,3,0,0,5,6,2] [14] [] t223033 = true := by
  decide +kernel
def t223032 : CertTree := (.conflictDup 0 3 6 10)
theorem t223032_ok : checkTreeNode 11 72 15 [1,8,14,4,3,13,6,5,10,2] [] [] t223032 = true := by
  decide +kernel
def t223031 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223031_ok : checkTreeNode 11 72 15 [1,8,0,4,3,13,6,5,10,2] [14] [] t223031 = true := by
  decide +kernel
def t213645 : CertTree := (.branch false t223050 [(3,t223051)])
theorem t213645_ok : checkTreeNode 11 72 14 [1,5,12,0,3,4,9,11,8,2] [] [] t213645 = true := by
  dsimp only [t213645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223050_ok,t223051_ok]
  decide +kernel
def t213644 : CertTree := (.advance 3 5 t223049)
theorem t213644_ok : checkTreeNode 11 72 14 [1,5,0,11,3,4,9,12,8,2] [] [] t213644 = true := by
  dsimp only [t213644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223049_ok]
  decide +kernel
def t213643 : CertTree := (.branch false t223047 [(2,t223048)])
theorem t213643_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,13,11,8,2] [] [] t213643 = true := by
  dsimp only [t213643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223047_ok,t223048_ok]
  decide +kernel
def t213642 : CertTree := (.conflictDup 0 3 7 9)
theorem t213642_ok : checkTreeNode 11 72 14 [1,5,13,9,3,4,0,11,8,2] [] [] t213642 = true := by
  decide +kernel
def t213641 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t213641_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,0,11,8,2] [13] [] t213641 = true := by
  decide +kernel
def t213640 : CertTree := (.branch false t223045 [(2,t223046)])
theorem t213640_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,11,13,8,2] [] [] t213640 = true := by
  dsimp only [t213640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223045_ok,t223046_ok]
  decide +kernel
def t213639 : CertTree := (.conflictDup 1 3 4 7)
theorem t213639_ok : checkTreeNode 11 72 14 [1,5,13,9,3,4,11,0,8,2] [] [] t213639 = true := by
  decide +kernel
def t213638 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213638_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,11,0,8,2] [13] [] t213638 = true := by
  decide +kernel
def t213637 : CertTree := (.conflictDup 5 7 7 9)
theorem t213637_ok : checkTreeNode 11 72 14 [1,5,10,0,3,4,13,8,9,2] [12] [] t213637 = true := by
  decide +kernel
def t213636 : CertTree := (.conflictDup 0 3 3 5)
theorem t213636_ok : checkTreeNode 11 72 14 [1,5,10,13,3,4,0,8,9,2] [12] [] t213636 = true := by
  decide +kernel
def t213635 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t213635_ok : checkTreeNode 11 72 14 [1,5,10,0,3,4,0,8,9,2] [13,12] [] t213635 = true := by
  decide +kernel
def t213634 : CertTree := (.advance 5 7 t223044)
theorem t213634_ok : checkTreeNode 11 72 14 [1,5,0,9,3,4,10,8,11,2] [] [] t213634 = true := by
  dsimp only [t213634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223044_ok]
  decide +kernel
def t213633 : CertTree := (.branch false t223042 [(2,t223043)])
theorem t213633_ok : checkTreeNode 11 72 14 [1,5,0,13,3,4,8,10,9,2] [] [] t213633 = true := by
  dsimp only [t213633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223042_ok,t223043_ok]
  decide +kernel
def t213632 : CertTree := (.conflictDup 0 3 7 9)
theorem t213632_ok : checkTreeNode 11 72 14 [1,5,13,0,3,4,8,10,9,2] [] [] t213632 = true := by
  decide +kernel
def t213631 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t213631_ok : checkTreeNode 11 72 14 [1,5,0,0,3,4,8,10,9,2] [13] [] t213631 = true := by
  decide +kernel
def t213630 : CertTree := (.branch false t223040 [(2,t223041)])
theorem t213630_ok : checkTreeNode 11 72 14 [1,5,0,8,3,4,13,9,10,2] [] [] t213630 = true := by
  dsimp only [t213630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223040_ok,t223041_ok]
  decide +kernel
def t213629 : CertTree := (.conflictDup 2 4 7 10)
theorem t213629_ok : checkTreeNode 11 72 14 [1,5,13,8,3,4,0,9,10,2] [] [] t213629 = true := by
  decide +kernel
def t213628 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t213628_ok : checkTreeNode 11 72 14 [1,5,0,8,3,4,0,9,10,2] [13] [] t213628 = true := by
  decide +kernel
def t213627 : CertTree := (.advance 0 3 t223039)
theorem t213627_ok : checkTreeNode 11 72 14 [1,5,8,0,3,4,11,9,10,2] [] [] t213627 = true := by
  dsimp only [t213627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223039_ok]
  decide +kernel
def t213626 : CertTree := (.branch false t223036 [(2,t223037),(5,t223038)])
theorem t213626_ok : checkTreeNode 11 72 14 [1,9,0,4,3,0,12,5,6,2] [] [] t213626 = true := by
  dsimp only [t213626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223036_ok,t223037_ok,t223038_ok]
  decide +kernel
def t213625 : CertTree := (.branch false t223033 [(5,t223034),(6,t223035)])
theorem t213625_ok : checkTreeNode 11 72 14 [1,9,12,4,3,0,0,5,6,2] [] [] t213625 = true := by
  dsimp only [t213625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223033_ok,t223034_ok,t223035_ok]
  decide +kernel
def t213624 : CertTree := (.branch false t223031 [(2,t223032)])
theorem t213624_ok : checkTreeNode 11 72 14 [1,8,0,4,3,13,6,5,10,2] [] [] t213624 = true := by
  dsimp only [t213624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223031_ok,t223032_ok]
  decide +kernel
def t213623 : CertTree := (.conflictDup 2 4 7 10)
theorem t213623_ok : checkTreeNode 11 72 14 [1,8,13,4,3,0,6,5,10,2] [] [] t213623 = true := by
  decide +kernel
def t213622 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213622_ok : checkTreeNode 11 72 14 [1,8,0,4,3,0,6,5,10,2] [13] [] t213622 = true := by
  decide +kernel
def t194869 : CertTree := (.conflictDup 4 7 7 10)
theorem t194869_ok : checkTreeNode 11 72 13 [1,9,5,0,3,4,12,11,6,2] [] [] t194869 = true := by
  decide +kernel
def t194868 : CertTree := (.conflictDup 3 6 7 10)
theorem t194868_ok : checkTreeNode 11 72 13 [1,9,5,12,3,4,0,11,6,2] [] [] t194868 = true := by
  decide +kernel
def t194867 : CertTree := (.dual 3 [(1,p 0x1e39cc1ce5162106)] [])
theorem t194867_ok : checkTreeNode 11 72 13 [1,9,5,0,3,4,0,11,6,2] [12] [] t194867 = true := by
  decide +kernel
def t194866 : CertTree := (.conflictDup 3 6 7 10)
theorem t194866_ok : checkTreeNode 11 72 13 [1,5,0,12,3,4,11,9,8,2] [] [] t194866 = true := by
  decide +kernel
def t194865 : CertTree := (.conflictDup 1 3 7 9)
theorem t194865_ok : checkTreeNode 11 72 13 [1,5,12,0,3,4,11,9,8,2] [] [] t194865 = true := by
  decide +kernel
def t194864 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t194864_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,11,9,8,2] [12] [] t194864 = true := by
  decide +kernel
def t194863 : CertTree := (.conflictDup 4 7 7 10)
theorem t194863_ok : checkTreeNode 11 72 13 [1,5,0,11,3,4,12,9,8,2] [] [] t194863 = true := by
  decide +kernel
def t194862 : CertTree := (.conflictDup 1 3 7 9)
theorem t194862_ok : checkTreeNode 11 72 13 [1,5,12,11,3,4,0,9,8,2] [] [] t194862 = true := by
  decide +kernel
def t194861 : CertTree := (.dual 3 [(1,p 0x3c739839ca1c318818c2)] [])
theorem t194861_ok : checkTreeNode 11 72 13 [1,5,0,11,3,4,0,9,8,2] [12] [] t194861 = true := by
  decide +kernel
def t194860 : CertTree := (.conflictDup 3 6 7 9)
theorem t194860_ok : checkTreeNode 11 72 13 [1,5,0,12,3,4,9,11,8,2] [] [] t194860 = true := by
  decide +kernel
def t194859 : CertTree := (.advance 5 7 t213645)
theorem t194859_ok : checkTreeNode 11 72 13 [1,5,12,0,3,4,9,11,8,2] [] [] t194859 = true := by
  dsimp only [t194859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213645_ok]
  decide +kernel
def t194858 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t194858_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,9,11,8,2] [12] [] t194858 = true := by
  decide +kernel
def t194857 : CertTree := (.advance 5 7 t213644)
theorem t194857_ok : checkTreeNode 11 72 13 [1,5,0,11,3,4,9,12,8,2] [] [] t194857 = true := by
  dsimp only [t194857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213644_ok]
  decide +kernel
def t194856 : CertTree := (.conflictDup 0 3 3 6)
theorem t194856_ok : checkTreeNode 11 72 13 [1,5,12,11,3,4,9,0,8,2] [] [] t194856 = true := by
  decide +kernel
def t194855 : CertTree := (.dual 4 [(1,p 0x22420e1c318818c2),(1,p 0x44841c18c6)] [])
theorem t194855_ok : checkTreeNode 11 72 13 [1,5,0,11,3,4,9,0,8,2] [12] [] t194855 = true := by
  decide +kernel
def t194854 : CertTree := (.branch false t213641 [(2,t213642),(6,t213643)])
theorem t194854_ok : checkTreeNode 11 72 13 [1,5,0,9,3,4,0,11,8,2] [] [] t194854 = true := by
  dsimp only [t194854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213641_ok,t213642_ok,t213643_ok]
  decide +kernel
def t194853 : CertTree := (.branch false t213638 [(2,t213639),(7,t213640)])
theorem t194853_ok : checkTreeNode 11 72 13 [1,5,0,9,3,4,11,0,8,2] [] [] t194853 = true := by
  dsimp only [t194853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213638_ok,t213639_ok,t213640_ok]
  decide +kernel
def t194852 : CertTree := (.conflictDup 4 7 7 9)
theorem t194852_ok : checkTreeNode 11 72 13 [1,5,9,0,3,4,12,11,8,2] [] [] t194852 = true := by
  decide +kernel
def t194851 : CertTree := (.conflictDup 2 4 7 10)
theorem t194851_ok : checkTreeNode 11 72 13 [1,5,9,12,3,4,0,11,8,2] [] [] t194851 = true := by
  decide +kernel
def t194850 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t194850_ok : checkTreeNode 11 72 13 [1,5,9,0,3,4,0,11,8,2] [12] [] t194850 = true := by
  decide +kernel
def t194849 : CertTree := (.conflictDup 4 7 7 10)
theorem t194849_ok : checkTreeNode 11 72 13 [1,5,10,0,3,4,12,8,9,2] [] [] t194849 = true := by
  decide +kernel
def t194848 : CertTree := (.conflictDup 3 6 7 10)
theorem t194848_ok : checkTreeNode 11 72 13 [1,5,10,12,3,4,0,8,9,2] [] [] t194848 = true := by
  decide +kernel
def t194847 : CertTree := (.branch false t213635 [(3,t213636),(6,t213637)])
theorem t194847_ok : checkTreeNode 11 72 13 [1,5,10,0,3,4,0,8,9,2] [12] [] t194847 = true := by
  dsimp only [t194847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213635_ok,t213636_ok,t213637_ok]
  decide +kernel
def t194846 : CertTree := (.advance 8 10 t213634)
theorem t194846_ok : checkTreeNode 11 72 13 [1,5,0,9,3,4,10,8,11,2] [] [] t194846 = true := by
  dsimp only [t194846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213634_ok]
  decide +kernel
def t194845 : CertTree := (.branch false t213631 [(2,t213632),(3,t213633)])
theorem t194845_ok : checkTreeNode 11 72 13 [1,5,0,0,3,4,8,10,9,2] [] [] t194845 = true := by
  dsimp only [t194845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213631_ok,t213632_ok,t213633_ok]
  decide +kernel
def t194844 : CertTree := (.branch false t213628 [(2,t213629),(6,t213630)])
theorem t194844_ok : checkTreeNode 11 72 13 [1,5,0,8,3,4,0,9,10,2] [] [] t194844 = true := by
  dsimp only [t194844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213628_ok,t213629_ok,t213630_ok]
  decide +kernel
def t194843 : CertTree := (.conflictDup 5 7 8 10)
theorem t194843_ok : checkTreeNode 11 72 13 [1,5,0,8,3,4,10,9,12,2] [] [] t194843 = true := by
  decide +kernel
def t194842 : CertTree := (.conflictDup 2 5 5 8)
theorem t194842_ok : checkTreeNode 11 72 13 [1,5,12,8,3,4,10,9,0,2] [] [] t194842 = true := by
  decide +kernel
def t194841 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194841_ok : checkTreeNode 11 72 13 [1,5,0,8,3,4,10,9,0,2] [12] [] t194841 = true := by
  decide +kernel
def t194840 : CertTree := (.conflictDup 3 7 7 10)
theorem t194840_ok : checkTreeNode 11 72 13 [1,5,0,8,3,4,9,10,12,2] [] [] t194840 = true := by
  decide +kernel
def t194839 : CertTree := (.conflictDup 2 5 5 8)
theorem t194839_ok : checkTreeNode 11 72 13 [1,5,12,8,3,4,9,10,0,2] [] [] t194839 = true := by
  decide +kernel
def t194838 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194838_ok : checkTreeNode 11 72 13 [1,5,0,8,3,4,9,10,0,2] [12] [] t194838 = true := by
  decide +kernel
def t194837 : CertTree := (.conflictDup 4 7 7 9)
theorem t194837_ok : checkTreeNode 11 72 13 [1,5,8,0,3,4,12,10,9,2] [] [] t194837 = true := by
  decide +kernel
def t194836 : CertTree := (.conflictDup 3 6 7 9)
theorem t194836_ok : checkTreeNode 11 72 13 [1,5,8,12,3,4,0,10,9,2] [] [] t194836 = true := by
  decide +kernel
def t194835 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t194835_ok : checkTreeNode 11 72 13 [1,5,8,0,3,4,0,10,9,2] [12] [] t194835 = true := by
  decide +kernel
def t194834 : CertTree := (.advance 1 3 t213627)
theorem t194834_ok : checkTreeNode 11 72 13 [1,5,8,0,3,4,11,9,10,2] [] [] t194834 = true := by
  dsimp only [t194834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213627_ok]
  decide +kernel
def t194833 : CertTree := (.advance 7 10 t213626)
theorem t194833_ok : checkTreeNode 11 72 13 [1,9,0,4,3,0,12,5,6,2] [] [] t194833 = true := by
  dsimp only [t194833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213626_ok]
  decide +kernel
def t194832 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194832_ok : checkTreeNode 11 72 13 [1,9,0,4,3,12,0,5,6,2] [] [] t194832 = true := by
  decide +kernel
def t194831 : CertTree := (.advance 7 10 t213625)
theorem t194831_ok : checkTreeNode 11 72 13 [1,9,12,4,3,0,0,5,6,2] [] [] t194831 = true := by
  dsimp only [t194831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213625_ok]
  decide +kernel
def t194830 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194830_ok : checkTreeNode 11 72 13 [1,9,0,4,3,0,0,5,6,2] [12] [] t194830 = true := by
  decide +kernel
def t194829 : CertTree := (.branch false t213622 [(2,t213623),(5,t213624)])
theorem t194829_ok : checkTreeNode 11 72 13 [1,8,0,4,3,0,6,5,10,2] [] [] t194829 = true := by
  dsimp only [t194829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213622_ok,t213623_ok,t213624_ok]
  decide +kernel
def t194828 : CertTree := (.conflictDup 4 7 7 10)
theorem t194828_ok : checkTreeNode 11 72 13 [1,8,0,4,3,10,6,5,12,2] [] [] t194828 = true := by
  decide +kernel
def t194827 : CertTree := (.conflictDup 0 3 5 8)
theorem t194827_ok : checkTreeNode 11 72 13 [1,8,12,4,3,10,6,5,0,2] [] [] t194827 = true := by
  decide +kernel
def t194826 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194826_ok : checkTreeNode 11 72 13 [1,8,0,4,3,10,6,5,0,2] [12] [] t194826 = true := by
  decide +kernel
def t194825 : CertTree := (.conflictDup 2 4 8 10)
theorem t194825_ok : checkTreeNode 11 72 13 [1,8,10,4,3,0,6,5,12,2] [] [] t194825 = true := by
  decide +kernel
def t194824 : CertTree := (.conflictDup 0 4 5 8)
theorem t194824_ok : checkTreeNode 11 72 13 [1,8,10,4,3,12,6,5,0,2] [] [] t194824 = true := by
  decide +kernel
def t194823 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t194823_ok : checkTreeNode 11 72 13 [1,8,10,4,3,0,6,5,0,2] [12] [] t194823 = true := by
  decide +kernel
def t166054 : CertTree := (.branch false t194867 [(3,t194868),(6,t194869)])
theorem t166054_ok : checkTreeNode 11 72 12 [1,9,5,0,3,4,0,11,6,2] [] [] t166054 = true := by
  dsimp only [t166054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194867_ok,t194868_ok,t194869_ok]
  decide +kernel
def t166053 : CertTree := (.conflictDup 0 3 5 7)
theorem t166053_ok : checkTreeNode 11 72 12 [1,9,5,0,3,4,11,0,6,2] [] [] t166053 = true := by
  decide +kernel
def t166052 : CertTree := (.conflictDup 1 3 3 5)
theorem t166052_ok : checkTreeNode 11 72 12 [1,9,5,11,3,4,0,0,6,2] [] [] t166052 = true := by
  decide +kernel
def t166051 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t166051_ok : checkTreeNode 11 72 12 [1,9,5,0,3,4,0,0,6,2] [11] [] t166051 = true := by
  decide +kernel
def t166050 : CertTree := (.conflictDup 4 7 7 10)
theorem t166050_ok : checkTreeNode 11 72 12 [1,8,5,0,3,4,11,6,10,2] [] [] t166050 = true := by
  decide +kernel
def t166049 : CertTree := (.conflictDup 3 6 7 10)
theorem t166049_ok : checkTreeNode 11 72 12 [1,8,5,11,3,4,0,6,10,2] [] [] t166049 = true := by
  decide +kernel
def t166048 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a2106)] [])
theorem t166048_ok : checkTreeNode 11 72 12 [1,8,5,0,3,4,0,6,10,2] [11] [] t166048 = true := by
  decide +kernel
def t166047 : CertTree := (.branch false t194864 [(2,t194865),(3,t194866)])
theorem t166047_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,11,9,8,2] [] [] t166047 = true := by
  dsimp only [t166047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194864_ok,t194865_ok,t194866_ok]
  decide +kernel
def t166046 : CertTree := (.branch false t194861 [(2,t194862),(6,t194863)])
theorem t166046_ok : checkTreeNode 11 72 12 [1,5,0,11,3,4,0,9,8,2] [] [] t166046 = true := by
  dsimp only [t166046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194861_ok,t194862_ok,t194863_ok]
  decide +kernel
def t166045 : CertTree := (.conflictDup 0 3 7 9)
theorem t166045_ok : checkTreeNode 11 72 12 [1,5,11,0,3,4,0,9,8,2] [] [] t166045 = true := by
  decide +kernel
def t166044 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t166044_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,0,9,8,2] [11] [] t166044 = true := by
  decide +kernel
def t166043 : CertTree := (.branch false t194858 [(2,t194859),(3,t194860)])
theorem t166043_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,9,11,8,2] [] [] t166043 = true := by
  dsimp only [t166043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194858_ok,t194859_ok,t194860_ok]
  decide +kernel
def t166042 : CertTree := (.branch false t194855 [(2,t194856),(7,t194857)])
theorem t166042_ok : checkTreeNode 11 72 12 [1,5,0,11,3,4,9,0,8,2] [] [] t166042 = true := by
  dsimp only [t166042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194855_ok,t194856_ok,t194857_ok]
  decide +kernel
def t166041 : CertTree := (.conflictDup 1 3 4 7)
theorem t166041_ok : checkTreeNode 11 72 12 [1,5,11,0,3,4,9,0,8,2] [] [] t166041 = true := by
  decide +kernel
def t166040 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t166040_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,9,0,8,2] [11] [] t166040 = true := by
  decide +kernel
def t166039 : CertTree := (.advance 3 5 t194854)
theorem t166039_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,0,11,8,2] [] [] t166039 = true := by
  dsimp only [t166039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194854_ok]
  decide +kernel
def t166038 : CertTree := (.advance 3 5 t194853)
theorem t166038_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,11,0,8,2] [] [] t166038 = true := by
  dsimp only [t166038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194853_ok]
  decide +kernel
def t166037 : CertTree := (.conflictDup 1 3 3 6)
theorem t166037_ok : checkTreeNode 11 72 12 [1,5,11,9,3,4,0,0,8,2] [] [] t166037 = true := by
  decide +kernel
def t166036 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x133c739818c6)] [])
theorem t166036_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,0,0,8,2] [11] [] t166036 = true := by
  decide +kernel
def t166035 : CertTree := (.branch false t194850 [(3,t194851),(6,t194852)])
theorem t166035_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,0,11,8,2] [] [] t166035 = true := by
  dsimp only [t166035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194850_ok,t194851_ok,t194852_ok]
  decide +kernel
def t166034 : CertTree := (.conflictDup 0 3 5 7)
theorem t166034_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,11,0,8,2] [] [] t166034 = true := by
  decide +kernel
def t166033 : CertTree := (.conflictDup 1 3 3 5)
theorem t166033_ok : checkTreeNode 11 72 12 [1,5,9,11,3,4,0,0,8,2] [] [] t166033 = true := by
  decide +kernel
def t166032 : CertTree := (.dual 2 [(1,p 0x113c73982908)] [])
theorem t166032_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,0,0,8,2] [11] [] t166032 = true := by
  decide +kernel
def t166031 : CertTree := (.branch false t194847 [(3,t194848),(6,t194849)])
theorem t166031_ok : checkTreeNode 11 72 12 [1,5,10,0,3,4,0,8,9,2] [] [] t166031 = true := by
  dsimp only [t166031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194847_ok,t194848_ok,t194849_ok]
  decide +kernel
def t166030 : CertTree := (.conflictDup 3 6 7 9)
theorem t166030_ok : checkTreeNode 11 72 12 [1,5,0,11,3,4,9,8,10,2] [] [] t166030 = true := by
  decide +kernel
def t166029 : CertTree := (.conflictDup 0 3 6 8)
theorem t166029_ok : checkTreeNode 11 72 12 [1,5,11,0,3,4,9,8,10,2] [] [] t166029 = true := by
  decide +kernel
def t166028 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t166028_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,9,8,10,2] [11] [] t166028 = true := by
  decide +kernel
def t166027 : CertTree := (.advance 3 5 t194846)
theorem t166027_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,10,8,11,2] [] [] t166027 = true := by
  dsimp only [t166027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194846_ok]
  decide +kernel
def t166026 : CertTree := (.conflictDup 1 4 4 8)
theorem t166026_ok : checkTreeNode 11 72 12 [1,5,11,9,3,4,10,8,0,2] [] [] t166026 = true := by
  decide +kernel
def t166025 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166025_ok : checkTreeNode 11 72 12 [1,5,0,9,3,4,10,8,0,2] [11] [] t166025 = true := by
  decide +kernel
def t166024 : CertTree := (.conflictDup 4 7 7 9)
theorem t166024_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,11,8,10,2] [] [] t166024 = true := by
  decide +kernel
def t166023 : CertTree := (.conflictDup 2 4 7 10)
theorem t166023_ok : checkTreeNode 11 72 12 [1,5,9,11,3,4,0,8,10,2] [] [] t166023 = true := by
  decide +kernel
def t166022 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a2106)] [])
theorem t166022_ok : checkTreeNode 11 72 12 [1,5,9,0,3,4,0,8,10,2] [11] [] t166022 = true := by
  decide +kernel
def t166021 : CertTree := (.conflictDup 3 5 8 10)
theorem t166021_ok : checkTreeNode 11 72 12 [1,5,9,10,3,4,0,8,11,2] [] [] t166021 = true := by
  decide +kernel
def t166020 : CertTree := (.conflictDup 2 4 6 8)
theorem t166020_ok : checkTreeNode 11 72 12 [1,5,9,10,3,4,11,8,0,2] [] [] t166020 = true := by
  decide +kernel
def t166019 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t166019_ok : checkTreeNode 11 72 12 [1,5,9,10,3,4,0,8,0,2] [11] [] t166019 = true := by
  decide +kernel
def t166018 : CertTree := (.advance 5 7 t194845)
theorem t166018_ok : checkTreeNode 11 72 12 [1,5,0,0,3,4,8,10,9,2] [] [] t166018 = true := by
  dsimp only [t166018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194845_ok]
  decide +kernel
def t166017 : CertTree := (.advance 8 10 t194844)
theorem t166017_ok : checkTreeNode 11 72 12 [1,5,0,8,3,4,0,9,10,2] [] [] t166017 = true := by
  dsimp only [t166017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194844_ok]
  decide +kernel
def t166016 : CertTree := (.branch false t194841 [(2,t194842),(8,t194843)])
theorem t166016_ok : checkTreeNode 11 72 12 [1,5,0,8,3,4,10,9,0,2] [] [] t166016 = true := by
  dsimp only [t166016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194841_ok,t194842_ok,t194843_ok]
  decide +kernel
def t166015 : CertTree := (.branch false t194838 [(2,t194839),(8,t194840)])
theorem t166015_ok : checkTreeNode 11 72 12 [1,5,0,8,3,4,9,10,0,2] [] [] t166015 = true := by
  dsimp only [t166015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194838_ok,t194839_ok,t194840_ok]
  decide +kernel
def t166014 : CertTree := (.branch false t194835 [(3,t194836),(6,t194837)])
theorem t166014_ok : checkTreeNode 11 72 12 [1,5,8,0,3,4,0,10,9,2] [] [] t166014 = true := by
  dsimp only [t166014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194835_ok,t194836_ok,t194837_ok]
  decide +kernel
def t166013 : CertTree := (.advance 8 10 t194834)
theorem t166013_ok : checkTreeNode 11 72 12 [1,5,8,0,3,4,11,9,10,2] [] [] t166013 = true := by
  dsimp only [t166013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194834_ok]
  decide +kernel
def t166012 : CertTree := (.conflictDup 2 4 7 9)
theorem t166012_ok : checkTreeNode 11 72 12 [1,5,8,11,3,4,0,9,10,2] [] [] t166012 = true := by
  decide +kernel
def t166011 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t166011_ok : checkTreeNode 11 72 12 [1,5,8,0,3,4,0,9,10,2] [11] [] t166011 = true := by
  decide +kernel
def t166010 : CertTree := (.branch false t194830 [(2,t194831),(5,t194832),(6,t194833)])
theorem t166010_ok : checkTreeNode 11 72 12 [1,9,0,4,3,0,0,5,6,2] [] [] t166010 = true := by
  dsimp only [t166010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194830_ok,t194831_ok,t194832_ok,t194833_ok]
  decide +kernel
def t166009 : CertTree := (.advance 8 10 t194829)
theorem t166009_ok : checkTreeNode 11 72 12 [1,8,0,4,3,0,6,5,10,2] [] [] t166009 = true := by
  dsimp only [t166009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194829_ok]
  decide +kernel
def t166008 : CertTree := (.branch false t194826 [(2,t194827),(8,t194828)])
theorem t166008_ok : checkTreeNode 11 72 12 [1,8,0,4,3,10,6,5,0,2] [] [] t166008 = true := by
  dsimp only [t166008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194826_ok,t194827_ok,t194828_ok]
  decide +kernel
def t166007 : CertTree := (.branch false t194823 [(5,t194824),(8,t194825)])
theorem t166007_ok : checkTreeNode 11 72 12 [1,8,10,4,3,0,6,5,0,2] [] [] t166007 = true := by
  dsimp only [t166007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194823_ok,t194824_ok,t194825_ok]
  decide +kernel
def t129458 : CertTree := (.conflictDup 4 7 7 10)
theorem t129458_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,10,9,6,2] [] [] t129458 = true := by
  decide +kernel
def t129457 : CertTree := (.conflictDup 3 6 7 10)
theorem t129457_ok : checkTreeNode 11 72 11 [1,0,5,10,3,4,0,9,6,2] [] [] t129457 = true := by
  decide +kernel
def t129456 : CertTree := (.conflictDup 1 3 7 9)
theorem t129456_ok : checkTreeNode 11 72 11 [1,10,5,0,3,4,0,9,6,2] [] [] t129456 = true := by
  decide +kernel
def t129455 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t129455_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,0,9,6,2] [10] [] t129455 = true := by
  decide +kernel
def t129454 : CertTree := (.conflictDup 4 7 7 9)
theorem t129454_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,9,10,6,2] [] [] t129454 = true := by
  decide +kernel
def t129453 : CertTree := (.conflictDup 3 5 5 7)
theorem t129453_ok : checkTreeNode 11 72 11 [1,0,5,10,3,4,9,0,6,2] [] [] t129453 = true := by
  decide +kernel
def t129452 : CertTree := (.conflictDup 0 3 4 7)
theorem t129452_ok : checkTreeNode 11 72 11 [1,10,5,0,3,4,9,0,6,2] [] [] t129452 = true := by
  decide +kernel
def t129451 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t129451_ok : checkTreeNode 11 72 11 [1,0,5,0,3,4,9,0,6,2] [10] [] t129451 = true := by
  decide +kernel
def t129450 : CertTree := (.conflictDup 3 6 7 9)
theorem t129450_ok : checkTreeNode 11 72 11 [1,0,5,9,3,4,0,10,6,2] [] [] t129450 = true := by
  decide +kernel
def t129449 : CertTree := (.conflictDup 2 4 5 7)
theorem t129449_ok : checkTreeNode 11 72 11 [1,0,5,9,3,4,10,0,6,2] [] [] t129449 = true := by
  decide +kernel
def t129448 : CertTree := (.conflictDup 0 3 3 6)
theorem t129448_ok : checkTreeNode 11 72 11 [1,10,5,9,3,4,0,0,6,2] [] [] t129448 = true := by
  decide +kernel
def t129447 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t129447_ok : checkTreeNode 11 72 11 [1,0,5,9,3,4,0,0,6,2] [10] [] t129447 = true := by
  decide +kernel
def t129446 : CertTree := (.branch false t166051 [(3,t166052),(6,t166053),(7,t166054)])
theorem t129446_ok : checkTreeNode 11 72 11 [1,9,5,0,3,4,0,0,6,2] [] [] t129446 = true := by
  dsimp only [t129446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166051_ok,t166052_ok,t166053_ok,t166054_ok]
  decide +kernel
def t129445 : CertTree := (.branch false t166048 [(3,t166049),(6,t166050)])
theorem t129445_ok : checkTreeNode 11 72 11 [1,8,5,0,3,4,0,6,10,2] [] [] t129445 = true := by
  dsimp only [t129445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166048_ok,t166049_ok,t166050_ok]
  decide +kernel
def t129444 : CertTree := (.conflictDup 0 3 5 7)
theorem t129444_ok : checkTreeNode 11 72 11 [1,8,5,0,3,4,10,6,0,2] [] [] t129444 = true := by
  decide +kernel
def t129443 : CertTree := (.conflictDup 1 3 3 5)
theorem t129443_ok : checkTreeNode 11 72 11 [1,8,5,10,3,4,0,6,0,2] [] [] t129443 = true := by
  decide +kernel
def t129442 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t129442_ok : checkTreeNode 11 72 11 [1,8,5,0,3,4,0,6,0,2] [10] [] t129442 = true := by
  decide +kernel
def t129441 : CertTree := (.branch false t166044 [(2,t166045),(3,t166046),(6,t166047)])
theorem t129441_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,0,9,8,2] [] [] t129441 = true := by
  dsimp only [t129441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166044_ok,t166045_ok,t166046_ok,t166047_ok]
  decide +kernel
def t129440 : CertTree := (.branch false t166040 [(2,t166041),(3,t166042),(7,t166043)])
theorem t129440_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,9,0,8,2] [] [] t129440 = true := by
  dsimp only [t129440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166040_ok,t166041_ok,t166042_ok,t166043_ok]
  decide +kernel
def t129439 : CertTree := (.branch false t166036 [(2,t166037),(6,t166038),(7,t166039)])
theorem t129439_ok : checkTreeNode 11 72 11 [1,5,0,9,3,4,0,0,8,2] [] [] t129439 = true := by
  dsimp only [t129439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166036_ok,t166037_ok,t166038_ok,t166039_ok]
  decide +kernel
def t129438 : CertTree := (.branch false t166032 [(3,t166033),(6,t166034),(7,t166035)])
theorem t129438_ok : checkTreeNode 11 72 11 [1,5,9,0,3,4,0,0,8,2] [] [] t129438 = true := by
  dsimp only [t129438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166032_ok,t166033_ok,t166034_ok,t166035_ok]
  decide +kernel
def t129437 : CertTree := (.conflictDup 4 7 7 9)
theorem t129437_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,10,8,9,2] [] [] t129437 = true := by
  decide +kernel
def t129436 : CertTree := (.conflictDup 3 6 7 9)
theorem t129436_ok : checkTreeNode 11 72 11 [1,5,0,10,3,4,0,8,9,2] [] [] t129436 = true := by
  decide +kernel
def t129435 : CertTree := (.advance 8 10 t166031)
theorem t129435_ok : checkTreeNode 11 72 11 [1,5,10,0,3,4,0,8,9,2] [] [] t129435 = true := by
  dsimp only [t129435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166031_ok]
  decide +kernel
def t129434 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t129434_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,0,8,9,2] [10] [] t129434 = true := by
  decide +kernel
def t129433 : CertTree := (.branch false t166028 [(2,t166029),(3,t166030)])
theorem t129433_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,9,8,10,2] [] [] t129433 = true := by
  dsimp only [t129433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166028_ok,t166029_ok,t166030_ok]
  decide +kernel
def t129432 : CertTree := (.conflictDup 3 6 6 8)
theorem t129432_ok : checkTreeNode 11 72 11 [1,5,0,10,3,4,9,8,0,2] [] [] t129432 = true := by
  decide +kernel
def t129431 : CertTree := (.conflictDup 0 3 4 7)
theorem t129431_ok : checkTreeNode 11 72 11 [1,5,10,0,3,4,9,8,0,2] [] [] t129431 = true := by
  decide +kernel
def t129430 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129430_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,9,8,0,2] [10] [] t129430 = true := by
  decide +kernel
def t129429 : CertTree := (.conflictDup 3 5 8 10)
theorem t129429_ok : checkTreeNode 11 72 11 [1,5,0,9,3,4,0,8,10,2] [] [] t129429 = true := by
  decide +kernel
def t129428 : CertTree := (.branch false t166025 [(2,t166026),(8,t166027)])
theorem t129428_ok : checkTreeNode 11 72 11 [1,5,0,9,3,4,10,8,0,2] [] [] t129428 = true := by
  dsimp only [t129428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166025_ok,t166026_ok,t166027_ok]
  decide +kernel
def t129427 : CertTree := (.conflictDup 0 3 3 6)
theorem t129427_ok : checkTreeNode 11 72 11 [1,5,10,9,3,4,0,8,0,2] [] [] t129427 = true := by
  decide +kernel
def t129426 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t129426_ok : checkTreeNode 11 72 11 [1,5,0,9,3,4,0,8,0,2] [10] [] t129426 = true := by
  decide +kernel
def t129425 : CertTree := (.branch false t166022 [(3,t166023),(6,t166024)])
theorem t129425_ok : checkTreeNode 11 72 11 [1,5,9,0,3,4,0,8,10,2] [] [] t129425 = true := by
  dsimp only [t129425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166022_ok,t166023_ok,t166024_ok]
  decide +kernel
def t129424 : CertTree := (.conflictDup 1 3 5 7)
theorem t129424_ok : checkTreeNode 11 72 11 [1,5,9,0,3,4,10,8,0,2] [] [] t129424 = true := by
  decide +kernel
def t129423 : CertTree := (.branch false t166019 [(6,t166020),(8,t166021)])
theorem t129423_ok : checkTreeNode 11 72 11 [1,5,9,10,3,4,0,8,0,2] [] [] t129423 = true := by
  dsimp only [t129423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166019_ok,t166020_ok,t166021_ok]
  decide +kernel
def t129422 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2106),(1666,p 0x14948739c2908)] [])
theorem t129422_ok : checkTreeNode 11 72 11 [1,5,9,0,3,4,0,8,0,2] [10] [] t129422 = true := by
  decide +kernel
def t129421 : CertTree := (.advance 8 10 t166018)
theorem t129421_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,8,10,9,2] [] [] t129421 = true := by
  dsimp only [t129421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166018_ok]
  decide +kernel
def t129420 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t129420_ok : checkTreeNode 11 72 11 [1,5,0,10,3,4,8,0,9,2] [] [] t129420 = true := by
  decide +kernel
def t129419 : CertTree := (.conflictDup 1 3 4 7)
theorem t129419_ok : checkTreeNode 11 72 11 [1,5,10,0,3,4,8,0,9,2] [] [] t129419 = true := by
  decide +kernel
def t129418 : CertTree := (.dual 10001 [(1667,p 0xa90838b1c318818c2),(833,p 0x10840b1c318818c2),(2500,p 0x21081618c6)] [])
theorem t129418_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,8,0,9,2] [10] [] t129418 = true := by
  decide +kernel
def t129417 : CertTree := (.conflictDup 5 7 8 10)
theorem t129417_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,8,9,10,2] [] [] t129417 = true := by
  decide +kernel
def t129416 : CertTree := (.conflictDup 3 6 6 8)
theorem t129416_ok : checkTreeNode 11 72 11 [1,5,0,10,3,4,8,9,0,2] [] [] t129416 = true := by
  decide +kernel
def t129415 : CertTree := (.conflictDup 1 3 4 7)
theorem t129415_ok : checkTreeNode 11 72 11 [1,5,10,0,3,4,8,9,0,2] [] [] t129415 = true := by
  decide +kernel
def t129414 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t129414_ok : checkTreeNode 11 72 11 [1,5,0,0,3,4,8,9,0,2] [10] [] t129414 = true := by
  decide +kernel
def t129413 : CertTree := (.advance 3 5 t166017)
theorem t129413_ok : checkTreeNode 11 72 11 [1,5,0,8,3,4,0,9,10,2] [] [] t129413 = true := by
  dsimp only [t129413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166017_ok]
  decide +kernel
def t129412 : CertTree := (.advance 3 5 t166016)
theorem t129412_ok : checkTreeNode 11 72 11 [1,5,0,8,3,4,10,9,0,2] [] [] t129412 = true := by
  dsimp only [t129412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166016_ok]
  decide +kernel
def t129411 : CertTree := (.conflictDup 1 3 3 6)
theorem t129411_ok : checkTreeNode 11 72 11 [1,5,10,8,3,4,0,9,0,2] [] [] t129411 = true := by
  decide +kernel
def t129410 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t129410_ok : checkTreeNode 11 72 11 [1,5,0,8,3,4,0,9,0,2] [10] [] t129410 = true := by
  decide +kernel
def t129409 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t129409_ok : checkTreeNode 11 72 11 [1,5,0,8,3,4,9,0,10,2] [] [] t129409 = true := by
  decide +kernel
def t129408 : CertTree := (.advance 3 5 t166015)
theorem t129408_ok : checkTreeNode 11 72 11 [1,5,0,8,3,4,9,10,0,2] [] [] t129408 = true := by
  dsimp only [t129408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166015_ok]
  decide +kernel
def t129407 : CertTree := (.conflictDup 0 3 4 7)
theorem t129407_ok : checkTreeNode 11 72 11 [1,5,10,8,3,4,9,0,0,2] [] [] t129407 = true := by
  decide +kernel
def t129406 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t129406_ok : checkTreeNode 11 72 11 [1,5,0,8,3,4,9,0,0,2] [10] [] t129406 = true := by
  decide +kernel
def t129405 : CertTree := (.advance 8 10 t166014)
theorem t129405_ok : checkTreeNode 11 72 11 [1,5,8,0,3,4,0,10,9,2] [] [] t129405 = true := by
  dsimp only [t129405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166014_ok]
  decide +kernel
def t129404 : CertTree := (.conflictDup 0 3 5 7)
theorem t129404_ok : checkTreeNode 11 72 11 [1,5,8,0,3,4,10,0,9,2] [] [] t129404 = true := by
  decide +kernel
def t129403 : CertTree := (.conflictDup 1 3 3 5)
theorem t129403_ok : checkTreeNode 11 72 11 [1,5,8,10,3,4,0,0,9,2] [] [] t129403 = true := by
  decide +kernel
def t129402 : CertTree := (.dual 2 [(1,p 0x111ce7122106),(1,p 0x2239ce)] [])
theorem t129402_ok : checkTreeNode 11 72 11 [1,5,8,0,3,4,0,0,9,2] [10] [] t129402 = true := by
  decide +kernel
def t129401 : CertTree := (.branch false t166011 [(3,t166012),(6,t166013)])
theorem t129401_ok : checkTreeNode 11 72 11 [1,5,8,0,3,4,0,9,10,2] [] [] t129401 = true := by
  dsimp only [t129401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166011_ok,t166012_ok,t166013_ok]
  decide +kernel
def t129400 : CertTree := (.conflictDup 0 3 5 7)
theorem t129400_ok : checkTreeNode 11 72 11 [1,5,8,0,3,4,10,9,0,2] [] [] t129400 = true := by
  decide +kernel
def t129399 : CertTree := (.conflictDup 1 3 3 5)
theorem t129399_ok : checkTreeNode 11 72 11 [1,5,8,10,3,4,0,9,0,2] [] [] t129399 = true := by
  decide +kernel
def t129398 : CertTree := (.dual 5000 [(238,p 0x54a4a0990730839478c41862083102),(1905,p 0x14948739c2108)] [])
theorem t129398_ok : checkTreeNode 11 72 11 [1,5,8,0,3,4,0,9,0,2] [10] [] t129398 = true := by
  decide +kernel
def t129397 : CertTree := (.conflictDup 4 6 7 10)
theorem t129397_ok : checkTreeNode 11 72 11 [1,0,0,4,3,10,9,5,6,2] [] [] t129397 = true := by
  decide +kernel
def t129396 : CertTree := (.conflictDup 2 4 6 8)
theorem t129396_ok : checkTreeNode 11 72 11 [1,0,10,4,3,0,9,5,6,2] [] [] t129396 = true := by
  decide +kernel
def t129395 : CertTree := (.conflictDup 0 2 7 9)
theorem t129395_ok : checkTreeNode 11 72 11 [1,10,0,4,3,0,9,5,6,2] [] [] t129395 = true := by
  decide +kernel
def t129394 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t129394_ok : checkTreeNode 11 72 11 [1,0,0,4,3,0,9,5,6,2] [10] [] t129394 = true := by
  decide +kernel
def t129393 : CertTree := (.advance 7 9 t166010)
theorem t129393_ok : checkTreeNode 11 72 11 [1,9,0,4,3,0,0,5,6,2] [] [] t129393 = true := by
  dsimp only [t129393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166010_ok]
  decide +kernel
def t129392 : CertTree := (.advance 6 8 t166009)
theorem t129392_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,6,5,10,2] [] [] t129392 = true := by
  dsimp only [t129392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166009_ok]
  decide +kernel
def t129391 : CertTree := (.advance 6 8 t166008)
theorem t129391_ok : checkTreeNode 11 72 11 [1,8,0,4,3,10,6,5,0,2] [] [] t129391 = true := by
  dsimp only [t129391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166008_ok]
  decide +kernel
def t129390 : CertTree := (.advance 6 8 t166007)
theorem t129390_ok : checkTreeNode 11 72 11 [1,8,10,4,3,0,6,5,0,2] [] [] t129390 = true := by
  dsimp only [t129390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166007_ok]
  decide +kernel
def t129389 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t129389_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,6,5,0,2] [10] [] t129389 = true := by
  decide +kernel
def t89882 : CertTree := (.branch false t129455 [(1,t129456),(3,t129457),(6,t129458)])
theorem t89882_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,0,9,6,2] [] [] t89882 = true := by
  dsimp only [t89882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129455_ok,t129456_ok,t129457_ok,t129458_ok]
  decide +kernel
def t89881 : CertTree := (.branch false t129451 [(1,t129452),(3,t129453),(7,t129454)])
theorem t89881_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,9,0,6,2] [] [] t89881 = true := by
  dsimp only [t89881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129451_ok,t129452_ok,t129453_ok,t129454_ok]
  decide +kernel
def t89880 : CertTree := (.branch false t129447 [(1,t129448),(6,t129449),(7,t129450)])
theorem t89880_ok : checkTreeNode 11 72 10 [1,0,5,9,3,4,0,0,6,2] [] [] t89880 = true := by
  dsimp only [t89880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129447_ok,t129448_ok,t129449_ok,t129450_ok]
  decide +kernel
def t89879 : CertTree := (.advance 0 2 t129446)
theorem t89879_ok : checkTreeNode 11 72 10 [1,9,5,0,3,4,0,0,6,2] [] [] t89879 = true := by
  dsimp only [t89879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129446_ok]
  decide +kernel
def t89878 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t89878_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,0,0,6,2] [9] [] t89878 = true := by
  decide +kernel
def t89877 : CertTree := (.conflictDup 4 7 7 10)
theorem t89877_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,9,6,8,2] [] [] t89877 = true := by
  decide +kernel
def t89876 : CertTree := (.conflictDup 3 6 7 10)
theorem t89876_ok : checkTreeNode 11 72 10 [1,0,5,9,3,4,0,6,8,2] [] [] t89876 = true := by
  decide +kernel
def t89875 : CertTree := (.conflictDup 0 2 8 10)
theorem t89875_ok : checkTreeNode 11 72 10 [1,9,5,0,3,4,0,6,8,2] [] [] t89875 = true := by
  decide +kernel
def t89874 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t89874_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,0,6,8,2] [9] [] t89874 = true := by
  decide +kernel
def t89873 : CertTree := (.conflictDup 4 7 7 9)
theorem t89873_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,8,6,9,2] [] [] t89873 = true := by
  decide +kernel
def t89872 : CertTree := (.conflictDup 2 4 6 8)
theorem t89872_ok : checkTreeNode 11 72 10 [1,0,5,9,3,4,8,6,0,2] [] [] t89872 = true := by
  decide +kernel
def t89871 : CertTree := (.conflictDup 1 3 6 8)
theorem t89871_ok : checkTreeNode 11 72 10 [1,9,5,0,3,4,8,6,0,2] [] [] t89871 = true := by
  decide +kernel
def t89870 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t89870_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,8,6,0,2] [9] [] t89870 = true := by
  decide +kernel
def t89869 : CertTree := (.branch false t129442 [(3,t129443),(6,t129444),(8,t129445)])
theorem t89869_ok : checkTreeNode 11 72 10 [1,8,5,0,3,4,0,6,0,2] [] [] t89869 = true := by
  dsimp only [t89869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129442_ok,t129443_ok,t129444_ok,t129445_ok]
  decide +kernel
def t89868 : CertTree := (.dual 80 [(3,p 0xf1c83162882),(2,p 0xb14830e1882),(12,p 0xb10830e1882)] [])
theorem t89868_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,6,8,9,2] [] [] t89868 = true := by
  decide +kernel
def t89867 : CertTree := (.conflictDup 2 4 6 8)
theorem t89867_ok : checkTreeNode 11 72 10 [1,0,5,9,3,4,6,8,0,2] [] [] t89867 = true := by
  decide +kernel
def t89866 : CertTree := (.conflictDup 1 3 6 8)
theorem t89866_ok : checkTreeNode 11 72 10 [1,9,5,0,3,4,6,8,0,2] [] [] t89866 = true := by
  decide +kernel
def t89865 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t89865_ok : checkTreeNode 11 72 10 [1,0,5,0,3,4,6,8,0,2] [9] [] t89865 = true := by
  decide +kernel
def t89864 : CertTree := (.advance 8 10 t129441)
theorem t89864_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,9,8,2] [] [] t89864 = true := by
  dsimp only [t89864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129441_ok]
  decide +kernel
def t89863 : CertTree := (.advance 8 10 t129440)
theorem t89863_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,9,0,8,2] [] [] t89863 = true := by
  dsimp only [t89863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129440_ok]
  decide +kernel
def t89862 : CertTree := (.advance 8 10 t129439)
theorem t89862_ok : checkTreeNode 11 72 10 [1,5,0,9,3,4,0,0,8,2] [] [] t89862 = true := by
  dsimp only [t89862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129439_ok]
  decide +kernel
def t89861 : CertTree := (.advance 8 10 t129438)
theorem t89861_ok : checkTreeNode 11 72 10 [1,5,9,0,3,4,0,0,8,2] [] [] t89861 = true := by
  dsimp only [t89861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129438_ok]
  decide +kernel
def t89860 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t89860_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,0,8,2] [9] [] t89860 = true := by
  decide +kernel
def t89859 : CertTree := (.branch false t129434 [(2,t129435),(3,t129436),(6,t129437)])
theorem t89859_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,8,9,2] [] [] t89859 = true := by
  dsimp only [t89859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129434_ok,t129435_ok,t129436_ok,t129437_ok]
  decide +kernel
def t89858 : CertTree := (.branch false t129430 [(2,t129431),(3,t129432),(8,t129433)])
theorem t89858_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,9,8,0,2] [] [] t89858 = true := by
  dsimp only [t89858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129430_ok,t129431_ok,t129432_ok,t129433_ok]
  decide +kernel
def t89857 : CertTree := (.branch false t129426 [(2,t129427),(6,t129428),(8,t129429)])
theorem t89857_ok : checkTreeNode 11 72 10 [1,5,0,9,3,4,0,8,0,2] [] [] t89857 = true := by
  dsimp only [t89857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129426_ok,t129427_ok,t129428_ok,t129429_ok]
  decide +kernel
def t89856 : CertTree := (.branch false t129422 [(3,t129423),(6,t129424),(8,t129425)])
theorem t89856_ok : checkTreeNode 11 72 10 [1,5,9,0,3,4,0,8,0,2] [] [] t89856 = true := by
  dsimp only [t89856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129422_ok,t129423_ok,t129424_ok,t129425_ok]
  decide +kernel
def t89855 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t89855_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,0,8,0,2] [9] [] t89855 = true := by
  decide +kernel
def t89854 : CertTree := (.branch false t129418 [(2,t129419),(3,t129420),(7,t129421)])
theorem t89854_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,8,0,9,2] [] [] t89854 = true := by
  dsimp only [t89854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129418_ok,t129419_ok,t129420_ok,t129421_ok]
  decide +kernel
def t89853 : CertTree := (.branch false t129414 [(2,t129415),(3,t129416),(8,t129417)])
theorem t89853_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,8,9,0,2] [] [] t89853 = true := by
  dsimp only [t89853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129414_ok,t129415_ok,t129416_ok,t129417_ok]
  decide +kernel
def t89852 : CertTree := (.conflictDup 3 5 5 7)
theorem t89852_ok : checkTreeNode 11 72 10 [1,5,0,9,3,4,8,0,0,2] [] [] t89852 = true := by
  decide +kernel
def t89851 : CertTree := (.conflictDup 0 3 4 7)
theorem t89851_ok : checkTreeNode 11 72 10 [1,5,9,0,3,4,8,0,0,2] [] [] t89851 = true := by
  decide +kernel
def t89850 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t89850_ok : checkTreeNode 11 72 10 [1,5,0,0,3,4,8,0,0,2] [9] [] t89850 = true := by
  decide +kernel
def t89849 : CertTree := (.conflictDup 3 5 8 10)
theorem t89849_ok : checkTreeNode 11 72 10 [1,5,0,8,3,4,0,0,9,2] [] [] t89849 = true := by
  decide +kernel
def t89848 : CertTree := (.branch false t129410 [(2,t129411),(6,t129412),(8,t129413)])
theorem t89848_ok : checkTreeNode 11 72 10 [1,5,0,8,3,4,0,9,0,2] [] [] t89848 = true := by
  dsimp only [t89848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129410_ok,t129411_ok,t129412_ok,t129413_ok]
  decide +kernel
def t89847 : CertTree := (.branch false t129406 [(2,t129407),(7,t129408),(8,t129409)])
theorem t89847_ok : checkTreeNode 11 72 10 [1,5,0,8,3,4,9,0,0,2] [] [] t89847 = true := by
  dsimp only [t89847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129406_ok,t129407_ok,t129408_ok,t129409_ok]
  decide +kernel
def t89846 : CertTree := (.conflictDup 0 3 3 6)
theorem t89846_ok : checkTreeNode 11 72 10 [1,5,9,8,3,4,0,0,0,2] [] [] t89846 = true := by
  decide +kernel
def t89845 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39439c834618830c2),(858,p 0x5553c739839ca1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t89845_ok : checkTreeNode 11 72 10 [1,5,0,8,3,4,0,0,0,2] [9] [] t89845 = true := by
  decide +kernel
def t89844 : CertTree := (.branch false t129402 [(3,t129403),(6,t129404),(7,t129405)])
theorem t89844_ok : checkTreeNode 11 72 10 [1,5,8,0,3,4,0,0,9,2] [] [] t89844 = true := by
  dsimp only [t89844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129402_ok,t129403_ok,t129404_ok,t129405_ok]
  decide +kernel
def t89843 : CertTree := (.branch false t129398 [(3,t129399),(6,t129400),(8,t129401)])
theorem t89843_ok : checkTreeNode 11 72 10 [1,5,8,0,3,4,0,9,0,2] [] [] t89843 = true := by
  dsimp only [t89843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129398_ok,t129399_ok,t129400_ok,t129401_ok]
  decide +kernel
def t89842 : CertTree := (.conflictDup 1 3 5 7)
theorem t89842_ok : checkTreeNode 11 72 10 [1,5,8,0,3,4,9,0,0,2] [] [] t89842 = true := by
  decide +kernel
def t89841 : CertTree := (.dual 10000 [(667,p 0x55554839841ca),(666,p 0x5554c739839ca),(1334,p 0xaa239ce)] [])
theorem t89841_ok : checkTreeNode 11 72 10 [1,5,8,9,3,4,0,0,0,2] [] [] t89841 = true := by
  decide +kernel
def t89840 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39478c41862083102),(858,p 0xaaa78e73073943108),(285,p 0x2a4210),(286,p 0x264210)] [])
theorem t89840_ok : checkTreeNode 11 72 10 [1,5,8,0,3,4,0,0,0,2] [9] [] t89840 = true := by
  decide +kernel
def t89839 : CertTree := (.branch false t129394 [(1,t129395),(2,t129396),(5,t129397)])
theorem t89839_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,9,5,6,2] [] [] t89839 = true := by
  dsimp only [t89839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129394_ok,t129395_ok,t129396_ok,t129397_ok]
  decide +kernel
def t89838 : CertTree := (.dual 2 [(1,p 0x839c48a1082)] [])
theorem t89838_ok : checkTreeNode 11 72 10 [1,0,0,4,3,9,0,5,6,2] [] [] t89838 = true := by
  decide +kernel
def t89837 : CertTree := (.conflictDup 2 4 7 10)
theorem t89837_ok : checkTreeNode 11 72 10 [1,0,9,4,3,0,0,5,6,2] [] [] t89837 = true := by
  decide +kernel
def t89836 : CertTree := (.advance 0 2 t129393)
theorem t89836_ok : checkTreeNode 11 72 10 [1,9,0,4,3,0,0,5,6,2] [] [] t89836 = true := by
  dsimp only [t89836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129393_ok]
  decide +kernel
def t89835 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t89835_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,0,5,6,2] [9] [] t89835 = true := by
  decide +kernel
def t89834 : CertTree := (.conflictDup 5 7 7 10)
theorem t89834_ok : checkTreeNode 11 72 10 [1,0,0,4,3,9,6,5,8,2] [] [] t89834 = true := by
  decide +kernel
def t89833 : CertTree := (.conflictDup 2 4 7 9)
theorem t89833_ok : checkTreeNode 11 72 10 [1,0,9,4,3,0,6,5,8,2] [] [] t89833 = true := by
  decide +kernel
def t89832 : CertTree := (.conflictDup 0 2 8 10)
theorem t89832_ok : checkTreeNode 11 72 10 [1,9,0,4,3,0,6,5,8,2] [] [] t89832 = true := by
  decide +kernel
def t89831 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t89831_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,6,5,8,2] [9] [] t89831 = true := by
  decide +kernel
def t89830 : CertTree := (.conflictDup 6 8 8 10)
theorem t89830_ok : checkTreeNode 11 72 10 [1,0,8,4,3,0,6,5,9,2] [] [] t89830 = true := by
  decide +kernel
def t89829 : CertTree := (.conflictDup 2 5 5 7)
theorem t89829_ok : checkTreeNode 11 72 10 [1,0,8,4,3,9,6,5,0,2] [] [] t89829 = true := by
  decide +kernel
def t89828 : CertTree := (.dual 10002 [(357,p 0x54a4a0524e4483143988),(1072,p 0x54a4a0524e4473143188),(714,p 0xa4a4318c)] [])
theorem t89828_ok : checkTreeNode 11 72 10 [1,9,8,4,3,0,6,5,0,2] [] [] t89828 = true := by
  decide +kernel
def t89827 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t89827_ok : checkTreeNode 11 72 10 [1,0,8,4,3,0,6,5,0,2] [9] [] t89827 = true := by
  decide +kernel
def t89826 : CertTree := (.branch false t129389 [(2,t129390),(5,t129391),(8,t129392)])
theorem t89826_ok : checkTreeNode 11 72 10 [1,8,0,4,3,0,6,5,0,2] [] [] t89826 = true := by
  dsimp only [t89826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129389_ok,t129390_ok,t129391_ok,t129392_ok]
  decide +kernel
def t54102 : CertTree := (.branch false t89878 [(1,t89879),(3,t89880),(6,t89881),(7,t89882)])
theorem t54102_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,0,0,6,2] [] [] t54102 = true := by
  dsimp only [t54102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89878_ok,t89879_ok,t89880_ok,t89881_ok,t89882_ok]
  decide +kernel
def t54101 : CertTree := (.branch false t89874 [(1,t89875),(3,t89876),(6,t89877)])
theorem t54101_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,0,6,8,2] [] [] t54101 = true := by
  dsimp only [t54101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89874_ok,t89875_ok,t89876_ok,t89877_ok]
  decide +kernel
def t54100 : CertTree := (.branch false t89870 [(1,t89871),(3,t89872),(8,t89873)])
theorem t54100_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,8,6,0,2] [] [] t54100 = true := by
  dsimp only [t54100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89870_ok,t89871_ok,t89872_ok,t89873_ok]
  decide +kernel
def t54099 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t54099_ok : checkTreeNode 11 72 9 [1,0,5,8,3,4,0,6,0,2] [] [] t54099 = true := by
  decide +kernel
def t54098 : CertTree := (.advance 0 2 t89869)
theorem t54098_ok : checkTreeNode 11 72 9 [1,8,5,0,3,4,0,6,0,2] [] [] t54098 = true := by
  dsimp only [t54098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89869_ok]
  decide +kernel
def t54097 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t54097_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,0,6,0,2] [8] [] t54097 = true := by
  decide +kernel
def t54096 : CertTree := (.conflictDup 5 7 8 10)
theorem t54096_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,6,0,8,2] [] [] t54096 = true := by
  decide +kernel
def t54095 : CertTree := (.branch false t89865 [(1,t89866),(3,t89867),(8,t89868)])
theorem t54095_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,6,8,0,2] [] [] t54095 = true := by
  dsimp only [t54095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89865_ok,t89866_ok,t89867_ok,t89868_ok]
  decide +kernel
def t54094 : CertTree := (.conflictDup 2 4 4 7)
theorem t54094_ok : checkTreeNode 11 72 9 [1,0,5,8,3,4,6,0,0,2] [] [] t54094 = true := by
  decide +kernel
def t54093 : CertTree := (.conflictDup 1 3 4 7)
theorem t54093_ok : checkTreeNode 11 72 9 [1,8,5,0,3,4,6,0,0,2] [] [] t54093 = true := by
  decide +kernel
def t54092 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t54092_ok : checkTreeNode 11 72 9 [1,0,5,0,3,4,6,0,0,2] [8] [] t54092 = true := by
  decide +kernel
def t54091 : CertTree := (.branch false t89860 [(2,t89861),(3,t89862),(6,t89863),(7,t89864)])
theorem t54091_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,0,0,8,2] [] [] t54091 = true := by
  dsimp only [t54091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89860_ok,t89861_ok,t89862_ok,t89863_ok,t89864_ok]
  decide +kernel
def t54090 : CertTree := (.branch false t89855 [(2,t89856),(3,t89857),(6,t89858),(8,t89859)])
theorem t54090_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,0,8,0,2] [] [] t54090 = true := by
  dsimp only [t54090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89855_ok,t89856_ok,t89857_ok,t89858_ok,t89859_ok]
  decide +kernel
def t54089 : CertTree := (.branch false t89850 [(2,t89851),(3,t89852),(7,t89853),(8,t89854)])
theorem t54089_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,8,0,0,2] [] [] t54089 = true := by
  dsimp only [t54089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89850_ok,t89851_ok,t89852_ok,t89853_ok,t89854_ok]
  decide +kernel
def t54088 : CertTree := (.branch false t89845 [(2,t89846),(6,t89847),(7,t89848),(8,t89849)])
theorem t54088_ok : checkTreeNode 11 72 9 [1,5,0,8,3,4,0,0,0,2] [] [] t54088 = true := by
  dsimp only [t54088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89845_ok,t89846_ok,t89847_ok,t89848_ok,t89849_ok]
  decide +kernel
def t54087 : CertTree := (.branch false t89840 [(3,t89841),(6,t89842),(7,t89843),(8,t89844)])
theorem t54087_ok : checkTreeNode 11 72 9 [1,5,8,0,3,4,0,0,0,2] [] [] t54087 = true := by
  dsimp only [t54087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89840_ok,t89841_ok,t89842_ok,t89843_ok,t89844_ok]
  decide +kernel
def t54086 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t54086_ok : checkTreeNode 11 72 9 [1,5,0,0,3,4,0,0,0,2] [8] [] t54086 = true := by
  decide +kernel
def t54085 : CertTree := (.branch false t89835 [(1,t89836),(2,t89837),(5,t89838),(6,t89839)])
theorem t54085_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,0,5,6,2] [] [] t54085 = true := by
  dsimp only [t54085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89835_ok,t89836_ok,t89837_ok,t89838_ok,t89839_ok]
  decide +kernel
def t54084 : CertTree := (.branch false t89831 [(1,t89832),(2,t89833),(5,t89834)])
theorem t54084_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,6,5,8,2] [] [] t54084 = true := by
  dsimp only [t54084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89831_ok,t89832_ok,t89833_ok,t89834_ok]
  decide +kernel
def t54083 : CertTree := (.conflictDup 4 6 6 8)
theorem t54083_ok : checkTreeNode 11 72 9 [1,0,0,4,3,8,6,5,0,2] [] [] t54083 = true := by
  decide +kernel
def t54082 : CertTree := (.branch false t89827 [(1,t89828),(5,t89829),(8,t89830)])
theorem t54082_ok : checkTreeNode 11 72 9 [1,0,8,4,3,0,6,5,0,2] [] [] t54082 = true := by
  dsimp only [t54082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89827_ok,t89828_ok,t89829_ok,t89830_ok]
  decide +kernel
def t54081 : CertTree := (.advance 0 2 t89826)
theorem t54081_ok : checkTreeNode 11 72 9 [1,8,0,4,3,0,6,5,0,2] [] [] t54081 = true := by
  dsimp only [t54081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89826_ok]
  decide +kernel
def t54080 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t54080_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,6,5,0,2] [8] [] t54080 = true := by
  decide +kernel
def t54079 : CertTree := (.conflictDup 3 6 7 9)
theorem t54079_ok : checkTreeNode 11 72 9 [1,0,0,4,3,6,0,5,8,2] [] [] t54079 = true := by
  decide +kernel
def t54078 : CertTree := (.conflictDup 3 6 6 8)
theorem t54078_ok : checkTreeNode 11 72 9 [1,0,0,4,3,6,8,5,0,2] [] [] t54078 = true := by
  decide +kernel
def t54077 : CertTree := (.dual 10 [(1,p 0x2a525054839841ca1ce4162882),(1,p 0x2a52501ce70a1082)] [])
theorem t54077_ok : checkTreeNode 11 72 9 [1,0,8,4,3,6,0,5,0,2] [] [] t54077 = true := by
  decide +kernel
def t54076 : CertTree := (.conflictDup 0 2 4 6)
theorem t54076_ok : checkTreeNode 11 72 9 [1,8,0,4,3,6,0,5,0,2] [] [] t54076 = true := by
  decide +kernel
def t54075 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t54075_ok : checkTreeNode 11 72 9 [1,0,0,4,3,6,0,5,0,2] [8] [] t54075 = true := by
  decide +kernel
def t54074 : CertTree := (.conflictDup 2 4 8 10)
theorem t54074_ok : checkTreeNode 11 72 9 [1,0,6,4,3,0,0,5,8,2] [] [] t54074 = true := by
  decide +kernel
def t54073 : CertTree := (.conflictDup 2 5 6 8)
theorem t54073_ok : checkTreeNode 11 72 9 [1,0,6,4,3,0,8,5,0,2] [] [] t54073 = true := by
  decide +kernel
def t54072 : CertTree := (.dual 10 [(1,p 0x2a525054839841ca1ce4162882),(1,p 0x2a52501ce70a1082)] [])
theorem t54072_ok : checkTreeNode 11 72 9 [1,0,6,4,3,8,0,5,0,2] [] [] t54072 = true := by
  decide +kernel
def t54071 : CertTree := (.dual 10001 [(526,p 0x1529282a89062873103186),(527,p 0xa9494134473143188),(2105,p 0x29291e318c)] [])
theorem t54071_ok : checkTreeNode 11 72 9 [1,8,6,4,3,0,0,5,0,2] [] [] t54071 = true := by
  decide +kernel
def t54070 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t54070_ok : checkTreeNode 11 72 9 [1,0,6,4,3,0,0,5,0,2] [8] [] t54070 = true := by
  decide +kernel
def t27780 : CertTree := (.advance 8 10 t54102)
theorem t27780_ok : checkTreeNode 11 72 8 [1,0,5,0,3,4,0,0,6,2] [] [] t27780 = true := by
  dsimp only [t27780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54102_ok]
  decide +kernel
def t27779 : CertTree := (.branch false t54097 [(1,t54098),(3,t54099),(6,t54100),(8,t54101)])
theorem t27779_ok : checkTreeNode 11 72 8 [1,0,5,0,3,4,0,6,0,2] [] [] t27779 = true := by
  dsimp only [t27779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54097_ok,t54098_ok,t54099_ok,t54100_ok,t54101_ok]
  decide +kernel
def t27778 : CertTree := (.branch false t54092 [(1,t54093),(3,t54094),(7,t54095),(8,t54096)])
theorem t27778_ok : checkTreeNode 11 72 8 [1,0,5,0,3,4,6,0,0,2] [] [] t27778 = true := by
  dsimp only [t27778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54092_ok,t54093_ok,t54094_ok,t54095_ok,t54096_ok]
  decide +kernel
def t27777 : CertTree := (.branch false t54086 [(2,t54087),(3,t54088),(6,t54089),(7,t54090),(8,t54091)])
theorem t27777_ok : checkTreeNode 11 72 8 [1,5,0,0,3,4,0,0,0,2] [] [] t27777 = true := by
  dsimp only [t27777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54086_ok,t54087_ok,t54088_ok,t54089_ok,t54090_ok,t54091_ok]
  decide +kernel
def t27776 : CertTree := (.advance 8 10 t54085)
theorem t27776_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,0,5,6,2] [] [] t27776 = true := by
  dsimp only [t27776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54085_ok]
  decide +kernel
def t27775 : CertTree := (.branch false t54080 [(1,t54081),(2,t54082),(5,t54083),(8,t54084)])
theorem t27775_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,6,5,0,2] [] [] t27775 = true := by
  dsimp only [t27775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54080_ok,t54081_ok,t54082_ok,t54083_ok,t54084_ok]
  decide +kernel
def t27774 : CertTree := (.branch false t54075 [(1,t54076),(2,t54077),(6,t54078),(8,t54079)])
theorem t27774_ok : checkTreeNode 11 72 8 [1,0,0,4,3,6,0,5,0,2] [] [] t27774 = true := by
  dsimp only [t27774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54075_ok,t54076_ok,t54077_ok,t54078_ok,t54079_ok]
  decide +kernel
def t27773 : CertTree := (.branch false t54070 [(1,t54071),(5,t54072),(6,t54073),(8,t54074)])
theorem t27773_ok : checkTreeNode 11 72 8 [1,0,6,4,3,0,0,5,0,2] [] [] t27773 = true := by
  dsimp only [t27773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54070_ok,t54071_ok,t54072_ok,t54073_ok,t54074_ok]
  decide +kernel
def t11491 : CertTree := (.advance 4 6 t27780)
theorem t11491_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,0,6,2] [] [] t11491 = true := by
  dsimp only [t11491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27780_ok]
  decide +kernel
def t11490 : CertTree := (.advance 4 6 t27779)
theorem t11490_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,6,0,2] [] [] t11490 = true := by
  dsimp only [t11490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27779_ok]
  decide +kernel
def t11489 : CertTree := (.advance 4 6 t27778)
theorem t11489_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,6,0,0,2] [] [] t11489 = true := by
  dsimp only [t11489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27778_ok]
  decide +kernel
def t11488 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11488_ok : checkTreeNode 11 72 7 [1,0,5,6,3,4,0,0,0,2] [] [] t11488 = true := by
  decide +kernel
def t11487 : CertTree := (.conflictDup 0 2 4 6)
theorem t11487_ok : checkTreeNode 11 72 7 [1,6,5,0,3,4,0,0,0,2] [] [] t11487 = true := by
  decide +kernel
def t11486 : CertTree := (.dual 10000 [(714,p 0x1555528e614728f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t11486_ok : checkTreeNode 11 72 7 [1,0,5,0,3,4,0,0,0,2] [6] [] t11486 = true := by
  decide +kernel
def t11485 : CertTree := (.advance 4 6 t27777)
theorem t11485_ok : checkTreeNode 11 72 7 [1,5,0,0,3,4,0,0,0,2] [] [] t11485 = true := by
  dsimp only [t11485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27777_ok]
  decide +kernel
def t11484 : CertTree := (.advance 3 5 t27776)
theorem t11484_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,0,5,6,2] [] [] t11484 = true := by
  dsimp only [t11484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27776_ok]
  decide +kernel
def t11483 : CertTree := (.advance 3 5 t27775)
theorem t11483_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,6,5,0,2] [] [] t11483 = true := by
  dsimp only [t11483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27775_ok]
  decide +kernel
def t11482 : CertTree := (.advance 3 5 t27774)
theorem t11482_ok : checkTreeNode 11 72 7 [1,0,0,4,3,6,0,5,0,2] [] [] t11482 = true := by
  dsimp only [t11482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27774_ok]
  decide +kernel
def t11481 : CertTree := (.advance 3 5 t27773)
theorem t11481_ok : checkTreeNode 11 72 7 [1,0,6,4,3,0,0,5,0,2] [] [] t11481 = true := by
  dsimp only [t11481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27773_ok]
  decide +kernel
def t11480 : CertTree := (.conflictDup 0 2 3 5)
theorem t11480_ok : checkTreeNode 11 72 7 [1,6,0,4,3,0,0,5,0,2] [] [] t11480 = true := by
  decide +kernel
def t11479 : CertTree := (.dual 8 [(1,p 0x1529282a88e62863105922082),(1,p 0x14948f34631438a1082)] [])
theorem t11479_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,0,5,0,2] [6] [] t11479 = true := by
  decide +kernel
def t3641 : CertTree := (.branch false t11486 [(1,t11487),(3,t11488),(6,t11489),(7,t11490),(8,t11491)])
theorem t3641_ok : checkTreeNode 11 72 6 [1,0,5,0,3,4,0,0,0,2] [] [] t3641 = true := by
  dsimp only [t3641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11486_ok,t11487_ok,t11488_ok,t11489_ok,t11490_ok,t11491_ok]
  decide +kernel
def t3640 : CertTree := (.advance 0 2 t11485)
theorem t3640_ok : checkTreeNode 11 72 6 [1,5,0,0,3,4,0,0,0,2] [] [] t3640 = true := by
  dsimp only [t3640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11485_ok]
  decide +kernel
def t3639 : CertTree := (.dual 10005 [(556,p 0x2aaaa51cc28e51e69a3082),(555,p 0x2aa9e39cc1ce51a38e1882),(556,p 0x1554f1ce61638e1882)] [])
theorem t3639_ok : checkTreeNode 11 72 6 [1,0,0,0,3,4,0,0,0,2] [5] [] t3639 = true := by
  decide +kernel
def t3638 : CertTree := (.conflictDup 3 5 8 10)
theorem t3638_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,0,5,2] [] [] t3638 = true := by
  decide +kernel
def t3637 : CertTree := (.branch false t11479 [(1,t11480),(2,t11481),(5,t11482),(6,t11483),(8,t11484)])
theorem t3637_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,0,5,0,2] [] [] t3637 = true := by
  dsimp only [t3637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11479_ok,t11480_ok,t11481_ok,t11482_ok,t11483_ok,t11484_ok]
  decide +kernel
end Pure11L72
