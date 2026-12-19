import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230536 : CertTree := (.conflictDup 3 6 7 10)
theorem t230536_ok : checkTreeNode 11 72 19 [2,9,5,1,18,4,8,13,7,3] [] [] t230536 = true := by
  decide +kernel
def t230535 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t230535_ok : checkTreeNode 11 72 19 [2,9,5,1,0,4,8,13,7,3] [18] [] t230535 = true := by
  decide +kernel
def t230256 : CertTree := (.branch false t230535 [(4,t230536)])
theorem t230256_ok : checkTreeNode 11 72 18 [2,9,5,1,0,4,8,13,7,3] [] [] t230256 = true := by
  dsimp only [t230256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230535_ok,t230536_ok]
  decide +kernel
def t229651 : CertTree := (.advance 0 4 t230256)
theorem t229651_ok : checkTreeNode 11 72 17 [2,9,5,1,0,4,8,13,7,3] [] [] t229651 = true := by
  dsimp only [t229651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230256_ok]
  decide +kernel
def t228119 : CertTree := (.advance 0 3 t229651)
theorem t228119_ok : checkTreeNode 11 72 16 [2,9,5,1,0,4,8,13,7,3] [] [] t228119 = true := by
  dsimp only [t228119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229651_ok]
  decide +kernel
def t225095 : CertTree := (.advance 1 4 t228119)
theorem t225095_ok : checkTreeNode 11 72 15 [2,9,5,1,0,4,8,13,7,3] [] [] t225095 = true := by
  dsimp only [t225095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228119_ok]
  decide +kernel
def t218513 : CertTree := (.conflictDup 4 7 7 10)
theorem t218513_ok : checkTreeNode 11 72 14 [2,7,0,1,11,4,6,13,5,3] [] [] t218513 = true := by
  decide +kernel
def t218512 : CertTree := (.conflictDup 1 4 4 7)
theorem t218512_ok : checkTreeNode 11 72 14 [2,7,13,1,11,4,6,0,5,3] [] [] t218512 = true := by
  decide +kernel
def t218511 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218511_ok : checkTreeNode 11 72 14 [2,7,0,1,11,4,6,0,5,3] [13] [] t218511 = true := by
  decide +kernel
def t218510 : CertTree := (.conflictDup 0 4 7 10)
theorem t218510_ok : checkTreeNode 11 72 14 [2,7,11,1,0,4,6,13,5,3] [] [] t218510 = true := by
  decide +kernel
def t218509 : CertTree := (.conflictDup 1 3 3 6)
theorem t218509_ok : checkTreeNode 11 72 14 [2,7,11,1,13,4,6,0,5,3] [] [] t218509 = true := by
  decide +kernel
def t218508 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t218508_ok : checkTreeNode 11 72 14 [2,7,11,1,0,4,6,0,5,3] [13] [] t218508 = true := by
  decide +kernel
def t218507 : CertTree := (.conflictDup 1 4 6 8)
theorem t218507_ok : checkTreeNode 11 72 14 [2,10,7,1,0,4,13,5,6,3] [] [] t218507 = true := by
  decide +kernel
def t218506 : CertTree := (.conflictDup 3 5 7 10)
theorem t218506_ok : checkTreeNode 11 72 14 [2,10,7,1,13,4,0,5,6,3] [] [] t218506 = true := by
  decide +kernel
def t218505 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t218505_ok : checkTreeNode 11 72 14 [2,10,7,1,0,4,0,5,6,3] [13] [] t218505 = true := by
  decide +kernel
def t218504 : CertTree := (.conflictDup 0 3 6 8)
theorem t218504_ok : checkTreeNode 11 72 14 [2,10,6,1,0,4,5,13,8,3] [] [] t218504 = true := by
  decide +kernel
def t218503 : CertTree := (.conflictDup 1 4 4 6)
theorem t218503_ok : checkTreeNode 11 72 14 [2,10,6,1,13,4,5,0,8,3] [] [] t218503 = true := by
  decide +kernel
def t218502 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218502_ok : checkTreeNode 11 72 14 [2,10,6,1,0,4,5,0,8,3] [13] [] t218502 = true := by
  decide +kernel
def t218501 : CertTree := (.conflictDup 4 7 7 9)
theorem t218501_ok : checkTreeNode 11 72 14 [2,6,0,1,11,4,5,13,7,3] [] [] t218501 = true := by
  decide +kernel
def t218500 : CertTree := (.conflictDup 1 4 4 7)
theorem t218500_ok : checkTreeNode 11 72 14 [2,6,13,1,11,4,5,0,7,3] [] [] t218500 = true := by
  decide +kernel
def t218499 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218499_ok : checkTreeNode 11 72 14 [2,6,0,1,11,4,5,0,7,3] [13] [] t218499 = true := by
  decide +kernel
def t218498 : CertTree := (.conflictDup 0 4 7 9)
theorem t218498_ok : checkTreeNode 11 72 14 [2,6,11,1,0,4,5,13,7,3] [] [] t218498 = true := by
  decide +kernel
def t218497 : CertTree := (.conflictDup 1 3 4 6)
theorem t218497_ok : checkTreeNode 11 72 14 [2,6,11,1,13,4,5,0,7,3] [] [] t218497 = true := by
  decide +kernel
def t218496 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t218496_ok : checkTreeNode 11 72 14 [2,6,11,1,0,4,5,0,7,3] [13] [] t218496 = true := by
  decide +kernel
def t218495 : CertTree := (.advance 1 3 t225095)
theorem t218495_ok : checkTreeNode 11 72 14 [2,9,5,1,0,4,8,13,7,3] [] [] t218495 = true := by
  dsimp only [t218495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225095_ok]
  decide +kernel
def t218494 : CertTree := (.conflictDup 0 4 4 6)
theorem t218494_ok : checkTreeNode 11 72 14 [2,9,5,1,13,4,8,0,7,3] [] [] t218494 = true := by
  decide +kernel
def t218493 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218493_ok : checkTreeNode 11 72 14 [2,9,5,1,0,4,8,0,7,3] [13] [] t218493 = true := by
  decide +kernel
def t204367 : CertTree := (.conflictDup 4 6 7 9)
theorem t204367_ok : checkTreeNode 11 72 13 [2,7,0,1,12,4,6,11,5,3] [] [] t204367 = true := by
  decide +kernel
def t204366 : CertTree := (.conflictDup 1 3 7 10)
theorem t204366_ok : checkTreeNode 11 72 13 [2,7,12,1,0,4,6,11,5,3] [] [] t204366 = true := by
  decide +kernel
def t204365 : CertTree := (.dual 10004 [(78,p 0x26494834618828c2),(310,p 0x1e31482c418820c2),(930,p 0x1a31482c418820c2),(232,p 0x34629020c6),(698,p 0x162948)] [])
theorem t204365_ok : checkTreeNode 11 72 13 [2,7,0,1,0,4,6,11,5,3] [12] [] t204365 = true := by
  decide +kernel
def t204364 : CertTree := (.branch false t218511 [(2,t218512),(7,t218513)])
theorem t204364_ok : checkTreeNode 11 72 13 [2,7,0,1,11,4,6,0,5,3] [] [] t204364 = true := by
  dsimp only [t204364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218511_ok,t218512_ok,t218513_ok]
  decide +kernel
def t204363 : CertTree := (.branch false t218508 [(4,t218509),(7,t218510)])
theorem t204363_ok : checkTreeNode 11 72 13 [2,7,11,1,0,4,6,0,5,3] [] [] t204363 = true := by
  dsimp only [t204363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218508_ok,t218509_ok,t218510_ok]
  decide +kernel
def t204362 : CertTree := (.conflictDup 0 3 7 9)
theorem t204362_ok : checkTreeNode 11 72 13 [2,9,6,1,0,4,10,12,5,3] [] [] t204362 = true := by
  decide +kernel
def t204361 : CertTree := (.conflictDup 1 4 4 6)
theorem t204361_ok : checkTreeNode 11 72 13 [2,9,6,1,12,4,10,0,5,3] [] [] t204361 = true := by
  decide +kernel
def t204360 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204360_ok : checkTreeNode 11 72 13 [2,9,6,1,0,4,10,0,5,3] [12] [] t204360 = true := by
  decide +kernel
def t204359 : CertTree := (.branch false t218505 [(4,t218506),(6,t218507)])
theorem t204359_ok : checkTreeNode 11 72 13 [2,10,7,1,0,4,0,5,6,3] [] [] t204359 = true := by
  dsimp only [t204359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218505_ok,t218506_ok,t218507_ok]
  decide +kernel
def t204358 : CertTree := (.branch false t218502 [(4,t218503),(7,t218504)])
theorem t204358_ok : checkTreeNode 11 72 13 [2,10,6,1,0,4,5,0,8,3] [] [] t204358 = true := by
  dsimp only [t204358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218502_ok,t218503_ok,t218504_ok]
  decide +kernel
def t204357 : CertTree := (.conflictDup 4 7 7 10)
theorem t204357_ok : checkTreeNode 11 72 13 [2,6,0,1,12,4,5,11,7,3] [] [] t204357 = true := by
  decide +kernel
def t204356 : CertTree := (.conflictDup 0 4 7 10)
theorem t204356_ok : checkTreeNode 11 72 13 [2,6,12,1,0,4,5,11,7,3] [] [] t204356 = true := by
  decide +kernel
def t204355 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t204355_ok : checkTreeNode 11 72 13 [2,6,0,1,0,4,5,11,7,3] [12] [] t204355 = true := by
  decide +kernel
def t204354 : CertTree := (.branch false t218499 [(2,t218500),(7,t218501)])
theorem t204354_ok : checkTreeNode 11 72 13 [2,6,0,1,11,4,5,0,7,3] [] [] t204354 = true := by
  dsimp only [t204354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218499_ok,t218500_ok,t218501_ok]
  decide +kernel
def t204353 : CertTree := (.branch false t218496 [(4,t218497),(7,t218498)])
theorem t204353_ok : checkTreeNode 11 72 13 [2,6,11,1,0,4,5,0,7,3] [] [] t204353 = true := by
  dsimp only [t204353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218496_ok,t218497_ok,t218498_ok]
  decide +kernel
def t204352 : CertTree := (.branch false t218493 [(4,t218494),(7,t218495)])
theorem t204352_ok : checkTreeNode 11 72 13 [2,9,5,1,0,4,8,0,7,3] [] [] t204352 = true := by
  dsimp only [t204352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218493_ok,t218494_ok,t218495_ok]
  decide +kernel
def t178921 : CertTree := (.branch false t204365 [(2,t204366),(4,t204367)])
theorem t178921_ok : checkTreeNode 11 72 12 [2,7,0,1,0,4,6,11,5,3] [] [] t178921 = true := by
  dsimp only [t178921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204365_ok,t204366_ok,t204367_ok]
  decide +kernel
def t178920 : CertTree := (.advance 3 5 t204364)
theorem t178920_ok : checkTreeNode 11 72 12 [2,7,0,1,11,4,6,0,5,3] [] [] t178920 = true := by
  dsimp only [t178920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204364_ok]
  decide +kernel
def t178919 : CertTree := (.advance 2 4 t204363)
theorem t178919_ok : checkTreeNode 11 72 12 [2,7,11,1,0,4,6,0,5,3] [] [] t178919 = true := by
  dsimp only [t178919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204363_ok]
  decide +kernel
def t178918 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178918_ok : checkTreeNode 11 72 12 [2,7,0,1,0,4,6,0,5,3] [11] [] t178918 = true := by
  decide +kernel
def t178917 : CertTree := (.conflictDup 2 5 7 10)
theorem t178917_ok : checkTreeNode 11 72 12 [2,0,6,1,11,4,9,10,5,3] [] [] t178917 = true := by
  decide +kernel
def t178916 : CertTree := (.conflictDup 1 4 7 10)
theorem t178916_ok : checkTreeNode 11 72 12 [2,11,6,1,0,4,9,10,5,3] [] [] t178916 = true := by
  decide +kernel
def t178915 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178915_ok : checkTreeNode 11 72 12 [2,0,6,1,0,4,9,10,5,3] [11] [] t178915 = true := by
  decide +kernel
def t178914 : CertTree := (.conflictDup 0 4 7 10)
theorem t178914_ok : checkTreeNode 11 72 12 [2,10,6,1,0,4,9,11,5,3] [] [] t178914 = true := by
  decide +kernel
def t178913 : CertTree := (.conflictDup 1 3 3 6)
theorem t178913_ok : checkTreeNode 11 72 12 [2,10,6,1,11,4,9,0,5,3] [] [] t178913 = true := by
  decide +kernel
def t178912 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t178912_ok : checkTreeNode 11 72 12 [2,10,6,1,0,4,9,0,5,3] [11] [] t178912 = true := by
  decide +kernel
def t178911 : CertTree := (.branch false t204360 [(4,t204361),(7,t204362)])
theorem t178911_ok : checkTreeNode 11 72 12 [2,9,6,1,0,4,10,0,5,3] [] [] t178911 = true := by
  dsimp only [t178911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204360_ok,t204361_ok,t204362_ok]
  decide +kernel
def t178910 : CertTree := (.advance 0 2 t204359)
theorem t178910_ok : checkTreeNode 11 72 12 [2,10,7,1,0,4,0,5,6,3] [] [] t178910 = true := by
  dsimp only [t178910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204359_ok]
  decide +kernel
def t178909 : CertTree := (.conflictDup 4 6 7 10)
theorem t178909_ok : checkTreeNode 11 72 12 [2,6,0,1,11,4,9,5,7,3] [] [] t178909 = true := by
  decide +kernel
def t178908 : CertTree := (.conflictDup 2 4 7 9)
theorem t178908_ok : checkTreeNode 11 72 12 [2,6,11,1,0,4,9,5,7,3] [] [] t178908 = true := by
  decide +kernel
def t178907 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178907_ok : checkTreeNode 11 72 12 [2,6,0,1,0,4,9,5,7,3] [11] [] t178907 = true := by
  decide +kernel
def t178906 : CertTree := (.advance 0 2 t204358)
theorem t178906_ok : checkTreeNode 11 72 12 [2,10,6,1,0,4,5,0,8,3] [] [] t178906 = true := by
  dsimp only [t178906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204358_ok]
  decide +kernel
def t178905 : CertTree := (.conflictDup 1 3 8 10)
theorem t178905_ok : checkTreeNode 11 72 12 [2,8,6,1,0,4,5,0,11,3] [] [] t178905 = true := by
  decide +kernel
def t178904 : CertTree := (.conflictDup 0 3 6 8)
theorem t178904_ok : checkTreeNode 11 72 12 [2,8,6,1,0,4,5,11,0,3] [] [] t178904 = true := by
  decide +kernel
def t178903 : CertTree := (.conflictDup 1 4 4 6)
theorem t178903_ok : checkTreeNode 11 72 12 [2,8,6,1,11,4,5,0,0,3] [] [] t178903 = true := by
  decide +kernel
def t178902 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t178902_ok : checkTreeNode 11 72 12 [2,8,6,1,0,4,5,0,0,3] [11] [] t178902 = true := by
  decide +kernel
def t178901 : CertTree := (.branch false t204355 [(2,t204356),(4,t204357)])
theorem t178901_ok : checkTreeNode 11 72 12 [2,6,0,1,0,4,5,11,7,3] [] [] t178901 = true := by
  dsimp only [t178901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204355_ok,t204356_ok,t204357_ok]
  decide +kernel
def t178900 : CertTree := (.advance 3 5 t204354)
theorem t178900_ok : checkTreeNode 11 72 12 [2,6,0,1,11,4,5,0,7,3] [] [] t178900 = true := by
  dsimp only [t178900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204354_ok]
  decide +kernel
def t178899 : CertTree := (.advance 2 4 t204353)
theorem t178899_ok : checkTreeNode 11 72 12 [2,6,11,1,0,4,5,0,7,3] [] [] t178899 = true := by
  dsimp only [t178899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204353_ok]
  decide +kernel
def t178898 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178898_ok : checkTreeNode 11 72 12 [2,6,0,1,0,4,5,0,7,3] [11] [] t178898 = true := by
  decide +kernel
def t178897 : CertTree := (.conflictDup 3 6 7 9)
theorem t178897_ok : checkTreeNode 11 72 12 [2,0,5,1,11,4,8,9,7,3] [] [] t178897 = true := by
  decide +kernel
def t178896 : CertTree := (.conflictDup 0 4 7 10)
theorem t178896_ok : checkTreeNode 11 72 12 [2,11,5,1,0,4,8,9,7,3] [] [] t178896 = true := by
  decide +kernel
def t178895 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t178895_ok : checkTreeNode 11 72 12 [2,0,5,1,0,4,8,9,7,3] [11] [] t178895 = true := by
  decide +kernel
def t178894 : CertTree := (.advance 5 7 t204352)
theorem t178894_ok : checkTreeNode 11 72 12 [2,9,5,1,0,4,8,0,7,3] [] [] t178894 = true := by
  dsimp only [t178894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204352_ok]
  decide +kernel
def t145078 : CertTree := (.conflictDup 5 7 7 10)
theorem t145078_ok : checkTreeNode 11 72 11 [2,7,0,1,0,4,10,6,5,3] [] [] t145078 = true := by
  decide +kernel
def t145077 : CertTree := (.conflictDup 4 6 7 10)
theorem t145077_ok : checkTreeNode 11 72 11 [2,7,0,1,10,4,0,6,5,3] [] [] t145077 = true := by
  decide +kernel
def t145076 : CertTree := (.conflictDup 2 4 7 9)
theorem t145076_ok : checkTreeNode 11 72 11 [2,7,10,1,0,4,0,6,5,3] [] [] t145076 = true := by
  decide +kernel
def t145075 : CertTree := (.dual 10002 [(698,p 0x1528e622394834518828c2),(232,p 0x1520e61e31482c418820c2),(233,p 0x111ce61a314824418820c2)] [])
theorem t145075_ok : checkTreeNode 11 72 11 [2,7,0,1,0,4,0,6,5,3] [10] [] t145075 = true := by
  decide +kernel
def t145074 : CertTree := (.branch false t178918 [(2,t178919),(4,t178920),(7,t178921)])
theorem t145074_ok : checkTreeNode 11 72 11 [2,7,0,1,0,4,6,0,5,3] [] [] t145074 = true := by
  dsimp only [t145074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178918_ok,t178919_ok,t178920_ok,t178921_ok]
  decide +kernel
def t145073 : CertTree := (.conflictDup 5 7 7 9)
theorem t145073_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,10,9,5,3] [] [] t145073 = true := by
  decide +kernel
def t145072 : CertTree := (.conflictDup 2 5 7 10)
theorem t145072_ok : checkTreeNode 11 72 11 [2,0,6,1,10,4,0,9,5,3] [] [] t145072 = true := by
  decide +kernel
def t145071 : CertTree := (.conflictDup 1 4 7 10)
theorem t145071_ok : checkTreeNode 11 72 11 [2,10,6,1,0,4,0,9,5,3] [] [] t145071 = true := by
  decide +kernel
def t145070 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t145070_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,0,9,5,3] [10] [] t145070 = true := by
  decide +kernel
def t145069 : CertTree := (.branch false t178915 [(1,t178916),(4,t178917)])
theorem t145069_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,9,10,5,3] [] [] t145069 = true := by
  dsimp only [t145069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178915_ok,t178916_ok,t178917_ok]
  decide +kernel
def t145068 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t145068_ok : checkTreeNode 11 72 11 [2,0,6,1,10,4,9,0,5,3] [] [] t145068 = true := by
  decide +kernel
def t145067 : CertTree := (.branch false t178912 [(4,t178913),(7,t178914)])
theorem t145067_ok : checkTreeNode 11 72 11 [2,10,6,1,0,4,9,0,5,3] [] [] t145067 = true := by
  dsimp only [t145067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178912_ok,t178913_ok,t178914_ok]
  decide +kernel
def t145066 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145066_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,9,0,5,3] [10] [] t145066 = true := by
  decide +kernel
def t145065 : CertTree := (.conflictDup 0 4 7 10)
theorem t145065_ok : checkTreeNode 11 72 11 [2,9,6,1,0,4,0,10,5,3] [] [] t145065 = true := by
  decide +kernel
def t145064 : CertTree := (.advance 0 2 t178911)
theorem t145064_ok : checkTreeNode 11 72 11 [2,9,6,1,0,4,10,0,5,3] [] [] t145064 = true := by
  dsimp only [t145064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178911_ok]
  decide +kernel
def t145063 : CertTree := (.conflictDup 1 3 3 6)
theorem t145063_ok : checkTreeNode 11 72 11 [2,9,6,1,10,4,0,0,5,3] [] [] t145063 = true := by
  decide +kernel
def t145062 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t145062_ok : checkTreeNode 11 72 11 [2,9,6,1,0,4,0,0,5,3] [10] [] t145062 = true := by
  decide +kernel
def t145061 : CertTree := (.conflictDup 5 7 7 10)
theorem t145061_ok : checkTreeNode 11 72 11 [2,0,7,1,0,4,10,5,6,3] [] [] t145061 = true := by
  decide +kernel
def t145060 : CertTree := (.conflictDup 4 6 7 10)
theorem t145060_ok : checkTreeNode 11 72 11 [2,0,7,1,10,4,0,5,6,3] [] [] t145060 = true := by
  decide +kernel
def t145059 : CertTree := (.advance 7 9 t178910)
theorem t145059_ok : checkTreeNode 11 72 11 [2,10,7,1,0,4,0,5,6,3] [] [] t145059 = true := by
  dsimp only [t145059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178910_ok]
  decide +kernel
def t145058 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t145058_ok : checkTreeNode 11 72 11 [2,0,7,1,0,4,0,5,6,3] [10] [] t145058 = true := by
  decide +kernel
def t145057 : CertTree := (.branch false t178907 [(2,t178908),(4,t178909)])
theorem t145057_ok : checkTreeNode 11 72 11 [2,6,0,1,0,4,9,5,7,3] [] [] t145057 = true := by
  dsimp only [t145057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178907_ok,t178908_ok,t178909_ok]
  decide +kernel
def t145056 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t145056_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,5,10,8,3] [] [] t145056 = true := by
  decide +kernel
def t145055 : CertTree := (.conflictDup 3 5 8 10)
theorem t145055_ok : checkTreeNode 11 72 11 [2,0,6,1,10,4,5,0,8,3] [] [] t145055 = true := by
  decide +kernel
def t145054 : CertTree := (.advance 8 10 t178906)
theorem t145054_ok : checkTreeNode 11 72 11 [2,10,6,1,0,4,5,0,8,3] [] [] t145054 = true := by
  dsimp only [t145054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178906_ok]
  decide +kernel
def t145053 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145053_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,5,0,8,3] [10] [] t145053 = true := by
  decide +kernel
def t145052 : CertTree := (.branch false t178902 [(4,t178903),(7,t178904),(8,t178905)])
theorem t145052_ok : checkTreeNode 11 72 11 [2,8,6,1,0,4,5,0,0,3] [] [] t145052 = true := by
  dsimp only [t145052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178902_ok,t178903_ok,t178904_ok,t178905_ok]
  decide +kernel
def t145051 : CertTree := (.branch false t178898 [(2,t178899),(4,t178900),(7,t178901)])
theorem t145051_ok : checkTreeNode 11 72 11 [2,6,0,1,0,4,5,0,7,3] [] [] t145051 = true := by
  dsimp only [t145051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178898_ok,t178899_ok,t178900_ok,t178901_ok]
  decide +kernel
def t145050 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t145050_ok : checkTreeNode 11 72 11 [2,6,0,1,0,4,5,7,10,3] [] [] t145050 = true := by
  decide +kernel
def t145049 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t145049_ok : checkTreeNode 11 72 11 [2,6,0,1,10,4,5,7,0,3] [] [] t145049 = true := by
  decide +kernel
def t145048 : CertTree := (.conflictDup 1 3 5 8)
theorem t145048_ok : checkTreeNode 11 72 11 [2,6,10,1,0,4,5,7,0,3] [] [] t145048 = true := by
  decide +kernel
def t145047 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t145047_ok : checkTreeNode 11 72 11 [2,6,0,1,0,4,5,7,0,3] [10] [] t145047 = true := by
  decide +kernel
def t145046 : CertTree := (.branch false t178895 [(1,t178896),(4,t178897)])
theorem t145046_ok : checkTreeNode 11 72 11 [2,0,5,1,0,4,8,9,7,3] [] [] t145046 = true := by
  dsimp only [t145046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178895_ok,t178896_ok,t178897_ok]
  decide +kernel
def t145045 : CertTree := (.advance 0 2 t178894)
theorem t145045_ok : checkTreeNode 11 72 11 [2,9,5,1,0,4,8,0,7,3] [] [] t145045 = true := by
  dsimp only [t145045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178894_ok]
  decide +kernel
def t105826 : CertTree := (.branch false t145075 [(2,t145076),(4,t145077),(6,t145078)])
theorem t105826_ok : checkTreeNode 11 72 10 [2,7,0,1,0,4,0,6,5,3] [] [] t105826 = true := by
  dsimp only [t105826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145075_ok,t145076_ok,t145077_ok,t145078_ok]
  decide +kernel
def t105825 : CertTree := (.advance 5 7 t145074)
theorem t105825_ok : checkTreeNode 11 72 10 [2,7,0,1,0,4,6,0,5,3] [] [] t105825 = true := by
  dsimp only [t105825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145074_ok]
  decide +kernel
def t105824 : CertTree := (.branch false t145070 [(1,t145071),(4,t145072),(6,t145073)])
theorem t105824_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,0,9,5,3] [] [] t105824 = true := by
  dsimp only [t105824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145070_ok,t145071_ok,t145072_ok,t145073_ok]
  decide +kernel
def t105823 : CertTree := (.branch false t145066 [(1,t145067),(4,t145068),(7,t145069)])
theorem t105823_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,9,0,5,3] [] [] t105823 = true := by
  dsimp only [t105823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145066_ok,t145067_ok,t145068_ok,t145069_ok]
  decide +kernel
def t105822 : CertTree := (.dual 16 [(1,p 0x154c839839ca1ce4122082),(1,p 0x1544739839ca1ce4122082),(2,p 0x54f1ce60a1082)] [])
theorem t105822_ok : checkTreeNode 11 72 10 [2,0,6,1,9,4,0,0,5,3] [] [] t105822 = true := by
  decide +kernel
def t105821 : CertTree := (.branch false t145062 [(4,t145063),(6,t145064),(7,t145065)])
theorem t105821_ok : checkTreeNode 11 72 10 [2,9,6,1,0,4,0,0,5,3] [] [] t105821 = true := by
  dsimp only [t105821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145062_ok,t145063_ok,t145064_ok,t145065_ok]
  decide +kernel
def t105820 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105820_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,0,0,5,3] [9] [] t105820 = true := by
  decide +kernel
def t105819 : CertTree := (.branch false t145058 [(1,t145059),(4,t145060),(6,t145061)])
theorem t105819_ok : checkTreeNode 11 72 10 [2,0,7,1,0,4,0,5,6,3] [] [] t105819 = true := by
  dsimp only [t105819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145058_ok,t145059_ok,t145060_ok,t145061_ok]
  decide +kernel
def t105818 : CertTree := (.conflictDup 5 7 7 9)
theorem t105818_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,9,5,8,3] [] [] t105818 = true := by
  decide +kernel
def t105817 : CertTree := (.conflictDup 2 5 7 10)
theorem t105817_ok : checkTreeNode 11 72 10 [2,0,6,1,9,4,0,5,8,3] [] [] t105817 = true := by
  decide +kernel
def t105816 : CertTree := (.conflictDup 0 2 8 10)
theorem t105816_ok : checkTreeNode 11 72 10 [2,9,6,1,0,4,0,5,8,3] [] [] t105816 = true := by
  decide +kernel
def t105815 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105815_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,0,5,8,3] [9] [] t105815 = true := by
  decide +kernel
def t105814 : CertTree := (.advance 8 10 t145057)
theorem t105814_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,9,5,7,3] [] [] t105814 = true := by
  dsimp only [t105814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145057_ok]
  decide +kernel
def t105813 : CertTree := (.conflictDup 3 5 8 10)
theorem t105813_ok : checkTreeNode 11 72 10 [2,6,0,1,9,4,0,5,7,3] [] [] t105813 = true := by
  decide +kernel
def t105812 : CertTree := (.conflictDup 2 4 8 10)
theorem t105812_ok : checkTreeNode 11 72 10 [2,6,9,1,0,4,0,5,7,3] [] [] t105812 = true := by
  decide +kernel
def t105811 : CertTree := (.dual 7 [(1,p 0x1520e61e31482c418820c2)] [])
theorem t105811_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,0,5,7,3] [9] [] t105811 = true := by
  decide +kernel
def t105810 : CertTree := (.conflictDup 6 8 8 10)
theorem t105810_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,7,5,9,3] [] [] t105810 = true := by
  decide +kernel
def t105809 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t105809_ok : checkTreeNode 11 72 10 [2,6,0,1,9,4,7,5,0,3] [] [] t105809 = true := by
  decide +kernel
def t105808 : CertTree := (.conflictDup 1 4 5 8)
theorem t105808_ok : checkTreeNode 11 72 10 [2,6,9,1,0,4,7,5,0,3] [] [] t105808 = true := by
  decide +kernel
def t105807 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t105807_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,7,5,0,3] [9] [] t105807 = true := by
  decide +kernel
def t105806 : CertTree := (.branch false t145053 [(1,t145054),(4,t145055),(7,t145056)])
theorem t105806_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,5,0,8,3] [] [] t105806 = true := by
  dsimp only [t105806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145053_ok,t145054_ok,t145055_ok,t145056_ok]
  decide +kernel
def t105805 : CertTree := (.advance 0 2 t145052)
theorem t105805_ok : checkTreeNode 11 72 10 [2,8,6,1,0,4,5,0,0,3] [] [] t105805 = true := by
  dsimp only [t105805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145052_ok]
  decide +kernel
def t105804 : CertTree := (.advance 8 10 t145051)
theorem t105804_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,5,0,7,3] [] [] t105804 = true := by
  dsimp only [t105804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145051_ok]
  decide +kernel
def t105803 : CertTree := (.branch false t145047 [(2,t145048),(4,t145049),(8,t145050)])
theorem t105803_ok : checkTreeNode 11 72 10 [2,6,0,1,0,4,5,7,0,3] [] [] t105803 = true := by
  dsimp only [t105803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145047_ok,t145048_ok,t145049_ok,t145050_ok]
  decide +kernel
def t105802 : CertTree := (.dual 10002 [(1667,p 0x1a314818a3122082)] [])
theorem t105802_ok : checkTreeNode 11 72 10 [2,0,5,1,0,4,9,8,7,3] [] [] t105802 = true := by
  decide +kernel
def t105801 : CertTree := (.conflictDup 3 5 8 10)
theorem t105801_ok : checkTreeNode 11 72 10 [2,0,5,1,9,4,0,8,7,3] [] [] t105801 = true := by
  decide +kernel
def t105800 : CertTree := (.conflictDup 1 4 7 9)
theorem t105800_ok : checkTreeNode 11 72 10 [2,9,5,1,0,4,0,8,7,3] [] [] t105800 = true := by
  decide +kernel
def t105799 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105799_ok : checkTreeNode 11 72 10 [2,0,5,1,0,4,0,8,7,3] [9] [] t105799 = true := by
  decide +kernel
def t105798 : CertTree := (.advance 8 10 t145046)
theorem t105798_ok : checkTreeNode 11 72 10 [2,0,5,1,0,4,8,9,7,3] [] [] t105798 = true := by
  dsimp only [t105798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145046_ok]
  decide +kernel
def t105797 : CertTree := (.conflictDup 3 5 8 10)
theorem t105797_ok : checkTreeNode 11 72 10 [2,0,5,1,9,4,8,0,7,3] [] [] t105797 = true := by
  decide +kernel
def t105796 : CertTree := (.advance 8 10 t145045)
theorem t105796_ok : checkTreeNode 11 72 10 [2,9,5,1,0,4,8,0,7,3] [] [] t105796 = true := by
  dsimp only [t105796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145045_ok]
  decide +kernel
def t105795 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105795_ok : checkTreeNode 11 72 10 [2,0,5,1,0,4,8,0,7,3] [9] [] t105795 = true := by
  decide +kernel
def t105794 : CertTree := (.dual 10002 [(1667,p 0x1a314818a3122082)] [])
theorem t105794_ok : checkTreeNode 11 72 10 [2,0,5,1,0,4,9,7,8,3] [] [] t105794 = true := by
  decide +kernel
def t105793 : CertTree := (.conflictDup 2 5 7 9)
theorem t105793_ok : checkTreeNode 11 72 10 [2,0,5,1,9,4,0,7,8,3] [] [] t105793 = true := by
  decide +kernel
def t105792 : CertTree := (.conflictDup 0 2 8 10)
theorem t105792_ok : checkTreeNode 11 72 10 [2,9,5,1,0,4,0,7,8,3] [] [] t105792 = true := by
  decide +kernel
def t105791 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105791_ok : checkTreeNode 11 72 10 [2,0,5,1,0,4,0,7,8,3] [9] [] t105791 = true := by
  decide +kernel
def t66689 : CertTree := (.advance 0 2 t105826)
theorem t66689_ok : checkTreeNode 11 72 9 [2,7,0,1,0,4,0,6,5,3] [] [] t66689 = true := by
  dsimp only [t66689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105826_ok]
  decide +kernel
def t66688 : CertTree := (.advance 0 2 t105825)
theorem t66688_ok : checkTreeNode 11 72 9 [2,7,0,1,0,4,6,0,5,3] [] [] t66688 = true := by
  dsimp only [t66688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105825_ok]
  decide +kernel
def t66687 : CertTree := (.branch false t105820 [(1,t105821),(4,t105822),(6,t105823),(7,t105824)])
theorem t66687_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,0,0,5,3] [] [] t66687 = true := by
  dsimp only [t66687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105820_ok,t105821_ok,t105822_ok,t105823_ok,t105824_ok]
  decide +kernel
def t66686 : CertTree := (.advance 8 10 t105819)
theorem t66686_ok : checkTreeNode 11 72 9 [2,0,7,1,0,4,0,5,6,3] [] [] t66686 = true := by
  dsimp only [t66686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105819_ok]
  decide +kernel
def t66685 : CertTree := (.conflictDup 6 8 8 10)
theorem t66685_ok : checkTreeNode 11 72 9 [2,7,0,1,0,4,6,5,8,3] [] [] t66685 = true := by
  decide +kernel
def t66684 : CertTree := (.conflictDup 0 2 3 5)
theorem t66684_ok : checkTreeNode 11 72 9 [2,7,0,1,8,4,6,5,0,3] [] [] t66684 = true := by
  decide +kernel
def t66683 : CertTree := (.conflictDup 1 3 5 8)
theorem t66683_ok : checkTreeNode 11 72 9 [2,7,8,1,0,4,6,5,0,3] [] [] t66683 = true := by
  decide +kernel
def t66682 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66682_ok : checkTreeNode 11 72 9 [2,7,0,1,0,4,6,5,0,3] [8] [] t66682 = true := by
  decide +kernel
def t66681 : CertTree := (.conflictDup 3 6 8 10)
theorem t66681_ok : checkTreeNode 11 72 9 [2,0,0,1,6,4,0,5,8,3] [] [] t66681 = true := by
  decide +kernel
def t66680 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66680_ok : checkTreeNode 11 72 9 [2,0,0,1,6,4,8,5,0,3] [] [] t66680 = true := by
  decide +kernel
def t66679 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t66679_ok : checkTreeNode 11 72 9 [2,0,8,1,6,4,0,5,0,3] [] [] t66679 = true := by
  decide +kernel
def t66678 : CertTree := (.conflictDup 0 2 4 6)
theorem t66678_ok : checkTreeNode 11 72 9 [2,8,0,1,6,4,0,5,0,3] [] [] t66678 = true := by
  decide +kernel
def t66677 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t66677_ok : checkTreeNode 11 72 9 [2,0,0,1,6,4,0,5,0,3] [8] [] t66677 = true := by
  decide +kernel
def t66676 : CertTree := (.branch false t105815 [(1,t105816),(4,t105817),(6,t105818)])
theorem t66676_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,0,5,8,3] [] [] t66676 = true := by
  dsimp only [t66676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105815_ok,t105816_ok,t105817_ok,t105818_ok]
  decide +kernel
def t66675 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t66675_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,8,5,0,3] [] [] t66675 = true := by
  decide +kernel
def t66674 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t66674_ok : checkTreeNode 11 72 9 [2,0,6,1,8,4,0,5,0,3] [] [] t66674 = true := by
  decide +kernel
def t66673 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66673_ok : checkTreeNode 11 72 9 [2,8,6,1,0,4,0,5,0,3] [] [] t66673 = true := by
  decide +kernel
def t66672 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t66672_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,0,5,0,3] [8] [] t66672 = true := by
  decide +kernel
def t66671 : CertTree := (.branch false t105811 [(2,t105812),(4,t105813),(6,t105814)])
theorem t66671_ok : checkTreeNode 11 72 9 [2,6,0,1,0,4,0,5,7,3] [] [] t66671 = true := by
  dsimp only [t66671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105811_ok,t105812_ok,t105813_ok,t105814_ok]
  decide +kernel
def t66670 : CertTree := (.branch false t105807 [(2,t105808),(4,t105809),(8,t105810)])
theorem t66670_ok : checkTreeNode 11 72 9 [2,6,0,1,0,4,7,5,0,3] [] [] t66670 = true := by
  dsimp only [t66670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105807_ok,t105808_ok,t105809_ok,t105810_ok]
  decide +kernel
def t66669 : CertTree := (.advance 5 7 t105806)
theorem t66669_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,5,0,8,3] [] [] t66669 = true := by
  dsimp only [t66669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105806_ok]
  decide +kernel
def t66668 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t66668_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,5,8,0,3] [] [] t66668 = true := by
  decide +kernel
def t66667 : CertTree := (.conflictDup 3 5 5 7)
theorem t66667_ok : checkTreeNode 11 72 9 [2,0,6,1,8,4,5,0,0,3] [] [] t66667 = true := by
  decide +kernel
def t66666 : CertTree := (.advance 5 7 t105805)
theorem t66666_ok : checkTreeNode 11 72 9 [2,8,6,1,0,4,5,0,0,3] [] [] t66666 = true := by
  dsimp only [t66666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105805_ok]
  decide +kernel
def t66665 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66665_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,5,0,0,3] [8] [] t66665 = true := by
  decide +kernel
def t66664 : CertTree := (.advance 5 7 t105804)
theorem t66664_ok : checkTreeNode 11 72 9 [2,6,0,1,0,4,5,0,7,3] [] [] t66664 = true := by
  dsimp only [t66664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105804_ok]
  decide +kernel
def t66663 : CertTree := (.advance 5 7 t105803)
theorem t66663_ok : checkTreeNode 11 72 9 [2,6,0,1,0,4,5,7,0,3] [] [] t66663 = true := by
  dsimp only [t66663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105803_ok]
  decide +kernel
def t66662 : CertTree := (.branch false t105799 [(1,t105800),(4,t105801),(6,t105802)])
theorem t66662_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,0,8,7,3] [] [] t66662 = true := by
  dsimp only [t66662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105799_ok,t105800_ok,t105801_ok,t105802_ok]
  decide +kernel
def t66661 : CertTree := (.branch false t105795 [(1,t105796),(4,t105797),(7,t105798)])
theorem t66661_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,8,0,7,3] [] [] t66661 = true := by
  dsimp only [t66661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105795_ok,t105796_ok,t105797_ok,t105798_ok]
  decide +kernel
def t66660 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t66660_ok : checkTreeNode 11 72 9 [2,0,5,1,8,4,0,0,7,3] [] [] t66660 = true := by
  decide +kernel
def t66659 : CertTree := (.conflictDup 0 2 8 10)
theorem t66659_ok : checkTreeNode 11 72 9 [2,8,5,1,0,4,0,0,7,3] [] [] t66659 = true := by
  decide +kernel
def t66658 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t66658_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,0,0,7,3] [8] [] t66658 = true := by
  decide +kernel
def t66657 : CertTree := (.branch false t105791 [(1,t105792),(4,t105793),(6,t105794)])
theorem t66657_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,0,7,8,3] [] [] t66657 = true := by
  dsimp only [t66657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105791_ok,t105792_ok,t105793_ok,t105794_ok]
  decide +kernel
def t66656 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t66656_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,8,7,0,3] [] [] t66656 = true := by
  decide +kernel
def t66655 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t66655_ok : checkTreeNode 11 72 9 [2,0,5,1,8,4,0,7,0,3] [] [] t66655 = true := by
  decide +kernel
def t66654 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66654_ok : checkTreeNode 11 72 9 [2,8,5,1,0,4,0,7,0,3] [] [] t66654 = true := by
  decide +kernel
def t66653 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t66653_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,0,7,0,3] [8] [] t66653 = true := by
  decide +kernel
def t66652 : CertTree := (.conflictDup 5 7 8 10)
theorem t66652_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,7,0,8,3] [] [] t66652 = true := by
  decide +kernel
def t66651 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t66651_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,7,8,0,3] [] [] t66651 = true := by
  decide +kernel
def t66650 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t66650_ok : checkTreeNode 11 72 9 [2,0,5,1,8,4,7,0,0,3] [] [] t66650 = true := by
  decide +kernel
def t66649 : CertTree := (.dual 10000 [(3333,p 0x55121071a2948),(1667,p 0xaa2420e)] [])
theorem t66649_ok : checkTreeNode 11 72 9 [2,8,5,1,0,4,7,0,0,3] [] [] t66649 = true := by
  decide +kernel
def t66648 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66648_ok : checkTreeNode 11 72 9 [2,0,5,1,0,4,7,0,0,3] [8] [] t66648 = true := by
  decide +kernel
def t35355 : CertTree := (.conflictDup 5 7 7 9)
theorem t35355_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,7,6,5,3] [] [] t35355 = true := by
  decide +kernel
def t35354 : CertTree := (.conflictDup 3 5 8 10)
theorem t35354_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,0,6,5,3] [] [] t35354 = true := by
  decide +kernel
def t35353 : CertTree := (.conflictDup 2 4 8 10)
theorem t35353_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,0,6,5,3] [] [] t35353 = true := by
  decide +kernel
def t35352 : CertTree := (.advance 8 10 t66689)
theorem t35352_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,0,6,5,3] [] [] t35352 = true := by
  dsimp only [t35352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66689_ok]
  decide +kernel
def t35351 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t35351_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,0,6,5,3] [7] [] t35351 = true := by
  decide +kernel
def t35350 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t35350_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,6,7,5,3] [] [] t35350 = true := by
  decide +kernel
def t35349 : CertTree := (.conflictDup 3 5 8 10)
theorem t35349_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,6,0,5,3] [] [] t35349 = true := by
  decide +kernel
def t35348 : CertTree := (.conflictDup 2 4 8 10)
theorem t35348_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,6,0,5,3] [] [] t35348 = true := by
  decide +kernel
def t35347 : CertTree := (.advance 8 10 t66688)
theorem t35347_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,6,0,5,3] [] [] t35347 = true := by
  dsimp only [t35347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66688_ok]
  decide +kernel
def t35346 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t35346_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,6,0,5,3] [7] [] t35346 = true := by
  decide +kernel
def t35345 : CertTree := (.advance 8 10 t66687)
theorem t35345_ok : checkTreeNode 11 72 8 [2,0,6,1,0,4,0,0,5,3] [] [] t35345 = true := by
  dsimp only [t35345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66687_ok]
  decide +kernel
def t35344 : CertTree := (.conflictDup 5 7 7 9)
theorem t35344_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,7,5,6,3] [] [] t35344 = true := by
  decide +kernel
def t35343 : CertTree := (.conflictDup 4 6 7 9)
theorem t35343_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,0,5,6,3] [] [] t35343 = true := by
  decide +kernel
def t35342 : CertTree := (.advance 2 4 t66686)
theorem t35342_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,0,5,6,3] [] [] t35342 = true := by
  dsimp only [t35342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66686_ok]
  decide +kernel
def t35341 : CertTree := (.conflictDup 0 2 8 10)
theorem t35341_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,0,5,6,3] [] [] t35341 = true := by
  decide +kernel
def t35340 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35340_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,0,5,6,3] [7] [] t35340 = true := by
  decide +kernel
def t35339 : CertTree := (.conflictDup 5 7 8 10)
theorem t35339_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,6,5,7,3] [] [] t35339 = true := by
  decide +kernel
def t35338 : CertTree := (.conflictDup 4 6 6 8)
theorem t35338_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,6,5,0,3] [] [] t35338 = true := by
  decide +kernel
def t35337 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e292622414818a3122082),(1111,p 0x15292812938d18a4122082)] [])
theorem t35337_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,6,5,0,3] [] [] t35337 = true := by
  decide +kernel
def t35336 : CertTree := (.branch false t66682 [(2,t66683),(4,t66684),(8,t66685)])
theorem t35336_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,6,5,0,3] [] [] t35336 = true := by
  dsimp only [t35336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66682_ok,t66683_ok,t66684_ok,t66685_ok]
  decide +kernel
def t35335 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t35335_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,6,5,0,3] [7] [] t35335 = true := by
  decide +kernel
def t35334 : CertTree := (.branch false t66677 [(1,t66678),(2,t66679),(6,t66680),(8,t66681)])
theorem t35334_ok : checkTreeNode 11 72 8 [2,0,0,1,6,4,0,5,0,3] [] [] t35334 = true := by
  dsimp only [t35334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66677_ok,t66678_ok,t66679_ok,t66680_ok,t66681_ok]
  decide +kernel
def t35333 : CertTree := (.branch false t66672 [(1,t66673),(4,t66674),(6,t66675),(8,t66676)])
theorem t35333_ok : checkTreeNode 11 72 8 [2,0,6,1,0,4,0,5,0,3] [] [] t35333 = true := by
  dsimp only [t35333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66672_ok,t66673_ok,t66674_ok,t66675_ok,t66676_ok]
  decide +kernel
def t35332 : CertTree := (.advance 0 2 t66671)
theorem t35332_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,0,5,7,3] [] [] t35332 = true := by
  dsimp only [t35332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66671_ok]
  decide +kernel
def t35331 : CertTree := (.advance 0 2 t66670)
theorem t35331_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,7,5,0,3] [] [] t35331 = true := by
  dsimp only [t35331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66670_ok]
  decide +kernel
def t35330 : CertTree := (.conflictDup 0 2 3 5)
theorem t35330_ok : checkTreeNode 11 72 8 [2,6,0,1,7,4,0,5,0,3] [] [] t35330 = true := by
  decide +kernel
def t35329 : CertTree := (.conflictDup 0 2 2 4)
theorem t35329_ok : checkTreeNode 11 72 8 [2,6,7,1,0,4,0,5,0,3] [] [] t35329 = true := by
  decide +kernel
def t35328 : CertTree := (.dual 5 [(1,p 0xa94941120e61e314824418818c2)] [])
theorem t35328_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,0,5,0,3] [7] [] t35328 = true := by
  decide +kernel
def t35327 : CertTree := (.dual 9999 [(667,p 0x3c72905962082),(666,p 0x3c72905922082),(1334,p 0x1084)] [])
theorem t35327_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,5,6,7,3] [] [] t35327 = true := by
  decide +kernel
def t35326 : CertTree := (.conflictDup 4 6 6 8)
theorem t35326_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,5,6,0,3] [] [] t35326 = true := by
  decide +kernel
def t35325 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29261e394818a3122082)] [])
theorem t35325_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,5,6,0,3] [] [] t35325 = true := by
  decide +kernel
def t35324 : CertTree := (.conflictDup 0 2 5 7)
theorem t35324_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,5,6,0,3] [] [] t35324 = true := by
  decide +kernel
def t35323 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t35323_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,5,6,0,3] [7] [] t35323 = true := by
  decide +kernel
def t35322 : CertTree := (.branch false t66665 [(1,t66666),(4,t66667),(7,t66668),(8,t66669)])
theorem t35322_ok : checkTreeNode 11 72 8 [2,0,6,1,0,4,5,0,0,3] [] [] t35322 = true := by
  dsimp only [t35322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66665_ok,t66666_ok,t66667_ok,t66668_ok,t66669_ok]
  decide +kernel
def t35321 : CertTree := (.advance 0 2 t66664)
theorem t35321_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,5,0,7,3] [] [] t35321 = true := by
  dsimp only [t35321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66664_ok]
  decide +kernel
def t35320 : CertTree := (.advance 0 2 t66663)
theorem t35320_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,5,7,0,3] [] [] t35320 = true := by
  dsimp only [t35320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66663_ok]
  decide +kernel
def t35319 : CertTree := (.conflictDup 0 2 3 5)
theorem t35319_ok : checkTreeNode 11 72 8 [2,6,0,1,7,4,5,0,0,3] [] [] t35319 = true := by
  decide +kernel
def t35318 : CertTree := (.conflictDup 0 2 2 4)
theorem t35318_ok : checkTreeNode 11 72 8 [2,6,7,1,0,4,5,0,0,3] [] [] t35318 = true := by
  decide +kernel
def t35317 : CertTree := (.dual 10001 [(588,p 0xaaa4a0e21061e314824418820c2),(588,p 0xaaa420e21061e314824418820c2),(589,p 0x55521071e314824418818c2),(1176,p 0x548420294a)] [])
theorem t35317_ok : checkTreeNode 11 72 8 [2,6,0,1,0,4,5,0,0,3] [7] [] t35317 = true := by
  decide +kernel
def t35316 : CertTree := (.branch false t66658 [(1,t66659),(4,t66660),(6,t66661),(7,t66662)])
theorem t35316_ok : checkTreeNode 11 72 8 [2,0,5,1,0,4,0,0,7,3] [] [] t35316 = true := by
  dsimp only [t35316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66658_ok,t66659_ok,t66660_ok,t66661_ok,t66662_ok]
  decide +kernel
def t35315 : CertTree := (.branch false t66653 [(1,t66654),(4,t66655),(6,t66656),(8,t66657)])
theorem t35315_ok : checkTreeNode 11 72 8 [2,0,5,1,0,4,0,7,0,3] [] [] t35315 = true := by
  dsimp only [t35315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66653_ok,t66654_ok,t66655_ok,t66656_ok,t66657_ok]
  decide +kernel
def t35314 : CertTree := (.branch false t66648 [(1,t66649),(4,t66650),(7,t66651),(8,t66652)])
theorem t35314_ok : checkTreeNode 11 72 8 [2,0,5,1,0,4,7,0,0,3] [] [] t35314 = true := by
  dsimp only [t35314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66648_ok,t66649_ok,t66650_ok,t66651_ok,t66652_ok]
  decide +kernel
def t35313 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t35313_ok : checkTreeNode 11 72 8 [2,0,5,1,7,4,0,0,0,3] [] [] t35313 = true := by
  decide +kernel
def t35312 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t35312_ok : checkTreeNode 11 72 8 [2,7,5,1,0,4,0,0,0,3] [] [] t35312 = true := by
  decide +kernel
def t35311 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t35311_ok : checkTreeNode 11 72 8 [2,0,5,1,0,4,0,0,0,3] [7] [] t35311 = true := by
  decide +kernel
def t15876 : CertTree := (.branch false t35351 [(1,t35352),(2,t35353),(4,t35354),(6,t35355)])
theorem t15876_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,6,5,3] [] [] t15876 = true := by
  dsimp only [t15876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35351_ok,t35352_ok,t35353_ok,t35354_ok,t35355_ok]
  decide +kernel
def t15875 : CertTree := (.branch false t35346 [(1,t35347),(2,t35348),(4,t35349),(7,t35350)])
theorem t15875_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,6,0,5,3] [] [] t15875 = true := by
  dsimp only [t15875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35346_ok,t35347_ok,t35348_ok,t35349_ok,t35350_ok]
  decide +kernel
def t15874 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t15874_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,0,0,5,3] [] [] t15874 = true := by
  decide +kernel
def t15873 : CertTree := (.advance 2 4 t35345)
theorem t15873_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,0,0,5,3] [] [] t15873 = true := by
  dsimp only [t15873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35345_ok]
  decide +kernel
def t15872 : CertTree := (.conflictDup 0 2 8 10)
theorem t15872_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,0,0,5,3] [] [] t15872 = true := by
  decide +kernel
def t15871 : CertTree := (.dual 20 [(1,p 0xaaa51cc4472906962882),(1,p 0xaaa41cc3c62905922082),(1,p 0xa9e39cc34529038e1882)] [])
theorem t15871_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,0,5,3] [6] [] t15871 = true := by
  decide +kernel
def t15870 : CertTree := (.branch false t35340 [(1,t35341),(2,t35342),(4,t35343),(6,t35344)])
theorem t15870_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,5,6,3] [] [] t15870 = true := by
  dsimp only [t15870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35340_ok,t35341_ok,t35342_ok,t35343_ok,t35344_ok]
  decide +kernel
def t15869 : CertTree := (.branch false t35335 [(1,t35336),(2,t35337),(4,t35338),(8,t35339)])
theorem t15869_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,6,5,0,3] [] [] t15869 = true := by
  dsimp only [t15869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35335_ok,t35336_ok,t35337_ok,t35338_ok,t35339_ok]
  decide +kernel
def t15868 : CertTree := (.advance 3 5 t35334)
theorem t15868_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,0,5,0,3] [] [] t15868 = true := by
  dsimp only [t15868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35334_ok]
  decide +kernel
def t15867 : CertTree := (.advance 2 4 t35333)
theorem t15867_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,0,5,0,3] [] [] t15867 = true := by
  dsimp only [t15867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35333_ok]
  decide +kernel
def t15866 : CertTree := (.branch false t35328 [(2,t35329),(4,t35330),(6,t35331),(8,t35332)])
theorem t15866_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,0,5,0,3] [] [] t15866 = true := by
  dsimp only [t15866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35328_ok,t35329_ok,t35330_ok,t35331_ok,t35332_ok]
  decide +kernel
def t15865 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t15865_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,5,0,3] [6] [] t15865 = true := by
  decide +kernel
def t15864 : CertTree := (.conflictDup 5 7 8 10)
theorem t15864_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,5,0,6,3] [] [] t15864 = true := by
  decide +kernel
def t15863 : CertTree := (.branch false t35323 [(1,t35324),(2,t35325),(4,t35326),(8,t35327)])
theorem t15863_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,5,6,0,3] [] [] t15863 = true := by
  dsimp only [t15863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35323_ok,t35324_ok,t35325_ok,t35326_ok,t35327_ok]
  decide +kernel
def t15862 : CertTree := (.dual 10000 [(312,p 0xaaa520e290612828941079a3082),(313,p 0xaaa520e250610828841069a3082),(938,p 0x54942048a1082),(156,p 0x54842048a1082),(781,p 0x1521080a1082)] [])
theorem t15862_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,5,0,0,3] [] [] t15862 = true := by
  decide +kernel
def t15861 : CertTree := (.advance 2 4 t35322)
theorem t15861_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,5,0,0,3] [] [] t15861 = true := by
  dsimp only [t15861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35322_ok]
  decide +kernel
def t15860 : CertTree := (.branch false t35317 [(2,t35318),(4,t35319),(7,t35320),(8,t35321)])
theorem t15860_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,5,0,0,3] [] [] t15860 = true := by
  dsimp only [t15860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35317_ok,t35318_ok,t35319_ok,t35320_ok,t35321_ok]
  decide +kernel
def t15859 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t15859_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,5,0,0,3] [6] [] t15859 = true := by
  decide +kernel
def t15858 : CertTree := (.branch false t35311 [(1,t35312),(4,t35313),(6,t35314),(7,t35315),(8,t35316)])
theorem t15858_ok : checkTreeNode 11 72 7 [2,0,5,1,0,4,0,0,0,3] [] [] t15858 = true := by
  dsimp only [t15858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35311_ok,t35312_ok,t35313_ok,t35314_ok,t35315_ok,t35316_ok]
  decide +kernel
def t5463 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t5463_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,4,0,0,3] [5] [] t5463 = true := by
  decide +kernel
def t5462 : CertTree := (.branch false t15871 [(1,t15872),(2,t15873),(4,t15874),(6,t15875),(7,t15876)])
theorem t5462_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,0,5,3] [] [] t5462 = true := by
  dsimp only [t5462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15871_ok,t15872_ok,t15873_ok,t15874_ok,t15875_ok,t15876_ok]
  decide +kernel
def t5461 : CertTree := (.branch false t15865 [(1,t15866),(2,t15867),(4,t15868),(6,t15869),(8,t15870)])
theorem t5461_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,5,0,3] [] [] t5461 = true := by
  dsimp only [t5461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15865_ok,t15866_ok,t15867_ok,t15868_ok,t15869_ok,t15870_ok]
  decide +kernel
def t5460 : CertTree := (.branch false t15859 [(1,t15860),(2,t15861),(4,t15862),(7,t15863),(8,t15864)])
theorem t5460_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,5,0,0,3] [] [] t5460 = true := by
  dsimp only [t5460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15859_ok,t15860_ok,t15861_ok,t15862_ok,t15863_ok,t15864_ok]
  decide +kernel
def t5459 : CertTree := (.dual 16 [(1,p 0x1555528e614728839079a3082),(1,p 0x1544739c38a1082),(2,p 0x54842038a1082)] [])
theorem t5459_ok : checkTreeNode 11 72 6 [2,0,0,1,5,4,0,0,0,3] [] [] t5459 = true := by
  decide +kernel
def t5458 : CertTree := (.advance 2 4 t15858)
theorem t5458_ok : checkTreeNode 11 72 6 [2,0,5,1,0,4,0,0,0,3] [] [] t5458 = true := by
  dsimp only [t5458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15858_ok]
  decide +kernel
end Pure11L72
