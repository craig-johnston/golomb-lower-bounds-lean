import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210997 : CertTree := (.conflictDup 3 5 8 10)
theorem t210997_ok : checkTreeNode 12 85 18 [1,3,11,13,10,9,7,5,17,6,2] [] [] t210997 = true := by
  decide +kernel
def t210996 : CertTree := (.dual 1 [] [])
theorem t210996_ok : checkTreeNode 12 85 18 [1,3,11,13,10,9,7,5,0,6,2] [17] [] t210996 = true := by
  decide +kernel
def t210480 : CertTree := (.branch false t210996 [(8,t210997)])
theorem t210480_ok : checkTreeNode 12 85 17 [1,3,11,13,10,9,7,5,0,6,2] [] [] t210480 = true := by
  dsimp only [t210480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210996_ok,t210997_ok]
  decide +kernel
def t209036 : CertTree := (.advance 5 7 t210480)
theorem t209036_ok : checkTreeNode 12 85 16 [1,3,11,13,10,9,7,5,0,6,2] [] [] t209036 = true := by
  dsimp only [t209036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210480_ok]
  decide +kernel
def t204916 : CertTree := (.conflictDup 3 6 7 10)
theorem t204916_ok : checkTreeNode 12 85 15 [1,4,0,3,9,14,6,7,11,8,2] [] [] t204916 = true := by
  decide +kernel
def t204915 : CertTree := (.conflictDup 1 4 8 11)
theorem t204915_ok : checkTreeNode 12 85 15 [1,4,14,3,9,0,6,7,11,8,2] [] [] t204915 = true := by
  decide +kernel
def t204914 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204914_ok : checkTreeNode 12 85 15 [1,4,0,3,9,0,6,7,11,8,2] [14] [] t204914 = true := by
  decide +kernel
def t204913 : CertTree := (.conflictDup 5 8 8 11)
theorem t204913_ok : checkTreeNode 12 85 15 [1,4,0,3,9,11,6,7,14,8,2] [] [] t204913 = true := by
  decide +kernel
def t204912 : CertTree := (.conflictDup 2 4 5 7)
theorem t204912_ok : checkTreeNode 12 85 15 [1,4,14,3,9,11,6,7,0,8,2] [] [] t204912 = true := by
  decide +kernel
def t204911 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204911_ok : checkTreeNode 12 85 15 [1,4,0,3,9,11,6,7,0,8,2] [14] [] t204911 = true := by
  decide +kernel
def t204910 : CertTree := (.conflictDup 5 8 8 11)
theorem t204910_ok : checkTreeNode 12 85 15 [1,4,0,3,9,7,6,11,14,8,2] [] [] t204910 = true := by
  decide +kernel
def t204909 : CertTree := (.conflictDup 2 4 6 8)
theorem t204909_ok : checkTreeNode 12 85 15 [1,4,14,3,9,7,6,11,0,8,2] [] [] t204909 = true := by
  decide +kernel
def t204908 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204908_ok : checkTreeNode 12 85 15 [1,4,0,3,9,7,6,11,0,8,2] [14] [] t204908 = true := by
  decide +kernel
def t204504 : CertTree := (.advance 0 3 t209036)
theorem t204504_ok : checkTreeNode 12 85 15 [1,3,11,13,10,9,7,5,0,6,2] [] [] t204504 = true := by
  dsimp only [t204504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209036_ok]
  decide +kernel
def t204503 : CertTree := (.conflictDup 2 4 8 11)
theorem t204503_ok : checkTreeNode 12 85 15 [1,3,13,9,10,11,7,5,14,6,2] [] [] t204503 = true := by
  decide +kernel
def t204502 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t204502_ok : checkTreeNode 12 85 15 [1,3,13,9,10,11,7,5,0,6,2] [14] [] t204502 = true := by
  decide +kernel
def t193840 : CertTree := (.branch false t204914 [(2,t204915),(5,t204916)])
theorem t193840_ok : checkTreeNode 12 85 14 [1,4,0,3,9,0,6,7,11,8,2] [] [] t193840 = true := by
  dsimp only [t193840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204914_ok,t204915_ok,t204916_ok]
  decide +kernel
def t193839 : CertTree := (.branch false t204911 [(2,t204912),(8,t204913)])
theorem t193839_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,6,7,0,8,2] [] [] t193839 = true := by
  dsimp only [t193839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204911_ok,t204912_ok,t204913_ok]
  decide +kernel
def t193838 : CertTree := (.branch false t204908 [(2,t204909),(8,t204910)])
theorem t193838_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,6,11,0,8,2] [] [] t193838 = true := by
  dsimp only [t193838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204908_ok,t204909_ok,t204910_ok]
  decide +kernel
def t193837 : CertTree := (.conflictDup 5 7 8 11)
theorem t193837_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,6,12,8,9,2] [] [] t193837 = true := by
  decide +kernel
def t193836 : CertTree := (.conflictDup 1 3 8 10)
theorem t193836_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,6,12,8,9,2] [] [] t193836 = true := by
  decide +kernel
def t193835 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193835_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,6,12,8,9,2] [13] [] t193835 = true := by
  decide +kernel
def t193391 : CertTree := (.conflictDup 5 8 8 11)
theorem t193391_ok : checkTreeNode 12 85 14 [1,3,11,0,10,9,7,5,13,6,2] [] [] t193391 = true := by
  decide +kernel
def t193390 : CertTree := (.advance 1 3 t204504)
theorem t193390_ok : checkTreeNode 12 85 14 [1,3,11,13,10,9,7,5,0,6,2] [] [] t193390 = true := by
  dsimp only [t193390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204504_ok]
  decide +kernel
def t193389 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t193389_ok : checkTreeNode 12 85 14 [1,3,11,0,10,9,7,5,0,6,2] [13] [] t193389 = true := by
  decide +kernel
def t193388 : CertTree := (.conflictDup 4 6 6 9)
theorem t193388_ok : checkTreeNode 12 85 14 [1,3,0,11,9,13,7,5,10,6,2] [] [] t193388 = true := by
  decide +kernel
def t193387 : CertTree := (.conflictDup 1 3 8 10)
theorem t193387_ok : checkTreeNode 12 85 14 [1,3,13,11,9,0,7,5,10,6,2] [] [] t193387 = true := by
  decide +kernel
def t193386 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193386_ok : checkTreeNode 12 85 14 [1,3,0,11,9,0,7,5,10,6,2] [13] [] t193386 = true := by
  decide +kernel
def t193385 : CertTree := (.conflictDup 4 6 8 10)
theorem t193385_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,7,5,13,6,2] [] [] t193385 = true := by
  decide +kernel
def t193384 : CertTree := (.conflictDup 0 3 5 7)
theorem t193384_ok : checkTreeNode 12 85 14 [1,3,13,11,9,10,7,5,0,6,2] [] [] t193384 = true := by
  decide +kernel
def t193383 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193383_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,7,5,0,6,2] [13] [] t193383 = true := by
  decide +kernel
def t193382 : CertTree := (.conflictDup 4 6 8 10)
theorem t193382_ok : checkTreeNode 12 85 14 [1,3,11,0,9,10,7,5,13,6,2] [] [] t193382 = true := by
  decide +kernel
def t193381 : CertTree := (.conflictDup 3 5 5 8)
theorem t193381_ok : checkTreeNode 12 85 14 [1,3,11,13,9,10,7,5,0,6,2] [] [] t193381 = true := by
  decide +kernel
def t193380 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t193380_ok : checkTreeNode 12 85 14 [1,3,11,0,9,10,7,5,0,6,2] [13] [] t193380 = true := by
  decide +kernel
def t193379 : CertTree := (.conflictDup 3 5 8 10)
theorem t193379_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,7,5,13,6,2] [] [] t193379 = true := by
  decide +kernel
def t193378 : CertTree := (.conflictDup 2 4 5 8)
theorem t193378_ok : checkTreeNode 12 85 14 [1,3,13,10,9,11,7,5,0,6,2] [] [] t193378 = true := by
  decide +kernel
def t193377 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193377_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,7,5,0,6,2] [13] [] t193377 = true := by
  decide +kernel
def t193376 : CertTree := (.conflictDup 2 4 8 11)
theorem t193376_ok : checkTreeNode 12 85 14 [1,3,11,10,9,0,7,5,13,6,2] [] [] t193376 = true := by
  decide +kernel
def t193375 : CertTree := (.conflictDup 0 4 5 8)
theorem t193375_ok : checkTreeNode 12 85 14 [1,3,11,10,9,13,7,5,0,6,2] [] [] t193375 = true := by
  decide +kernel
def t193374 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193374_ok : checkTreeNode 12 85 14 [1,3,11,10,9,0,7,5,0,6,2] [13] [] t193374 = true := by
  decide +kernel
def t193373 : CertTree := (.conflictDup 4 6 8 11)
theorem t193373_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,7,5,13,6,2] [] [] t193373 = true := by
  decide +kernel
def t193372 : CertTree := (.conflictDup 2 4 5 8)
theorem t193372_ok : checkTreeNode 12 85 14 [1,3,13,9,11,10,7,5,0,6,2] [] [] t193372 = true := by
  decide +kernel
def t193371 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193371_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,7,5,0,6,2] [13] [] t193371 = true := by
  decide +kernel
def t193370 : CertTree := (.conflictDup 0 4 7 10)
theorem t193370_ok : checkTreeNode 12 85 14 [1,3,11,9,0,10,7,5,13,6,2] [] [] t193370 = true := by
  decide +kernel
def t193369 : CertTree := (.conflictDup 3 5 5 8)
theorem t193369_ok : checkTreeNode 12 85 14 [1,3,11,9,13,10,7,5,0,6,2] [] [] t193369 = true := by
  decide +kernel
def t193368 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t193368_ok : checkTreeNode 12 85 14 [1,3,11,9,0,10,7,5,0,6,2] [13] [] t193368 = true := by
  decide +kernel
def t193367 : CertTree := (.conflictDup 4 6 8 11)
theorem t193367_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,7,5,13,6,2] [] [] t193367 = true := by
  decide +kernel
def t193366 : CertTree := (.branch false t204502 [(8,t204503)])
theorem t193366_ok : checkTreeNode 12 85 14 [1,3,13,9,10,11,7,5,0,6,2] [] [] t193366 = true := by
  dsimp only [t193366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204502_ok,t204503_ok]
  decide +kernel
def t193365 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193365_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,7,5,0,6,2] [13] [] t193365 = true := by
  decide +kernel
def t193364 : CertTree := (.conflictDup 3 5 8 10)
theorem t193364_ok : checkTreeNode 12 85 14 [1,3,11,9,10,0,7,5,13,6,2] [] [] t193364 = true := by
  decide +kernel
def t193363 : CertTree := (.conflictDup 2 4 5 7)
theorem t193363_ok : checkTreeNode 12 85 14 [1,3,11,9,10,13,7,5,0,6,2] [] [] t193363 = true := by
  decide +kernel
def t193362 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t193362_ok : checkTreeNode 12 85 14 [1,3,11,9,10,0,7,5,0,6,2] [13] [] t193362 = true := by
  decide +kernel
def t171842 : CertTree := (.conflictDup 3 6 7 11)
theorem t171842_ok : checkTreeNode 12 85 13 [1,4,0,3,11,12,6,7,9,8,2] [] [] t171842 = true := by
  decide +kernel
def t171841 : CertTree := (.conflictDup 1 4 8 11)
theorem t171841_ok : checkTreeNode 12 85 13 [1,4,12,3,11,0,6,7,9,8,2] [] [] t171841 = true := by
  decide +kernel
def t171840 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171840_ok : checkTreeNode 12 85 13 [1,4,0,3,11,0,6,7,9,8,2] [12] [] t171840 = true := by
  decide +kernel
def t171839 : CertTree := (.conflictDup 4 6 8 11)
theorem t171839_ok : checkTreeNode 12 85 13 [1,4,0,3,12,9,6,7,11,8,2] [] [] t171839 = true := by
  decide +kernel
def t171838 : CertTree := (.conflictDup 1 4 8 10)
theorem t171838_ok : checkTreeNode 12 85 13 [1,4,12,3,0,9,6,7,11,8,2] [] [] t171838 = true := by
  decide +kernel
def t171837 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171837_ok : checkTreeNode 12 85 13 [1,4,0,3,0,9,6,7,11,8,2] [12] [] t171837 = true := by
  decide +kernel
def t171836 : CertTree := (.conflictDup 5 8 8 11)
theorem t171836_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,6,7,12,8,2] [] [] t171836 = true := by
  decide +kernel
def t171835 : CertTree := (.conflictDup 2 4 5 7)
theorem t171835_ok : checkTreeNode 12 85 13 [1,4,12,3,11,9,6,7,0,8,2] [] [] t171835 = true := by
  decide +kernel
def t171834 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171834_ok : checkTreeNode 12 85 13 [1,4,0,3,11,9,6,7,0,8,2] [12] [] t171834 = true := by
  decide +kernel
def t171833 : CertTree := (.advance 6 8 t193840)
theorem t171833_ok : checkTreeNode 12 85 13 [1,4,0,3,9,0,6,7,11,8,2] [] [] t171833 = true := by
  dsimp only [t171833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193840_ok]
  decide +kernel
def t171832 : CertTree := (.advance 6 8 t193839)
theorem t171832_ok : checkTreeNode 12 85 13 [1,4,0,3,9,11,6,7,0,8,2] [] [] t171832 = true := by
  dsimp only [t171832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193839_ok]
  decide +kernel
def t171831 : CertTree := (.conflictDup 3 6 7 9)
theorem t171831_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,6,12,9,8,2] [] [] t171831 = true := by
  decide +kernel
def t171830 : CertTree := (.conflictDup 1 4 8 11)
theorem t171830_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,6,0,9,8,2] [] [] t171830 = true := by
  decide +kernel
def t171829 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171829_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,6,0,9,8,2] [12] [] t171829 = true := by
  decide +kernel
def t171828 : CertTree := (.conflictDup 4 6 8 10)
theorem t171828_ok : checkTreeNode 12 85 13 [1,4,0,3,12,7,6,9,11,8,2] [] [] t171828 = true := by
  decide +kernel
def t171827 : CertTree := (.conflictDup 1 4 8 10)
theorem t171827_ok : checkTreeNode 12 85 13 [1,4,12,3,0,7,6,9,11,8,2] [] [] t171827 = true := by
  decide +kernel
def t171826 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171826_ok : checkTreeNode 12 85 13 [1,4,0,3,0,7,6,9,11,8,2] [12] [] t171826 = true := by
  decide +kernel
def t171825 : CertTree := (.conflictDup 5 8 8 11)
theorem t171825_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,6,9,12,8,2] [] [] t171825 = true := by
  decide +kernel
def t171824 : CertTree := (.conflictDup 2 4 6 8)
theorem t171824_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,6,9,0,8,2] [] [] t171824 = true := by
  decide +kernel
def t171823 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171823_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,6,9,0,8,2] [12] [] t171823 = true := by
  decide +kernel
def t171822 : CertTree := (.advance 5 7 t193838)
theorem t171822_ok : checkTreeNode 12 85 13 [1,4,0,3,9,7,6,11,0,8,2] [] [] t171822 = true := by
  dsimp only [t171822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193838_ok]
  decide +kernel
def t171821 : CertTree := (.conflictDup 4 6 8 11)
theorem t171821_ok : checkTreeNode 12 85 13 [1,4,0,3,12,7,6,10,8,9,2] [] [] t171821 = true := by
  decide +kernel
def t171820 : CertTree := (.conflictDup 1 4 8 11)
theorem t171820_ok : checkTreeNode 12 85 13 [1,4,12,3,0,7,6,10,8,9,2] [] [] t171820 = true := by
  decide +kernel
def t171819 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171819_ok : checkTreeNode 12 85 13 [1,4,0,3,0,7,6,10,8,9,2] [12] [] t171819 = true := by
  decide +kernel
def t171818 : CertTree := (.branch false t193835 [(2,t193836),(5,t193837)])
theorem t171818_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,6,12,8,9,2] [] [] t171818 = true := by
  dsimp only [t171818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193835_ok,t193836_ok,t193837_ok]
  decide +kernel
def t171817 : CertTree := (.conflictDup 4 6 8 11)
theorem t171817_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,6,0,8,9,2] [] [] t171817 = true := by
  decide +kernel
def t171816 : CertTree := (.conflictDup 1 4 8 11)
theorem t171816_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,6,0,8,9,2] [] [] t171816 = true := by
  decide +kernel
def t171815 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171815_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,6,0,8,9,2] [12] [] t171815 = true := by
  decide +kernel
def t171814 : CertTree := (.conflictDup 4 7 8 10)
theorem t171814_ok : checkTreeNode 12 85 13 [1,4,0,3,7,8,6,0,12,9,2] [] [] t171814 = true := by
  decide +kernel
def t171813 : CertTree := (.conflictDup 3 6 6 8)
theorem t171813_ok : checkTreeNode 12 85 13 [1,4,0,3,7,8,6,12,0,9,2] [] [] t171813 = true := by
  decide +kernel
def t171812 : CertTree := (.conflictDup 2 4 4 6)
theorem t171812_ok : checkTreeNode 12 85 13 [1,4,12,3,7,8,6,0,0,9,2] [] [] t171812 = true := by
  decide +kernel
def t171811 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t171811_ok : checkTreeNode 12 85 13 [1,4,0,3,7,8,6,0,0,9,2] [12] [] t171811 = true := by
  decide +kernel
def t170429 : CertTree := (.branch false t193389 [(3,t193390),(8,t193391)])
theorem t170429_ok : checkTreeNode 12 85 13 [1,3,11,0,10,9,7,5,0,6,2] [] [] t170429 = true := by
  dsimp only [t170429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193389_ok,t193390_ok,t193391_ok]
  decide +kernel
def t170428 : CertTree := (.branch false t193386 [(2,t193387),(5,t193388)])
theorem t170428_ok : checkTreeNode 12 85 13 [1,3,0,11,9,0,7,5,10,6,2] [] [] t170428 = true := by
  dsimp only [t170428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193386_ok,t193387_ok,t193388_ok]
  decide +kernel
def t170427 : CertTree := (.branch false t193383 [(2,t193384),(8,t193385)])
theorem t170427_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,7,5,0,6,2] [] [] t170427 = true := by
  dsimp only [t170427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193383_ok,t193384_ok,t193385_ok]
  decide +kernel
def t170426 : CertTree := (.branch false t193380 [(3,t193381),(8,t193382)])
theorem t170426_ok : checkTreeNode 12 85 13 [1,3,11,0,9,10,7,5,0,6,2] [] [] t170426 = true := by
  dsimp only [t170426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193380_ok,t193381_ok,t193382_ok]
  decide +kernel
def t170425 : CertTree := (.branch false t193377 [(2,t193378),(8,t193379)])
theorem t170425_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,7,5,0,6,2] [] [] t170425 = true := by
  dsimp only [t170425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193377_ok,t193378_ok,t193379_ok]
  decide +kernel
def t170424 : CertTree := (.branch false t193374 [(5,t193375),(8,t193376)])
theorem t170424_ok : checkTreeNode 12 85 13 [1,3,11,10,9,0,7,5,0,6,2] [] [] t170424 = true := by
  dsimp only [t170424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193374_ok,t193375_ok,t193376_ok]
  decide +kernel
def t170423 : CertTree := (.branch false t193371 [(2,t193372),(8,t193373)])
theorem t170423_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,7,5,0,6,2] [] [] t170423 = true := by
  dsimp only [t170423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193371_ok,t193372_ok,t193373_ok]
  decide +kernel
def t170422 : CertTree := (.branch false t193368 [(4,t193369),(8,t193370)])
theorem t170422_ok : checkTreeNode 12 85 13 [1,3,11,9,0,10,7,5,0,6,2] [] [] t170422 = true := by
  dsimp only [t170422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193368_ok,t193369_ok,t193370_ok]
  decide +kernel
def t170421 : CertTree := (.branch false t193365 [(2,t193366),(8,t193367)])
theorem t170421_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,7,5,0,6,2] [] [] t170421 = true := by
  dsimp only [t170421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193365_ok,t193366_ok,t193367_ok]
  decide +kernel
def t170420 : CertTree := (.branch false t193362 [(5,t193363),(8,t193364)])
theorem t170420_ok : checkTreeNode 12 85 13 [1,3,11,9,10,0,7,5,0,6,2] [] [] t170420 = true := by
  dsimp only [t170420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193362_ok,t193363_ok,t193364_ok]
  decide +kernel
def t137147 : CertTree := (.conflictDup 5 7 8 10)
theorem t137147_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,6,7,9,8,2] [] [] t137147 = true := by
  decide +kernel
def t137146 : CertTree := (.branch false t171840 [(2,t171841),(5,t171842)])
theorem t137146_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,6,7,9,8,2] [] [] t137146 = true := by
  dsimp only [t137146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171840_ok,t171841_ok,t171842_ok]
  decide +kernel
def t137145 : CertTree := (.conflictDup 0 4 8 11)
theorem t137145_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,6,7,9,8,2] [] [] t137145 = true := by
  decide +kernel
def t137144 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137144_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,6,7,9,8,2] [11] [] t137144 = true := by
  decide +kernel
def t137143 : CertTree := (.branch false t171837 [(2,t171838),(4,t171839)])
theorem t137143_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,6,7,11,8,2] [] [] t137143 = true := by
  dsimp only [t137143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171837_ok,t171838_ok,t171839_ok]
  decide +kernel
def t137142 : CertTree := (.branch false t171834 [(2,t171835),(8,t171836)])
theorem t137142_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,6,7,0,8,2] [] [] t137142 = true := by
  dsimp only [t137142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171834_ok,t171835_ok,t171836_ok]
  decide +kernel
def t137141 : CertTree := (.conflictDup 1 3 5 7)
theorem t137141_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,6,7,0,8,2] [] [] t137141 = true := by
  decide +kernel
def t137140 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137140_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,6,7,0,8,2] [11] [] t137140 = true := by
  decide +kernel
def t137139 : CertTree := (.advance 3 5 t171833)
theorem t137139_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,6,7,11,8,2] [] [] t137139 = true := by
  dsimp only [t137139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171833_ok]
  decide +kernel
def t137138 : CertTree := (.advance 3 5 t171832)
theorem t137138_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,6,7,0,8,2] [] [] t137138 = true := by
  dsimp only [t137138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171832_ok]
  decide +kernel
def t137137 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t137137_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,6,7,0,8,2] [] [] t137137 = true := by
  decide +kernel
def t137136 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137136_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,6,7,0,8,2] [11] [] t137136 = true := by
  decide +kernel
def t137135 : CertTree := (.conflictDup 6 8 8 10)
theorem t137135_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,6,11,9,8,2] [] [] t137135 = true := by
  decide +kernel
def t137134 : CertTree := (.branch false t171829 [(2,t171830),(7,t171831)])
theorem t137134_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,6,0,9,8,2] [] [] t137134 = true := by
  dsimp only [t137134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171829_ok,t171830_ok,t171831_ok]
  decide +kernel
def t137133 : CertTree := (.conflictDup 0 4 8 11)
theorem t137133_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,6,0,9,8,2] [] [] t137133 = true := by
  decide +kernel
def t137132 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137132_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,6,0,9,8,2] [11] [] t137132 = true := by
  decide +kernel
def t137131 : CertTree := (.branch false t171826 [(2,t171827),(4,t171828)])
theorem t137131_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,6,9,11,8,2] [] [] t137131 = true := by
  dsimp only [t137131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171826_ok,t171827_ok,t171828_ok]
  decide +kernel
def t137130 : CertTree := (.branch false t171823 [(2,t171824),(8,t171825)])
theorem t137130_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,6,9,0,8,2] [] [] t137130 = true := by
  dsimp only [t137130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171823_ok,t171824_ok,t171825_ok]
  decide +kernel
def t137129 : CertTree := (.conflictDup 1 3 6 8)
theorem t137129_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,6,9,0,8,2] [] [] t137129 = true := by
  decide +kernel
def t137128 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137128_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,6,9,0,8,2] [11] [] t137128 = true := by
  decide +kernel
def t137127 : CertTree := (.conflictDup 3 6 8 10)
theorem t137127_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,6,0,11,8,2] [] [] t137127 = true := by
  decide +kernel
def t137126 : CertTree := (.advance 3 5 t171822)
theorem t137126_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,6,11,0,8,2] [] [] t137126 = true := by
  dsimp only [t137126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171822_ok]
  decide +kernel
def t137125 : CertTree := (.conflictDup 0 3 4 6)
theorem t137125_ok : checkTreeNode 12 85 12 [1,4,11,3,9,7,6,0,0,8,2] [] [] t137125 = true := by
  decide +kernel
def t137124 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137124_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,6,0,0,8,2] [11] [] t137124 = true := by
  decide +kernel
def t137123 : CertTree := (.branch false t171819 [(2,t171820),(4,t171821)])
theorem t137123_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,6,10,8,9,2] [] [] t137123 = true := by
  dsimp only [t137123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171819_ok,t171820_ok,t171821_ok]
  decide +kernel
def t137122 : CertTree := (.branch false t171815 [(2,t171816),(5,t171817),(7,t171818)])
theorem t137122_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,6,0,8,9,2] [] [] t137122 = true := by
  dsimp only [t137122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171815_ok,t171816_ok,t171817_ok,t171818_ok]
  decide +kernel
def t137121 : CertTree := (.conflictDup 3 6 8 10)
theorem t137121_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,6,0,8,11,2] [] [] t137121 = true := by
  decide +kernel
def t137120 : CertTree := (.conflictDup 3 6 7 9)
theorem t137120_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,6,11,8,0,2] [] [] t137120 = true := by
  decide +kernel
def t137119 : CertTree := (.conflictDup 1 3 5 7)
theorem t137119_ok : checkTreeNode 12 85 12 [1,4,11,3,7,9,6,0,8,0,2] [] [] t137119 = true := by
  decide +kernel
def t137118 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137118_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,6,0,8,0,2] [11] [] t137118 = true := by
  decide +kernel
def t137117 : CertTree := (.branch false t171811 [(2,t171812),(7,t171813),(8,t171814)])
theorem t137117_ok : checkTreeNode 12 85 12 [1,4,0,3,7,8,6,0,0,9,2] [] [] t137117 = true := by
  dsimp only [t137117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171811_ok,t171812_ok,t171813_ok,t171814_ok]
  decide +kernel
def t135388 : CertTree := (.conflictDup 4 6 8 11)
theorem t135388_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,7,5,11,6,2] [] [] t135388 = true := by
  decide +kernel
def t135387 : CertTree := (.conflictDup 3 5 5 8)
theorem t135387_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,7,5,0,6,2] [] [] t135387 = true := by
  decide +kernel
def t135386 : CertTree := (.advance 6 8 t170429)
theorem t135386_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,7,5,0,6,2] [] [] t135386 = true := by
  dsimp only [t135386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170429_ok]
  decide +kernel
def t135385 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135385_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,7,5,0,6,2] [11] [] t135385 = true := by
  decide +kernel
def t135384 : CertTree := (.conflictDup 5 7 7 9)
theorem t135384_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,7,5,11,6,2] [] [] t135384 = true := by
  decide +kernel
def t135383 : CertTree := (.conflictDup 3 5 5 8)
theorem t135383_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,7,5,0,6,2] [] [] t135383 = true := by
  decide +kernel
def t135382 : CertTree := (.conflictDup 2 4 5 8)
theorem t135382_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,7,5,0,6,2] [] [] t135382 = true := by
  decide +kernel
def t135381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135381_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,7,5,0,6,2] [11] [] t135381 = true := by
  decide +kernel
def t135380 : CertTree := (.conflictDup 5 7 8 11)
theorem t135380_ok : checkTreeNode 12 85 12 [1,3,0,0,9,11,7,5,10,6,2] [] [] t135380 = true := by
  decide +kernel
def t135379 : CertTree := (.advance 6 8 t170428)
theorem t135379_ok : checkTreeNode 12 85 12 [1,3,0,11,9,0,7,5,10,6,2] [] [] t135379 = true := by
  dsimp only [t135379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170428_ok]
  decide +kernel
def t135378 : CertTree := (.conflictDup 0 3 7 9)
theorem t135378_ok : checkTreeNode 12 85 12 [1,3,11,0,9,0,7,5,10,6,2] [] [] t135378 = true := by
  decide +kernel
def t135377 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135377_ok : checkTreeNode 12 85 12 [1,3,0,0,9,0,7,5,10,6,2] [11] [] t135377 = true := by
  decide +kernel
def t135376 : CertTree := (.conflictDup 4 6 8 11)
theorem t135376_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,7,5,11,6,2] [] [] t135376 = true := by
  decide +kernel
def t135375 : CertTree := (.advance 6 8 t170427)
theorem t135375_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,7,5,0,6,2] [] [] t135375 = true := by
  dsimp only [t135375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170427_ok]
  decide +kernel
def t135374 : CertTree := (.advance 6 8 t170426)
theorem t135374_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,7,5,0,6,2] [] [] t135374 = true := by
  dsimp only [t135374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170426_ok]
  decide +kernel
def t135373 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135373_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,7,5,0,6,2] [11] [] t135373 = true := by
  decide +kernel
def t135372 : CertTree := (.conflictDup 3 5 8 11)
theorem t135372_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,7,5,11,6,2] [] [] t135372 = true := by
  decide +kernel
def t135371 : CertTree := (.advance 6 8 t170425)
theorem t135371_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,7,5,0,6,2] [] [] t135371 = true := by
  dsimp only [t135371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170425_ok]
  decide +kernel
def t135370 : CertTree := (.advance 6 8 t170424)
theorem t135370_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,7,5,0,6,2] [] [] t135370 = true := by
  dsimp only [t135370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170424_ok]
  decide +kernel
def t135369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135369_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,7,5,0,6,2] [11] [] t135369 = true := by
  decide +kernel
def t135368 : CertTree := (.conflictDup 5 7 8 10)
theorem t135368_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,7,5,11,6,2] [] [] t135368 = true := by
  decide +kernel
def t135367 : CertTree := (.advance 6 8 t170423)
theorem t135367_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,7,5,0,6,2] [] [] t135367 = true := by
  dsimp only [t135367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170423_ok]
  decide +kernel
def t135366 : CertTree := (.advance 6 8 t170422)
theorem t135366_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,7,5,0,6,2] [] [] t135366 = true := by
  dsimp only [t135366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170422_ok]
  decide +kernel
def t135365 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135365_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,7,5,0,6,2] [11] [] t135365 = true := by
  decide +kernel
def t135364 : CertTree := (.conflictDup 3 5 8 11)
theorem t135364_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,7,5,11,6,2] [] [] t135364 = true := by
  decide +kernel
def t135363 : CertTree := (.advance 6 8 t170421)
theorem t135363_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,7,5,0,6,2] [] [] t135363 = true := by
  dsimp only [t135363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170421_ok]
  decide +kernel
def t135362 : CertTree := (.advance 6 8 t170420)
theorem t135362_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,7,5,0,6,2] [] [] t135362 = true := by
  dsimp only [t135362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170420_ok]
  decide +kernel
def t135361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135361_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,7,5,0,6,2] [11] [] t135361 = true := by
  decide +kernel
def t98685 : CertTree := (.branch false t137144 [(2,t137145),(4,t137146),(5,t137147)])
theorem t98685_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,7,9,8,2] [] [] t98685 = true := by
  dsimp only [t98685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137144_ok,t137145_ok,t137146_ok,t137147_ok]
  decide +kernel
def t98684 : CertTree := (.branch false t137140 [(2,t137141),(4,t137142),(8,t137143)])
theorem t98684_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,6,7,0,8,2] [] [] t98684 = true := by
  dsimp only [t98684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137140_ok,t137141_ok,t137142_ok,t137143_ok]
  decide +kernel
def t98683 : CertTree := (.branch false t137136 [(2,t137137),(5,t137138),(8,t137139)])
theorem t98683_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,6,7,0,8,2] [] [] t98683 = true := by
  dsimp only [t98683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137136_ok,t137137_ok,t137138_ok,t137139_ok]
  decide +kernel
def t98682 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98682_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,6,7,8,9,2] [] [] t98682 = true := by
  decide +kernel
def t98681 : CertTree := (.conflictDup 3 5 6 8)
theorem t98681_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,6,7,8,9,2] [] [] t98681 = true := by
  decide +kernel
def t98680 : CertTree := (.conflictDup 1 4 8 10)
theorem t98680_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,6,7,8,9,2] [] [] t98680 = true := by
  decide +kernel
def t98679 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98679_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,7,8,9,2] [10] [] t98679 = true := by
  decide +kernel
def t98678 : CertTree := (.conflictDup 5 8 8 11)
theorem t98678_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,7,10,9,2] [] [] t98678 = true := by
  decide +kernel
def t98677 : CertTree := (.conflictDup 3 5 6 8)
theorem t98677_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,6,7,0,9,2] [] [] t98677 = true := by
  decide +kernel
def t98676 : CertTree := (.conflictDup 2 4 6 8)
theorem t98676_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,6,7,0,9,2] [] [] t98676 = true := by
  decide +kernel
def t98675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98675_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,7,0,9,2] [10] [] t98675 = true := by
  decide +kernel
def t98674 : CertTree := (.conflictDup 5 8 8 11)
theorem t98674_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,7,9,10,2] [] [] t98674 = true := by
  decide +kernel
def t98673 : CertTree := (.conflictDup 3 5 6 8)
theorem t98673_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,6,7,9,0,2] [] [] t98673 = true := by
  decide +kernel
def t98672 : CertTree := (.conflictDup 2 4 6 8)
theorem t98672_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,6,7,9,0,2] [] [] t98672 = true := by
  decide +kernel
def t98671 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98671_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,7,9,0,2] [10] [] t98671 = true := by
  decide +kernel
def t98670 : CertTree := (.branch false t137132 [(2,t137133),(4,t137134),(7,t137135)])
theorem t98670_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,0,9,8,2] [] [] t98670 = true := by
  dsimp only [t98670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137132_ok,t137133_ok,t137134_ok,t137135_ok]
  decide +kernel
def t98669 : CertTree := (.branch false t137128 [(2,t137129),(4,t137130),(8,t137131)])
theorem t98669_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,9,0,8,2] [] [] t98669 = true := by
  dsimp only [t98669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137128_ok,t137129_ok,t137130_ok,t137131_ok]
  decide +kernel
def t98668 : CertTree := (.branch false t137124 [(2,t137125),(7,t137126),(8,t137127)])
theorem t98668_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,6,0,0,8,2] [] [] t98668 = true := by
  dsimp only [t98668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137124_ok,t137125_ok,t137126_ok,t137127_ok]
  decide +kernel
def t98667 : CertTree := (.advance 9 11 t137123)
theorem t98667_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,10,8,9,2] [] [] t98667 = true := by
  dsimp only [t98667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137123_ok]
  decide +kernel
def t98666 : CertTree := (.conflictDup 4 6 8 10)
theorem t98666_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,6,0,8,9,2] [] [] t98666 = true := by
  decide +kernel
def t98665 : CertTree := (.conflictDup 1 4 8 10)
theorem t98665_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,6,0,8,9,2] [] [] t98665 = true := by
  decide +kernel
def t98664 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98664_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,0,8,9,2] [10] [] t98664 = true := by
  decide +kernel
def t98663 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t98663_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,9,8,10,2] [] [] t98663 = true := by
  decide +kernel
def t98662 : CertTree := (.conflictDup 4 6 7 9)
theorem t98662_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,6,9,8,0,2] [] [] t98662 = true := by
  decide +kernel
def t98661 : CertTree := (.conflictDup 1 4 7 9)
theorem t98661_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,6,9,8,0,2] [] [] t98661 = true := by
  decide +kernel
def t98660 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98660_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,9,8,0,2] [10] [] t98660 = true := by
  decide +kernel
def t98659 : CertTree := (.conflictDup 3 5 9 11)
theorem t98659_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,6,0,8,10,2] [] [] t98659 = true := by
  decide +kernel
def t98658 : CertTree := (.conflictDup 4 6 6 8)
theorem t98658_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,6,10,8,0,2] [] [] t98658 = true := by
  decide +kernel
def t98657 : CertTree := (.conflictDup 2 4 5 7)
theorem t98657_ok : checkTreeNode 12 85 11 [1,4,10,3,9,7,6,0,8,0,2] [] [] t98657 = true := by
  decide +kernel
def t98656 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98656_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,6,0,8,0,2] [10] [] t98656 = true := by
  decide +kernel
def t98655 : CertTree := (.conflictDup 5 8 8 11)
theorem t98655_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,8,10,9,2] [] [] t98655 = true := by
  decide +kernel
def t98654 : CertTree := (.conflictDup 3 5 5 7)
theorem t98654_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,6,8,0,9,2] [] [] t98654 = true := by
  decide +kernel
def t98653 : CertTree := (.conflictDup 1 3 6 8)
theorem t98653_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,6,8,0,9,2] [] [] t98653 = true := by
  decide +kernel
def t98652 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98652_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,8,0,9,2] [10] [] t98652 = true := by
  decide +kernel
def t98651 : CertTree := (.conflictDup 5 8 8 11)
theorem t98651_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,8,9,10,2] [] [] t98651 = true := by
  decide +kernel
def t98650 : CertTree := (.conflictDup 4 6 7 9)
theorem t98650_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,6,8,9,0,2] [] [] t98650 = true := by
  decide +kernel
def t98649 : CertTree := (.conflictDup 1 4 7 9)
theorem t98649_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,6,8,9,0,2] [] [] t98649 = true := by
  decide +kernel
def t98648 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98648_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,6,8,9,0,2] [10] [] t98648 = true := by
  decide +kernel
def t98647 : CertTree := (.conflictDup 4 7 8 11)
theorem t98647_ok : checkTreeNode 12 85 11 [1,4,0,3,8,7,6,0,9,10,2] [] [] t98647 = true := by
  decide +kernel
def t98646 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t98646_ok : checkTreeNode 12 85 11 [1,4,0,3,8,7,6,10,9,0,2] [] [] t98646 = true := by
  decide +kernel
def t98645 : CertTree := (.conflictDup 2 4 5 7)
theorem t98645_ok : checkTreeNode 12 85 11 [1,4,10,3,8,7,6,0,9,0,2] [] [] t98645 = true := by
  decide +kernel
def t98644 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98644_ok : checkTreeNode 12 85 11 [1,4,0,3,8,7,6,0,9,0,2] [10] [] t98644 = true := by
  decide +kernel
def t98643 : CertTree := (.advance 9 11 t137122)
theorem t98643_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,6,0,8,9,2] [] [] t98643 = true := by
  dsimp only [t98643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137122_ok]
  decide +kernel
def t98642 : CertTree := (.branch false t137118 [(2,t137119),(7,t137120),(9,t137121)])
theorem t98642_ok : checkTreeNode 12 85 11 [1,4,0,3,7,9,6,0,8,0,2] [] [] t98642 = true := by
  dsimp only [t98642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137118_ok,t137119_ok,t137120_ok,t137121_ok]
  decide +kernel
def t98641 : CertTree := (.advance 9 11 t137117)
theorem t98641_ok : checkTreeNode 12 85 11 [1,4,0,3,7,8,6,0,0,9,2] [] [] t98641 = true := by
  dsimp only [t98641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137117_ok]
  decide +kernel
def t97092 : CertTree := (.conflictDup 5 7 8 10)
theorem t97092_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,7,5,10,6,2] [] [] t97092 = true := by
  decide +kernel
def t97091 : CertTree := (.branch false t135385 [(2,t135386),(3,t135387),(8,t135388)])
theorem t97091_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,7,5,0,6,2] [] [] t97091 = true := by
  dsimp only [t97091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135385_ok,t135386_ok,t135387_ok,t135388_ok]
  decide +kernel
def t97090 : CertTree := (.branch false t135381 [(2,t135382),(4,t135383),(8,t135384)])
theorem t97090_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,7,5,0,6,2] [] [] t97090 = true := by
  dsimp only [t97090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135381_ok,t135382_ok,t135383_ok,t135384_ok]
  decide +kernel
def t97089 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t97089_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,7,5,0,6,2] [] [] t97089 = true := by
  decide +kernel
def t97088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97088_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,7,5,0,6,2] [10] [] t97088 = true := by
  decide +kernel
def t97087 : CertTree := (.branch false t135377 [(2,t135378),(3,t135379),(5,t135380)])
theorem t97087_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,7,5,10,6,2] [] [] t97087 = true := by
  dsimp only [t97087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135377_ok,t135378_ok,t135379_ok,t135380_ok]
  decide +kernel
def t97086 : CertTree := (.branch false t135373 [(2,t135374),(3,t135375),(8,t135376)])
theorem t97086_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,7,5,0,6,2] [] [] t97086 = true := by
  dsimp only [t97086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135373_ok,t135374_ok,t135375_ok,t135376_ok]
  decide +kernel
def t97085 : CertTree := (.branch false t135369 [(2,t135370),(5,t135371),(8,t135372)])
theorem t97085_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,7,5,0,6,2] [] [] t97085 = true := by
  dsimp only [t97085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135369_ok,t135370_ok,t135371_ok,t135372_ok]
  decide +kernel
def t97084 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t97084_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,7,5,0,6,2] [] [] t97084 = true := by
  decide +kernel
def t97083 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97083_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,7,5,0,6,2] [10] [] t97083 = true := by
  decide +kernel
def t97082 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t97082_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,7,5,10,6,2] [] [] t97082 = true := by
  decide +kernel
def t97081 : CertTree := (.branch false t135365 [(2,t135366),(4,t135367),(8,t135368)])
theorem t97081_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,7,5,0,6,2] [] [] t97081 = true := by
  dsimp only [t97081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135365_ok,t135366_ok,t135367_ok,t135368_ok]
  decide +kernel
def t97080 : CertTree := (.branch false t135361 [(2,t135362),(5,t135363),(8,t135364)])
theorem t97080_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,7,5,0,6,2] [] [] t97080 = true := by
  dsimp only [t97080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135361_ok,t135362_ok,t135363_ok,t135364_ok]
  decide +kernel
def t97079 : CertTree := (.dual 1 [(1,p 0x25291a294a)] [])
theorem t97079_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,7,5,0,6,2] [] [] t97079 = true := by
  decide +kernel
def t97078 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97078_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,7,5,0,6,2] [10] [] t97078 = true := by
  decide +kernel
def t60793 : CertTree := (.advance 9 11 t98685)
theorem t60793_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,7,9,8,2] [] [] t60793 = true := by
  dsimp only [t60793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98685_ok]
  decide +kernel
def t60792 : CertTree := (.advance 9 11 t98684)
theorem t60792_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,6,7,0,8,2] [] [] t60792 = true := by
  dsimp only [t60792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98684_ok]
  decide +kernel
def t60791 : CertTree := (.advance 9 11 t98683)
theorem t60791_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,6,7,0,8,2] [] [] t60791 = true := by
  dsimp only [t60791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98683_ok]
  decide +kernel
def t60790 : CertTree := (.conflictDup 1 3 6 8)
theorem t60790_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,6,7,0,8,2] [] [] t60790 = true := by
  decide +kernel
def t60789 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t60789_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,7,0,8,2] [9] [] t60789 = true := by
  decide +kernel
def t60788 : CertTree := (.branch false t98679 [(2,t98680),(4,t98681),(5,t98682)])
theorem t60788_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,7,8,9,2] [] [] t60788 = true := by
  dsimp only [t60788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98679_ok,t98680_ok,t98681_ok,t98682_ok]
  decide +kernel
def t60787 : CertTree := (.conflictDup 5 7 7 9)
theorem t60787_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,6,7,8,0,2] [] [] t60787 = true := by
  decide +kernel
def t60786 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60786_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,6,7,8,0,2] [] [] t60786 = true := by
  decide +kernel
def t60785 : CertTree := (.conflictDup 1 3 6 8)
theorem t60785_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,6,7,8,0,2] [] [] t60785 = true := by
  decide +kernel
def t60784 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t60784_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,7,8,0,2] [9] [] t60784 = true := by
  decide +kernel
def t60783 : CertTree := (.branch false t98675 [(2,t98676),(4,t98677),(8,t98678)])
theorem t60783_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,7,0,9,2] [] [] t60783 = true := by
  dsimp only [t60783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98675_ok,t98676_ok,t98677_ok,t98678_ok]
  decide +kernel
def t60782 : CertTree := (.branch false t98671 [(2,t98672),(4,t98673),(9,t98674)])
theorem t60782_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,7,9,0,2] [] [] t60782 = true := by
  dsimp only [t60782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98671_ok,t98672_ok,t98673_ok,t98674_ok]
  decide +kernel
def t60781 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t60781_ok : checkTreeNode 12 85 10 [1,4,0,3,9,8,6,7,0,0,2] [] [] t60781 = true := by
  decide +kernel
def t60780 : CertTree := (.conflictDup 1 3 6 8)
theorem t60780_ok : checkTreeNode 12 85 10 [1,4,9,3,0,8,6,7,0,0,2] [] [] t60780 = true := by
  decide +kernel
def t60779 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t60779_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,7,0,0,2] [9] [] t60779 = true := by
  decide +kernel
def t60778 : CertTree := (.advance 9 11 t98670)
theorem t60778_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,0,9,8,2] [] [] t60778 = true := by
  dsimp only [t60778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98670_ok]
  decide +kernel
def t60777 : CertTree := (.advance 9 11 t98669)
theorem t60777_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,9,0,8,2] [] [] t60777 = true := by
  dsimp only [t60777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98669_ok]
  decide +kernel
def t60776 : CertTree := (.advance 9 11 t98668)
theorem t60776_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,6,0,0,8,2] [] [] t60776 = true := by
  dsimp only [t60776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98668_ok]
  decide +kernel
def t60775 : CertTree := (.conflictDup 1 3 5 7)
theorem t60775_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,6,0,0,8,2] [] [] t60775 = true := by
  decide +kernel
def t60774 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t60774_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,0,0,8,2] [9] [] t60774 = true := by
  decide +kernel
def t60773 : CertTree := (.branch false t98664 [(2,t98665),(4,t98666),(7,t98667)])
theorem t60773_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,0,8,9,2] [] [] t60773 = true := by
  dsimp only [t60773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98664_ok,t98665_ok,t98666_ok,t98667_ok]
  decide +kernel
def t60772 : CertTree := (.branch false t98660 [(2,t98661),(4,t98662),(9,t98663)])
theorem t60772_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,9,8,0,2] [] [] t60772 = true := by
  dsimp only [t60772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98660_ok,t98661_ok,t98662_ok,t98663_ok]
  decide +kernel
def t60771 : CertTree := (.branch false t98656 [(2,t98657),(7,t98658),(9,t98659)])
theorem t60771_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,6,0,8,0,2] [] [] t60771 = true := by
  dsimp only [t60771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98656_ok,t98657_ok,t98658_ok,t98659_ok]
  decide +kernel
def t60770 : CertTree := (.conflictDup 1 3 5 7)
theorem t60770_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,6,0,8,0,2] [] [] t60770 = true := by
  decide +kernel
def t60769 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t60769_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,0,8,0,2] [9] [] t60769 = true := by
  decide +kernel
def t60768 : CertTree := (.branch false t98652 [(2,t98653),(4,t98654),(8,t98655)])
theorem t60768_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,8,0,9,2] [] [] t60768 = true := by
  dsimp only [t60768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98652_ok,t98653_ok,t98654_ok,t98655_ok]
  decide +kernel
def t60767 : CertTree := (.branch false t98648 [(2,t98649),(4,t98650),(9,t98651)])
theorem t60767_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,8,9,0,2] [] [] t60767 = true := by
  dsimp only [t60767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98648_ok,t98649_ok,t98650_ok,t98651_ok]
  decide +kernel
def t60766 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t60766_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,6,8,0,0,2] [] [] t60766 = true := by
  decide +kernel
def t60765 : CertTree := (.conflictDup 0 3 6 8)
theorem t60765_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,6,8,0,0,2] [] [] t60765 = true := by
  decide +kernel
def t60764 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t60764_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,6,8,0,0,2] [9] [] t60764 = true := by
  decide +kernel
def t60763 : CertTree := (.conflictDup 3 5 9 11)
theorem t60763_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,6,0,0,9,2] [] [] t60763 = true := by
  decide +kernel
def t60762 : CertTree := (.branch false t98644 [(2,t98645),(7,t98646),(9,t98647)])
theorem t60762_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,6,0,9,0,2] [] [] t60762 = true := by
  dsimp only [t60762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98644_ok,t98645_ok,t98646_ok,t98647_ok]
  decide +kernel
def t60761 : CertTree := (.conflictDup 4 6 6 8)
theorem t60761_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,6,9,0,0,2] [] [] t60761 = true := by
  decide +kernel
def t60760 : CertTree := (.conflictDup 1 3 5 7)
theorem t60760_ok : checkTreeNode 12 85 10 [1,4,9,3,8,7,6,0,0,0,2] [] [] t60760 = true := by
  decide +kernel
def t60759 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t60759_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,6,0,0,0,2] [9] [] t60759 = true := by
  decide +kernel
def t60758 : CertTree := (.advance 3 5 t98643)
theorem t60758_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,6,0,8,9,2] [] [] t60758 = true := by
  dsimp only [t60758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98643_ok]
  decide +kernel
def t60757 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60757_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,6,9,8,0,2] [] [] t60757 = true := by
  decide +kernel
def t60756 : CertTree := (.advance 3 5 t98642)
theorem t60756_ok : checkTreeNode 12 85 10 [1,4,0,3,7,9,6,0,8,0,2] [] [] t60756 = true := by
  dsimp only [t60756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98642_ok]
  decide +kernel
def t60755 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60755_ok : checkTreeNode 12 85 10 [1,4,9,3,7,0,6,0,8,0,2] [] [] t60755 = true := by
  decide +kernel
def t60754 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t60754_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,6,0,8,0,2] [9] [] t60754 = true := by
  decide +kernel
def t60753 : CertTree := (.advance 3 5 t98641)
theorem t60753_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,6,0,0,9,2] [] [] t60753 = true := by
  dsimp only [t60753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98641_ok]
  decide +kernel
def t60752 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941442083c618830c2),(3846,p 0x5294)] [])
theorem t60752_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,6,0,9,0,2] [] [] t60752 = true := by
  decide +kernel
def t60751 : CertTree := (.conflictDup 4 6 6 8)
theorem t60751_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,6,9,0,0,2] [] [] t60751 = true := by
  decide +kernel
def t60750 : CertTree := (.conflictDup 0 3 5 7)
theorem t60750_ok : checkTreeNode 12 85 10 [1,4,9,3,7,8,6,0,0,0,2] [] [] t60750 = true := by
  decide +kernel
def t60749 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t60749_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,6,0,0,0,2] [9] [] t60749 = true := by
  decide +kernel
def t59504 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t59504_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,7,5,9,6,2] [] [] t59504 = true := by
  decide +kernel
def t59503 : CertTree := (.branch false t97088 [(2,t97089),(3,t97090),(4,t97091),(8,t97092)])
theorem t59503_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,7,5,0,6,2] [] [] t59503 = true := by
  dsimp only [t59503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97088_ok,t97089_ok,t97090_ok,t97091_ok,t97092_ok]
  decide +kernel
def t59502 : CertTree := (.branch false t97083 [(2,t97084),(3,t97085),(5,t97086),(8,t97087)])
theorem t59502_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,7,5,0,6,2] [] [] t59502 = true := by
  dsimp only [t59502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97083_ok,t97084_ok,t97085_ok,t97086_ok,t97087_ok]
  decide +kernel
def t59501 : CertTree := (.branch false t97078 [(2,t97079),(4,t97080),(5,t97081),(8,t97082)])
theorem t59501_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,7,5,0,6,2] [] [] t59501 = true := by
  dsimp only [t59501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97078_ok,t97079_ok,t97080_ok,t97081_ok,t97082_ok]
  decide +kernel
def t59500 : CertTree := (.conflictDup 1 3 6 8)
theorem t59500_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,7,5,0,6,2] [] [] t59500 = true := by
  decide +kernel
def t59499 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t59499_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,7,5,0,6,2] [9] [] t59499 = true := by
  decide +kernel
def t32277 : CertTree := (.branch false t60789 [(2,t60790),(4,t60791),(5,t60792),(8,t60793)])
theorem t32277_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,7,0,8,2] [] [] t32277 = true := by
  dsimp only [t32277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60789_ok,t60790_ok,t60791_ok,t60792_ok,t60793_ok]
  decide +kernel
def t32276 : CertTree := (.branch false t60784 [(2,t60785),(4,t60786),(5,t60787),(9,t60788)])
theorem t32276_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,7,8,0,2] [] [] t32276 = true := by
  dsimp only [t32276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60784_ok,t60785_ok,t60786_ok,t60787_ok,t60788_ok]
  decide +kernel
def t32275 : CertTree := (.branch false t60779 [(2,t60780),(4,t60781),(8,t60782),(9,t60783)])
theorem t32275_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,6,7,0,0,2] [] [] t32275 = true := by
  dsimp only [t32275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60779_ok,t60780_ok,t60781_ok,t60782_ok,t60783_ok]
  decide +kernel
def t32274 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32274_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,6,7,0,0,2] [] [] t32274 = true := by
  decide +kernel
def t32273 : CertTree := (.conflictDup 0 3 6 8)
theorem t32273_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,6,7,0,0,2] [] [] t32273 = true := by
  decide +kernel
def t32272 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t32272_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,7,0,0,2] [8] [] t32272 = true := by
  decide +kernel
def t32271 : CertTree := (.branch false t60774 [(2,t60775),(4,t60776),(7,t60777),(8,t60778)])
theorem t32271_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,6,0,0,8,2] [] [] t32271 = true := by
  dsimp only [t32271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60774_ok,t60775_ok,t60776_ok,t60777_ok,t60778_ok]
  decide +kernel
def t32270 : CertTree := (.branch false t60769 [(2,t60770),(4,t60771),(7,t60772),(9,t60773)])
theorem t32270_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,6,0,8,0,2] [] [] t32270 = true := by
  dsimp only [t32270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60769_ok,t60770_ok,t60771_ok,t60772_ok,t60773_ok]
  decide +kernel
def t32269 : CertTree := (.branch false t60764 [(2,t60765),(4,t60766),(8,t60767),(9,t60768)])
theorem t32269_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,6,8,0,0,2] [] [] t32269 = true := by
  dsimp only [t32269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60764_ok,t60765_ok,t60766_ok,t60767_ok,t60768_ok]
  decide +kernel
def t32268 : CertTree := (.branch false t60759 [(2,t60760),(7,t60761),(8,t60762),(9,t60763)])
theorem t32268_ok : checkTreeNode 12 85 9 [1,4,0,3,8,7,6,0,0,0,2] [] [] t32268 = true := by
  dsimp only [t32268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60759_ok,t60760_ok,t60761_ok,t60762_ok,t60763_ok]
  decide +kernel
def t32267 : CertTree := (.conflictDup 0 3 5 7)
theorem t32267_ok : checkTreeNode 12 85 9 [1,4,8,3,0,7,6,0,0,0,2] [] [] t32267 = true := by
  decide +kernel
def t32266 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t32266_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,6,0,0,0,2] [8] [] t32266 = true := by
  decide +kernel
def t32265 : CertTree := (.conflictDup 3 5 9 11)
theorem t32265_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,6,0,0,8,2] [] [] t32265 = true := by
  decide +kernel
def t32264 : CertTree := (.branch false t60754 [(2,t60755),(5,t60756),(7,t60757),(9,t60758)])
theorem t32264_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,6,0,8,0,2] [] [] t32264 = true := by
  dsimp only [t32264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60754_ok,t60755_ok,t60756_ok,t60757_ok,t60758_ok]
  decide +kernel
def t32263 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32263_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,6,8,0,0,2] [] [] t32263 = true := by
  decide +kernel
def t32262 : CertTree := (.branch false t60749 [(2,t60750),(7,t60751),(8,t60752),(9,t60753)])
theorem t32262_ok : checkTreeNode 12 85 9 [1,4,0,3,7,8,6,0,0,0,2] [] [] t32262 = true := by
  dsimp only [t32262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60749_ok,t60750_ok,t60751_ok,t60752_ok,t60753_ok]
  decide +kernel
def t32261 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t32261_ok : checkTreeNode 12 85 9 [1,4,8,3,7,0,6,0,0,0,2] [] [] t32261 = true := by
  decide +kernel
def t32260 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t32260_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,6,0,0,0,2] [8] [] t32260 = true := by
  decide +kernel
def t31498 : CertTree := (.branch false t59499 [(2,t59500),(3,t59501),(4,t59502),(5,t59503),(8,t59504)])
theorem t31498_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,7,5,0,6,2] [] [] t31498 = true := by
  dsimp only [t31498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59499_ok,t59500_ok,t59501_ok,t59502_ok,t59503_ok,t59504_ok]
  decide +kernel
def t16163 : CertTree := (.branch false t32272 [(2,t32273),(4,t32274),(5,t32275),(8,t32276),(9,t32277)])
theorem t16163_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,6,7,0,0,2] [] [] t16163 = true := by
  dsimp only [t16163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32272_ok,t32273_ok,t32274_ok,t32275_ok,t32276_ok,t32277_ok]
  decide +kernel
def t16162 : CertTree := (.branch false t32266 [(2,t32267),(4,t32268),(7,t32269),(8,t32270),(9,t32271)])
theorem t16162_ok : checkTreeNode 12 85 8 [1,4,0,3,0,7,6,0,0,0,2] [] [] t16162 = true := by
  dsimp only [t16162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32266_ok,t32267_ok,t32268_ok,t32269_ok,t32270_ok,t32271_ok]
  decide +kernel
def t16161 : CertTree := (.branch false t32260 [(2,t32261),(5,t32262),(7,t32263),(8,t32264),(9,t32265)])
theorem t16161_ok : checkTreeNode 12 85 8 [1,4,0,3,7,0,6,0,0,0,2] [] [] t16161 = true := by
  dsimp only [t16161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32260_ok,t32261_ok,t32262_ok,t32263_ok,t32264_ok,t32265_ok]
  decide +kernel
def t16160 : CertTree := (.dual 10002 [(55,p 0x2ebae5a0e4d11ca40c51862883142),(164,p 0x2ebae5a0e4d11ca40c51852882942),(54,p 0x2ebae4a0e45118a40c51852882942),(765,p 0xbaeb9283913c62902946),(55,p 0xbaea9083913c62902946),(492,p 0x5d744841c79a2948),(328,p 0x5d321081e294a),(218,p 0x5a9421081a294a)] [])
theorem t16160_ok : checkTreeNode 12 85 8 [1,4,7,3,0,0,6,0,0,0,2] [] [] t16160 = true := by
  decide +kernel
def t16159 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t16159_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,6,0,0,0,2] [7] [] t16159 = true := by
  decide +kernel
def t15672 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t15672_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,5,7,6,2] [] [] t15672 = true := by
  decide +kernel
def t15671 : CertTree := (.advance 9 11 t31498)
theorem t15671_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,5,0,6,2] [] [] t15671 = true := by
  dsimp only [t15671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31498_ok]
  decide +kernel
end Pure12L85
