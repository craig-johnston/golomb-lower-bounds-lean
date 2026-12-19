import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230065 : CertTree := (.conflictDup 2 5 6 10)
theorem t230065_ok : checkTreeNode 11 72 18 [1,9,17,3,8,5,7,15,4,2] [14] [] t230065 = true := by
  decide +kernel
def t230064 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230064_ok : checkTreeNode 11 72 18 [1,9,0,3,8,5,7,15,4,2] [17,14] [] t230064 = true := by
  decide +kernel
def t230063 : CertTree := (.conflictDup 3 7 7 10)
theorem t230063_ok : checkTreeNode 11 72 18 [1,9,15,3,8,5,7,17,4,2] [14] [] t230063 = true := by
  decide +kernel
def t230062 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230062_ok : checkTreeNode 11 72 18 [1,9,15,3,8,5,7,0,4,2] [17,14] [] t230062 = true := by
  decide +kernel
def t229145 : CertTree := (.branch false t230064 [(2,t230065)])
theorem t229145_ok : checkTreeNode 11 72 17 [1,9,0,3,8,5,7,15,4,2] [14] [] t229145 = true := by
  dsimp only [t229145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230064_ok,t230065_ok]
  decide +kernel
def t229144 : CertTree := (.branch false t230062 [(7,t230063)])
theorem t229144_ok : checkTreeNode 11 72 17 [1,9,15,3,8,5,7,0,4,2] [14] [] t229144 = true := by
  dsimp only [t229144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230062_ok,t230063_ok]
  decide +kernel
def t229143 : CertTree := (.conflictDup 1 4 7 10)
theorem t229143_ok : checkTreeNode 11 72 17 [1,8,11,3,7,5,13,16,4,2] [] [] t229143 = true := by
  decide +kernel
def t229142 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229142_ok : checkTreeNode 11 72 17 [1,8,11,3,7,5,13,0,4,2] [16] [] t229142 = true := by
  decide +kernel
def t227012 : CertTree := (.advance 3 6 t229145)
theorem t227012_ok : checkTreeNode 11 72 16 [1,9,0,3,8,5,7,15,4,2] [14] [] t227012 = true := by
  dsimp only [t227012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229145_ok]
  decide +kernel
def t227011 : CertTree := (.advance 3 6 t229144)
theorem t227011_ok : checkTreeNode 11 72 16 [1,9,15,3,8,5,7,0,4,2] [14] [] t227011 = true := by
  dsimp only [t227011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229144_ok]
  decide +kernel
def t227010 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227010_ok : checkTreeNode 11 72 16 [1,9,0,3,8,5,7,0,4,2] [15,14] [] t227010 = true := by
  decide +kernel
def t227009 : CertTree := (.conflictDup 3 6 7 10)
theorem t227009_ok : checkTreeNode 11 72 16 [1,8,11,3,13,5,7,15,4,2] [10] [] t227009 = true := by
  decide +kernel
def t227008 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227008_ok : checkTreeNode 11 72 16 [1,8,11,3,13,5,7,0,4,2] [15,10] [] t227008 = true := by
  decide +kernel
def t227007 : CertTree := (.branch false t229142 [(7,t229143)])
theorem t227007_ok : checkTreeNode 11 72 16 [1,8,11,3,7,5,13,0,4,2] [] [] t227007 = true := by
  dsimp only [t227007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229142_ok,t229143_ok]
  decide +kernel
def t222920 : CertTree := (.conflictDup 4 7 7 10)
theorem t222920_ok : checkTreeNode 11 72 15 [1,9,0,3,8,5,7,14,4,2] [] [] t222920 = true := by
  decide +kernel
def t222919 : CertTree := (.conflictDup 1 3 3 7)
theorem t222919_ok : checkTreeNode 11 72 15 [1,9,14,3,8,5,7,0,4,2] [] [] t222919 = true := by
  decide +kernel
def t222918 : CertTree := (.branch false t227010 [(2,t227011),(7,t227012)])
theorem t222918_ok : checkTreeNode 11 72 15 [1,9,0,3,8,5,7,0,4,2] [14] [] t222918 = true := by
  dsimp only [t222918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227010_ok,t227011_ok,t227012_ok]
  decide +kernel
def t222917 : CertTree := (.conflictDup 1 4 7 10)
theorem t222917_ok : checkTreeNode 11 72 15 [1,9,8,3,0,5,7,14,4,2] [13] [] t222917 = true := by
  decide +kernel
def t222916 : CertTree := (.conflictDup 1 3 3 5)
theorem t222916_ok : checkTreeNode 11 72 15 [1,9,8,3,14,5,7,0,4,2] [13] [] t222916 = true := by
  decide +kernel
def t222915 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t222915_ok : checkTreeNode 11 72 15 [1,9,8,3,0,5,7,0,4,2] [14,13] [] t222915 = true := by
  decide +kernel
def t222914 : CertTree := (.conflictDup 3 6 7 9)
theorem t222914_ok : checkTreeNode 11 72 15 [1,8,0,3,10,5,7,14,4,2] [11] [] t222914 = true := by
  decide +kernel
def t222913 : CertTree := (.conflictDup 1 3 4 7)
theorem t222913_ok : checkTreeNode 11 72 15 [1,8,14,3,10,5,7,0,4,2] [11] [] t222913 = true := by
  decide +kernel
def t222912 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222912_ok : checkTreeNode 11 72 15 [1,8,0,3,10,5,7,0,4,2] [14,11] [] t222912 = true := by
  decide +kernel
def t222911 : CertTree := (.conflictDup 1 3 7 9)
theorem t222911_ok : checkTreeNode 11 72 15 [1,8,10,3,0,5,7,14,4,2] [11] [] t222911 = true := by
  decide +kernel
def t222910 : CertTree := (.conflictDup 0 3 4 6)
theorem t222910_ok : checkTreeNode 11 72 15 [1,8,10,3,14,5,7,0,4,2] [11] [] t222910 = true := by
  decide +kernel
def t222909 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t222909_ok : checkTreeNode 11 72 15 [1,8,10,3,0,5,7,0,4,2] [14,11] [] t222909 = true := by
  decide +kernel
def t222908 : CertTree := (.branch false t227008 [(7,t227009)])
theorem t222908_ok : checkTreeNode 11 72 15 [1,8,11,3,13,5,7,0,4,2] [10] [] t222908 = true := by
  dsimp only [t222908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227008_ok,t227009_ok]
  decide +kernel
def t222907 : CertTree := (.conflictDup 2 4 7 9)
theorem t222907_ok : checkTreeNode 11 72 15 [1,8,14,3,7,5,11,13,4,2] [] [] t222907 = true := by
  decide +kernel
def t222906 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222906_ok : checkTreeNode 11 72 15 [1,8,0,3,7,5,11,13,4,2] [14] [] t222906 = true := by
  decide +kernel
def t222905 : CertTree := (.advance 3 6 t227007)
theorem t222905_ok : checkTreeNode 11 72 15 [1,8,11,3,7,5,13,0,4,2] [] [] t222905 = true := by
  dsimp only [t222905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227007_ok]
  decide +kernel
def t213371 : CertTree := (.branch false t222918 [(2,t222919),(7,t222920)])
theorem t213371_ok : checkTreeNode 11 72 14 [1,9,0,3,8,5,7,0,4,2] [] [] t213371 = true := by
  dsimp only [t213371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222918_ok,t222919_ok,t222920_ok]
  decide +kernel
def t213370 : CertTree := (.conflictDup 1 3 7 9)
theorem t213370_ok : checkTreeNode 11 72 14 [1,9,8,3,0,5,7,13,4,2] [] [] t213370 = true := by
  decide +kernel
def t213369 : CertTree := (.conflictDup 0 3 4 6)
theorem t213369_ok : checkTreeNode 11 72 14 [1,9,8,3,13,5,7,0,4,2] [] [] t213369 = true := by
  decide +kernel
def t213368 : CertTree := (.branch false t222915 [(4,t222916),(7,t222917)])
theorem t213368_ok : checkTreeNode 11 72 14 [1,9,8,3,0,5,7,0,4,2] [13] [] t213368 = true := by
  dsimp only [t213368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222915_ok,t222916_ok,t222917_ok]
  decide +kernel
def t213367 : CertTree := (.branch false t222912 [(2,t222913),(7,t222914)])
theorem t213367_ok : checkTreeNode 11 72 14 [1,8,0,3,10,5,7,0,4,2] [11] [] t213367 = true := by
  dsimp only [t213367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222912_ok,t222913_ok,t222914_ok]
  decide +kernel
def t213366 : CertTree := (.branch false t222909 [(4,t222910),(7,t222911)])
theorem t213366_ok : checkTreeNode 11 72 14 [1,8,10,3,0,5,7,0,4,2] [11] [] t213366 = true := by
  dsimp only [t213366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222909_ok,t222910_ok,t222911_ok]
  decide +kernel
def t213365 : CertTree := (.conflictDup 3 6 7 10)
theorem t213365_ok : checkTreeNode 11 72 14 [1,8,0,3,11,5,7,13,4,2] [10] [] t213365 = true := by
  decide +kernel
def t213364 : CertTree := (.conflictDup 2 4 4 6)
theorem t213364_ok : checkTreeNode 11 72 14 [1,8,13,3,11,5,7,0,4,2] [10] [] t213364 = true := by
  decide +kernel
def t213363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213363_ok : checkTreeNode 11 72 14 [1,8,0,3,11,5,7,0,4,2] [13,10] [] t213363 = true := by
  decide +kernel
def t213362 : CertTree := (.conflictDup 1 3 7 10)
theorem t213362_ok : checkTreeNode 11 72 14 [1,8,11,3,0,5,7,13,4,2] [10] [] t213362 = true := by
  decide +kernel
def t213361 : CertTree := (.advance 2 4 t222908)
theorem t213361_ok : checkTreeNode 11 72 14 [1,8,11,3,13,5,7,0,4,2] [10] [] t213361 = true := by
  dsimp only [t213361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222908_ok]
  decide +kernel
def t213360 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213360_ok : checkTreeNode 11 72 14 [1,8,11,3,0,5,7,0,4,2] [13,10] [] t213360 = true := by
  decide +kernel
def t213359 : CertTree := (.dual 16 [(1,p 0x1a3082),(1,p 0x122082)] [])
theorem t213359_ok : checkTreeNode 11 72 14 [1,0,8,3,7,5,9,13,4,2] [] [] t213359 = true := by
  decide +kernel
def t213358 : CertTree := (.conflictDup 0 2 5 7)
theorem t213358_ok : checkTreeNode 11 72 14 [1,13,8,3,7,5,9,0,4,2] [] [] t213358 = true := by
  decide +kernel
def t213357 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213357_ok : checkTreeNode 11 72 14 [1,0,8,3,7,5,9,0,4,2] [13] [] t213357 = true := by
  decide +kernel
def t213356 : CertTree := (.branch false t222906 [(2,t222907)])
theorem t213356_ok : checkTreeNode 11 72 14 [1,8,0,3,7,5,11,13,4,2] [] [] t213356 = true := by
  dsimp only [t213356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222906_ok,t222907_ok]
  decide +kernel
def t213355 : CertTree := (.conflictDup 2 4 5 7)
theorem t213355_ok : checkTreeNode 11 72 14 [1,8,13,3,7,5,11,0,4,2] [] [] t213355 = true := by
  decide +kernel
def t213354 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213354_ok : checkTreeNode 11 72 14 [1,8,0,3,7,5,11,0,4,2] [13] [] t213354 = true := by
  decide +kernel
def t213353 : CertTree := (.conflictDup 1 3 7 10)
theorem t213353_ok : checkTreeNode 11 72 14 [1,8,11,3,7,5,0,13,4,2] [] [] t213353 = true := by
  decide +kernel
def t213352 : CertTree := (.advance 2 4 t222905)
theorem t213352_ok : checkTreeNode 11 72 14 [1,8,11,3,7,5,13,0,4,2] [] [] t213352 = true := by
  dsimp only [t213352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222905_ok]
  decide +kernel
def t213351 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t213351_ok : checkTreeNode 11 72 14 [1,8,11,3,7,5,0,0,4,2] [13] [] t213351 = true := by
  decide +kernel
def t213350 : CertTree := (.conflictDup 3 6 7 9)
theorem t213350_ok : checkTreeNode 11 72 14 [1,7,0,3,9,5,10,13,4,2] [11] [] t213350 = true := by
  decide +kernel
def t213349 : CertTree := (.conflictDup 0 4 4 7)
theorem t213349_ok : checkTreeNode 11 72 14 [1,7,13,3,9,5,10,0,4,2] [11] [] t213349 = true := by
  decide +kernel
def t213348 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213348_ok : checkTreeNode 11 72 14 [1,7,0,3,9,5,10,0,4,2] [13,11] [] t213348 = true := by
  decide +kernel
def t213347 : CertTree := (.conflictDup 3 6 7 9)
theorem t213347_ok : checkTreeNode 11 72 14 [1,7,0,3,9,5,11,13,4,2] [10] [] t213347 = true := by
  decide +kernel
def t213346 : CertTree := (.conflictDup 2 4 5 7)
theorem t213346_ok : checkTreeNode 11 72 14 [1,7,13,3,9,5,11,0,4,2] [10] [] t213346 = true := by
  decide +kernel
def t213345 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213345_ok : checkTreeNode 11 72 14 [1,7,0,3,9,5,11,0,4,2] [13,10] [] t213345 = true := by
  decide +kernel
def t194470 : CertTree := (.conflictDup 4 6 6 8)
theorem t194470_ok : checkTreeNode 11 72 13 [1,8,0,3,12,5,10,7,4,2] [] [] t194470 = true := by
  decide +kernel
def t194469 : CertTree := (.conflictDup 1 4 6 10)
theorem t194469_ok : checkTreeNode 11 72 13 [1,8,12,3,0,5,10,7,4,2] [] [] t194469 = true := by
  decide +kernel
def t194468 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t194468_ok : checkTreeNode 11 72 13 [1,8,0,3,0,5,10,7,4,2] [12] [] t194468 = true := by
  decide +kernel
def t194467 : CertTree := (.dual 10001 [(263,p 0x22394834518828c2),(1053,p 0x1e31482c418820c2),(789,p 0x294a)] [])
theorem t194467_ok : checkTreeNode 11 72 13 [1,8,0,3,0,5,12,7,4,2] [10] [] t194467 = true := by
  decide +kernel
def t194466 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t194466_ok : checkTreeNode 11 72 13 [1,8,0,3,12,5,0,7,4,2] [10] [] t194466 = true := by
  decide +kernel
def t194465 : CertTree := (.dual 10002 [(1667,p 0x2a41cc3462902946),(1666,p 0x294a)] [])
theorem t194465_ok : checkTreeNode 11 72 13 [1,8,12,3,0,5,0,7,4,2] [10] [] t194465 = true := by
  decide +kernel
def t194464 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t194464_ok : checkTreeNode 11 72 13 [1,8,0,3,0,5,0,7,4,2] [12,10] [] t194464 = true := by
  decide +kernel
def t194463 : CertTree := (.advance 4 6 t213371)
theorem t194463_ok : checkTreeNode 11 72 13 [1,9,0,3,8,5,7,0,4,2] [] [] t194463 = true := by
  dsimp only [t194463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213371_ok]
  decide +kernel
def t194462 : CertTree := (.branch false t213368 [(4,t213369),(7,t213370)])
theorem t194462_ok : checkTreeNode 11 72 13 [1,9,8,3,0,5,7,0,4,2] [] [] t194462 = true := by
  dsimp only [t194462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213368_ok,t213369_ok,t213370_ok]
  decide +kernel
def t194461 : CertTree := (.advance 3 5 t213367)
theorem t194461_ok : checkTreeNode 11 72 13 [1,8,0,3,10,5,7,0,4,2] [11] [] t194461 = true := by
  dsimp only [t194461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213367_ok]
  decide +kernel
def t194460 : CertTree := (.advance 2 4 t213366)
theorem t194460_ok : checkTreeNode 11 72 13 [1,8,10,3,0,5,7,0,4,2] [11] [] t194460 = true := by
  dsimp only [t194460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213366_ok]
  decide +kernel
def t194459 : CertTree := (.branch false t213363 [(2,t213364),(7,t213365)])
theorem t194459_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,7,0,4,2] [10] [] t194459 = true := by
  dsimp only [t194459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213363_ok,t213364_ok,t213365_ok]
  decide +kernel
def t194458 : CertTree := (.branch false t213360 [(4,t213361),(7,t213362)])
theorem t194458_ok : checkTreeNode 11 72 13 [1,8,11,3,0,5,7,0,4,2] [10] [] t194458 = true := by
  dsimp only [t194458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213360_ok,t213361_ok,t213362_ok]
  decide +kernel
def t194457 : CertTree := (.branch false t213357 [(1,t213358),(7,t213359)])
theorem t194457_ok : checkTreeNode 11 72 13 [1,0,8,3,7,5,9,0,4,2] [] [] t194457 = true := by
  dsimp only [t194457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213357_ok,t213358_ok,t213359_ok]
  decide +kernel
def t194456 : CertTree := (.branch false t213354 [(2,t213355),(7,t213356)])
theorem t194456_ok : checkTreeNode 11 72 13 [1,8,0,3,7,5,11,0,4,2] [] [] t194456 = true := by
  dsimp only [t194456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213354_ok,t213355_ok,t213356_ok]
  decide +kernel
def t194455 : CertTree := (.branch false t213351 [(6,t213352),(7,t213353)])
theorem t194455_ok : checkTreeNode 11 72 13 [1,8,11,3,7,5,0,0,4,2] [] [] t194455 = true := by
  dsimp only [t194455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213351_ok,t213352_ok,t213353_ok]
  decide +kernel
def t194454 : CertTree := (.conflictDup 2 5 7 10)
theorem t194454_ok : checkTreeNode 11 72 13 [1,0,7,3,8,5,9,12,4,2] [] [] t194454 = true := by
  decide +kernel
def t194453 : CertTree := (.conflictDup 1 4 4 7)
theorem t194453_ok : checkTreeNode 11 72 13 [1,12,7,3,8,5,9,0,4,2] [] [] t194453 = true := by
  decide +kernel
def t194452 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194452_ok : checkTreeNode 11 72 13 [1,0,7,3,8,5,9,0,4,2] [12] [] t194452 = true := by
  decide +kernel
def t194451 : CertTree := (.conflictDup 3 5 7 10)
theorem t194451_ok : checkTreeNode 11 72 13 [1,7,0,3,12,5,11,9,4,2] [10] [] t194451 = true := by
  decide +kernel
def t194450 : CertTree := (.conflictDup 2 4 7 10)
theorem t194450_ok : checkTreeNode 11 72 13 [1,7,12,3,0,5,11,9,4,2] [10] [] t194450 = true := by
  decide +kernel
def t194449 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194449_ok : checkTreeNode 11 72 13 [1,7,0,3,0,5,11,9,4,2] [12,10] [] t194449 = true := by
  decide +kernel
def t194448 : CertTree := (.conflictDup 3 6 7 10)
theorem t194448_ok : checkTreeNode 11 72 13 [1,7,0,3,10,5,9,12,4,2] [11] [] t194448 = true := by
  decide +kernel
def t194447 : CertTree := (.conflictDup 2 4 4 6)
theorem t194447_ok : checkTreeNode 11 72 13 [1,7,12,3,10,5,9,0,4,2] [11] [] t194447 = true := by
  decide +kernel
def t194446 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194446_ok : checkTreeNode 11 72 13 [1,7,0,3,10,5,9,0,4,2] [12,11] [] t194446 = true := by
  decide +kernel
def t194445 : CertTree := (.branch false t213348 [(2,t213349),(7,t213350)])
theorem t194445_ok : checkTreeNode 11 72 13 [1,7,0,3,9,5,10,0,4,2] [11] [] t194445 = true := by
  dsimp only [t194445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213348_ok,t213349_ok,t213350_ok]
  decide +kernel
def t194444 : CertTree := (.branch false t213345 [(2,t213346),(7,t213347)])
theorem t194444_ok : checkTreeNode 11 72 13 [1,7,0,3,9,5,11,0,4,2] [10] [] t194444 = true := by
  dsimp only [t194444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213345_ok,t213346_ok,t213347_ok]
  decide +kernel
def t194443 : CertTree := (.conflictDup 4 6 7 9)
theorem t194443_ok : checkTreeNode 11 72 13 [1,7,0,3,11,5,10,12,4,2] [9] [] t194443 = true := by
  decide +kernel
def t194442 : CertTree := (.conflictDup 2 4 5 7)
theorem t194442_ok : checkTreeNode 11 72 13 [1,7,12,3,11,5,10,0,4,2] [9] [] t194442 = true := by
  decide +kernel
def t194441 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194441_ok : checkTreeNode 11 72 13 [1,7,0,3,11,5,10,0,4,2] [12,9] [] t194441 = true := by
  decide +kernel
def t194440 : CertTree := (.conflictDup 3 6 7 10)
theorem t194440_ok : checkTreeNode 11 72 13 [1,7,0,3,10,5,11,12,4,2] [9] [] t194440 = true := by
  decide +kernel
def t194439 : CertTree := (.conflictDup 2 4 4 6)
theorem t194439_ok : checkTreeNode 11 72 13 [1,7,12,3,10,5,11,0,4,2] [9] [] t194439 = true := by
  decide +kernel
def t194438 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194438_ok : checkTreeNode 11 72 13 [1,7,0,3,10,5,11,0,4,2] [12,9] [] t194438 = true := by
  decide +kernel
def t194437 : CertTree := (.conflictDup 4 6 7 9)
theorem t194437_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,10,12,4,2] [7] [] t194437 = true := by
  decide +kernel
def t194436 : CertTree := (.conflictDup 2 4 5 7)
theorem t194436_ok : checkTreeNode 11 72 13 [1,8,12,3,11,5,10,0,4,2] [7] [] t194436 = true := by
  decide +kernel
def t194435 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194435_ok : checkTreeNode 11 72 13 [1,8,0,3,11,5,10,0,4,2] [12,7] [] t194435 = true := by
  decide +kernel
def t165650 : CertTree := (.branch false t194468 [(2,t194469),(4,t194470)])
theorem t165650_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,10,7,4,2] [] [] t165650 = true := by
  dsimp only [t165650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194468_ok,t194469_ok,t194470_ok]
  decide +kernel
def t165649 : CertTree := (.branch false t194464 [(2,t194465),(4,t194466),(6,t194467)])
theorem t165649_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,0,7,4,2] [10] [] t165649 = true := by
  dsimp only [t165649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194464_ok,t194465_ok,t194466_ok,t194467_ok]
  decide +kernel
def t165648 : CertTree := (.advance 5 7 t194463)
theorem t165648_ok : checkTreeNode 11 72 12 [1,9,0,3,8,5,7,0,4,2] [] [] t165648 = true := by
  dsimp only [t165648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194463_ok]
  decide +kernel
def t165647 : CertTree := (.advance 5 7 t194462)
theorem t165647_ok : checkTreeNode 11 72 12 [1,9,8,3,0,5,7,0,4,2] [] [] t165647 = true := by
  dsimp only [t165647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194462_ok]
  decide +kernel
def t165646 : CertTree := (.conflictDup 4 6 7 10)
theorem t165646_ok : checkTreeNode 11 72 12 [1,8,0,3,11,5,7,10,4,2] [] [] t165646 = true := by
  decide +kernel
def t165645 : CertTree := (.conflictDup 2 4 7 9)
theorem t165645_ok : checkTreeNode 11 72 12 [1,8,11,3,0,5,7,10,4,2] [] [] t165645 = true := by
  decide +kernel
def t165644 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t165644_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,7,10,4,2] [11] [] t165644 = true := by
  decide +kernel
def t165643 : CertTree := (.conflictDup 4 6 7 9)
theorem t165643_ok : checkTreeNode 11 72 12 [1,8,0,3,10,5,7,11,4,2] [] [] t165643 = true := by
  decide +kernel
def t165642 : CertTree := (.conflictDup 1 4 4 7)
theorem t165642_ok : checkTreeNode 11 72 12 [1,8,11,3,10,5,7,0,4,2] [] [] t165642 = true := by
  decide +kernel
def t165641 : CertTree := (.advance 5 7 t194461)
theorem t165641_ok : checkTreeNode 11 72 12 [1,8,0,3,10,5,7,0,4,2] [11] [] t165641 = true := by
  dsimp only [t165641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194461_ok]
  decide +kernel
def t165640 : CertTree := (.conflictDup 0 4 6 9)
theorem t165640_ok : checkTreeNode 11 72 12 [1,8,10,3,0,5,7,11,4,2] [] [] t165640 = true := by
  decide +kernel
def t165639 : CertTree := (.conflictDup 0 3 3 6)
theorem t165639_ok : checkTreeNode 11 72 12 [1,8,10,3,11,5,7,0,4,2] [] [] t165639 = true := by
  decide +kernel
def t165638 : CertTree := (.advance 5 7 t194460)
theorem t165638_ok : checkTreeNode 11 72 12 [1,8,10,3,0,5,7,0,4,2] [11] [] t165638 = true := by
  dsimp only [t165638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194460_ok]
  decide +kernel
def t165637 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t165637_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,7,11,4,2] [10] [] t165637 = true := by
  decide +kernel
def t165636 : CertTree := (.advance 5 7 t194459)
theorem t165636_ok : checkTreeNode 11 72 12 [1,8,0,3,11,5,7,0,4,2] [10] [] t165636 = true := by
  dsimp only [t165636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194459_ok]
  decide +kernel
def t165635 : CertTree := (.advance 5 7 t194458)
theorem t165635_ok : checkTreeNode 11 72 12 [1,8,11,3,0,5,7,0,4,2] [10] [] t165635 = true := by
  dsimp only [t165635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194458_ok]
  decide +kernel
def t165634 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165634_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,7,0,4,2] [11,10] [] t165634 = true := by
  decide +kernel
def t165633 : CertTree := (.advance 4 6 t194457)
theorem t165633_ok : checkTreeNode 11 72 12 [1,0,8,3,7,5,9,0,4,2] [] [] t165633 = true := by
  dsimp only [t165633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194457_ok]
  decide +kernel
def t165632 : CertTree := (.conflictDup 3 6 7 9)
theorem t165632_ok : checkTreeNode 11 72 12 [1,8,0,3,7,5,0,11,4,2] [] [] t165632 = true := by
  decide +kernel
def t165631 : CertTree := (.advance 4 6 t194456)
theorem t165631_ok : checkTreeNode 11 72 12 [1,8,0,3,7,5,11,0,4,2] [] [] t165631 = true := by
  dsimp only [t165631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194456_ok]
  decide +kernel
def t165630 : CertTree := (.advance 4 6 t194455)
theorem t165630_ok : checkTreeNode 11 72 12 [1,8,11,3,7,5,0,0,4,2] [] [] t165630 = true := by
  dsimp only [t165630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194455_ok]
  decide +kernel
def t165629 : CertTree := (.dual 2 [(1,p 0x4c739c20c6),(1,p 0x39ce)] [])
theorem t165629_ok : checkTreeNode 11 72 12 [1,8,0,3,7,5,0,0,4,2] [11] [] t165629 = true := by
  decide +kernel
def t165628 : CertTree := (.conflictDup 3 6 7 10)
theorem t165628_ok : checkTreeNode 11 72 12 [1,0,7,3,9,5,8,11,4,2] [] [] t165628 = true := by
  decide +kernel
def t165627 : CertTree := (.conflictDup 0 4 4 7)
theorem t165627_ok : checkTreeNode 11 72 12 [1,11,7,3,9,5,8,0,4,2] [] [] t165627 = true := by
  decide +kernel
def t165626 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t165626_ok : checkTreeNode 11 72 12 [1,0,7,3,9,5,8,0,4,2] [11] [] t165626 = true := by
  decide +kernel
def t165625 : CertTree := (.branch false t194452 [(1,t194453),(7,t194454)])
theorem t165625_ok : checkTreeNode 11 72 12 [1,0,7,3,8,5,9,0,4,2] [] [] t165625 = true := by
  dsimp only [t165625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194452_ok,t194453_ok,t194454_ok]
  decide +kernel
def t165624 : CertTree := (.conflictDup 1 3 7 9)
theorem t165624_ok : checkTreeNode 11 72 12 [1,8,7,3,0,5,0,11,4,2] [] [] t165624 = true := by
  decide +kernel
def t165623 : CertTree := (.conflictDup 0 3 5 7)
theorem t165623_ok : checkTreeNode 11 72 12 [1,8,7,3,0,5,11,0,4,2] [] [] t165623 = true := by
  decide +kernel
def t165622 : CertTree := (.conflictDup 0 3 4 6)
theorem t165622_ok : checkTreeNode 11 72 12 [1,8,7,3,11,5,0,0,4,2] [] [] t165622 = true := by
  decide +kernel
def t165621 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t165621_ok : checkTreeNode 11 72 12 [1,8,7,3,0,5,0,0,4,2] [11] [] t165621 = true := by
  decide +kernel
def t165620 : CertTree := (.branch false t194449 [(2,t194450),(4,t194451)])
theorem t165620_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,11,9,4,2] [10] [] t165620 = true := by
  dsimp only [t165620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194449_ok,t194450_ok,t194451_ok]
  decide +kernel
def t165619 : CertTree := (.dual 2 [(1,p 0x3c739820c6)] [])
theorem t165619_ok : checkTreeNode 11 72 12 [1,7,0,3,11,5,0,9,4,2] [10] [] t165619 = true := by
  decide +kernel
def t165618 : CertTree := (.dual 4 [(1,p 0x131ce61a3148)] [])
theorem t165618_ok : checkTreeNode 11 72 12 [1,7,11,3,0,5,0,9,4,2] [10] [] t165618 = true := by
  decide +kernel
def t165617 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165617_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,0,9,4,2] [11,10] [] t165617 = true := by
  decide +kernel
def t165616 : CertTree := (.conflictDup 4 6 7 9)
theorem t165616_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,9,11,4,2] [] [] t165616 = true := by
  decide +kernel
def t165615 : CertTree := (.conflictDup 2 4 5 7)
theorem t165615_ok : checkTreeNode 11 72 12 [1,7,11,3,10,5,9,0,4,2] [] [] t165615 = true := by
  decide +kernel
def t165614 : CertTree := (.branch false t194446 [(2,t194447),(7,t194448)])
theorem t165614_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,9,0,4,2] [11] [] t165614 = true := by
  dsimp only [t165614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194446_ok,t194447_ok,t194448_ok]
  decide +kernel
def t165613 : CertTree := (.conflictDup 1 3 7 10)
theorem t165613_ok : checkTreeNode 11 72 12 [1,7,10,3,0,5,9,11,4,2] [] [] t165613 = true := by
  decide +kernel
def t165612 : CertTree := (.conflictDup 3 5 5 7)
theorem t165612_ok : checkTreeNode 11 72 12 [1,7,10,3,11,5,9,0,4,2] [] [] t165612 = true := by
  decide +kernel
def t165611 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t165611_ok : checkTreeNode 11 72 12 [1,7,10,3,0,5,9,0,4,2] [11] [] t165611 = true := by
  decide +kernel
def t165610 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t165610_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,9,11,4,2] [10] [] t165610 = true := by
  decide +kernel
def t165609 : CertTree := (.conflictDup 3 5 5 7)
theorem t165609_ok : checkTreeNode 11 72 12 [1,7,0,3,11,5,9,0,4,2] [10] [] t165609 = true := by
  decide +kernel
def t165608 : CertTree := (.conflictDup 2 4 5 7)
theorem t165608_ok : checkTreeNode 11 72 12 [1,7,11,3,0,5,9,0,4,2] [10] [] t165608 = true := by
  decide +kernel
def t165607 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165607_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,9,0,4,2] [11,10] [] t165607 = true := by
  decide +kernel
def t165606 : CertTree := (.conflictDup 3 6 7 10)
theorem t165606_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,10,11,4,2] [] [] t165606 = true := by
  decide +kernel
def t165605 : CertTree := (.conflictDup 2 4 4 6)
theorem t165605_ok : checkTreeNode 11 72 12 [1,7,11,3,9,5,10,0,4,2] [] [] t165605 = true := by
  decide +kernel
def t165604 : CertTree := (.advance 3 5 t194445)
theorem t165604_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,10,0,4,2] [11] [] t165604 = true := by
  dsimp only [t165604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194445_ok]
  decide +kernel
def t165603 : CertTree := (.conflictDup 3 6 7 10)
theorem t165603_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,0,11,4,2] [10] [] t165603 = true := by
  decide +kernel
def t165602 : CertTree := (.advance 3 5 t194444)
theorem t165602_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,11,0,4,2] [10] [] t165602 = true := by
  dsimp only [t165602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194444_ok]
  decide +kernel
def t165601 : CertTree := (.conflictDup 2 4 4 6)
theorem t165601_ok : checkTreeNode 11 72 12 [1,7,11,3,9,5,0,0,4,2] [10] [] t165601 = true := by
  decide +kernel
def t165600 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t165600_ok : checkTreeNode 11 72 12 [1,7,0,3,9,5,0,0,4,2] [11,10] [] t165600 = true := by
  decide +kernel
def t165599 : CertTree := (.conflictDup 0 3 7 10)
theorem t165599_ok : checkTreeNode 11 72 12 [1,7,9,3,0,5,10,11,4,2] [] [] t165599 = true := by
  decide +kernel
def t165598 : CertTree := (.conflictDup 1 3 4 6)
theorem t165598_ok : checkTreeNode 11 72 12 [1,7,9,3,11,5,10,0,4,2] [] [] t165598 = true := by
  decide +kernel
def t165597 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t165597_ok : checkTreeNode 11 72 12 [1,7,9,3,0,5,10,0,4,2] [11] [] t165597 = true := by
  decide +kernel
def t165596 : CertTree := (.conflictDup 0 3 7 10)
theorem t165596_ok : checkTreeNode 11 72 12 [1,7,9,3,10,5,0,11,4,2] [] [] t165596 = true := by
  decide +kernel
def t165595 : CertTree := (.conflictDup 1 3 5 7)
theorem t165595_ok : checkTreeNode 11 72 12 [1,7,9,3,10,5,11,0,4,2] [] [] t165595 = true := by
  decide +kernel
def t165594 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t165594_ok : checkTreeNode 11 72 12 [1,7,9,3,10,5,0,0,4,2] [11] [] t165594 = true := by
  decide +kernel
def t165593 : CertTree := (.conflictDup 5 7 7 10)
theorem t165593_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,11,10,4,2] [9] [] t165593 = true := by
  decide +kernel
def t165592 : CertTree := (.conflictDup 4 6 7 10)
theorem t165592_ok : checkTreeNode 11 72 12 [1,7,0,3,11,5,0,10,4,2] [9] [] t165592 = true := by
  decide +kernel
def t165591 : CertTree := (.conflictDup 2 4 7 9)
theorem t165591_ok : checkTreeNode 11 72 12 [1,7,11,3,0,5,0,10,4,2] [9] [] t165591 = true := by
  decide +kernel
def t165590 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165590_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,0,10,4,2] [11,9] [] t165590 = true := by
  decide +kernel
def t165589 : CertTree := (.conflictDup 5 7 7 9)
theorem t165589_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,10,11,4,2] [9] [] t165589 = true := by
  decide +kernel
def t165588 : CertTree := (.branch false t194441 [(2,t194442),(7,t194443)])
theorem t165588_ok : checkTreeNode 11 72 12 [1,7,0,3,11,5,10,0,4,2] [9] [] t165588 = true := by
  dsimp only [t165588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194441_ok,t194442_ok,t194443_ok]
  decide +kernel
def t165587 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t165587_ok : checkTreeNode 11 72 12 [1,7,11,3,0,5,10,0,4,2] [9] [] t165587 = true := by
  decide +kernel
def t165586 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165586_ok : checkTreeNode 11 72 12 [1,7,0,3,0,5,10,0,4,2] [11,9] [] t165586 = true := by
  decide +kernel
def t165585 : CertTree := (.conflictDup 4 6 7 9)
theorem t165585_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,0,11,4,2] [9] [] t165585 = true := by
  decide +kernel
def t165584 : CertTree := (.branch false t194438 [(2,t194439),(7,t194440)])
theorem t165584_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,11,0,4,2] [9] [] t165584 = true := by
  dsimp only [t165584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194438_ok,t194439_ok,t194440_ok]
  decide +kernel
def t165583 : CertTree := (.conflictDup 1 3 3 6)
theorem t165583_ok : checkTreeNode 11 72 12 [1,7,11,3,10,5,0,0,4,2] [9] [] t165583 = true := by
  decide +kernel
def t165582 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t165582_ok : checkTreeNode 11 72 12 [1,7,0,3,10,5,0,0,4,2] [11,9] [] t165582 = true := by
  decide +kernel
def t165581 : CertTree := (.conflictDup 5 7 7 10)
theorem t165581_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,11,10,4,2] [7] [] t165581 = true := by
  decide +kernel
def t165580 : CertTree := (.conflictDup 4 6 7 10)
theorem t165580_ok : checkTreeNode 11 72 12 [1,8,0,3,11,5,0,10,4,2] [7] [] t165580 = true := by
  decide +kernel
def t165579 : CertTree := (.conflictDup 2 4 7 9)
theorem t165579_ok : checkTreeNode 11 72 12 [1,8,11,3,0,5,0,10,4,2] [7] [] t165579 = true := by
  decide +kernel
def t165578 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165578_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,0,10,4,2] [11,7] [] t165578 = true := by
  decide +kernel
def t165577 : CertTree := (.conflictDup 5 7 7 9)
theorem t165577_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,10,11,4,2] [7] [] t165577 = true := by
  decide +kernel
def t165576 : CertTree := (.branch false t194435 [(2,t194436),(7,t194437)])
theorem t165576_ok : checkTreeNode 11 72 12 [1,8,0,3,11,5,10,0,4,2] [7] [] t165576 = true := by
  dsimp only [t165576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194435_ok,t194436_ok,t194437_ok]
  decide +kernel
def t165575 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t165575_ok : checkTreeNode 11 72 12 [1,8,11,3,0,5,10,0,4,2] [7] [] t165575 = true := by
  decide +kernel
def t165574 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165574_ok : checkTreeNode 11 72 12 [1,8,0,3,0,5,10,0,4,2] [11,7] [] t165574 = true := by
  decide +kernel
def t129079 : CertTree := (.advance 7 9 t165650)
theorem t129079_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,10,7,4,2] [] [] t129079 = true := by
  dsimp only [t129079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165650_ok]
  decide +kernel
def t129078 : CertTree := (.conflictDup 3 5 7 10)
theorem t129078_ok : checkTreeNode 11 72 11 [1,8,0,3,10,5,0,7,4,2] [] [] t129078 = true := by
  decide +kernel
def t129077 : CertTree := (.conflictDup 2 4 7 10)
theorem t129077_ok : checkTreeNode 11 72 11 [1,8,10,3,0,5,0,7,4,2] [] [] t129077 = true := by
  decide +kernel
def t129076 : CertTree := (.advance 7 9 t165649)
theorem t129076_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,0,7,4,2] [10] [] t129076 = true := by
  dsimp only [t129076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165649_ok]
  decide +kernel
def t129075 : CertTree := (.advance 3 5 t165648)
theorem t129075_ok : checkTreeNode 11 72 11 [1,9,0,3,8,5,7,0,4,2] [] [] t129075 = true := by
  dsimp only [t129075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165648_ok]
  decide +kernel
def t129074 : CertTree := (.conflictDup 4 6 7 10)
theorem t129074_ok : checkTreeNode 11 72 11 [1,0,8,3,10,5,7,9,4,2] [] [] t129074 = true := by
  decide +kernel
def t129073 : CertTree := (.conflictDup 0 4 6 10)
theorem t129073_ok : checkTreeNode 11 72 11 [1,10,8,3,0,5,7,9,4,2] [] [] t129073 = true := by
  decide +kernel
def t129072 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129072_ok : checkTreeNode 11 72 11 [1,0,8,3,0,5,7,9,4,2] [10] [] t129072 = true := by
  decide +kernel
def t129071 : CertTree := (.advance 2 4 t165647)
theorem t129071_ok : checkTreeNode 11 72 11 [1,9,8,3,0,5,7,0,4,2] [] [] t129071 = true := by
  dsimp only [t129071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165647_ok]
  decide +kernel
def t129070 : CertTree := (.branch false t165644 [(2,t165645),(4,t165646)])
theorem t129070_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,7,10,4,2] [] [] t129070 = true := by
  dsimp only [t129070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165644_ok,t165645_ok,t165646_ok]
  decide +kernel
def t129069 : CertTree := (.branch false t165641 [(2,t165642),(7,t165643)])
theorem t129069_ok : checkTreeNode 11 72 11 [1,8,0,3,10,5,7,0,4,2] [] [] t129069 = true := by
  dsimp only [t129069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165641_ok,t165642_ok,t165643_ok]
  decide +kernel
def t129068 : CertTree := (.branch false t165638 [(4,t165639),(7,t165640)])
theorem t129068_ok : checkTreeNode 11 72 11 [1,8,10,3,0,5,7,0,4,2] [] [] t129068 = true := by
  dsimp only [t129068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165638_ok,t165639_ok,t165640_ok]
  decide +kernel
def t129067 : CertTree := (.branch false t165634 [(2,t165635),(4,t165636),(7,t165637)])
theorem t129067_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,7,0,4,2] [10] [] t129067 = true := by
  dsimp only [t129067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165634_ok,t165635_ok,t165636_ok,t165637_ok]
  decide +kernel
def t129066 : CertTree := (.advance 2 4 t165633)
theorem t129066_ok : checkTreeNode 11 72 11 [1,0,8,3,7,5,9,0,4,2] [] [] t129066 = true := by
  dsimp only [t129066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165633_ok]
  decide +kernel
def t129065 : CertTree := (.branch false t165629 [(2,t165630),(6,t165631),(7,t165632)])
theorem t129065_ok : checkTreeNode 11 72 11 [1,8,0,3,7,5,0,0,4,2] [] [] t129065 = true := by
  dsimp only [t129065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165629_ok,t165630_ok,t165631_ok,t165632_ok]
  decide +kernel
def t129064 : CertTree := (.branch false t165626 [(1,t165627),(7,t165628)])
theorem t129064_ok : checkTreeNode 11 72 11 [1,0,7,3,9,5,8,0,4,2] [] [] t129064 = true := by
  dsimp only [t129064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165626_ok,t165627_ok,t165628_ok]
  decide +kernel
def t129063 : CertTree := (.advance 3 5 t165625)
theorem t129063_ok : checkTreeNode 11 72 11 [1,0,7,3,8,5,9,0,4,2] [] [] t129063 = true := by
  dsimp only [t129063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165625_ok]
  decide +kernel
def t129062 : CertTree := (.branch false t165621 [(4,t165622),(6,t165623),(7,t165624)])
theorem t129062_ok : checkTreeNode 11 72 11 [1,8,7,3,0,5,0,0,4,2] [] [] t129062 = true := by
  dsimp only [t129062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165621_ok,t165622_ok,t165623_ok,t165624_ok]
  decide +kernel
def t129061 : CertTree := (.conflictDup 5 7 7 10)
theorem t129061_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,10,9,4,2] [] [] t129061 = true := by
  decide +kernel
def t129060 : CertTree := (.conflictDup 4 6 7 10)
theorem t129060_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,0,9,4,2] [] [] t129060 = true := by
  decide +kernel
def t129059 : CertTree := (.conflictDup 2 4 7 9)
theorem t129059_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,0,9,4,2] [] [] t129059 = true := by
  decide +kernel
def t129058 : CertTree := (.branch false t165617 [(2,t165618),(4,t165619),(6,t165620)])
theorem t129058_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,0,9,4,2] [10] [] t129058 = true := by
  dsimp only [t129058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165617_ok,t165618_ok,t165619_ok,t165620_ok]
  decide +kernel
def t129057 : CertTree := (.conflictDup 5 7 7 9)
theorem t129057_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,9,10,4,2] [] [] t129057 = true := by
  decide +kernel
def t129056 : CertTree := (.branch false t165614 [(2,t165615),(7,t165616)])
theorem t129056_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,9,0,4,2] [] [] t129056 = true := by
  dsimp only [t129056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165614_ok,t165615_ok,t165616_ok]
  decide +kernel
def t129055 : CertTree := (.branch false t165611 [(4,t165612),(7,t165613)])
theorem t129055_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,9,0,4,2] [] [] t129055 = true := by
  dsimp only [t129055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165611_ok,t165612_ok,t165613_ok]
  decide +kernel
def t129054 : CertTree := (.branch false t165607 [(2,t165608),(4,t165609),(7,t165610)])
theorem t129054_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,9,0,4,2] [10] [] t129054 = true := by
  dsimp only [t129054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165607_ok,t165608_ok,t165609_ok,t165610_ok]
  decide +kernel
def t129053 : CertTree := (.conflictDup 4 6 7 9)
theorem t129053_ok : checkTreeNode 11 72 11 [1,7,0,3,9,5,0,10,4,2] [] [] t129053 = true := by
  decide +kernel
def t129052 : CertTree := (.branch false t165604 [(2,t165605),(7,t165606)])
theorem t129052_ok : checkTreeNode 11 72 11 [1,7,0,3,9,5,10,0,4,2] [] [] t129052 = true := by
  dsimp only [t129052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165604_ok,t165605_ok,t165606_ok]
  decide +kernel
def t129051 : CertTree := (.conflictDup 1 3 3 6)
theorem t129051_ok : checkTreeNode 11 72 11 [1,7,10,3,9,5,0,0,4,2] [] [] t129051 = true := by
  decide +kernel
def t129050 : CertTree := (.branch false t165600 [(2,t165601),(6,t165602),(7,t165603)])
theorem t129050_ok : checkTreeNode 11 72 11 [1,7,0,3,9,5,0,0,4,2] [10] [] t129050 = true := by
  dsimp only [t129050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165600_ok,t165601_ok,t165602_ok,t165603_ok]
  decide +kernel
def t129049 : CertTree := (.conflictDup 1 3 7 10)
theorem t129049_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,0,10,4,2] [] [] t129049 = true := by
  decide +kernel
def t129048 : CertTree := (.branch false t165597 [(4,t165598),(7,t165599)])
theorem t129048_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,10,0,4,2] [] [] t129048 = true := by
  dsimp only [t129048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165597_ok,t165598_ok,t165599_ok]
  decide +kernel
def t129047 : CertTree := (.branch false t165594 [(6,t165595),(7,t165596)])
theorem t129047_ok : checkTreeNode 11 72 11 [1,7,9,3,10,5,0,0,4,2] [] [] t129047 = true := by
  dsimp only [t129047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165594_ok,t165595_ok,t165596_ok]
  decide +kernel
def t129046 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t129046_ok : checkTreeNode 11 72 11 [1,7,9,3,0,5,0,0,4,2] [10] [] t129046 = true := by
  decide +kernel
def t129045 : CertTree := (.branch false t165590 [(2,t165591),(4,t165592),(6,t165593)])
theorem t129045_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,0,10,4,2] [9] [] t129045 = true := by
  dsimp only [t129045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165590_ok,t165591_ok,t165592_ok,t165593_ok]
  decide +kernel
def t129044 : CertTree := (.branch false t165586 [(2,t165587),(4,t165588),(7,t165589)])
theorem t129044_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,10,0,4,2] [9] [] t129044 = true := by
  dsimp only [t129044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165586_ok,t165587_ok,t165588_ok,t165589_ok]
  decide +kernel
def t129043 : CertTree := (.branch false t165582 [(2,t165583),(6,t165584),(7,t165585)])
theorem t129043_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,0,0,4,2] [9] [] t129043 = true := by
  dsimp only [t129043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165582_ok,t165583_ok,t165584_ok,t165585_ok]
  decide +kernel
def t129042 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t129042_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,0,0,4,2] [9] [] t129042 = true := by
  decide +kernel
def t129041 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t129041_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,0,0,4,2] [10,9] [] t129041 = true := by
  decide +kernel
def t129040 : CertTree := (.branch false t165578 [(2,t165579),(4,t165580),(6,t165581)])
theorem t129040_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,0,10,4,2] [7] [] t129040 = true := by
  dsimp only [t129040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165578_ok,t165579_ok,t165580_ok,t165581_ok]
  decide +kernel
def t129039 : CertTree := (.branch false t165574 [(2,t165575),(4,t165576),(7,t165577)])
theorem t129039_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,10,0,4,2] [7] [] t129039 = true := by
  dsimp only [t129039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165574_ok,t165575_ok,t165576_ok,t165577_ok]
  decide +kernel
def t129038 : CertTree := (.dual 10000 [(1667,p 0xa9e39cc24318818c2),(1666,p 0x153c739820c6)] [])
theorem t129038_ok : checkTreeNode 11 72 11 [1,8,0,3,10,5,0,0,4,2] [7] [] t129038 = true := by
  decide +kernel
def t129037 : CertTree := (.dual 10003 [(53,p 0x2aa92730f1ca40e51862883142),(263,p 0xaaa41cc3c62903146),(947,p 0xaaa41cc3c62902946),(53,p 0xaa641cc3c62902946),(263,p 0xa9e39cc3462902946),(158,p 0x739c294a)] [])
theorem t129037_ok : checkTreeNode 11 72 11 [1,8,10,3,0,5,0,0,4,2] [7] [] t129037 = true := by
  decide +kernel
def t129036 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t129036_ok : checkTreeNode 11 72 11 [1,8,0,3,0,5,0,0,4,2] [10,7] [] t129036 = true := by
  decide +kernel
def t89528 : CertTree := (.branch false t129076 [(2,t129077),(4,t129078),(6,t129079)])
theorem t89528_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,0,7,4,2] [] [] t89528 = true := by
  dsimp only [t89528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129076_ok,t129077_ok,t129078_ok,t129079_ok]
  decide +kernel
def t89527 : CertTree := (.conflictDup 4 6 7 9)
theorem t89527_ok : checkTreeNode 11 72 10 [1,0,0,3,8,5,7,9,4,2] [] [] t89527 = true := by
  decide +kernel
def t89526 : CertTree := (.conflictDup 2 4 5 7)
theorem t89526_ok : checkTreeNode 11 72 10 [1,0,9,3,8,5,7,0,4,2] [] [] t89526 = true := by
  decide +kernel
def t89525 : CertTree := (.advance 0 2 t129075)
theorem t89525_ok : checkTreeNode 11 72 10 [1,9,0,3,8,5,7,0,4,2] [] [] t89525 = true := by
  dsimp only [t89525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129075_ok]
  decide +kernel
def t89524 : CertTree := (.dual 16 [(1,p 0xa9483884186962882),(3,p 0xa42048a1082),(1,p 0xa1082)] [])
theorem t89524_ok : checkTreeNode 11 72 10 [1,0,0,3,8,5,7,0,4,2] [9] [] t89524 = true := by
  decide +kernel
def t89523 : CertTree := (.branch false t129072 [(1,t129073),(4,t129074)])
theorem t89523_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,7,9,4,2] [] [] t89523 = true := by
  dsimp only [t89523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129072_ok,t129073_ok,t129074_ok]
  decide +kernel
def t89522 : CertTree := (.conflictDup 3 5 5 7)
theorem t89522_ok : checkTreeNode 11 72 10 [1,0,8,3,9,5,7,0,4,2] [] [] t89522 = true := by
  decide +kernel
def t89521 : CertTree := (.advance 0 2 t129071)
theorem t89521_ok : checkTreeNode 11 72 10 [1,9,8,3,0,5,7,0,4,2] [] [] t89521 = true := by
  dsimp only [t89521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129071_ok]
  decide +kernel
def t89520 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t89520_ok : checkTreeNode 11 72 10 [1,0,8,3,0,5,7,0,4,2] [9] [] t89520 = true := by
  decide +kernel
def t89519 : CertTree := (.branch false t129067 [(2,t129068),(4,t129069),(7,t129070)])
theorem t89519_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,7,0,4,2] [] [] t89519 = true := by
  dsimp only [t89519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129067_ok,t129068_ok,t129069_ok,t129070_ok]
  decide +kernel
def t89518 : CertTree := (.conflictDup 3 6 7 10)
theorem t89518_ok : checkTreeNode 11 72 10 [1,0,0,3,7,5,8,9,4,2] [] [] t89518 = true := by
  decide +kernel
def t89517 : CertTree := (.conflictDup 2 4 4 6)
theorem t89517_ok : checkTreeNode 11 72 10 [1,0,9,3,7,5,8,0,4,2] [] [] t89517 = true := by
  decide +kernel
def t89516 : CertTree := (.conflictDup 0 2 3 5)
theorem t89516_ok : checkTreeNode 11 72 10 [1,9,0,3,7,5,8,0,4,2] [] [] t89516 = true := by
  decide +kernel
def t89515 : CertTree := (.dual 16 [(1,p 0xa9483884186962882),(3,p 0xa42048a1082),(1,p 0xa1082)] [])
theorem t89515_ok : checkTreeNode 11 72 10 [1,0,0,3,7,5,8,0,4,2] [9] [] t89515 = true := by
  decide +kernel
def t89514 : CertTree := (.conflictDup 3 6 7 10)
theorem t89514_ok : checkTreeNode 11 72 10 [1,0,8,3,7,5,0,9,4,2] [] [] t89514 = true := by
  decide +kernel
def t89513 : CertTree := (.advance 3 5 t129066)
theorem t89513_ok : checkTreeNode 11 72 10 [1,0,8,3,7,5,9,0,4,2] [] [] t89513 = true := by
  dsimp only [t89513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129066_ok]
  decide +kernel
def t89512 : CertTree := (.conflictDup 0 2 3 5)
theorem t89512_ok : checkTreeNode 11 72 10 [1,9,8,3,7,5,0,0,4,2] [] [] t89512 = true := by
  decide +kernel
def t89511 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t89511_ok : checkTreeNode 11 72 10 [1,0,8,3,7,5,0,0,4,2] [9] [] t89511 = true := by
  decide +kernel
def t89510 : CertTree := (.advance 3 5 t129065)
theorem t89510_ok : checkTreeNode 11 72 10 [1,8,0,3,7,5,0,0,4,2] [] [] t89510 = true := by
  dsimp only [t89510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129065_ok]
  decide +kernel
def t89509 : CertTree := (.conflictDup 5 7 7 10)
theorem t89509_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,9,8,4,2] [] [] t89509 = true := by
  decide +kernel
def t89508 : CertTree := (.conflictDup 4 6 7 10)
theorem t89508_ok : checkTreeNode 11 72 10 [1,0,7,3,9,5,0,8,4,2] [] [] t89508 = true := by
  decide +kernel
def t89507 : CertTree := (.conflictDup 0 2 2 4)
theorem t89507_ok : checkTreeNode 11 72 10 [1,9,7,3,0,5,0,8,4,2] [] [] t89507 = true := by
  decide +kernel
def t89506 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t89506_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,0,8,4,2] [9] [] t89506 = true := by
  decide +kernel
def t89505 : CertTree := (.conflictDup 5 7 7 9)
theorem t89505_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,8,9,4,2] [] [] t89505 = true := by
  decide +kernel
def t89504 : CertTree := (.advance 2 4 t129064)
theorem t89504_ok : checkTreeNode 11 72 10 [1,0,7,3,9,5,8,0,4,2] [] [] t89504 = true := by
  dsimp only [t89504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129064_ok]
  decide +kernel
def t89503 : CertTree := (.conflictDup 0 2 2 4)
theorem t89503_ok : checkTreeNode 11 72 10 [1,9,7,3,0,5,8,0,4,2] [] [] t89503 = true := by
  decide +kernel
def t89502 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t89502_ok : checkTreeNode 11 72 10 [1,0,7,3,0,5,8,0,4,2] [9] [] t89502 = true := by
  decide +kernel
def t89501 : CertTree := (.conflictDup 4 6 7 9)
theorem t89501_ok : checkTreeNode 11 72 10 [1,0,7,3,8,5,0,9,4,2] [] [] t89501 = true := by
  decide +kernel
def t89500 : CertTree := (.advance 2 4 t129063)
theorem t89500_ok : checkTreeNode 11 72 10 [1,0,7,3,8,5,9,0,4,2] [] [] t89500 = true := by
  dsimp only [t89500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129063_ok]
  decide +kernel
def t89499 : CertTree := (.conflictDup 1 3 3 6)
theorem t89499_ok : checkTreeNode 11 72 10 [1,9,7,3,8,5,0,0,4,2] [] [] t89499 = true := by
  decide +kernel
def t89498 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t89498_ok : checkTreeNode 11 72 10 [1,0,7,3,8,5,0,0,4,2] [9] [] t89498 = true := by
  decide +kernel
def t89497 : CertTree := (.advance 2 4 t129062)
theorem t89497_ok : checkTreeNode 11 72 10 [1,8,7,3,0,5,0,0,4,2] [] [] t89497 = true := by
  dsimp only [t89497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129062_ok]
  decide +kernel
def t89496 : CertTree := (.branch false t129058 [(2,t129059),(4,t129060),(6,t129061)])
theorem t89496_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,9,4,2] [] [] t89496 = true := by
  dsimp only [t89496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129058_ok,t129059_ok,t129060_ok,t129061_ok]
  decide +kernel
def t89495 : CertTree := (.branch false t129054 [(2,t129055),(4,t129056),(7,t129057)])
theorem t89495_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,9,0,4,2] [] [] t89495 = true := by
  dsimp only [t89495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129054_ok,t129055_ok,t129056_ok,t129057_ok]
  decide +kernel
def t89494 : CertTree := (.branch false t129050 [(2,t129051),(6,t129052),(7,t129053)])
theorem t89494_ok : checkTreeNode 11 72 10 [1,7,0,3,9,5,0,0,4,2] [] [] t89494 = true := by
  dsimp only [t89494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129050_ok,t129051_ok,t129052_ok,t129053_ok]
  decide +kernel
def t89493 : CertTree := (.branch false t129046 [(4,t129047),(6,t129048),(7,t129049)])
theorem t89493_ok : checkTreeNode 11 72 10 [1,7,9,3,0,5,0,0,4,2] [] [] t89493 = true := by
  dsimp only [t89493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129046_ok,t129047_ok,t129048_ok,t129049_ok]
  decide +kernel
def t89492 : CertTree := (.branch false t129041 [(2,t129042),(4,t129043),(6,t129044),(7,t129045)])
theorem t89492_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,0,4,2] [9] [] t89492 = true := by
  dsimp only [t89492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129041_ok,t129042_ok,t129043_ok,t129044_ok,t129045_ok]
  decide +kernel
def t89491 : CertTree := (.branch false t129036 [(2,t129037),(4,t129038),(6,t129039),(7,t129040)])
theorem t89491_ok : checkTreeNode 11 72 10 [1,8,0,3,0,5,0,0,4,2] [7] [] t89491 = true := by
  dsimp only [t89491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129036_ok,t129037_ok,t129038_ok,t129039_ok,t129040_ok]
  decide +kernel
def t53819 : CertTree := (.conflictDup 5 7 7 10)
theorem t53819_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,8,7,4,2] [] [] t53819 = true := by
  decide +kernel
def t53818 : CertTree := (.conflictDup 4 6 7 10)
theorem t53818_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,0,7,4,2] [] [] t53818 = true := by
  decide +kernel
def t53817 : CertTree := (.conflictDup 2 4 7 9)
theorem t53817_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,0,7,4,2] [] [] t53817 = true := by
  decide +kernel
def t53816 : CertTree := (.advance 0 2 t89528)
theorem t53816_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,0,7,4,2] [] [] t53816 = true := by
  dsimp only [t53816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89528_ok]
  decide +kernel
def t53815 : CertTree := (.dual 16 [(2,p 0x2a41cc3c62905922082),(1,p 0x1e39cc34629048a1082)] [])
theorem t53815_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,0,7,4,2] [8] [] t53815 = true := by
  decide +kernel
def t53814 : CertTree := (.conflictDup 5 7 7 9)
theorem t53814_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,7,8,4,2] [] [] t53814 = true := by
  decide +kernel
def t53813 : CertTree := (.branch false t89524 [(1,t89525),(2,t89526),(7,t89527)])
theorem t53813_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,7,0,4,2] [] [] t53813 = true := by
  dsimp only [t53813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89524_ok,t89525_ok,t89526_ok,t89527_ok]
  decide +kernel
def t53812 : CertTree := (.branch false t89520 [(1,t89521),(4,t89522),(7,t89523)])
theorem t53812_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,7,0,4,2] [] [] t53812 = true := by
  dsimp only [t53812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89520_ok,t89521_ok,t89522_ok,t89523_ok]
  decide +kernel
def t53811 : CertTree := (.advance 0 2 t89519)
theorem t53811_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,7,0,4,2] [] [] t53811 = true := by
  dsimp only [t53811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89519_ok]
  decide +kernel
def t53810 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t53810_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,7,0,4,2] [8] [] t53810 = true := by
  decide +kernel
def t53809 : CertTree := (.conflictDup 4 6 7 9)
theorem t53809_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,0,8,4,2] [] [] t53809 = true := by
  decide +kernel
def t53808 : CertTree := (.branch false t89515 [(1,t89516),(2,t89517),(7,t89518)])
theorem t53808_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,8,0,4,2] [] [] t53808 = true := by
  dsimp only [t53808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89515_ok,t89516_ok,t89517_ok,t89518_ok]
  decide +kernel
def t53807 : CertTree := (.branch false t89511 [(1,t89512),(6,t89513),(7,t89514)])
theorem t53807_ok : checkTreeNode 11 72 9 [1,0,8,3,7,5,0,0,4,2] [] [] t53807 = true := by
  dsimp only [t53807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89511_ok,t89512_ok,t89513_ok,t89514_ok]
  decide +kernel
def t53806 : CertTree := (.advance 0 2 t89510)
theorem t53806_ok : checkTreeNode 11 72 9 [1,8,0,3,7,5,0,0,4,2] [] [] t53806 = true := by
  dsimp only [t53806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89510_ok]
  decide +kernel
def t53805 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t53805_ok : checkTreeNode 11 72 9 [1,0,0,3,7,5,0,0,4,2] [8] [] t53805 = true := by
  decide +kernel
def t53804 : CertTree := (.branch false t89506 [(1,t89507),(4,t89508),(6,t89509)])
theorem t53804_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,0,8,4,2] [] [] t53804 = true := by
  dsimp only [t53804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89506_ok,t89507_ok,t89508_ok,t89509_ok]
  decide +kernel
def t53803 : CertTree := (.branch false t89502 [(1,t89503),(4,t89504),(7,t89505)])
theorem t53803_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,8,0,4,2] [] [] t53803 = true := by
  dsimp only [t53803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89502_ok,t89503_ok,t89504_ok,t89505_ok]
  decide +kernel
def t53802 : CertTree := (.branch false t89498 [(1,t89499),(6,t89500),(7,t89501)])
theorem t53802_ok : checkTreeNode 11 72 9 [1,0,7,3,8,5,0,0,4,2] [] [] t53802 = true := by
  dsimp only [t53802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89498_ok,t89499_ok,t89500_ok,t89501_ok]
  decide +kernel
def t53801 : CertTree := (.advance 0 2 t89497)
theorem t53801_ok : checkTreeNode 11 72 9 [1,8,7,3,0,5,0,0,4,2] [] [] t53801 = true := by
  dsimp only [t53801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89497_ok]
  decide +kernel
def t53800 : CertTree := (.dual 10000 [(385,p 0x55524e61e39481ca3162882),(1153,p 0x55320e61a314814a3122082),(385,p 0x39ce)] [])
theorem t53800_ok : checkTreeNode 11 72 9 [1,0,7,3,0,5,0,0,4,2] [8] [] t53800 = true := by
  decide +kernel
def t53799 : CertTree := (.branch false t89492 [(2,t89493),(4,t89494),(6,t89495),(7,t89496)])
theorem t53799_ok : checkTreeNode 11 72 9 [1,7,0,3,0,5,0,0,4,2] [] [] t53799 = true := by
  dsimp only [t53799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89492_ok,t89493_ok,t89494_ok,t89495_ok,t89496_ok]
  decide +kernel
def t53798 : CertTree := (.dual 16 [(2,p 0x2a41cc3c62905922082),(1,p 0x1e39cc34629048a1082)] [])
theorem t53798_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,0,8,4,2] [7] [] t53798 = true := by
  decide +kernel
def t53797 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t53797_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,8,0,4,2] [7] [] t53797 = true := by
  decide +kernel
def t53796 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t53796_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,0,0,4,2] [7] [] t53796 = true := by
  decide +kernel
def t53795 : CertTree := (.dual 10000 [(385,p 0x55524e61e39481ca3162882),(1153,p 0x55320e61a314814a3122082),(385,p 0x39ce)] [])
theorem t53795_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,0,0,4,2] [7] [] t53795 = true := by
  decide +kernel
def t53794 : CertTree := (.advance 0 2 t89491)
theorem t53794_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,0,0,4,2] [7] [] t53794 = true := by
  dsimp only [t53794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89491_ok]
  decide +kernel
def t53793 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53793_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,0,0,4,2] [8,7] [] t53793 = true := by
  decide +kernel
def t27642 : CertTree := (.branch false t53815 [(1,t53816),(2,t53817),(4,t53818),(6,t53819)])
theorem t27642_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,7,4,2] [] [] t27642 = true := by
  dsimp only [t27642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53815_ok,t53816_ok,t53817_ok,t53818_ok,t53819_ok]
  decide +kernel
def t27641 : CertTree := (.branch false t53810 [(1,t53811),(2,t53812),(4,t53813),(7,t53814)])
theorem t27641_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,7,0,4,2] [] [] t27641 = true := by
  dsimp only [t27641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53810_ok,t53811_ok,t53812_ok,t53813_ok,t53814_ok]
  decide +kernel
def t27640 : CertTree := (.branch false t53805 [(1,t53806),(2,t53807),(6,t53808),(7,t53809)])
theorem t27640_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,0,0,4,2] [] [] t27640 = true := by
  dsimp only [t27640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53805_ok,t53806_ok,t53807_ok,t53808_ok,t53809_ok]
  decide +kernel
def t27639 : CertTree := (.branch false t53800 [(1,t53801),(4,t53802),(6,t53803),(7,t53804)])
theorem t27639_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,0,0,4,2] [] [] t27639 = true := by
  dsimp only [t27639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53800_ok,t53801_ok,t53802_ok,t53803_ok,t53804_ok]
  decide +kernel
def t27638 : CertTree := (.advance 0 2 t53799)
theorem t27638_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,0,0,4,2] [] [] t27638 = true := by
  dsimp only [t27638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53799_ok]
  decide +kernel
def t27637 : CertTree := (.branch false t53793 [(1,t53794),(2,t53795),(4,t53796),(6,t53797),(7,t53798)])
theorem t27637_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,0,4,2] [7] [] t27637 = true := by
  dsimp only [t27637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53793_ok,t53794_ok,t53795_ok,t53796_ok,t53797_ok,t53798_ok]
  decide +kernel
def t11419 : CertTree := (.branch false t27637 [(1,t27638),(2,t27639),(4,t27640),(6,t27641),(7,t27642)])
theorem t11419_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,0,4,2] [] [] t11419 = true := by
  dsimp only [t11419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27637_ok,t27638_ok,t27639_ok,t27640_ok,t27641_ok,t27642_ok]
  decide +kernel
def t3621 : CertTree := (.advance 8 10 t11419)
theorem t3621_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,0,0,4,2] [] [] t3621 = true := by
  dsimp only [t3621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11419_ok]
  decide +kernel
end Pure11L72
