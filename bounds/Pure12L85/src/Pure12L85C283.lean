import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205020 : CertTree := (.conflictDup 4 6 7 11)
theorem t205020_ok : checkTreeNode 12 85 15 [1,5,0,3,10,14,8,4,11,7,2] [] [] t205020 = true := by
  decide +kernel
def t205019 : CertTree := (.conflictDup 0 3 8 11)
theorem t205019_ok : checkTreeNode 12 85 15 [1,5,14,3,10,0,8,4,11,7,2] [] [] t205019 = true := by
  decide +kernel
def t205018 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205018_ok : checkTreeNode 12 85 15 [1,5,0,3,10,0,8,4,11,7,2] [14] [] t205018 = true := by
  decide +kernel
def t205017 : CertTree := (.conflictDup 5 8 8 11)
theorem t205017_ok : checkTreeNode 12 85 15 [1,5,0,3,10,11,8,4,14,7,2] [] [] t205017 = true := by
  decide +kernel
def t205016 : CertTree := (.conflictDup 0 4 5 8)
theorem t205016_ok : checkTreeNode 12 85 15 [1,5,14,3,10,11,8,4,0,7,2] [] [] t205016 = true := by
  decide +kernel
def t205015 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205015_ok : checkTreeNode 12 85 15 [1,5,0,3,10,11,8,4,0,7,2] [14] [] t205015 = true := by
  decide +kernel
def t205014 : CertTree := (.conflictDup 5 7 8 11)
theorem t205014_ok : checkTreeNode 12 85 15 [1,5,0,3,8,7,14,4,9,10,2] [] [] t205014 = true := by
  decide +kernel
def t205013 : CertTree := (.conflictDup 1 3 8 10)
theorem t205013_ok : checkTreeNode 12 85 15 [1,5,14,3,8,7,0,4,9,10,2] [] [] t205013 = true := by
  decide +kernel
def t205012 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205012_ok : checkTreeNode 12 85 15 [1,5,0,3,8,7,0,4,9,10,2] [14] [] t205012 = true := by
  decide +kernel
def t194088 : CertTree := (.conflictDup 5 8 8 11)
theorem t194088_ok : checkTreeNode 12 85 14 [1,5,0,3,11,10,8,4,13,7,2] [] [] t194088 = true := by
  decide +kernel
def t194087 : CertTree := (.conflictDup 0 4 5 8)
theorem t194087_ok : checkTreeNode 12 85 14 [1,5,13,3,11,10,8,4,0,7,2] [] [] t194087 = true := by
  decide +kernel
def t194086 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194086_ok : checkTreeNode 12 85 14 [1,5,0,3,11,10,8,4,0,7,2] [13] [] t194086 = true := by
  decide +kernel
def t194085 : CertTree := (.conflictDup 5 8 8 11)
theorem t194085_ok : checkTreeNode 12 85 14 [1,5,11,3,0,10,8,4,13,7,2] [] [] t194085 = true := by
  decide +kernel
def t194084 : CertTree := (.conflictDup 1 3 3 5)
theorem t194084_ok : checkTreeNode 12 85 14 [1,5,11,3,13,10,8,4,0,7,2] [] [] t194084 = true := by
  decide +kernel
def t194083 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t194083_ok : checkTreeNode 12 85 14 [1,5,11,3,0,10,8,4,0,7,2] [13] [] t194083 = true := by
  decide +kernel
def t194082 : CertTree := (.branch false t205018 [(2,t205019),(5,t205020)])
theorem t194082_ok : checkTreeNode 12 85 14 [1,5,0,3,10,0,8,4,11,7,2] [] [] t194082 = true := by
  dsimp only [t194082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205018_ok,t205019_ok,t205020_ok]
  decide +kernel
def t194081 : CertTree := (.branch false t205015 [(2,t205016),(8,t205017)])
theorem t194081_ok : checkTreeNode 12 85 14 [1,5,0,3,10,11,8,4,0,7,2] [] [] t194081 = true := by
  dsimp only [t194081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205015_ok,t205016_ok,t205017_ok]
  decide +kernel
def t194080 : CertTree := (.conflictDup 4 6 7 10)
theorem t194080_ok : checkTreeNode 12 85 14 [1,5,0,3,8,13,12,4,10,7,2] [] [] t194080 = true := by
  decide +kernel
def t194079 : CertTree := (.conflictDup 0 3 8 11)
theorem t194079_ok : checkTreeNode 12 85 14 [1,5,13,3,8,0,12,4,10,7,2] [] [] t194079 = true := by
  decide +kernel
def t194078 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194078_ok : checkTreeNode 12 85 14 [1,5,0,3,8,0,12,4,10,7,2] [13] [] t194078 = true := by
  decide +kernel
def t194077 : CertTree := (.conflictDup 4 6 8 11)
theorem t194077_ok : checkTreeNode 12 85 14 [1,5,0,3,8,13,10,4,12,7,2] [] [] t194077 = true := by
  decide +kernel
def t194076 : CertTree := (.conflictDup 1 4 8 11)
theorem t194076_ok : checkTreeNode 12 85 14 [1,5,13,3,8,0,10,4,12,7,2] [] [] t194076 = true := by
  decide +kernel
def t194075 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194075_ok : checkTreeNode 12 85 14 [1,5,0,3,8,0,10,4,12,7,2] [13] [] t194075 = true := by
  decide +kernel
def t194074 : CertTree := (.conflictDup 5 7 8 11)
theorem t194074_ok : checkTreeNode 12 85 14 [1,5,0,3,8,12,10,4,13,7,2] [] [] t194074 = true := by
  decide +kernel
def t194073 : CertTree := (.conflictDup 0 4 5 7)
theorem t194073_ok : checkTreeNode 12 85 14 [1,5,13,3,8,12,10,4,0,7,2] [] [] t194073 = true := by
  decide +kernel
def t194072 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194072_ok : checkTreeNode 12 85 14 [1,5,0,3,8,12,10,4,0,7,2] [13] [] t194072 = true := by
  decide +kernel
def t194071 : CertTree := (.conflictDup 5 7 8 11)
theorem t194071_ok : checkTreeNode 12 85 14 [1,5,0,3,8,10,12,4,13,7,2] [] [] t194071 = true := by
  decide +kernel
def t194070 : CertTree := (.conflictDup 2 4 6 8)
theorem t194070_ok : checkTreeNode 12 85 14 [1,5,13,3,8,10,12,4,0,7,2] [] [] t194070 = true := by
  decide +kernel
def t194069 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t194069_ok : checkTreeNode 12 85 14 [1,5,0,3,8,10,12,4,0,7,2] [13] [] t194069 = true := by
  decide +kernel
def t194068 : CertTree := (.branch false t205012 [(2,t205013),(6,t205014)])
theorem t194068_ok : checkTreeNode 12 85 14 [1,5,0,3,8,7,0,4,9,10,2] [] [] t194068 = true := by
  dsimp only [t194068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205012_ok,t205013_ok,t205014_ok]
  decide +kernel
def t194067 : CertTree := (.conflictDup 6 8 8 10)
theorem t194067_ok : checkTreeNode 12 85 14 [1,5,0,3,7,0,13,4,8,9,2] [] [] t194067 = true := by
  decide +kernel
def t194066 : CertTree := (.conflictDup 3 6 7 11)
theorem t194066_ok : checkTreeNode 12 85 14 [1,5,0,3,7,13,0,4,8,9,2] [] [] t194066 = true := by
  decide +kernel
def t194065 : CertTree := (.conflictDup 0 3 8 11)
theorem t194065_ok : checkTreeNode 12 85 14 [1,5,13,3,7,0,0,4,8,9,2] [] [] t194065 = true := by
  decide +kernel
def t194064 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t194064_ok : checkTreeNode 12 85 14 [1,5,0,3,7,0,0,4,8,9,2] [13] [] t194064 = true := by
  decide +kernel
def t194063 : CertTree := (.conflictDup 5 7 8 10)
theorem t194063_ok : checkTreeNode 12 85 14 [1,5,0,3,7,8,13,4,12,9,2] [] [] t194063 = true := by
  decide +kernel
def t194062 : CertTree := (.conflictDup 2 5 8 11)
theorem t194062_ok : checkTreeNode 12 85 14 [1,5,13,3,7,8,0,4,12,9,2] [] [] t194062 = true := by
  decide +kernel
def t194061 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194061_ok : checkTreeNode 12 85 14 [1,5,0,3,7,8,0,4,12,9,2] [13] [] t194061 = true := by
  decide +kernel
def t172368 : CertTree := (.branch false t194086 [(2,t194087),(8,t194088)])
theorem t172368_ok : checkTreeNode 12 85 13 [1,5,0,3,11,10,8,4,0,7,2] [] [] t172368 = true := by
  dsimp only [t172368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194086_ok,t194087_ok,t194088_ok]
  decide +kernel
def t172367 : CertTree := (.branch false t194083 [(4,t194084),(8,t194085)])
theorem t172367_ok : checkTreeNode 12 85 13 [1,5,11,3,0,10,8,4,0,7,2] [] [] t172367 = true := by
  dsimp only [t172367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194083_ok,t194084_ok,t194085_ok]
  decide +kernel
def t172366 : CertTree := (.advance 3 5 t194082)
theorem t172366_ok : checkTreeNode 12 85 13 [1,5,0,3,10,0,8,4,11,7,2] [] [] t172366 = true := by
  dsimp only [t172366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194082_ok]
  decide +kernel
def t172365 : CertTree := (.advance 3 5 t194081)
theorem t172365_ok : checkTreeNode 12 85 13 [1,5,0,3,10,11,8,4,0,7,2] [] [] t172365 = true := by
  dsimp only [t172365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194081_ok]
  decide +kernel
def t172364 : CertTree := (.conflictDup 3 6 8 11)
theorem t172364_ok : checkTreeNode 12 85 13 [1,5,0,3,10,8,11,4,12,7,2] [] [] t172364 = true := by
  decide +kernel
def t172363 : CertTree := (.conflictDup 2 4 6 8)
theorem t172363_ok : checkTreeNode 12 85 13 [1,5,12,3,10,8,11,4,0,7,2] [] [] t172363 = true := by
  decide +kernel
def t172362 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t172362_ok : checkTreeNode 12 85 13 [1,5,0,3,10,8,11,4,0,7,2] [12] [] t172362 = true := by
  decide +kernel
def t172361 : CertTree := (.branch false t194078 [(2,t194079),(5,t194080)])
theorem t172361_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,12,4,10,7,2] [] [] t172361 = true := by
  dsimp only [t172361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194078_ok,t194079_ok,t194080_ok]
  decide +kernel
def t172360 : CertTree := (.conflictDup 3 6 7 11)
theorem t172360_ok : checkTreeNode 12 85 13 [1,5,0,3,8,12,0,4,10,7,2] [] [] t172360 = true := by
  decide +kernel
def t172359 : CertTree := (.conflictDup 1 3 8 10)
theorem t172359_ok : checkTreeNode 12 85 13 [1,5,12,3,8,0,0,4,10,7,2] [] [] t172359 = true := by
  decide +kernel
def t172358 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172358_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,0,4,10,7,2] [12] [] t172358 = true := by
  decide +kernel
def t172357 : CertTree := (.branch false t194075 [(2,t194076),(5,t194077)])
theorem t172357_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,10,4,12,7,2] [] [] t172357 = true := by
  dsimp only [t172357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194075_ok,t194076_ok,t194077_ok]
  decide +kernel
def t172356 : CertTree := (.branch false t194072 [(2,t194073),(8,t194074)])
theorem t172356_ok : checkTreeNode 12 85 13 [1,5,0,3,8,12,10,4,0,7,2] [] [] t172356 = true := by
  dsimp only [t172356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194072_ok,t194073_ok,t194074_ok]
  decide +kernel
def t172355 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t172355_ok : checkTreeNode 12 85 13 [1,5,12,3,8,0,10,4,0,7,2] [] [] t172355 = true := by
  decide +kernel
def t172354 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t172354_ok : checkTreeNode 12 85 13 [1,5,0,3,8,0,10,4,0,7,2] [12] [] t172354 = true := by
  decide +kernel
def t172353 : CertTree := (.conflictDup 3 6 8 11)
theorem t172353_ok : checkTreeNode 12 85 13 [1,5,0,3,8,10,0,4,12,7,2] [] [] t172353 = true := by
  decide +kernel
def t172352 : CertTree := (.branch false t194069 [(2,t194070),(8,t194071)])
theorem t172352_ok : checkTreeNode 12 85 13 [1,5,0,3,8,10,12,4,0,7,2] [] [] t172352 = true := by
  dsimp only [t172352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194069_ok,t194070_ok,t194071_ok]
  decide +kernel
def t172351 : CertTree := (.conflictDup 0 3 4 6)
theorem t172351_ok : checkTreeNode 12 85 13 [1,5,12,3,8,10,0,4,0,7,2] [] [] t172351 = true := by
  decide +kernel
def t172350 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172350_ok : checkTreeNode 12 85 13 [1,5,0,3,8,10,0,4,0,7,2] [12] [] t172350 = true := by
  decide +kernel
def t172349 : CertTree := (.conflictDup 5 8 8 10)
theorem t172349_ok : checkTreeNode 12 85 13 [1,5,0,3,0,9,7,4,12,8,2] [] [] t172349 = true := by
  decide +kernel
def t172348 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172348_ok : checkTreeNode 12 85 13 [1,5,0,3,12,9,7,4,0,8,2] [] [] t172348 = true := by
  decide +kernel
def t172347 : CertTree := (.conflictDup 1 4 5 8)
theorem t172347_ok : checkTreeNode 12 85 13 [1,5,12,3,0,9,7,4,0,8,2] [] [] t172347 = true := by
  decide +kernel
def t172346 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172346_ok : checkTreeNode 12 85 13 [1,5,0,3,0,9,7,4,0,8,2] [12] [] t172346 = true := by
  decide +kernel
def t172345 : CertTree := (.advance 7 9 t194068)
theorem t172345_ok : checkTreeNode 12 85 13 [1,5,0,3,8,7,0,4,9,10,2] [] [] t172345 = true := by
  dsimp only [t172345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194068_ok]
  decide +kernel
def t172344 : CertTree := (.branch false t194064 [(2,t194065),(5,t194066),(6,t194067)])
theorem t172344_ok : checkTreeNode 12 85 13 [1,5,0,3,7,0,0,4,8,9,2] [] [] t172344 = true := by
  dsimp only [t172344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194064_ok,t194065_ok,t194066_ok,t194067_ok]
  decide +kernel
def t172343 : CertTree := (.branch false t194061 [(2,t194062),(6,t194063)])
theorem t172343_ok : checkTreeNode 12 85 13 [1,5,0,3,7,8,0,4,12,9,2] [] [] t172343 = true := by
  dsimp only [t172343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194061_ok,t194062_ok,t194063_ok]
  decide +kernel
def t172342 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172342_ok : checkTreeNode 12 85 13 [1,5,0,3,7,8,12,4,0,9,2] [] [] t172342 = true := by
  decide +kernel
def t172341 : CertTree := (.conflictDup 2 4 4 6)
theorem t172341_ok : checkTreeNode 12 85 13 [1,5,12,3,7,8,0,4,0,9,2] [] [] t172341 = true := by
  decide +kernel
def t172340 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t172340_ok : checkTreeNode 12 85 13 [1,5,0,3,7,8,0,4,0,9,2] [12] [] t172340 = true := by
  decide +kernel
def t137821 : CertTree := (.conflictDup 6 8 8 10)
theorem t137821_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,11,4,8,7,2] [] [] t137821 = true := by
  decide +kernel
def t137820 : CertTree := (.conflictDup 4 6 7 11)
theorem t137820_ok : checkTreeNode 12 85 12 [1,5,0,3,11,10,0,4,8,7,2] [] [] t137820 = true := by
  decide +kernel
def t137819 : CertTree := (.conflictDup 0 3 8 11)
theorem t137819_ok : checkTreeNode 12 85 12 [1,5,11,3,0,10,0,4,8,7,2] [] [] t137819 = true := by
  decide +kernel
def t137818 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137818_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,0,4,8,7,2] [11] [] t137818 = true := by
  decide +kernel
def t137817 : CertTree := (.conflictDup 6 8 8 10)
theorem t137817_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,11,4,8,7,2] [] [] t137817 = true := by
  decide +kernel
def t137816 : CertTree := (.conflictDup 4 6 7 11)
theorem t137816_ok : checkTreeNode 12 85 12 [1,5,0,3,10,11,0,4,8,7,2] [] [] t137816 = true := by
  decide +kernel
def t137815 : CertTree := (.conflictDup 0 3 8 11)
theorem t137815_ok : checkTreeNode 12 85 12 [1,5,11,3,10,0,0,4,8,7,2] [] [] t137815 = true := by
  decide +kernel
def t137814 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t137814_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,0,4,8,7,2] [11] [] t137814 = true := by
  decide +kernel
def t137813 : CertTree := (.conflictDup 5 7 8 10)
theorem t137813_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,8,4,11,7,2] [] [] t137813 = true := by
  decide +kernel
def t137812 : CertTree := (.advance 6 8 t172368)
theorem t137812_ok : checkTreeNode 12 85 12 [1,5,0,3,11,10,8,4,0,7,2] [] [] t137812 = true := by
  dsimp only [t137812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172368_ok]
  decide +kernel
def t137811 : CertTree := (.advance 6 8 t172367)
theorem t137811_ok : checkTreeNode 12 85 12 [1,5,11,3,0,10,8,4,0,7,2] [] [] t137811 = true := by
  dsimp only [t137811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172367_ok]
  decide +kernel
def t137810 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137810_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,8,4,0,7,2] [11] [] t137810 = true := by
  decide +kernel
def t137809 : CertTree := (.advance 6 8 t172366)
theorem t137809_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,8,4,11,7,2] [] [] t137809 = true := by
  dsimp only [t137809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172366_ok]
  decide +kernel
def t137808 : CertTree := (.advance 6 8 t172365)
theorem t137808_ok : checkTreeNode 12 85 12 [1,5,0,3,10,11,8,4,0,7,2] [] [] t137808 = true := by
  dsimp only [t137808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172365_ok]
  decide +kernel
def t137807 : CertTree := (.dual 7 [(1,p 0x5cb4a04a4e4473143988)] [])
theorem t137807_ok : checkTreeNode 12 85 12 [1,5,11,3,10,0,8,4,0,7,2] [] [] t137807 = true := by
  decide +kernel
def t137806 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137806_ok : checkTreeNode 12 85 12 [1,5,0,3,10,0,8,4,0,7,2] [11] [] t137806 = true := by
  decide +kernel
def t137805 : CertTree := (.conflictDup 5 7 8 11)
theorem t137805_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,11,4,10,7,2] [] [] t137805 = true := by
  decide +kernel
def t137804 : CertTree := (.conflictDup 4 6 8 11)
theorem t137804_ok : checkTreeNode 12 85 12 [1,5,0,3,11,8,0,4,10,7,2] [] [] t137804 = true := by
  decide +kernel
def t137803 : CertTree := (.conflictDup 1 4 8 11)
theorem t137803_ok : checkTreeNode 12 85 12 [1,5,11,3,0,8,0,4,10,7,2] [] [] t137803 = true := by
  decide +kernel
def t137802 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137802_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,0,4,10,7,2] [11] [] t137802 = true := by
  decide +kernel
def t137801 : CertTree := (.conflictDup 5 7 8 10)
theorem t137801_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,10,4,11,7,2] [] [] t137801 = true := by
  decide +kernel
def t137800 : CertTree := (.conflictDup 3 5 6 8)
theorem t137800_ok : checkTreeNode 12 85 12 [1,5,0,3,11,8,10,4,0,7,2] [] [] t137800 = true := by
  decide +kernel
def t137799 : CertTree := (.conflictDup 2 4 6 8)
theorem t137799_ok : checkTreeNode 12 85 12 [1,5,11,3,0,8,10,4,0,7,2] [] [] t137799 = true := by
  decide +kernel
def t137798 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137798_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,10,4,0,7,2] [11] [] t137798 = true := by
  decide +kernel
def t137797 : CertTree := (.conflictDup 4 6 8 10)
theorem t137797_ok : checkTreeNode 12 85 12 [1,5,0,3,10,8,0,4,11,7,2] [] [] t137797 = true := by
  decide +kernel
def t137796 : CertTree := (.branch false t172362 [(2,t172363),(8,t172364)])
theorem t137796_ok : checkTreeNode 12 85 12 [1,5,0,3,10,8,11,4,0,7,2] [] [] t137796 = true := by
  dsimp only [t137796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172362_ok,t172363_ok,t172364_ok]
  decide +kernel
def t137795 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t137795_ok : checkTreeNode 12 85 12 [1,5,11,3,10,8,0,4,0,7,2] [] [] t137795 = true := by
  decide +kernel
def t137794 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137794_ok : checkTreeNode 12 85 12 [1,5,0,3,10,8,0,4,0,7,2] [11] [] t137794 = true := by
  decide +kernel
def t137793 : CertTree := (.conflictDup 1 4 8 10)
theorem t137793_ok : checkTreeNode 12 85 12 [1,5,10,3,0,8,0,4,11,7,2] [] [] t137793 = true := by
  decide +kernel
def t137792 : CertTree := (.conflictDup 1 3 6 8)
theorem t137792_ok : checkTreeNode 12 85 12 [1,5,10,3,0,8,11,4,0,7,2] [] [] t137792 = true := by
  decide +kernel
def t137791 : CertTree := (.conflictDup 0 4 4 6)
theorem t137791_ok : checkTreeNode 12 85 12 [1,5,10,3,11,8,0,4,0,7,2] [] [] t137791 = true := by
  decide +kernel
def t137790 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t137790_ok : checkTreeNode 12 85 12 [1,5,10,3,0,8,0,4,0,7,2] [11] [] t137790 = true := by
  decide +kernel
def t137789 : CertTree := (.branch false t172358 [(2,t172359),(5,t172360),(6,t172361)])
theorem t137789_ok : checkTreeNode 12 85 12 [1,5,0,3,8,0,0,4,10,7,2] [] [] t137789 = true := by
  dsimp only [t137789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172358_ok,t172359_ok,t172360_ok,t172361_ok]
  decide +kernel
def t137788 : CertTree := (.branch false t172354 [(2,t172355),(5,t172356),(8,t172357)])
theorem t137788_ok : checkTreeNode 12 85 12 [1,5,0,3,8,0,10,4,0,7,2] [] [] t137788 = true := by
  dsimp only [t137788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172354_ok,t172355_ok,t172356_ok,t172357_ok]
  decide +kernel
def t137787 : CertTree := (.branch false t172350 [(2,t172351),(6,t172352),(8,t172353)])
theorem t137787_ok : checkTreeNode 12 85 12 [1,5,0,3,8,10,0,4,0,7,2] [] [] t137787 = true := by
  dsimp only [t137787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172350_ok,t172351_ok,t172352_ok,t172353_ok]
  decide +kernel
def t137786 : CertTree := (.branch false t172346 [(2,t172347),(4,t172348),(8,t172349)])
theorem t137786_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,7,4,0,8,2] [] [] t137786 = true := by
  dsimp only [t137786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172346_ok,t172347_ok,t172348_ok,t172349_ok]
  decide +kernel
def t137785 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137785_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,11,4,9,8,2] [] [] t137785 = true := by
  decide +kernel
def t137784 : CertTree := (.conflictDup 3 6 7 10)
theorem t137784_ok : checkTreeNode 12 85 12 [1,5,0,3,11,7,0,4,9,8,2] [] [] t137784 = true := by
  decide +kernel
def t137783 : CertTree := (.conflictDup 1 4 8 11)
theorem t137783_ok : checkTreeNode 12 85 12 [1,5,11,3,0,7,0,4,9,8,2] [] [] t137783 = true := by
  decide +kernel
def t137782 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137782_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,0,4,9,8,2] [11] [] t137782 = true := by
  decide +kernel
def t137781 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137781_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,9,4,11,8,2] [] [] t137781 = true := by
  decide +kernel
def t137780 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t137780_ok : checkTreeNode 12 85 12 [1,5,0,3,11,7,9,4,0,8,2] [] [] t137780 = true := by
  decide +kernel
def t137779 : CertTree := (.conflictDup 0 4 5 8)
theorem t137779_ok : checkTreeNode 12 85 12 [1,5,11,3,0,7,9,4,0,8,2] [] [] t137779 = true := by
  decide +kernel
def t137778 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137778_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,9,4,0,8,2] [11] [] t137778 = true := by
  decide +kernel
def t137777 : CertTree := (.conflictDup 3 6 8 10)
theorem t137777_ok : checkTreeNode 12 85 12 [1,5,0,3,9,7,0,4,11,8,2] [] [] t137777 = true := by
  decide +kernel
def t137776 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t137776_ok : checkTreeNode 12 85 12 [1,5,0,3,9,7,11,4,0,8,2] [] [] t137776 = true := by
  decide +kernel
def t137775 : CertTree := (.conflictDup 1 3 4 6)
theorem t137775_ok : checkTreeNode 12 85 12 [1,5,11,3,9,7,0,4,0,8,2] [] [] t137775 = true := by
  decide +kernel
def t137774 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137774_ok : checkTreeNode 12 85 12 [1,5,0,3,9,7,0,4,0,8,2] [11] [] t137774 = true := by
  decide +kernel
def t137773 : CertTree := (.advance 9 11 t172345)
theorem t137773_ok : checkTreeNode 12 85 12 [1,5,0,3,8,7,0,4,9,10,2] [] [] t137773 = true := by
  dsimp only [t137773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172345_ok]
  decide +kernel
def t137772 : CertTree := (.advance 7 9 t172344)
theorem t137772_ok : checkTreeNode 12 85 12 [1,5,0,3,7,0,0,4,8,9,2] [] [] t137772 = true := by
  dsimp only [t137772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172344_ok]
  decide +kernel
def t137771 : CertTree := (.conflictDup 3 6 8 10)
theorem t137771_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,0,4,8,11,2] [] [] t137771 = true := by
  decide +kernel
def t137770 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t137770_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,11,4,8,0,2] [] [] t137770 = true := by
  decide +kernel
def t137769 : CertTree := (.conflictDup 1 3 4 6)
theorem t137769_ok : checkTreeNode 12 85 12 [1,5,11,3,7,9,0,4,8,0,2] [] [] t137769 = true := by
  decide +kernel
def t137768 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137768_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,0,4,8,0,2] [11] [] t137768 = true := by
  decide +kernel
def t137767 : CertTree := (.branch false t172340 [(2,t172341),(6,t172342),(8,t172343)])
theorem t137767_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,0,4,0,9,2] [] [] t137767 = true := by
  dsimp only [t137767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172340_ok,t172341_ok,t172342_ok,t172343_ok]
  decide +kernel
def t99259 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t99259_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,10,4,8,7,2] [] [] t99259 = true := by
  decide +kernel
def t99258 : CertTree := (.branch false t137818 [(2,t137819),(4,t137820),(6,t137821)])
theorem t99258_ok : checkTreeNode 12 85 11 [1,5,0,3,0,10,0,4,8,7,2] [] [] t99258 = true := by
  dsimp only [t99258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137818_ok,t137819_ok,t137820_ok,t137821_ok]
  decide +kernel
def t99257 : CertTree := (.branch false t137814 [(2,t137815),(5,t137816),(6,t137817)])
theorem t99257_ok : checkTreeNode 12 85 11 [1,5,0,3,10,0,0,4,8,7,2] [] [] t99257 = true := by
  dsimp only [t99257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137814_ok,t137815_ok,t137816_ok,t137817_ok]
  decide +kernel
def t99256 : CertTree := (.conflictDup 1 3 8 10)
theorem t99256_ok : checkTreeNode 12 85 11 [1,5,10,3,0,0,0,4,8,7,2] [] [] t99256 = true := by
  decide +kernel
def t99255 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99255_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,0,4,8,7,2] [10] [] t99255 = true := by
  decide +kernel
def t99254 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t99254_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,8,4,10,7,2] [] [] t99254 = true := by
  decide +kernel
def t99253 : CertTree := (.branch false t137810 [(2,t137811),(4,t137812),(8,t137813)])
theorem t99253_ok : checkTreeNode 12 85 11 [1,5,0,3,0,10,8,4,0,7,2] [] [] t99253 = true := by
  dsimp only [t99253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137810_ok,t137811_ok,t137812_ok,t137813_ok]
  decide +kernel
def t99252 : CertTree := (.branch false t137806 [(2,t137807),(5,t137808),(8,t137809)])
theorem t99252_ok : checkTreeNode 12 85 11 [1,5,0,3,10,0,8,4,0,7,2] [] [] t99252 = true := by
  dsimp only [t99252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137806_ok,t137807_ok,t137808_ok,t137809_ok]
  decide +kernel
def t99251 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t99251_ok : checkTreeNode 12 85 11 [1,5,10,3,0,0,8,4,0,7,2] [] [] t99251 = true := by
  decide +kernel
def t99250 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99250_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,8,4,0,7,2] [10] [] t99250 = true := by
  decide +kernel
def t99249 : CertTree := (.branch false t137802 [(2,t137803),(4,t137804),(6,t137805)])
theorem t99249_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,0,4,10,7,2] [] [] t99249 = true := by
  dsimp only [t99249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137802_ok,t137803_ok,t137804_ok,t137805_ok]
  decide +kernel
def t99248 : CertTree := (.branch false t137798 [(2,t137799),(4,t137800),(8,t137801)])
theorem t99248_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,10,4,0,7,2] [] [] t99248 = true := by
  dsimp only [t99248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137798_ok,t137799_ok,t137800_ok,t137801_ok]
  decide +kernel
def t99247 : CertTree := (.branch false t137794 [(2,t137795),(6,t137796),(8,t137797)])
theorem t99247_ok : checkTreeNode 12 85 11 [1,5,0,3,10,8,0,4,0,7,2] [] [] t99247 = true := by
  dsimp only [t99247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137794_ok,t137795_ok,t137796_ok,t137797_ok]
  decide +kernel
def t99246 : CertTree := (.branch false t137790 [(4,t137791),(6,t137792),(8,t137793)])
theorem t99246_ok : checkTreeNode 12 85 11 [1,5,10,3,0,8,0,4,0,7,2] [] [] t99246 = true := by
  dsimp only [t99246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137790_ok,t137791_ok,t137792_ok,t137793_ok]
  decide +kernel
def t99245 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99245_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,0,4,0,7,2] [10] [] t99245 = true := by
  decide +kernel
def t99244 : CertTree := (.advance 3 5 t137789)
theorem t99244_ok : checkTreeNode 12 85 11 [1,5,0,3,8,0,0,4,10,7,2] [] [] t99244 = true := by
  dsimp only [t99244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137789_ok]
  decide +kernel
def t99243 : CertTree := (.advance 3 5 t137788)
theorem t99243_ok : checkTreeNode 12 85 11 [1,5,0,3,8,0,10,4,0,7,2] [] [] t99243 = true := by
  dsimp only [t99243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137788_ok]
  decide +kernel
def t99242 : CertTree := (.advance 3 5 t137787)
theorem t99242_ok : checkTreeNode 12 85 11 [1,5,0,3,8,10,0,4,0,7,2] [] [] t99242 = true := by
  dsimp only [t99242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137787_ok]
  decide +kernel
def t99241 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t99241_ok : checkTreeNode 12 85 11 [1,5,10,3,8,0,0,4,0,7,2] [] [] t99241 = true := by
  decide +kernel
def t99240 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99240_ok : checkTreeNode 12 85 11 [1,5,0,3,8,0,0,4,0,7,2] [10] [] t99240 = true := by
  decide +kernel
def t99239 : CertTree := (.conflictDup 3 5 9 11)
theorem t99239_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,0,4,7,10,2] [] [] t99239 = true := by
  decide +kernel
def t99238 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99238_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,10,4,7,0,2] [] [] t99238 = true := by
  decide +kernel
def t99237 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99237_ok : checkTreeNode 12 85 11 [1,5,10,3,9,8,0,4,7,0,2] [] [] t99237 = true := by
  decide +kernel
def t99236 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99236_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,0,4,7,0,2] [10] [] t99236 = true := by
  decide +kernel
def t99235 : CertTree := (.advance 6 8 t137786)
theorem t99235_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,7,4,0,8,2] [] [] t99235 = true := by
  dsimp only [t99235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137786_ok]
  decide +kernel
def t99234 : CertTree := (.branch false t137782 [(2,t137783),(4,t137784),(6,t137785)])
theorem t99234_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,0,4,9,8,2] [] [] t99234 = true := by
  dsimp only [t99234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137782_ok,t137783_ok,t137784_ok,t137785_ok]
  decide +kernel
def t99233 : CertTree := (.branch false t137778 [(2,t137779),(4,t137780),(8,t137781)])
theorem t99233_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,9,4,0,8,2] [] [] t99233 = true := by
  dsimp only [t99233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137778_ok,t137779_ok,t137780_ok,t137781_ok]
  decide +kernel
def t99232 : CertTree := (.branch false t137774 [(2,t137775),(6,t137776),(8,t137777)])
theorem t99232_ok : checkTreeNode 12 85 11 [1,5,0,3,9,7,0,4,0,8,2] [] [] t99232 = true := by
  dsimp only [t99232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137774_ok,t137775_ok,t137776_ok,t137777_ok]
  decide +kernel
def t99231 : CertTree := (.conflictDup 5 7 8 10)
theorem t99231_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,10,4,8,9,2] [] [] t99231 = true := by
  decide +kernel
def t99230 : CertTree := (.conflictDup 4 6 8 10)
theorem t99230_ok : checkTreeNode 12 85 11 [1,5,0,3,10,7,0,4,8,9,2] [] [] t99230 = true := by
  decide +kernel
def t99229 : CertTree := (.conflictDup 0 4 8 11)
theorem t99229_ok : checkTreeNode 12 85 11 [1,5,10,3,0,7,0,4,8,9,2] [] [] t99229 = true := by
  decide +kernel
def t99228 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99228_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,0,4,8,9,2] [10] [] t99228 = true := by
  decide +kernel
def t99227 : CertTree := (.conflictDup 5 8 8 10)
theorem t99227_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,8,4,10,9,2] [] [] t99227 = true := by
  decide +kernel
def t99226 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t99226_ok : checkTreeNode 12 85 11 [1,5,0,3,10,7,8,4,0,9,2] [] [] t99226 = true := by
  decide +kernel
def t99225 : CertTree := (.conflictDup 0 4 5 8)
theorem t99225_ok : checkTreeNode 12 85 11 [1,5,10,3,0,7,8,4,0,9,2] [] [] t99225 = true := by
  decide +kernel
def t99224 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t99224_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,8,4,0,9,2] [10] [] t99224 = true := by
  decide +kernel
def t99223 : CertTree := (.advance 3 5 t137773)
theorem t99223_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,0,4,9,10,2] [] [] t99223 = true := by
  dsimp only [t99223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137773_ok]
  decide +kernel
def t99222 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t99222_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,10,4,9,0,2] [] [] t99222 = true := by
  decide +kernel
def t99221 : CertTree := (.conflictDup 2 4 7 9)
theorem t99221_ok : checkTreeNode 12 85 11 [1,5,10,3,8,7,0,4,9,0,2] [] [] t99221 = true := by
  decide +kernel
def t99220 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99220_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,0,4,9,0,2] [10] [] t99220 = true := by
  decide +kernel
def t99219 : CertTree := (.advance 9 11 t137772)
theorem t99219_ok : checkTreeNode 12 85 11 [1,5,0,3,7,0,0,4,8,9,2] [] [] t99219 = true := by
  dsimp only [t99219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137772_ok]
  decide +kernel
def t99218 : CertTree := (.branch false t137768 [(2,t137769),(6,t137770),(9,t137771)])
theorem t99218_ok : checkTreeNode 12 85 11 [1,5,0,3,7,9,0,4,8,0,2] [] [] t99218 = true := by
  dsimp only [t99218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137768_ok,t137769_ok,t137770_ok,t137771_ok]
  decide +kernel
def t99217 : CertTree := (.advance 9 11 t137767)
theorem t99217_ok : checkTreeNode 12 85 11 [1,5,0,3,7,8,0,4,0,9,2] [] [] t99217 = true := by
  dsimp only [t99217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137767_ok]
  decide +kernel
def t61328 : CertTree := (.branch false t99255 [(2,t99256),(4,t99257),(5,t99258),(6,t99259)])
theorem t61328_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,0,4,8,7,2] [] [] t61328 = true := by
  dsimp only [t61328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99255_ok,t99256_ok,t99257_ok,t99258_ok,t99259_ok]
  decide +kernel
def t61327 : CertTree := (.branch false t99250 [(2,t99251),(4,t99252),(5,t99253),(8,t99254)])
theorem t61327_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,8,4,0,7,2] [] [] t61327 = true := by
  dsimp only [t61327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99250_ok,t99251_ok,t99252_ok,t99253_ok,t99254_ok]
  decide +kernel
def t61326 : CertTree := (.branch false t99245 [(2,t99246),(4,t99247),(6,t99248),(8,t99249)])
theorem t61326_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,4,0,7,2] [] [] t61326 = true := by
  dsimp only [t61326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99245_ok,t99246_ok,t99247_ok,t99248_ok,t99249_ok]
  decide +kernel
def t61325 : CertTree := (.branch false t99240 [(2,t99241),(5,t99242),(6,t99243),(8,t99244)])
theorem t61325_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,0,4,0,7,2] [] [] t61325 = true := by
  dsimp only [t61325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99240_ok,t99241_ok,t99242_ok,t99243_ok,t99244_ok]
  decide +kernel
def t61324 : CertTree := (.conflictDup 7 9 9 11)
theorem t61324_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,4,7,9,2] [] [] t61324 = true := by
  decide +kernel
def t61323 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61323_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,9,4,7,0,2] [] [] t61323 = true := by
  decide +kernel
def t61322 : CertTree := (.branch false t99236 [(2,t99237),(6,t99238),(9,t99239)])
theorem t61322_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,0,4,7,0,2] [] [] t61322 = true := by
  dsimp only [t61322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99236_ok,t99237_ok,t99238_ok,t99239_ok]
  decide +kernel
def t61321 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61321_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,0,4,7,0,2] [] [] t61321 = true := by
  decide +kernel
def t61320 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61320_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,4,7,0,2] [9] [] t61320 = true := by
  decide +kernel
def t61319 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t61319_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,7,4,9,8,2] [] [] t61319 = true := by
  decide +kernel
def t61318 : CertTree := (.advance 9 11 t99235)
theorem t61318_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,7,4,0,8,2] [] [] t61318 = true := by
  dsimp only [t61318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99235_ok]
  decide +kernel
def t61317 : CertTree := (.dual 10002 [(426,p 0x5cb4a05a4e4c8314418834518828c2),(425,p 0x5cb4a05a4e44831441882c518828c2),(213,p 0x5cb4a05a4e44731439882c518828c2)] [])
theorem t61317_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,7,4,0,8,2] [] [] t61317 = true := by
  decide +kernel
def t61316 : CertTree := (.dual 5 [(1,p 0xb92940949c7962948),(3,p 0x1a294a)] [])
theorem t61316_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,7,4,0,8,2] [] [] t61316 = true := by
  decide +kernel
def t61315 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t61315_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,7,4,0,8,2] [9] [] t61315 = true := by
  decide +kernel
def t61314 : CertTree := (.conflictDup 6 8 9 11)
theorem t61314_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,4,0,9,2] [] [] t61314 = true := by
  decide +kernel
def t61313 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61313_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,4,9,0,2] [] [] t61313 = true := by
  decide +kernel
def t61312 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t61312_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,7,4,0,0,2] [] [] t61312 = true := by
  decide +kernel
def t61311 : CertTree := (.conflictDup 0 3 5 7)
theorem t61311_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,7,4,0,0,2] [] [] t61311 = true := by
  decide +kernel
def t61310 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61310_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,4,0,0,2] [9] [] t61310 = true := by
  decide +kernel
def t61309 : CertTree := (.advance 9 11 t99234)
theorem t61309_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,4,9,8,2] [] [] t61309 = true := by
  dsimp only [t61309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99234_ok]
  decide +kernel
def t61308 : CertTree := (.advance 9 11 t99233)
theorem t61308_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,9,4,0,8,2] [] [] t61308 = true := by
  dsimp only [t61308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99233_ok]
  decide +kernel
def t61307 : CertTree := (.advance 9 11 t99232)
theorem t61307_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,0,4,0,8,2] [] [] t61307 = true := by
  dsimp only [t61307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99232_ok]
  decide +kernel
def t61306 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t61306_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,0,4,0,8,2] [] [] t61306 = true := by
  decide +kernel
def t61305 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61305_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,4,0,8,2] [9] [] t61305 = true := by
  decide +kernel
def t61304 : CertTree := (.branch false t99228 [(2,t99229),(4,t99230),(6,t99231)])
theorem t61304_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,4,8,9,2] [] [] t61304 = true := by
  dsimp only [t61304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99228_ok,t99229_ok,t99230_ok,t99231_ok]
  decide +kernel
def t61303 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61303_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,9,4,8,0,2] [] [] t61303 = true := by
  decide +kernel
def t61302 : CertTree := (.conflictDup 3 5 7 9)
theorem t61302_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,0,4,8,0,2] [] [] t61302 = true := by
  decide +kernel
def t61301 : CertTree := (.conflictDup 2 4 7 9)
theorem t61301_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,0,4,8,0,2] [] [] t61301 = true := by
  decide +kernel
def t61300 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61300_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,4,8,0,2] [9] [] t61300 = true := by
  decide +kernel
def t61299 : CertTree := (.branch false t99224 [(2,t99225),(4,t99226),(8,t99227)])
theorem t61299_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,4,0,9,2] [] [] t61299 = true := by
  dsimp only [t61299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99224_ok,t99225_ok,t99226_ok,t99227_ok]
  decide +kernel
def t61298 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61298_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,4,9,0,2] [] [] t61298 = true := by
  decide +kernel
def t61297 : CertTree := (.conflictDup 3 5 6 8)
theorem t61297_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,8,4,0,0,2] [] [] t61297 = true := by
  decide +kernel
def t61296 : CertTree := (.conflictDup 2 4 6 8)
theorem t61296_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,8,4,0,0,2] [] [] t61296 = true := by
  decide +kernel
def t61295 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61295_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,4,0,0,2] [9] [] t61295 = true := by
  decide +kernel
def t61294 : CertTree := (.conflictDup 3 5 9 11)
theorem t61294_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,0,4,0,9,2] [] [] t61294 = true := by
  decide +kernel
def t61293 : CertTree := (.branch false t99220 [(2,t99221),(6,t99222),(9,t99223)])
theorem t61293_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,0,4,9,0,2] [] [] t61293 = true := by
  dsimp only [t61293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99220_ok,t99221_ok,t99222_ok,t99223_ok]
  decide +kernel
def t61292 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t61292_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,9,4,0,0,2] [] [] t61292 = true := by
  decide +kernel
def t61291 : CertTree := (.conflictDup 0 3 4 6)
theorem t61291_ok : checkTreeNode 12 85 10 [1,5,9,3,8,7,0,4,0,0,2] [] [] t61291 = true := by
  decide +kernel
def t61290 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t61290_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,0,4,0,0,2] [9] [] t61290 = true := by
  decide +kernel
def t61289 : CertTree := (.advance 3 5 t99219)
theorem t61289_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,0,4,8,9,2] [] [] t61289 = true := by
  dsimp only [t61289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99219_ok]
  decide +kernel
def t61288 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61288_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,9,4,8,0,2] [] [] t61288 = true := by
  decide +kernel
def t61287 : CertTree := (.advance 3 5 t99218)
theorem t61287_ok : checkTreeNode 12 85 10 [1,5,0,3,7,9,0,4,8,0,2] [] [] t61287 = true := by
  dsimp only [t61287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99218_ok]
  decide +kernel
def t61286 : CertTree := (.conflictDup 2 4 7 9)
theorem t61286_ok : checkTreeNode 12 85 10 [1,5,9,3,7,0,0,4,8,0,2] [] [] t61286 = true := by
  decide +kernel
def t61285 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61285_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,0,4,8,0,2] [9] [] t61285 = true := by
  decide +kernel
def t61284 : CertTree := (.advance 3 5 t99217)
theorem t61284_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,0,4,0,9,2] [] [] t61284 = true := by
  dsimp only [t61284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99217_ok]
  decide +kernel
def t61283 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b92730939441c834618830c2),(416,p 0xb96a48b520a92730839441c834618830c2),(3750,p 0x5294)] [])
theorem t61283_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,0,4,9,0,2] [] [] t61283 = true := by
  decide +kernel
def t61282 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t61282_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,9,4,0,0,2] [] [] t61282 = true := by
  decide +kernel
def t61281 : CertTree := (.conflictDup 0 3 4 6)
theorem t61281_ok : checkTreeNode 12 85 10 [1,5,9,3,7,8,0,4,0,0,2] [] [] t61281 = true := by
  decide +kernel
def t61280 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t61280_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,0,4,0,0,2] [9] [] t61280 = true := by
  decide +kernel
def t32561 : CertTree := (.advance 9 11 t61328)
theorem t32561_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,4,8,7,2] [] [] t32561 = true := by
  dsimp only [t32561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61328_ok]
  decide +kernel
def t32560 : CertTree := (.advance 9 11 t61327)
theorem t32560_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,8,4,0,7,2] [] [] t32560 = true := by
  dsimp only [t32560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61327_ok]
  decide +kernel
def t32559 : CertTree := (.advance 9 11 t61326)
theorem t32559_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,0,4,0,7,2] [] [] t32559 = true := by
  dsimp only [t32559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61326_ok]
  decide +kernel
def t32558 : CertTree := (.advance 9 11 t61325)
theorem t32558_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,0,4,0,7,2] [] [] t32558 = true := by
  dsimp only [t32558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61325_ok]
  decide +kernel
def t32557 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t32557_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,0,4,0,7,2] [] [] t32557 = true := by
  decide +kernel
def t32556 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t32556_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,4,0,7,2] [8] [] t32556 = true := by
  decide +kernel
def t32555 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t32555_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,4,7,8,2] [] [] t32555 = true := by
  decide +kernel
def t32554 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32554_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,8,4,7,0,2] [] [] t32554 = true := by
  decide +kernel
def t32553 : CertTree := (.branch false t61320 [(2,t61321),(4,t61322),(6,t61323),(9,t61324)])
theorem t32553_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,0,4,7,0,2] [] [] t32553 = true := by
  dsimp only [t32553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61320_ok,t61321_ok,t61322_ok,t61323_ok,t61324_ok]
  decide +kernel
def t32552 : CertTree := (.conflictDup 3 5 7 9)
theorem t32552_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,0,4,7,0,2] [] [] t32552 = true := by
  decide +kernel
def t32551 : CertTree := (.conflictDup 2 4 7 9)
theorem t32551_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,0,4,7,0,2] [] [] t32551 = true := by
  decide +kernel
def t32550 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t32550_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,4,7,0,2] [8] [] t32550 = true := by
  decide +kernel
def t32549 : CertTree := (.branch false t61315 [(2,t61316),(4,t61317),(5,t61318),(8,t61319)])
theorem t32549_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,4,0,8,2] [] [] t32549 = true := by
  dsimp only [t32549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61315_ok,t61316_ok,t61317_ok,t61318_ok,t61319_ok]
  decide +kernel
def t32548 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32548_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,4,8,0,2] [] [] t32548 = true := by
  decide +kernel
def t32547 : CertTree := (.branch false t61310 [(2,t61311),(4,t61312),(8,t61313),(9,t61314)])
theorem t32547_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,7,4,0,0,2] [] [] t32547 = true := by
  dsimp only [t32547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61310_ok,t61311_ok,t61312_ok,t61313_ok,t61314_ok]
  decide +kernel
def t32546 : CertTree := (.conflictDup 3 5 6 8)
theorem t32546_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,7,4,0,0,2] [] [] t32546 = true := by
  decide +kernel
def t32545 : CertTree := (.conflictDup 2 4 6 8)
theorem t32545_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,7,4,0,0,2] [] [] t32545 = true := by
  decide +kernel
def t32544 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t32544_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,4,0,0,2] [8] [] t32544 = true := by
  decide +kernel
def t32543 : CertTree := (.branch false t61305 [(2,t61306),(4,t61307),(6,t61308),(8,t61309)])
theorem t32543_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,4,0,8,2] [] [] t32543 = true := by
  dsimp only [t32543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61305_ok,t61306_ok,t61307_ok,t61308_ok,t61309_ok]
  decide +kernel
def t32542 : CertTree := (.branch false t61300 [(2,t61301),(4,t61302),(6,t61303),(9,t61304)])
theorem t32542_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,4,8,0,2] [] [] t32542 = true := by
  dsimp only [t32542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61300_ok,t61301_ok,t61302_ok,t61303_ok,t61304_ok]
  decide +kernel
def t32541 : CertTree := (.branch false t61295 [(2,t61296),(4,t61297),(8,t61298),(9,t61299)])
theorem t32541_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,8,4,0,0,2] [] [] t32541 = true := by
  dsimp only [t32541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61295_ok,t61296_ok,t61297_ok,t61298_ok,t61299_ok]
  decide +kernel
def t32540 : CertTree := (.branch false t61290 [(2,t61291),(6,t61292),(8,t61293),(9,t61294)])
theorem t32540_ok : checkTreeNode 12 85 9 [1,5,0,3,8,7,0,4,0,0,2] [] [] t32540 = true := by
  dsimp only [t32540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61290_ok,t61291_ok,t61292_ok,t61293_ok,t61294_ok]
  decide +kernel
def t32539 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t32539_ok : checkTreeNode 12 85 9 [1,5,8,3,0,7,0,4,0,0,2] [] [] t32539 = true := by
  decide +kernel
def t32538 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t32538_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,4,0,0,2] [8] [] t32538 = true := by
  decide +kernel
def t32537 : CertTree := (.conflictDup 3 5 9 11)
theorem t32537_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,0,4,0,8,2] [] [] t32537 = true := by
  decide +kernel
def t32536 : CertTree := (.branch false t61285 [(2,t61286),(5,t61287),(6,t61288),(9,t61289)])
theorem t32536_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,0,4,8,0,2] [] [] t32536 = true := by
  dsimp only [t32536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61285_ok,t61286_ok,t61287_ok,t61288_ok,t61289_ok]
  decide +kernel
def t32535 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32535_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,8,4,0,0,2] [] [] t32535 = true := by
  decide +kernel
def t32534 : CertTree := (.branch false t61280 [(2,t61281),(6,t61282),(8,t61283),(9,t61284)])
theorem t32534_ok : checkTreeNode 12 85 9 [1,5,0,3,7,8,0,4,0,0,2] [] [] t32534 = true := by
  dsimp only [t32534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61280_ok,t61281_ok,t61282_ok,t61283_ok,t61284_ok]
  decide +kernel
def t32533 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t32533_ok : checkTreeNode 12 85 9 [1,5,8,3,7,0,0,4,0,0,2] [] [] t32533 = true := by
  decide +kernel
def t32532 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t32532_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,0,4,0,0,2] [8] [] t32532 = true := by
  decide +kernel
def t16314 : CertTree := (.branch false t32556 [(2,t32557),(4,t32558),(5,t32559),(6,t32560),(8,t32561)])
theorem t16314_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,4,0,7,2] [] [] t16314 = true := by
  dsimp only [t16314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32556_ok,t32557_ok,t32558_ok,t32559_ok,t32560_ok,t32561_ok]
  decide +kernel
def t16313 : CertTree := (.branch false t32550 [(2,t32551),(4,t32552),(5,t32553),(6,t32554),(9,t32555)])
theorem t16313_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,4,7,0,2] [] [] t16313 = true := by
  dsimp only [t16313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32550_ok,t32551_ok,t32552_ok,t32553_ok,t32554_ok,t32555_ok]
  decide +kernel
def t16312 : CertTree := (.branch false t32544 [(2,t32545),(4,t32546),(5,t32547),(8,t32548),(9,t32549)])
theorem t16312_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,7,4,0,0,2] [] [] t16312 = true := by
  dsimp only [t16312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32544_ok,t32545_ok,t32546_ok,t32547_ok,t32548_ok,t32549_ok]
  decide +kernel
def t16311 : CertTree := (.branch false t32538 [(2,t32539),(4,t32540),(6,t32541),(8,t32542),(9,t32543)])
theorem t16311_ok : checkTreeNode 12 85 8 [1,5,0,3,0,7,0,4,0,0,2] [] [] t16311 = true := by
  dsimp only [t16311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32538_ok,t32539_ok,t32540_ok,t32541_ok,t32542_ok,t32543_ok]
  decide +kernel
def t16310 : CertTree := (.branch false t32532 [(2,t32533),(5,t32534),(6,t32535),(8,t32536),(9,t32537)])
theorem t16310_ok : checkTreeNode 12 85 8 [1,5,0,3,7,0,0,4,0,0,2] [] [] t16310 = true := by
  dsimp only [t16310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32532_ok,t32533_ok,t32534_ok,t32535_ok,t32536_ok,t32537_ok]
  decide +kernel
def t16309 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t16309_ok : checkTreeNode 12 85 8 [1,5,7,3,0,0,0,4,0,0,2] [] [] t16309 = true := by
  decide +kernel
def t16308 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t16308_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,4,0,0,2] [7] [] t16308 = true := by
  decide +kernel
def t7540 : CertTree := (.branch false t16308 [(2,t16309),(4,t16310),(5,t16311),(6,t16312),(8,t16313),(9,t16314)])
theorem t7540_ok : checkTreeNode 12 85 7 [1,5,0,3,0,0,0,4,0,0,2] [] [] t7540 = true := by
  dsimp only [t7540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16308_ok,t16309_ok,t16310_ok,t16311_ok,t16312_ok,t16313_ok,t16314_ok]
  decide +kernel
def t2931 : CertTree := (.dual 9999 [(274,p 0x5d72d282e9a241481ca3162882),(274,p 0x5d72d282689e314818a3122082),(411,p 0x5d72d282689a314814a3122082),(616,p 0x5d725282289a294814a3122082),(274,p 0x2d4a1e318c)] [])
theorem t2931_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,4,0,0,2] [] [] t2931 = true := by
  decide +kernel
def t2930 : CertTree := (.advance 0 2 t7540)
theorem t2930_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,4,0,0,2] [] [] t2930 = true := by
  dsimp only [t2930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7540_ok]
  decide +kernel
end Pure12L85
