import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207401 : CertTree := (.conflictDup 4 7 8 11)
theorem t207401_ok : checkTreeNode 12 85 15 [3,1,0,12,10,8,5,6,14,7,2] [] [] t207401 = true := by
  decide +kernel
def t207400 : CertTree := (.conflictDup 0 3 4 6)
theorem t207400_ok : checkTreeNode 12 85 15 [3,1,14,12,10,8,5,6,0,7,2] [] [] t207400 = true := by
  decide +kernel
def t207399 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207399_ok : checkTreeNode 12 85 15 [3,1,0,12,10,8,5,6,0,7,2] [14] [] t207399 = true := by
  decide +kernel
def t207398 : CertTree := (.conflictDup 4 6 7 9)
theorem t207398_ok : checkTreeNode 12 85 15 [3,1,0,10,12,8,5,6,14,7,2] [] [] t207398 = true := by
  decide +kernel
def t207397 : CertTree := (.conflictDup 1 4 4 7)
theorem t207397_ok : checkTreeNode 12 85 15 [3,1,14,10,12,8,5,6,0,7,2] [] [] t207397 = true := by
  decide +kernel
def t207396 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207396_ok : checkTreeNode 12 85 15 [3,1,0,10,12,8,5,6,0,7,2] [14] [] t207396 = true := by
  decide +kernel
def t207395 : CertTree := (.conflictDup 1 4 8 11)
theorem t207395_ok : checkTreeNode 12 85 15 [3,1,12,10,8,0,5,6,14,7,2] [] [] t207395 = true := by
  decide +kernel
def t207394 : CertTree := (.conflictDup 2 4 4 6)
theorem t207394_ok : checkTreeNode 12 85 15 [3,1,12,10,8,14,5,6,0,7,2] [] [] t207394 = true := by
  decide +kernel
def t207393 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207393_ok : checkTreeNode 12 85 15 [3,1,12,10,8,0,5,6,0,7,2] [14] [] t207393 = true := by
  decide +kernel
def t207392 : CertTree := (.conflictDup 1 4 8 10)
theorem t207392_ok : checkTreeNode 12 85 15 [3,1,12,8,10,0,5,6,14,7,2] [] [] t207392 = true := by
  decide +kernel
def t207391 : CertTree := (.conflictDup 0 4 4 6)
theorem t207391_ok : checkTreeNode 12 85 15 [3,1,12,8,10,14,5,6,0,7,2] [] [] t207391 = true := by
  decide +kernel
def t207390 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207390_ok : checkTreeNode 12 85 15 [3,1,12,8,10,0,5,6,0,7,2] [14] [] t207390 = true := by
  decide +kernel
def t207389 : CertTree := (.conflictDup 3 5 8 10)
theorem t207389_ok : checkTreeNode 12 85 15 [3,1,0,13,9,7,5,6,14,8,2] [] [] t207389 = true := by
  decide +kernel
def t207388 : CertTree := (.conflictDup 0 3 5 8)
theorem t207388_ok : checkTreeNode 12 85 15 [3,1,14,13,9,7,5,6,0,8,2] [] [] t207388 = true := by
  decide +kernel
def t207387 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207387_ok : checkTreeNode 12 85 15 [3,1,0,13,9,7,5,6,0,8,2] [14] [] t207387 = true := by
  decide +kernel
def t207386 : CertTree := (.conflictDup 3 5 8 10)
theorem t207386_ok : checkTreeNode 12 85 15 [3,1,0,9,13,7,5,6,14,8,2] [] [] t207386 = true := by
  decide +kernel
def t207385 : CertTree := (.conflictDup 0 3 5 8)
theorem t207385_ok : checkTreeNode 12 85 15 [3,1,14,9,13,7,5,6,0,8,2] [] [] t207385 = true := by
  decide +kernel
def t207384 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207384_ok : checkTreeNode 12 85 15 [3,1,0,9,13,7,5,6,0,8,2] [14] [] t207384 = true := by
  decide +kernel
def t200041 : CertTree := (.branch false t207399 [(2,t207400),(8,t207401)])
theorem t200041_ok : checkTreeNode 12 85 14 [3,1,0,12,10,8,5,6,0,7,2] [] [] t200041 = true := by
  dsimp only [t200041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207399_ok,t207400_ok,t207401_ok]
  decide +kernel
def t200040 : CertTree := (.branch false t207396 [(2,t207397),(8,t207398)])
theorem t200040_ok : checkTreeNode 12 85 14 [3,1,0,10,12,8,5,6,0,7,2] [] [] t200040 = true := by
  dsimp only [t200040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207396_ok,t207397_ok,t207398_ok]
  decide +kernel
def t200039 : CertTree := (.conflictDup 3 5 8 10)
theorem t200039_ok : checkTreeNode 12 85 14 [3,1,0,12,8,10,5,6,13,7,2] [] [] t200039 = true := by
  decide +kernel
def t200038 : CertTree := (.conflictDup 0 4 4 8)
theorem t200038_ok : checkTreeNode 12 85 14 [3,1,13,12,8,10,5,6,0,7,2] [] [] t200038 = true := by
  decide +kernel
def t200037 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200037_ok : checkTreeNode 12 85 14 [3,1,0,12,8,10,5,6,0,7,2] [13] [] t200037 = true := by
  decide +kernel
def t200036 : CertTree := (.conflictDup 4 6 8 10)
theorem t200036_ok : checkTreeNode 12 85 14 [3,1,0,10,8,12,5,6,13,7,2] [] [] t200036 = true := by
  decide +kernel
def t200035 : CertTree := (.conflictDup 2 4 5 8)
theorem t200035_ok : checkTreeNode 12 85 14 [3,1,13,10,8,12,5,6,0,7,2] [] [] t200035 = true := by
  decide +kernel
def t200034 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200034_ok : checkTreeNode 12 85 14 [3,1,0,10,8,12,5,6,0,7,2] [13] [] t200034 = true := by
  decide +kernel
def t200033 : CertTree := (.branch false t207393 [(5,t207394),(8,t207395)])
theorem t200033_ok : checkTreeNode 12 85 14 [3,1,12,10,8,0,5,6,0,7,2] [] [] t200033 = true := by
  dsimp only [t200033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207393_ok,t207394_ok,t207395_ok]
  decide +kernel
def t200032 : CertTree := (.conflictDup 4 6 8 11)
theorem t200032_ok : checkTreeNode 12 85 14 [3,1,0,8,12,10,5,6,13,7,2] [] [] t200032 = true := by
  decide +kernel
def t200031 : CertTree := (.conflictDup 2 4 5 8)
theorem t200031_ok : checkTreeNode 12 85 14 [3,1,13,8,12,10,5,6,0,7,2] [] [] t200031 = true := by
  decide +kernel
def t200030 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200030_ok : checkTreeNode 12 85 14 [3,1,0,8,12,10,5,6,0,7,2] [13] [] t200030 = true := by
  decide +kernel
def t200029 : CertTree := (.conflictDup 4 6 8 11)
theorem t200029_ok : checkTreeNode 12 85 14 [3,1,0,8,10,12,5,6,13,7,2] [] [] t200029 = true := by
  decide +kernel
def t200028 : CertTree := (.conflictDup 0 3 5 7)
theorem t200028_ok : checkTreeNode 12 85 14 [3,1,13,8,10,12,5,6,0,7,2] [] [] t200028 = true := by
  decide +kernel
def t200027 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200027_ok : checkTreeNode 12 85 14 [3,1,0,8,10,12,5,6,0,7,2] [13] [] t200027 = true := by
  decide +kernel
def t200026 : CertTree := (.branch false t207390 [(5,t207391),(8,t207392)])
theorem t200026_ok : checkTreeNode 12 85 14 [3,1,12,8,10,0,5,6,0,7,2] [] [] t200026 = true := by
  dsimp only [t200026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207390_ok,t207391_ok,t207392_ok]
  decide +kernel
def t200025 : CertTree := (.conflictDup 4 7 8 10)
theorem t200025_ok : checkTreeNode 12 85 14 [3,1,0,0,9,7,5,6,13,8,2] [] [] t200025 = true := by
  decide +kernel
def t200024 : CertTree := (.branch false t207387 [(2,t207388),(8,t207389)])
theorem t200024_ok : checkTreeNode 12 85 14 [3,1,0,13,9,7,5,6,0,8,2] [] [] t200024 = true := by
  dsimp only [t200024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207387_ok,t207388_ok,t207389_ok]
  decide +kernel
def t200023 : CertTree := (.dual 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] [])
theorem t200023_ok : checkTreeNode 12 85 14 [3,1,13,0,9,7,5,6,0,8,2] [] [] t200023 = true := by
  decide +kernel
def t200022 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t200022_ok : checkTreeNode 12 85 14 [3,1,0,0,9,7,5,6,0,8,2] [13] [] t200022 = true := by
  decide +kernel
def t200021 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t200021_ok : checkTreeNode 12 85 14 [3,1,0,9,0,7,5,6,13,8,2] [] [] t200021 = true := by
  decide +kernel
def t200020 : CertTree := (.branch false t207384 [(2,t207385),(8,t207386)])
theorem t200020_ok : checkTreeNode 12 85 14 [3,1,0,9,13,7,5,6,0,8,2] [] [] t200020 = true := by
  dsimp only [t200020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207384_ok,t207385_ok,t207386_ok]
  decide +kernel
def t200019 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t200019_ok : checkTreeNode 12 85 14 [3,1,13,9,0,7,5,6,0,8,2] [] [] t200019 = true := by
  decide +kernel
def t200018 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t200018_ok : checkTreeNode 12 85 14 [3,1,0,9,0,7,5,6,0,8,2] [13] [] t200018 = true := by
  decide +kernel
def t200017 : CertTree := (.conflictDup 4 7 8 10)
theorem t200017_ok : checkTreeNode 12 85 14 [3,1,0,12,7,9,5,6,13,8,2] [] [] t200017 = true := by
  decide +kernel
def t200016 : CertTree := (.conflictDup 1 3 5 7)
theorem t200016_ok : checkTreeNode 12 85 14 [3,1,13,12,7,9,5,6,0,8,2] [] [] t200016 = true := by
  decide +kernel
def t200015 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200015_ok : checkTreeNode 12 85 14 [3,1,0,12,7,9,5,6,0,8,2] [13] [] t200015 = true := by
  decide +kernel
def t200014 : CertTree := (.conflictDup 5 8 8 11)
theorem t200014_ok : checkTreeNode 12 85 14 [3,1,0,9,7,12,5,6,13,8,2] [] [] t200014 = true := by
  decide +kernel
def t200013 : CertTree := (.conflictDup 1 4 5 8)
theorem t200013_ok : checkTreeNode 12 85 14 [3,1,13,9,7,12,5,6,0,8,2] [] [] t200013 = true := by
  decide +kernel
def t200012 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200012_ok : checkTreeNode 12 85 14 [3,1,0,9,7,12,5,6,0,8,2] [13] [] t200012 = true := by
  decide +kernel
def t200011 : CertTree := (.conflictDup 4 6 8 10)
theorem t200011_ok : checkTreeNode 12 85 14 [3,1,0,7,12,9,5,6,13,8,2] [] [] t200011 = true := by
  decide +kernel
def t200010 : CertTree := (.conflictDup 2 4 5 8)
theorem t200010_ok : checkTreeNode 12 85 14 [3,1,13,7,12,9,5,6,0,8,2] [] [] t200010 = true := by
  decide +kernel
def t200009 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200009_ok : checkTreeNode 12 85 14 [3,1,0,7,12,9,5,6,0,8,2] [13] [] t200009 = true := by
  decide +kernel
def t200008 : CertTree := (.conflictDup 5 8 8 11)
theorem t200008_ok : checkTreeNode 12 85 14 [3,1,0,7,9,12,5,6,13,8,2] [] [] t200008 = true := by
  decide +kernel
def t200007 : CertTree := (.conflictDup 0 3 5 7)
theorem t200007_ok : checkTreeNode 12 85 14 [3,1,13,7,9,12,5,6,0,8,2] [] [] t200007 = true := by
  decide +kernel
def t200006 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200006_ok : checkTreeNode 12 85 14 [3,1,0,7,9,12,5,6,0,8,2] [13] [] t200006 = true := by
  decide +kernel
def t182981 : CertTree := (.conflictDup 5 8 8 10)
theorem t182981_ok : checkTreeNode 12 85 13 [3,1,0,0,10,8,5,6,12,7,2] [] [] t182981 = true := by
  decide +kernel
def t182980 : CertTree := (.advance 5 7 t200041)
theorem t182980_ok : checkTreeNode 12 85 13 [3,1,0,12,10,8,5,6,0,7,2] [] [] t182980 = true := by
  dsimp only [t182980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200041_ok]
  decide +kernel
def t182979 : CertTree := (.conflictDup 1 3 5 7)
theorem t182979_ok : checkTreeNode 12 85 13 [3,1,12,0,10,8,5,6,0,7,2] [] [] t182979 = true := by
  decide +kernel
def t182978 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182978_ok : checkTreeNode 12 85 13 [3,1,0,0,10,8,5,6,0,7,2] [12] [] t182978 = true := by
  decide +kernel
def t182977 : CertTree := (.conflictDup 5 8 8 10)
theorem t182977_ok : checkTreeNode 12 85 13 [3,1,0,10,0,8,5,6,12,7,2] [] [] t182977 = true := by
  decide +kernel
def t182976 : CertTree := (.advance 5 7 t200040)
theorem t182976_ok : checkTreeNode 12 85 13 [3,1,0,10,12,8,5,6,0,7,2] [] [] t182976 = true := by
  dsimp only [t182976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200040_ok]
  decide +kernel
def t182975 : CertTree := (.conflictDup 1 3 5 7)
theorem t182975_ok : checkTreeNode 12 85 13 [3,1,12,10,0,8,5,6,0,7,2] [] [] t182975 = true := by
  decide +kernel
def t182974 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182974_ok : checkTreeNode 12 85 13 [3,1,0,10,0,8,5,6,0,7,2] [12] [] t182974 = true := by
  decide +kernel
def t182973 : CertTree := (.conflictDup 5 8 8 11)
theorem t182973_ok : checkTreeNode 12 85 13 [3,1,0,0,8,10,5,6,12,7,2] [] [] t182973 = true := by
  decide +kernel
def t182972 : CertTree := (.branch false t200037 [(2,t200038),(8,t200039)])
theorem t182972_ok : checkTreeNode 12 85 13 [3,1,0,12,8,10,5,6,0,7,2] [] [] t182972 = true := by
  dsimp only [t182972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200037_ok,t200038_ok,t200039_ok]
  decide +kernel
def t182971 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t182971_ok : checkTreeNode 12 85 13 [3,1,12,0,8,10,5,6,0,7,2] [] [] t182971 = true := by
  decide +kernel
def t182970 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182970_ok : checkTreeNode 12 85 13 [3,1,0,0,8,10,5,6,0,7,2] [12] [] t182970 = true := by
  decide +kernel
def t182969 : CertTree := (.conflictDup 3 5 7 9)
theorem t182969_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,5,6,12,7,2] [] [] t182969 = true := by
  decide +kernel
def t182968 : CertTree := (.branch false t200034 [(2,t200035),(8,t200036)])
theorem t182968_ok : checkTreeNode 12 85 13 [3,1,0,10,8,12,5,6,0,7,2] [] [] t182968 = true := by
  dsimp only [t182968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200034_ok,t200035_ok,t200036_ok]
  decide +kernel
def t182967 : CertTree := (.advance 1 3 t200033)
theorem t182967_ok : checkTreeNode 12 85 13 [3,1,12,10,8,0,5,6,0,7,2] [] [] t182967 = true := by
  dsimp only [t182967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200033_ok]
  decide +kernel
def t182966 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182966_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,5,6,0,7,2] [12] [] t182966 = true := by
  decide +kernel
def t182965 : CertTree := (.conflictDup 5 8 8 11)
theorem t182965_ok : checkTreeNode 12 85 13 [3,1,0,8,0,10,5,6,12,7,2] [] [] t182965 = true := by
  decide +kernel
def t182964 : CertTree := (.branch false t200030 [(2,t200031),(8,t200032)])
theorem t182964_ok : checkTreeNode 12 85 13 [3,1,0,8,12,10,5,6,0,7,2] [] [] t182964 = true := by
  dsimp only [t182964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200030_ok,t200031_ok,t200032_ok]
  decide +kernel
def t182963 : CertTree := (.conflictDup 1 4 5 8)
theorem t182963_ok : checkTreeNode 12 85 13 [3,1,12,8,0,10,5,6,0,7,2] [] [] t182963 = true := by
  decide +kernel
def t182962 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182962_ok : checkTreeNode 12 85 13 [3,1,0,8,0,10,5,6,0,7,2] [12] [] t182962 = true := by
  decide +kernel
def t182961 : CertTree := (.conflictDup 3 5 7 9)
theorem t182961_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,5,6,12,7,2] [] [] t182961 = true := by
  decide +kernel
def t182960 : CertTree := (.branch false t200027 [(2,t200028),(8,t200029)])
theorem t182960_ok : checkTreeNode 12 85 13 [3,1,0,8,10,12,5,6,0,7,2] [] [] t182960 = true := by
  dsimp only [t182960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200027_ok,t200028_ok,t200029_ok]
  decide +kernel
def t182959 : CertTree := (.advance 1 3 t200026)
theorem t182959_ok : checkTreeNode 12 85 13 [3,1,12,8,10,0,5,6,0,7,2] [] [] t182959 = true := by
  dsimp only [t182959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200026_ok]
  decide +kernel
def t182958 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182958_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,5,6,0,7,2] [12] [] t182958 = true := by
  decide +kernel
def t182957 : CertTree := (.branch false t200022 [(2,t200023),(3,t200024),(8,t200025)])
theorem t182957_ok : checkTreeNode 12 85 13 [3,1,0,0,9,7,5,6,0,8,2] [] [] t182957 = true := by
  dsimp only [t182957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200022_ok,t200023_ok,t200024_ok,t200025_ok]
  decide +kernel
def t182956 : CertTree := (.branch false t200018 [(2,t200019),(4,t200020),(8,t200021)])
theorem t182956_ok : checkTreeNode 12 85 13 [3,1,0,9,0,7,5,6,0,8,2] [] [] t182956 = true := by
  dsimp only [t182956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200018_ok,t200019_ok,t200020_ok,t200021_ok]
  decide +kernel
def t182955 : CertTree := (.conflictDup 5 8 8 10)
theorem t182955_ok : checkTreeNode 12 85 13 [3,1,0,0,7,9,5,6,12,8,2] [] [] t182955 = true := by
  decide +kernel
def t182954 : CertTree := (.branch false t200015 [(2,t200016),(8,t200017)])
theorem t182954_ok : checkTreeNode 12 85 13 [3,1,0,12,7,9,5,6,0,8,2] [] [] t182954 = true := by
  dsimp only [t182954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200015_ok,t200016_ok,t200017_ok]
  decide +kernel
def t182953 : CertTree := (.conflictDup 0 3 4 6)
theorem t182953_ok : checkTreeNode 12 85 13 [3,1,12,0,7,9,5,6,0,8,2] [] [] t182953 = true := by
  decide +kernel
def t182952 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182952_ok : checkTreeNode 12 85 13 [3,1,0,0,7,9,5,6,0,8,2] [12] [] t182952 = true := by
  decide +kernel
def t182951 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t182951_ok : checkTreeNode 12 85 13 [3,1,0,9,7,0,5,6,12,8,2] [] [] t182951 = true := by
  decide +kernel
def t182950 : CertTree := (.branch false t200012 [(2,t200013),(8,t200014)])
theorem t182950_ok : checkTreeNode 12 85 13 [3,1,0,9,7,12,5,6,0,8,2] [] [] t182950 = true := by
  dsimp only [t182950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200012_ok,t200013_ok,t200014_ok]
  decide +kernel
def t182949 : CertTree := (.conflictDup 0 3 3 5)
theorem t182949_ok : checkTreeNode 12 85 13 [3,1,12,9,7,0,5,6,0,8,2] [] [] t182949 = true := by
  decide +kernel
def t182948 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182948_ok : checkTreeNode 12 85 13 [3,1,0,9,7,0,5,6,0,8,2] [12] [] t182948 = true := by
  decide +kernel
def t182947 : CertTree := (.conflictDup 5 8 8 10)
theorem t182947_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,5,6,12,8,2] [] [] t182947 = true := by
  decide +kernel
def t182946 : CertTree := (.branch false t200009 [(2,t200010),(8,t200011)])
theorem t182946_ok : checkTreeNode 12 85 13 [3,1,0,7,12,9,5,6,0,8,2] [] [] t182946 = true := by
  dsimp only [t182946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200009_ok,t200010_ok,t200011_ok]
  decide +kernel
def t182945 : CertTree := (.conflictDup 1 4 5 8)
theorem t182945_ok : checkTreeNode 12 85 13 [3,1,12,7,0,9,5,6,0,8,2] [] [] t182945 = true := by
  decide +kernel
def t182944 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182944_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,5,6,0,8,2] [12] [] t182944 = true := by
  decide +kernel
def t182943 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t182943_ok : checkTreeNode 12 85 13 [3,1,0,7,9,0,5,6,12,8,2] [] [] t182943 = true := by
  decide +kernel
def t182942 : CertTree := (.branch false t200006 [(2,t200007),(8,t200008)])
theorem t182942_ok : checkTreeNode 12 85 13 [3,1,0,7,9,12,5,6,0,8,2] [] [] t182942 = true := by
  dsimp only [t182942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200006_ok,t200007_ok,t200008_ok]
  decide +kernel
def t182941 : CertTree := (.conflictDup 0 3 3 5)
theorem t182941_ok : checkTreeNode 12 85 13 [3,1,12,7,9,0,5,6,0,8,2] [] [] t182941 = true := by
  decide +kernel
def t182940 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t182940_ok : checkTreeNode 12 85 13 [3,1,0,7,9,0,5,6,0,8,2] [12] [] t182940 = true := by
  decide +kernel
def t152803 : CertTree := (.branch false t182978 [(2,t182979),(3,t182980),(8,t182981)])
theorem t152803_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,5,6,0,7,2] [] [] t152803 = true := by
  dsimp only [t152803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182978_ok,t182979_ok,t182980_ok,t182981_ok]
  decide +kernel
def t152802 : CertTree := (.branch false t182974 [(2,t182975),(4,t182976),(8,t182977)])
theorem t152802_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,5,6,0,7,2] [] [] t152802 = true := by
  dsimp only [t152802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182974_ok,t182975_ok,t182976_ok,t182977_ok]
  decide +kernel
def t152801 : CertTree := (.branch false t182970 [(2,t182971),(3,t182972),(8,t182973)])
theorem t152801_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,5,6,0,7,2] [] [] t152801 = true := by
  dsimp only [t152801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182970_ok,t182971_ok,t182972_ok,t182973_ok]
  decide +kernel
def t152800 : CertTree := (.branch false t182966 [(2,t182967),(5,t182968),(8,t182969)])
theorem t152800_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,5,6,0,7,2] [] [] t152800 = true := by
  dsimp only [t152800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182966_ok,t182967_ok,t182968_ok,t182969_ok]
  decide +kernel
def t152799 : CertTree := (.branch false t182962 [(2,t182963),(4,t182964),(8,t182965)])
theorem t152799_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,5,6,0,7,2] [] [] t152799 = true := by
  dsimp only [t152799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182962_ok,t182963_ok,t182964_ok,t182965_ok]
  decide +kernel
def t152798 : CertTree := (.branch false t182958 [(2,t182959),(5,t182960),(8,t182961)])
theorem t152798_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,5,6,0,7,2] [] [] t152798 = true := by
  dsimp only [t152798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182958_ok,t182959_ok,t182960_ok,t182961_ok]
  decide +kernel
def t152797 : CertTree := (.advance 5 7 t182957)
theorem t152797_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,5,6,0,8,2] [] [] t152797 = true := by
  dsimp only [t152797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182957_ok]
  decide +kernel
def t152796 : CertTree := (.advance 5 7 t182956)
theorem t152796_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,6,0,8,2] [] [] t152796 = true := by
  dsimp only [t152796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182956_ok]
  decide +kernel
def t152795 : CertTree := (.branch false t182952 [(2,t182953),(3,t182954),(8,t182955)])
theorem t152795_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,5,6,0,8,2] [] [] t152795 = true := by
  dsimp only [t152795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182952_ok,t182953_ok,t182954_ok,t182955_ok]
  decide +kernel
def t152794 : CertTree := (.branch false t182948 [(2,t182949),(5,t182950),(8,t182951)])
theorem t152794_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,5,6,0,8,2] [] [] t152794 = true := by
  dsimp only [t152794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182948_ok,t182949_ok,t182950_ok,t182951_ok]
  decide +kernel
def t152793 : CertTree := (.branch false t182944 [(2,t182945),(4,t182946),(8,t182947)])
theorem t152793_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,6,0,8,2] [] [] t152793 = true := by
  dsimp only [t152793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182944_ok,t182945_ok,t182946_ok,t182947_ok]
  decide +kernel
def t152792 : CertTree := (.branch false t182940 [(2,t182941),(5,t182942),(8,t182943)])
theorem t152792_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,5,6,0,8,2] [] [] t152792 = true := by
  dsimp only [t152792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182940_ok,t182941_ok,t182942_ok,t182943_ok]
  decide +kernel
def t113159 : CertTree := (.conflictDup 5 8 8 11)
theorem t113159_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,5,6,10,7,2] [] [] t113159 = true := by
  decide +kernel
def t113158 : CertTree := (.advance 6 8 t152803)
theorem t113158_ok : checkTreeNode 12 85 11 [3,1,0,0,10,8,5,6,0,7,2] [] [] t113158 = true := by
  dsimp only [t113158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152803_ok]
  decide +kernel
def t113157 : CertTree := (.advance 6 8 t152802)
theorem t113157_ok : checkTreeNode 12 85 11 [3,1,0,10,0,8,5,6,0,7,2] [] [] t113157 = true := by
  dsimp only [t113157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152802_ok]
  decide +kernel
def t113156 : CertTree := (.conflictDup 1 3 6 8)
theorem t113156_ok : checkTreeNode 12 85 11 [3,1,10,0,0,8,5,6,0,7,2] [] [] t113156 = true := by
  decide +kernel
def t113155 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113155_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,5,6,0,7,2] [10] [] t113155 = true := by
  decide +kernel
def t113154 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t113154_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,5,6,10,7,2] [] [] t113154 = true := by
  decide +kernel
def t113153 : CertTree := (.advance 6 8 t152801)
theorem t113153_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,5,6,0,7,2] [] [] t113153 = true := by
  dsimp only [t113153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152801_ok]
  decide +kernel
def t113152 : CertTree := (.advance 6 8 t152800)
theorem t113152_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,5,6,0,7,2] [] [] t113152 = true := by
  dsimp only [t113152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152800_ok]
  decide +kernel
def t113151 : CertTree := (.conflictDup 1 3 6 8)
theorem t113151_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,5,6,0,7,2] [] [] t113151 = true := by
  decide +kernel
def t113150 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113150_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,5,6,0,7,2] [10] [] t113150 = true := by
  decide +kernel
def t113149 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t113149_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,5,6,10,7,2] [] [] t113149 = true := by
  decide +kernel
def t113148 : CertTree := (.advance 6 8 t152799)
theorem t113148_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,5,6,0,7,2] [] [] t113148 = true := by
  dsimp only [t113148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152799_ok]
  decide +kernel
def t113147 : CertTree := (.advance 6 8 t152798)
theorem t113147_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,5,6,0,7,2] [] [] t113147 = true := by
  dsimp only [t113147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152798_ok]
  decide +kernel
def t113146 : CertTree := (.conflictDup 1 3 6 8)
theorem t113146_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,5,6,0,7,2] [] [] t113146 = true := by
  decide +kernel
def t113145 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113145_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,5,6,0,7,2] [10] [] t113145 = true := by
  decide +kernel
def t113144 : CertTree := (.advance 6 8 t152797)
theorem t113144_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,6,0,8,2] [] [] t113144 = true := by
  dsimp only [t113144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152797_ok]
  decide +kernel
def t113143 : CertTree := (.advance 6 8 t152796)
theorem t113143_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,6,0,8,2] [] [] t113143 = true := by
  dsimp only [t113143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152796_ok]
  decide +kernel
def t113142 : CertTree := (.advance 6 8 t152795)
theorem t113142_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,6,0,8,2] [] [] t113142 = true := by
  dsimp only [t113142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152795_ok]
  decide +kernel
def t113141 : CertTree := (.advance 6 8 t152794)
theorem t113141_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,6,0,8,2] [] [] t113141 = true := by
  dsimp only [t113141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152794_ok]
  decide +kernel
def t113140 : CertTree := (.advance 6 8 t152793)
theorem t113140_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,6,0,8,2] [] [] t113140 = true := by
  dsimp only [t113140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152793_ok]
  decide +kernel
def t113139 : CertTree := (.advance 6 8 t152792)
theorem t113139_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,6,0,8,2] [] [] t113139 = true := by
  dsimp only [t113139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152792_ok]
  decide +kernel
def t74440 : CertTree := (.branch false t113155 [(2,t113156),(3,t113157),(4,t113158),(8,t113159)])
theorem t74440_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,5,6,0,7,2] [] [] t74440 = true := by
  dsimp only [t74440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113155_ok,t113156_ok,t113157_ok,t113158_ok,t113159_ok]
  decide +kernel
def t74439 : CertTree := (.branch false t113150 [(2,t113151),(3,t113152),(5,t113153),(8,t113154)])
theorem t74439_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,5,6,0,7,2] [] [] t74439 = true := by
  dsimp only [t74439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113150_ok,t113151_ok,t113152_ok,t113153_ok,t113154_ok]
  decide +kernel
def t74438 : CertTree := (.branch false t113145 [(2,t113146),(4,t113147),(5,t113148),(8,t113149)])
theorem t74438_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,5,6,0,7,2] [] [] t74438 = true := by
  dsimp only [t74438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113145_ok,t113146_ok,t113147_ok,t113148_ok,t113149_ok]
  decide +kernel
def t74437 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74437_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,6,9,8,2] [] [] t74437 = true := by
  decide +kernel
def t74436 : CertTree := (.advance 9 11 t113144)
theorem t74436_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,5,6,0,8,2] [] [] t74436 = true := by
  dsimp only [t74436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113144_ok]
  decide +kernel
def t74435 : CertTree := (.advance 9 11 t113143)
theorem t74435_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,5,6,0,8,2] [] [] t74435 = true := by
  dsimp only [t74435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113143_ok]
  decide +kernel
def t74434 : CertTree := (.conflictDup 1 3 9 11)
theorem t74434_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,5,6,0,8,2] [] [] t74434 = true := by
  decide +kernel
def t74433 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t74433_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,6,0,8,2] [9] [] t74433 = true := by
  decide +kernel
def t74432 : CertTree := (.conflictDup 6 8 9 11)
theorem t74432_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,5,6,0,9,2] [] [] t74432 = true := by
  decide +kernel
def t74431 : CertTree := (.conflictDup 4 6 7 9)
theorem t74431_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,5,6,9,0,2] [] [] t74431 = true := by
  decide +kernel
def t74430 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74430_ok : checkTreeNode 12 85 10 [3,1,0,9,8,7,5,6,0,0,2] [] [] t74430 = true := by
  decide +kernel
def t74429 : CertTree := (.dual 4 [(1,p 0xba64a5024420c2104),(1,p 0x5c94a42108)] [])
theorem t74429_ok : checkTreeNode 12 85 10 [3,1,9,0,8,7,5,6,0,0,2] [] [] t74429 = true := by
  decide +kernel
def t74428 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74428_ok : checkTreeNode 12 85 10 [3,1,0,0,8,7,5,6,0,0,2] [9] [] t74428 = true := by
  decide +kernel
def t74427 : CertTree := (.conflictDup 6 8 9 11)
theorem t74427_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,5,6,0,9,2] [] [] t74427 = true := by
  decide +kernel
def t74426 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74426_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,5,6,9,0,2] [] [] t74426 = true := by
  decide +kernel
def t74425 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74425_ok : checkTreeNode 12 85 10 [3,1,0,8,9,7,5,6,0,0,2] [] [] t74425 = true := by
  decide +kernel
def t74424 : CertTree := (.conflictDup 1 4 5 8)
theorem t74424_ok : checkTreeNode 12 85 10 [3,1,9,8,0,7,5,6,0,0,2] [] [] t74424 = true := by
  decide +kernel
def t74423 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74423_ok : checkTreeNode 12 85 10 [3,1,0,8,0,7,5,6,0,0,2] [9] [] t74423 = true := by
  decide +kernel
def t74422 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t74422_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,6,9,8,2] [] [] t74422 = true := by
  decide +kernel
def t74421 : CertTree := (.advance 9 11 t113142)
theorem t74421_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,5,6,0,8,2] [] [] t74421 = true := by
  dsimp only [t74421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113142_ok]
  decide +kernel
def t74420 : CertTree := (.advance 9 11 t113141)
theorem t74420_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,5,6,0,8,2] [] [] t74420 = true := by
  dsimp only [t74420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113141_ok]
  decide +kernel
def t74419 : CertTree := (.conflictDup 1 3 9 11)
theorem t74419_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,5,6,0,8,2] [] [] t74419 = true := by
  decide +kernel
def t74418 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74418_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,6,0,8,2] [9] [] t74418 = true := by
  decide +kernel
def t74417 : CertTree := (.conflictDup 6 8 9 11)
theorem t74417_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,5,6,0,9,2] [] [] t74417 = true := by
  decide +kernel
def t74416 : CertTree := (.conflictDup 4 6 7 9)
theorem t74416_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,5,6,9,0,2] [] [] t74416 = true := by
  decide +kernel
def t74415 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74415_ok : checkTreeNode 12 85 10 [3,1,0,9,7,8,5,6,0,0,2] [] [] t74415 = true := by
  decide +kernel
def t74414 : CertTree := (.conflictDup 0 3 5 7)
theorem t74414_ok : checkTreeNode 12 85 10 [3,1,9,0,7,8,5,6,0,0,2] [] [] t74414 = true := by
  decide +kernel
def t74413 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74413_ok : checkTreeNode 12 85 10 [3,1,0,0,7,8,5,6,0,0,2] [9] [] t74413 = true := by
  decide +kernel
def t74412 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t74412_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,6,9,8,2] [] [] t74412 = true := by
  decide +kernel
def t74411 : CertTree := (.advance 9 11 t113140)
theorem t74411_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,5,6,0,8,2] [] [] t74411 = true := by
  dsimp only [t74411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113140_ok]
  decide +kernel
def t74410 : CertTree := (.advance 9 11 t113139)
theorem t74410_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,5,6,0,8,2] [] [] t74410 = true := by
  dsimp only [t74410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113139_ok]
  decide +kernel
def t74409 : CertTree := (.conflictDup 1 3 9 11)
theorem t74409_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,5,6,0,8,2] [] [] t74409 = true := by
  decide +kernel
def t74408 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74408_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,6,0,8,2] [9] [] t74408 = true := by
  decide +kernel
def t74407 : CertTree := (.conflictDup 6 8 9 11)
theorem t74407_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,5,6,0,9,2] [] [] t74407 = true := by
  decide +kernel
def t74406 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74406_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,5,6,9,0,2] [] [] t74406 = true := by
  decide +kernel
def t74405 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74405_ok : checkTreeNode 12 85 10 [3,1,0,7,9,8,5,6,0,0,2] [] [] t74405 = true := by
  decide +kernel
def t74404 : CertTree := (.conflictDup 0 3 5 7)
theorem t74404_ok : checkTreeNode 12 85 10 [3,1,9,7,0,8,5,6,0,0,2] [] [] t74404 = true := by
  decide +kernel
def t74403 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74403_ok : checkTreeNode 12 85 10 [3,1,0,7,0,8,5,6,0,0,2] [9] [] t74403 = true := by
  decide +kernel
def t40072 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t40072_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,5,6,8,7,2] [] [] t40072 = true := by
  decide +kernel
def t40071 : CertTree := (.advance 9 11 t74440)
theorem t40071_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,5,6,0,7,2] [] [] t40071 = true := by
  dsimp only [t40071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74440_ok]
  decide +kernel
def t40070 : CertTree := (.advance 9 11 t74439)
theorem t40070_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,5,6,0,7,2] [] [] t40070 = true := by
  dsimp only [t40070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74439_ok]
  decide +kernel
def t40069 : CertTree := (.advance 9 11 t74438)
theorem t40069_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,5,6,0,7,2] [] [] t40069 = true := by
  dsimp only [t40069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74438_ok]
  decide +kernel
def t40068 : CertTree := (.conflictDup 1 3 9 11)
theorem t40068_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,5,6,0,7,2] [] [] t40068 = true := by
  decide +kernel
def t40067 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t40067_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,5,6,0,7,2] [8] [] t40067 = true := by
  decide +kernel
def t40066 : CertTree := (.branch false t74433 [(2,t74434),(3,t74435),(4,t74436),(8,t74437)])
theorem t40066_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,6,0,8,2] [] [] t40066 = true := by
  dsimp only [t40066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74433_ok,t74434_ok,t74435_ok,t74436_ok,t74437_ok]
  decide +kernel
def t40065 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40065_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,6,8,0,2] [] [] t40065 = true := by
  decide +kernel
def t40064 : CertTree := (.branch false t74428 [(2,t74429),(3,t74430),(8,t74431),(9,t74432)])
theorem t40064_ok : checkTreeNode 12 85 9 [3,1,0,0,8,7,5,6,0,0,2] [] [] t40064 = true := by
  dsimp only [t40064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74428_ok,t74429_ok,t74430_ok,t74431_ok,t74432_ok]
  decide +kernel
def t40063 : CertTree := (.branch false t74423 [(2,t74424),(4,t74425),(8,t74426),(9,t74427)])
theorem t40063_ok : checkTreeNode 12 85 9 [3,1,0,8,0,7,5,6,0,0,2] [] [] t40063 = true := by
  dsimp only [t40063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74423_ok,t74424_ok,t74425_ok,t74426_ok,t74427_ok]
  decide +kernel
def t40062 : CertTree := (.conflictDup 0 3 5 7)
theorem t40062_ok : checkTreeNode 12 85 9 [3,1,8,0,0,7,5,6,0,0,2] [] [] t40062 = true := by
  decide +kernel
def t40061 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40061_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,6,0,0,2] [8] [] t40061 = true := by
  decide +kernel
def t40060 : CertTree := (.branch false t74418 [(2,t74419),(3,t74420),(5,t74421),(8,t74422)])
theorem t40060_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,6,0,8,2] [] [] t40060 = true := by
  dsimp only [t40060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74418_ok,t74419_ok,t74420_ok,t74421_ok,t74422_ok]
  decide +kernel
def t40059 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40059_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,6,8,0,2] [] [] t40059 = true := by
  decide +kernel
def t40058 : CertTree := (.branch false t74413 [(2,t74414),(3,t74415),(8,t74416),(9,t74417)])
theorem t40058_ok : checkTreeNode 12 85 9 [3,1,0,0,7,8,5,6,0,0,2] [] [] t40058 = true := by
  dsimp only [t40058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74413_ok,t74414_ok,t74415_ok,t74416_ok,t74417_ok]
  decide +kernel
def t40057 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40057_ok : checkTreeNode 12 85 9 [3,1,0,8,7,0,5,6,0,0,2] [] [] t40057 = true := by
  decide +kernel
def t40056 : CertTree := (.dual 10000 [(270,p 0x175cb4a0524e4c831468a41852082902),(811,p 0x175cb4a04a4e44831468a41852082902),(270,p 0xba64a503c63142108),(1352,p 0x5c94a4318c)] [])
theorem t40056_ok : checkTreeNode 12 85 9 [3,1,8,0,7,0,5,6,0,0,2] [] [] t40056 = true := by
  decide +kernel
def t40055 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40055_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,6,0,0,2] [8] [] t40055 = true := by
  decide +kernel
def t40054 : CertTree := (.branch false t74408 [(2,t74409),(4,t74410),(5,t74411),(8,t74412)])
theorem t40054_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,6,0,8,2] [] [] t40054 = true := by
  dsimp only [t40054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74408_ok,t74409_ok,t74410_ok,t74411_ok,t74412_ok]
  decide +kernel
def t40053 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40053_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,6,8,0,2] [] [] t40053 = true := by
  decide +kernel
def t40052 : CertTree := (.branch false t74403 [(2,t74404),(4,t74405),(8,t74406),(9,t74407)])
theorem t40052_ok : checkTreeNode 12 85 9 [3,1,0,7,0,8,5,6,0,0,2] [] [] t40052 = true := by
  dsimp only [t40052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74403_ok,t74404_ok,t74405_ok,t74406_ok,t74407_ok]
  decide +kernel
def t40051 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40051_ok : checkTreeNode 12 85 9 [3,1,0,7,8,0,5,6,0,0,2] [] [] t40051 = true := by
  decide +kernel
def t40050 : CertTree := (.dual 10002 [(55,p 0x175cb4a05a4e4d11ca40c51862883142),(164,p 0x175cb4a05a4e4d11ca40c51852882942),(54,p 0x175cb4a04a4e45118a40c51852882942),(765,p 0x5d72d281293913c62902946),(55,p 0x2eb9494113c62902946),(492,p 0x5cb4a479a2948),(328,p 0x1725291e294a),(218,p 0x2d4a1a294a)] [])
theorem t40050_ok : checkTreeNode 12 85 9 [3,1,8,7,0,0,5,6,0,0,2] [] [] t40050 = true := by
  decide +kernel
def t40049 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40049_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,6,0,0,2] [8] [] t40049 = true := by
  decide +kernel
def t19762 : CertTree := (.branch false t40067 [(2,t40068),(3,t40069),(4,t40070),(5,t40071),(8,t40072)])
theorem t19762_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,6,0,7,2] [] [] t19762 = true := by
  dsimp only [t19762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40067_ok,t40068_ok,t40069_ok,t40070_ok,t40071_ok,t40072_ok]
  decide +kernel
def t19761 : CertTree := (.dual 73 [(3,p 0x2e5a922d4816a3954cf2c518828c2),(1,p 0x2e5a922d4816a3933cd2c518828c2),(3,p 0x2e5a922d4816a3933cd2c518820c2),(1,p 0x172d4916a4113cd24418820c2),(2,p 0xb96a48f34b1c318818c2)] [])
theorem t19761_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,6,7,0,2] [] [] t19761 = true := by
  decide +kernel
def t19760 : CertTree := (.branch false t40061 [(2,t40062),(3,t40063),(4,t40064),(8,t40065),(9,t40066)])
theorem t19760_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,5,6,0,0,2] [] [] t19760 = true := by
  dsimp only [t19760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40061_ok,t40062_ok,t40063_ok,t40064_ok,t40065_ok,t40066_ok]
  decide +kernel
def t19759 : CertTree := (.branch false t40055 [(2,t40056),(3,t40057),(5,t40058),(8,t40059),(9,t40060)])
theorem t19759_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,5,6,0,0,2] [] [] t19759 = true := by
  dsimp only [t19759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40055_ok,t40056_ok,t40057_ok,t40058_ok,t40059_ok,t40060_ok]
  decide +kernel
def t19758 : CertTree := (.branch false t40049 [(2,t40050),(4,t40051),(5,t40052),(8,t40053),(9,t40054)])
theorem t19758_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,5,6,0,0,2] [] [] t19758 = true := by
  dsimp only [t19758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40049_ok,t40050_ok,t40051_ok,t40052_ok,t40053_ok,t40054_ok]
  decide +kernel
def t19757 : CertTree := (.conflictDup 0 3 6 8)
theorem t19757_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,5,6,0,0,2] [] [] t19757 = true := by
  decide +kernel
def t19756 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t19756_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,6,0,0,2] [7] [] t19756 = true := by
  decide +kernel
def t9078 : CertTree := (.branch false t19756 [(2,t19757),(3,t19758),(4,t19759),(5,t19760),(8,t19761),(9,t19762)])
theorem t9078_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,6,0,0,2] [] [] t9078 = true := by
  dsimp only [t9078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19756_ok,t19757_ok,t19758_ok,t19759_ok,t19760_ok,t19761_ok,t19762_ok]
  decide +kernel
end Pure12L85
