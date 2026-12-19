import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200099 : CertTree := (.conflictDup 5 8 8 10)
theorem t200099_ok : checkTreeNode 12 85 14 [3,1,0,6,11,9,7,5,13,8,2] [] [] t200099 = true := by
  decide +kernel
def t200098 : CertTree := (.conflictDup 1 4 4 6)
theorem t200098_ok : checkTreeNode 12 85 14 [3,1,13,6,11,9,7,5,0,8,2] [] [] t200098 = true := by
  decide +kernel
def t200097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200097_ok : checkTreeNode 12 85 14 [3,1,0,6,11,9,7,5,0,8,2] [13] [] t200097 = true := by
  decide +kernel
def t200096 : CertTree := (.conflictDup 5 8 8 11)
theorem t200096_ok : checkTreeNode 12 85 14 [3,1,0,6,9,11,7,5,13,8,2] [] [] t200096 = true := by
  decide +kernel
def t200095 : CertTree := (.conflictDup 0 4 5 8)
theorem t200095_ok : checkTreeNode 12 85 14 [3,1,13,6,9,11,7,5,0,8,2] [] [] t200095 = true := by
  decide +kernel
def t200094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200094_ok : checkTreeNode 12 85 14 [3,1,0,6,9,11,7,5,0,8,2] [13] [] t200094 = true := by
  decide +kernel
def t183102 : CertTree := (.conflictDup 4 6 8 11)
theorem t183102_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,8,5,12,7,2] [] [] t183102 = true := by
  decide +kernel
def t183101 : CertTree := (.conflictDup 1 3 6 8)
theorem t183101_ok : checkTreeNode 12 85 13 [3,1,12,6,11,10,8,5,0,7,2] [] [] t183101 = true := by
  decide +kernel
def t183100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183100_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,8,5,0,7,2] [12] [] t183100 = true := by
  decide +kernel
def t183099 : CertTree := (.conflictDup 4 6 8 11)
theorem t183099_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,5,12,7,2] [] [] t183099 = true := by
  decide +kernel
def t183098 : CertTree := (.conflictDup 1 3 6 8)
theorem t183098_ok : checkTreeNode 12 85 13 [3,1,12,6,10,11,8,5,0,7,2] [] [] t183098 = true := by
  decide +kernel
def t183097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183097_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,5,0,7,2] [12] [] t183097 = true := by
  decide +kernel
def t183096 : CertTree := (.conflictDup 4 6 8 10)
theorem t183096_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,10,5,12,7,2] [] [] t183096 = true := by
  decide +kernel
def t183095 : CertTree := (.conflictDup 2 4 5 7)
theorem t183095_ok : checkTreeNode 12 85 13 [3,1,12,6,11,8,10,5,0,7,2] [] [] t183095 = true := by
  decide +kernel
def t183094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183094_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,10,5,0,7,2] [12] [] t183094 = true := by
  decide +kernel
def t183093 : CertTree := (.conflictDup 3 6 6 9)
theorem t183093_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,11,5,10,7,2] [] [] t183093 = true := by
  decide +kernel
def t183092 : CertTree := (.conflictDup 1 4 8 11)
theorem t183092_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,11,5,10,7,2] [] [] t183092 = true := by
  decide +kernel
def t183091 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183091_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,11,5,10,7,2] [12] [] t183091 = true := by
  decide +kernel
def t183090 : CertTree := (.conflictDup 4 6 8 11)
theorem t183090_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,10,5,11,7,2] [] [] t183090 = true := by
  decide +kernel
def t183089 : CertTree := (.conflictDup 2 4 8 10)
theorem t183089_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,10,5,11,7,2] [] [] t183089 = true := by
  decide +kernel
def t183088 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183088_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,10,5,11,7,2] [12] [] t183088 = true := by
  decide +kernel
def t183087 : CertTree := (.conflictDup 5 7 8 11)
theorem t183087_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,10,5,12,7,2] [] [] t183087 = true := by
  decide +kernel
def t183086 : CertTree := (.conflictDup 2 5 5 8)
theorem t183086_ok : checkTreeNode 12 85 13 [3,1,12,6,8,11,10,5,0,7,2] [] [] t183086 = true := by
  decide +kernel
def t183085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183085_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,10,5,0,7,2] [12] [] t183085 = true := by
  decide +kernel
def t183084 : CertTree := (.conflictDup 5 7 8 11)
theorem t183084_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,11,5,12,7,2] [] [] t183084 = true := by
  decide +kernel
def t183083 : CertTree := (.conflictDup 0 3 6 8)
theorem t183083_ok : checkTreeNode 12 85 13 [3,1,12,6,8,10,11,5,0,7,2] [] [] t183083 = true := by
  decide +kernel
def t183082 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183082_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,11,5,0,7,2] [12] [] t183082 = true := by
  decide +kernel
def t183081 : CertTree := (.branch false t200097 [(2,t200098),(8,t200099)])
theorem t183081_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,7,5,0,8,2] [] [] t183081 = true := by
  dsimp only [t183081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200097_ok,t200098_ok,t200099_ok]
  decide +kernel
def t183080 : CertTree := (.branch false t200094 [(2,t200095),(8,t200096)])
theorem t183080_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,7,5,0,8,2] [] [] t183080 = true := by
  dsimp only [t183080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200094_ok,t200095_ok,t200096_ok]
  decide +kernel
def t183079 : CertTree := (.conflictDup 4 6 8 11)
theorem t183079_ok : checkTreeNode 12 85 13 [3,1,0,6,12,7,11,5,9,8,2] [] [] t183079 = true := by
  decide +kernel
def t183078 : CertTree := (.conflictDup 1 4 8 11)
theorem t183078_ok : checkTreeNode 12 85 13 [3,1,12,6,0,7,11,5,9,8,2] [] [] t183078 = true := by
  decide +kernel
def t183077 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183077_ok : checkTreeNode 12 85 13 [3,1,0,6,0,7,11,5,9,8,2] [12] [] t183077 = true := by
  decide +kernel
def t183076 : CertTree := (.conflictDup 4 7 7 11)
theorem t183076_ok : checkTreeNode 12 85 13 [3,1,0,6,11,7,9,5,12,8,2] [] [] t183076 = true := by
  decide +kernel
def t183075 : CertTree := (.conflictDup 0 3 5 7)
theorem t183075_ok : checkTreeNode 12 85 13 [3,1,12,6,11,7,9,5,0,8,2] [] [] t183075 = true := by
  decide +kernel
def t183074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183074_ok : checkTreeNode 12 85 13 [3,1,0,6,11,7,9,5,0,8,2] [12] [] t183074 = true := by
  decide +kernel
def t183073 : CertTree := (.conflictDup 4 6 8 11)
theorem t183073_ok : checkTreeNode 12 85 13 [3,1,0,6,7,12,11,5,9,8,2] [] [] t183073 = true := by
  decide +kernel
def t183072 : CertTree := (.conflictDup 1 4 8 11)
theorem t183072_ok : checkTreeNode 12 85 13 [3,1,12,6,7,0,11,5,9,8,2] [] [] t183072 = true := by
  decide +kernel
def t183071 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183071_ok : checkTreeNode 12 85 13 [3,1,0,6,7,0,11,5,9,8,2] [12] [] t183071 = true := by
  decide +kernel
def t183070 : CertTree := (.conflictDup 5 7 8 10)
theorem t183070_ok : checkTreeNode 12 85 13 [3,1,0,6,7,11,9,5,12,8,2] [] [] t183070 = true := by
  decide +kernel
def t183069 : CertTree := (.conflictDup 2 5 5 8)
theorem t183069_ok : checkTreeNode 12 85 13 [3,1,12,6,7,11,9,5,0,8,2] [] [] t183069 = true := by
  decide +kernel
def t183068 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183068_ok : checkTreeNode 12 85 13 [3,1,0,6,7,11,9,5,0,8,2] [12] [] t183068 = true := by
  decide +kernel
def t153027 : CertTree := (.conflictDup 5 7 8 10)
theorem t153027_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,5,11,7,2] [] [] t153027 = true := by
  decide +kernel
def t153026 : CertTree := (.branch false t183100 [(2,t183101),(8,t183102)])
theorem t153026_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,8,5,0,7,2] [] [] t153026 = true := by
  dsimp only [t153026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183100_ok,t183101_ok,t183102_ok]
  decide +kernel
def t153025 : CertTree := (.conflictDup 1 4 5 7)
theorem t153025_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,8,5,0,7,2] [] [] t153025 = true := by
  decide +kernel
def t153024 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153024_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,5,0,7,2] [11] [] t153024 = true := by
  decide +kernel
def t153023 : CertTree := (.conflictDup 3 5 7 9)
theorem t153023_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,5,11,7,2] [] [] t153023 = true := by
  decide +kernel
def t153022 : CertTree := (.branch false t183097 [(2,t183098),(8,t183099)])
theorem t153022_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,8,5,0,7,2] [] [] t153022 = true := by
  dsimp only [t153022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183097_ok,t183098_ok,t183099_ok]
  decide +kernel
def t153021 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t153021_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,8,5,0,7,2] [] [] t153021 = true := by
  decide +kernel
def t153020 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153020_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,5,0,7,2] [11] [] t153020 = true := by
  decide +kernel
def t153019 : CertTree := (.conflictDup 5 7 8 11)
theorem t153019_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,11,5,10,7,2] [] [] t153019 = true := by
  decide +kernel
def t153018 : CertTree := (.conflictDup 4 6 8 11)
theorem t153018_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,0,5,10,7,2] [] [] t153018 = true := by
  decide +kernel
def t153017 : CertTree := (.conflictDup 2 4 8 10)
theorem t153017_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,0,5,10,7,2] [] [] t153017 = true := by
  decide +kernel
def t153016 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153016_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,0,5,10,7,2] [11] [] t153016 = true := by
  decide +kernel
def t153015 : CertTree := (.conflictDup 5 7 8 10)
theorem t153015_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,5,11,7,2] [] [] t153015 = true := by
  decide +kernel
def t153014 : CertTree := (.branch false t183094 [(2,t183095),(8,t183096)])
theorem t153014_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,10,5,0,7,2] [] [] t153014 = true := by
  dsimp only [t153014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183094_ok,t183095_ok,t183096_ok]
  decide +kernel
def t153013 : CertTree := (.conflictDup 0 3 6 8)
theorem t153013_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,10,5,0,7,2] [] [] t153013 = true := by
  decide +kernel
def t153012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153012_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,5,0,7,2] [11] [] t153012 = true := by
  decide +kernel
def t153011 : CertTree := (.conflictDup 4 6 8 10)
theorem t153011_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,5,11,7,2] [] [] t153011 = true := by
  decide +kernel
def t153010 : CertTree := (.conflictDup 3 5 6 8)
theorem t153010_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,11,5,0,7,2] [] [] t153010 = true := by
  decide +kernel
def t153009 : CertTree := (.conflictDup 1 4 4 6)
theorem t153009_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,0,5,0,7,2] [] [] t153009 = true := by
  decide +kernel
def t153008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153008_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,5,0,7,2] [11] [] t153008 = true := by
  decide +kernel
def t153007 : CertTree := (.branch false t183091 [(2,t183092),(5,t183093)])
theorem t153007_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,11,5,10,7,2] [] [] t153007 = true := by
  dsimp only [t153007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183091_ok,t183092_ok,t183093_ok]
  decide +kernel
def t153006 : CertTree := (.conflictDup 4 6 8 11)
theorem t153006_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,0,5,10,7,2] [] [] t153006 = true := by
  decide +kernel
def t153005 : CertTree := (.conflictDup 2 4 8 10)
theorem t153005_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,0,5,10,7,2] [] [] t153005 = true := by
  decide +kernel
def t153004 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153004_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,0,5,10,7,2] [11] [] t153004 = true := by
  decide +kernel
def t153003 : CertTree := (.branch false t183088 [(2,t183089),(5,t183090)])
theorem t153003_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,10,5,11,7,2] [] [] t153003 = true := by
  dsimp only [t153003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183088_ok,t183089_ok,t183090_ok]
  decide +kernel
def t153002 : CertTree := (.branch false t183085 [(2,t183086),(8,t183087)])
theorem t153002_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,10,5,0,7,2] [] [] t153002 = true := by
  dsimp only [t153002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183085_ok,t183086_ok,t183087_ok]
  decide +kernel
def t153001 : CertTree := (.conflictDup 0 3 6 8)
theorem t153001_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,10,5,0,7,2] [] [] t153001 = true := by
  decide +kernel
def t153000 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t153000_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,10,5,0,7,2] [11] [] t153000 = true := by
  decide +kernel
def t152999 : CertTree := (.conflictDup 4 6 8 10)
theorem t152999_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,0,5,11,7,2] [] [] t152999 = true := by
  decide +kernel
def t152998 : CertTree := (.branch false t183082 [(2,t183083),(8,t183084)])
theorem t152998_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,11,5,0,7,2] [] [] t152998 = true := by
  dsimp only [t152998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183082_ok,t183083_ok,t183084_ok]
  decide +kernel
def t152997 : CertTree := (.conflictDup 1 4 4 6)
theorem t152997_ok : checkTreeNode 12 85 12 [3,1,11,6,8,10,0,5,0,7,2] [] [] t152997 = true := by
  decide +kernel
def t152996 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152996_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,0,5,0,7,2] [11] [] t152996 = true := by
  decide +kernel
def t152995 : CertTree := (.conflictDup 5 8 8 11)
theorem t152995_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,7,5,11,8,2] [] [] t152995 = true := by
  decide +kernel
def t152994 : CertTree := (.advance 6 8 t183081)
theorem t152994_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,7,5,0,8,2] [] [] t152994 = true := by
  dsimp only [t152994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183081_ok]
  decide +kernel
def t152993 : CertTree := (.conflictDup 1 3 6 8)
theorem t152993_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,7,5,0,8,2] [] [] t152993 = true := by
  decide +kernel
def t152992 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152992_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,7,5,0,8,2] [11] [] t152992 = true := by
  decide +kernel
def t152991 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t152991_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,7,5,11,8,2] [] [] t152991 = true := by
  decide +kernel
def t152990 : CertTree := (.advance 6 8 t183080)
theorem t152990_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,7,5,0,8,2] [] [] t152990 = true := by
  dsimp only [t152990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183080_ok]
  decide +kernel
def t152989 : CertTree := (.conflictDup 1 3 6 8)
theorem t152989_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,7,5,0,8,2] [] [] t152989 = true := by
  decide +kernel
def t152988 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152988_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,7,5,0,8,2] [11] [] t152988 = true := by
  decide +kernel
def t152987 : CertTree := (.branch false t183077 [(2,t183078),(4,t183079)])
theorem t152987_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,11,5,9,8,2] [] [] t152987 = true := by
  dsimp only [t152987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183077_ok,t183078_ok,t183079_ok]
  decide +kernel
def t152986 : CertTree := (.conflictDup 3 5 8 10)
theorem t152986_ok : checkTreeNode 12 85 12 [3,1,0,6,11,7,0,5,9,8,2] [] [] t152986 = true := by
  decide +kernel
def t152985 : CertTree := (.conflictDup 2 4 8 10)
theorem t152985_ok : checkTreeNode 12 85 12 [3,1,11,6,0,7,0,5,9,8,2] [] [] t152985 = true := by
  decide +kernel
def t152984 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152984_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,0,5,9,8,2] [11] [] t152984 = true := by
  decide +kernel
def t152983 : CertTree := (.conflictDup 5 8 8 11)
theorem t152983_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,9,5,11,8,2] [] [] t152983 = true := by
  decide +kernel
def t152982 : CertTree := (.branch false t183074 [(2,t183075),(8,t183076)])
theorem t152982_ok : checkTreeNode 12 85 12 [3,1,0,6,11,7,9,5,0,8,2] [] [] t152982 = true := by
  dsimp only [t152982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183074_ok,t183075_ok,t183076_ok]
  decide +kernel
def t152981 : CertTree := (.conflictDup 0 4 5 8)
theorem t152981_ok : checkTreeNode 12 85 12 [3,1,11,6,0,7,9,5,0,8,2] [] [] t152981 = true := by
  decide +kernel
def t152980 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152980_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,9,5,0,8,2] [11] [] t152980 = true := by
  decide +kernel
def t152979 : CertTree := (.conflictDup 4 6 7 9)
theorem t152979_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,0,5,11,8,2] [] [] t152979 = true := by
  decide +kernel
def t152978 : CertTree := (.conflictDup 4 6 6 8)
theorem t152978_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,11,5,0,8,2] [] [] t152978 = true := by
  decide +kernel
def t152977 : CertTree := (.conflictDup 0 3 3 5)
theorem t152977_ok : checkTreeNode 12 85 12 [3,1,11,6,9,7,0,5,0,8,2] [] [] t152977 = true := by
  decide +kernel
def t152976 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152976_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,0,5,0,8,2] [11] [] t152976 = true := by
  decide +kernel
def t152975 : CertTree := (.conflictDup 5 7 8 10)
theorem t152975_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,11,5,8,10,2] [] [] t152975 = true := by
  decide +kernel
def t152974 : CertTree := (.conflictDup 1 3 9 11)
theorem t152974_ok : checkTreeNode 12 85 12 [3,1,11,6,9,7,0,5,8,10,2] [] [] t152974 = true := by
  decide +kernel
def t152973 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152973_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,0,5,8,10,2] [11] [] t152973 = true := by
  decide +kernel
def t152972 : CertTree := (.branch false t183071 [(2,t183072),(5,t183073)])
theorem t152972_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,11,5,9,8,2] [] [] t152972 = true := by
  dsimp only [t152972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183071_ok,t183072_ok,t183073_ok]
  decide +kernel
def t152971 : CertTree := (.conflictDup 3 6 7 11)
theorem t152971_ok : checkTreeNode 12 85 12 [3,1,0,6,7,11,0,5,9,8,2] [] [] t152971 = true := by
  decide +kernel
def t152970 : CertTree := (.conflictDup 2 4 8 10)
theorem t152970_ok : checkTreeNode 12 85 12 [3,1,11,6,7,0,0,5,9,8,2] [] [] t152970 = true := by
  decide +kernel
def t152969 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t152969_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,0,5,9,8,2] [11] [] t152969 = true := by
  decide +kernel
def t152968 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t152968_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,9,5,11,8,2] [] [] t152968 = true := by
  decide +kernel
def t152967 : CertTree := (.branch false t183068 [(2,t183069),(8,t183070)])
theorem t152967_ok : checkTreeNode 12 85 12 [3,1,0,6,7,11,9,5,0,8,2] [] [] t152967 = true := by
  dsimp only [t152967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183068_ok,t183069_ok,t183070_ok]
  decide +kernel
def t152966 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t152966_ok : checkTreeNode 12 85 12 [3,1,11,6,7,0,9,5,0,8,2] [] [] t152966 = true := by
  decide +kernel
def t152965 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152965_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,9,5,0,8,2] [11] [] t152965 = true := by
  decide +kernel
def t152964 : CertTree := (.conflictDup 4 6 7 9)
theorem t152964_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,0,5,11,8,2] [] [] t152964 = true := by
  decide +kernel
def t152963 : CertTree := (.conflictDup 4 6 6 8)
theorem t152963_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,11,5,0,8,2] [] [] t152963 = true := by
  decide +kernel
def t152962 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t152962_ok : checkTreeNode 12 85 12 [3,1,11,6,7,9,0,5,0,8,2] [] [] t152962 = true := by
  decide +kernel
def t152961 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152961_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,0,5,0,8,2] [11] [] t152961 = true := by
  decide +kernel
def t113365 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t113365_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,5,10,7,2] [] [] t113365 = true := by
  decide +kernel
def t113364 : CertTree := (.branch false t153024 [(2,t153025),(4,t153026),(8,t153027)])
theorem t113364_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,8,5,0,7,2] [] [] t113364 = true := by
  dsimp only [t113364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153024_ok,t153025_ok,t153026_ok,t153027_ok]
  decide +kernel
def t113363 : CertTree := (.branch false t153020 [(2,t153021),(5,t153022),(8,t153023)])
theorem t113363_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,8,5,0,7,2] [] [] t113363 = true := by
  dsimp only [t113363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153020_ok,t153021_ok,t153022_ok,t153023_ok]
  decide +kernel
def t113362 : CertTree := (.dual 5 [(1,p 0x5ca4a07962948),(3,p 0x1a294a)] [])
theorem t113362_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,8,5,0,7,2] [] [] t113362 = true := by
  decide +kernel
def t113361 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113361_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,5,0,7,2] [10] [] t113361 = true := by
  decide +kernel
def t113360 : CertTree := (.branch false t153016 [(2,t153017),(4,t153018),(6,t153019)])
theorem t113360_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,5,10,7,2] [] [] t113360 = true := by
  dsimp only [t113360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153016_ok,t153017_ok,t153018_ok,t153019_ok]
  decide +kernel
def t113359 : CertTree := (.branch false t153012 [(2,t153013),(4,t153014),(8,t153015)])
theorem t113359_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,5,0,7,2] [] [] t113359 = true := by
  dsimp only [t113359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153012_ok,t153013_ok,t153014_ok,t153015_ok]
  decide +kernel
def t113358 : CertTree := (.branch false t153008 [(2,t153009),(6,t153010),(8,t153011)])
theorem t113358_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,5,0,7,2] [] [] t113358 = true := by
  dsimp only [t113358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153008_ok,t153009_ok,t153010_ok,t153011_ok]
  decide +kernel
def t113357 : CertTree := (.dual 3 [(1,p 0xa9294111ce61a2948)] [])
theorem t113357_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,5,0,7,2] [] [] t113357 = true := by
  decide +kernel
def t113356 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113356_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,5,0,7,2] [10] [] t113356 = true := by
  decide +kernel
def t113355 : CertTree := (.branch false t153004 [(2,t153005),(5,t153006),(6,t153007)])
theorem t113355_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,5,10,7,2] [] [] t113355 = true := by
  dsimp only [t113355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153004_ok,t153005_ok,t153006_ok,t153007_ok]
  decide +kernel
def t113354 : CertTree := (.branch false t153000 [(2,t153001),(5,t153002),(8,t153003)])
theorem t113354_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,10,5,0,7,2] [] [] t113354 = true := by
  dsimp only [t113354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153000_ok,t153001_ok,t153002_ok,t153003_ok]
  decide +kernel
def t113353 : CertTree := (.branch false t152996 [(2,t152997),(6,t152998),(8,t152999)])
theorem t113353_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,0,5,0,7,2] [] [] t113353 = true := by
  dsimp only [t113353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152996_ok,t152997_ok,t152998_ok,t152999_ok]
  decide +kernel
def t113352 : CertTree := (.conflictDup 0 3 3 5)
theorem t113352_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,0,5,0,7,2] [] [] t113352 = true := by
  decide +kernel
def t113351 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113351_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,5,0,7,2] [10] [] t113351 = true := by
  decide +kernel
def t113350 : CertTree := (.conflictDup 5 7 8 11)
theorem t113350_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,5,7,9,2] [] [] t113350 = true := by
  decide +kernel
def t113349 : CertTree := (.conflictDup 4 6 8 11)
theorem t113349_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,5,7,9,2] [] [] t113349 = true := by
  decide +kernel
def t113348 : CertTree := (.conflictDup 1 3 9 11)
theorem t113348_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,5,7,9,2] [] [] t113348 = true := by
  decide +kernel
def t113347 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113347_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,5,7,9,2] [10] [] t113347 = true := by
  decide +kernel
def t113346 : CertTree := (.conflictDup 7 9 9 11)
theorem t113346_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,5,7,10,2] [] [] t113346 = true := by
  decide +kernel
def t113345 : CertTree := (.conflictDup 3 5 6 8)
theorem t113345_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,10,5,7,0,2] [] [] t113345 = true := by
  decide +kernel
def t113344 : CertTree := (.conflictDup 1 4 4 6)
theorem t113344_ok : checkTreeNode 12 85 11 [3,1,10,6,9,8,0,5,7,0,2] [] [] t113344 = true := by
  decide +kernel
def t113343 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113343_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,5,7,0,2] [10] [] t113343 = true := by
  decide +kernel
def t113342 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t113342_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,10,5,7,9,2] [] [] t113342 = true := by
  decide +kernel
def t113341 : CertTree := (.conflictDup 4 6 8 11)
theorem t113341_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,0,5,7,9,2] [] [] t113341 = true := by
  decide +kernel
def t113340 : CertTree := (.conflictDup 1 3 9 11)
theorem t113340_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,0,5,7,9,2] [] [] t113340 = true := by
  decide +kernel
def t113339 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113339_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,0,5,7,9,2] [10] [] t113339 = true := by
  decide +kernel
def t113338 : CertTree := (.conflictDup 7 9 9 11)
theorem t113338_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,5,7,10,2] [] [] t113338 = true := by
  decide +kernel
def t113337 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113337_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,10,5,7,0,2] [] [] t113337 = true := by
  decide +kernel
def t113336 : CertTree := (.conflictDup 1 4 4 6)
theorem t113336_ok : checkTreeNode 12 85 11 [3,1,10,6,8,9,0,5,7,0,2] [] [] t113336 = true := by
  decide +kernel
def t113335 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113335_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,5,7,0,2] [10] [] t113335 = true := by
  decide +kernel
def t113334 : CertTree := (.branch false t152992 [(2,t152993),(4,t152994),(8,t152995)])
theorem t113334_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,7,5,0,8,2] [] [] t113334 = true := by
  dsimp only [t113334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152992_ok,t152993_ok,t152994_ok,t152995_ok]
  decide +kernel
def t113333 : CertTree := (.branch false t152988 [(2,t152989),(5,t152990),(8,t152991)])
theorem t113333_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,7,5,0,8,2] [] [] t113333 = true := by
  dsimp only [t113333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152988_ok,t152989_ok,t152990_ok,t152991_ok]
  decide +kernel
def t113332 : CertTree := (.conflictDup 5 7 7 9)
theorem t113332_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,7,5,10,9,2] [] [] t113332 = true := by
  decide +kernel
def t113331 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t113331_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,7,5,0,9,2] [] [] t113331 = true := by
  decide +kernel
def t113330 : CertTree := (.conflictDup 1 3 9 11)
theorem t113330_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,7,5,0,9,2] [] [] t113330 = true := by
  decide +kernel
def t113329 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t113329_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,7,5,0,9,2] [10] [] t113329 = true := by
  decide +kernel
def t113328 : CertTree := (.branch false t152984 [(2,t152985),(4,t152986),(6,t152987)])
theorem t113328_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,0,5,9,8,2] [] [] t113328 = true := by
  dsimp only [t113328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152984_ok,t152985_ok,t152986_ok,t152987_ok]
  decide +kernel
def t113327 : CertTree := (.branch false t152980 [(2,t152981),(4,t152982),(8,t152983)])
theorem t113327_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,9,5,0,8,2] [] [] t113327 = true := by
  dsimp only [t113327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152980_ok,t152981_ok,t152982_ok,t152983_ok]
  decide +kernel
def t113326 : CertTree := (.branch false t152976 [(2,t152977),(6,t152978),(8,t152979)])
theorem t113326_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,0,5,0,8,2] [] [] t113326 = true := by
  dsimp only [t113326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152976_ok,t152977_ok,t152978_ok,t152979_ok]
  decide +kernel
def t113325 : CertTree := (.conflictDup 5 7 8 10)
theorem t113325_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,10,5,8,9,2] [] [] t113325 = true := by
  decide +kernel
def t113324 : CertTree := (.conflictDup 4 6 8 10)
theorem t113324_ok : checkTreeNode 12 85 11 [3,1,0,6,10,7,0,5,8,9,2] [] [] t113324 = true := by
  decide +kernel
def t113323 : CertTree := (.conflictDup 1 3 9 11)
theorem t113323_ok : checkTreeNode 12 85 11 [3,1,10,6,0,7,0,5,8,9,2] [] [] t113323 = true := by
  decide +kernel
def t113322 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113322_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,0,5,8,9,2] [10] [] t113322 = true := by
  decide +kernel
def t113321 : CertTree := (.branch false t152973 [(2,t152974),(6,t152975)])
theorem t113321_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,0,5,8,10,2] [] [] t113321 = true := by
  dsimp only [t113321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152973_ok,t152974_ok,t152975_ok]
  decide +kernel
def t113320 : CertTree := (.conflictDup 3 5 6 8)
theorem t113320_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,10,5,8,0,2] [] [] t113320 = true := by
  decide +kernel
def t113319 : CertTree := (.conflictDup 2 4 4 6)
theorem t113319_ok : checkTreeNode 12 85 11 [3,1,10,6,9,7,0,5,8,0,2] [] [] t113319 = true := by
  decide +kernel
def t113318 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113318_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,0,5,8,0,2] [10] [] t113318 = true := by
  decide +kernel
def t113317 : CertTree := (.conflictDup 5 7 7 9)
theorem t113317_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,8,5,10,9,2] [] [] t113317 = true := by
  decide +kernel
def t113316 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t113316_ok : checkTreeNode 12 85 11 [3,1,0,6,10,7,8,5,0,9,2] [] [] t113316 = true := by
  decide +kernel
def t113315 : CertTree := (.conflictDup 1 3 9 11)
theorem t113315_ok : checkTreeNode 12 85 11 [3,1,10,6,0,7,8,5,0,9,2] [] [] t113315 = true := by
  decide +kernel
def t113314 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t113314_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,8,5,0,9,2] [10] [] t113314 = true := by
  decide +kernel
def t113313 : CertTree := (.conflictDup 3 6 8 11)
theorem t113313_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,0,5,10,9,2] [] [] t113313 = true := by
  decide +kernel
def t113312 : CertTree := (.conflictDup 4 6 6 8)
theorem t113312_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,10,5,0,9,2] [] [] t113312 = true := by
  decide +kernel
def t113311 : CertTree := (.conflictDup 1 3 9 11)
theorem t113311_ok : checkTreeNode 12 85 11 [3,1,10,6,8,7,0,5,0,9,2] [] [] t113311 = true := by
  decide +kernel
def t113310 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t113310_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,0,5,0,9,2] [10] [] t113310 = true := by
  decide +kernel
def t113309 : CertTree := (.branch false t152969 [(2,t152970),(5,t152971),(6,t152972)])
theorem t113309_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,0,5,9,8,2] [] [] t113309 = true := by
  dsimp only [t113309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152969_ok,t152970_ok,t152971_ok,t152972_ok]
  decide +kernel
def t113308 : CertTree := (.branch false t152965 [(2,t152966),(5,t152967),(8,t152968)])
theorem t113308_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,9,5,0,8,2] [] [] t113308 = true := by
  dsimp only [t113308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152965_ok,t152966_ok,t152967_ok,t152968_ok]
  decide +kernel
def t113307 : CertTree := (.branch false t152961 [(2,t152962),(6,t152963),(8,t152964)])
theorem t113307_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,0,5,0,8,2] [] [] t113307 = true := by
  dsimp only [t113307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152961_ok,t152962_ok,t152963_ok,t152964_ok]
  decide +kernel
def t113306 : CertTree := (.conflictDup 3 6 8 11)
theorem t113306_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,5,10,9,2] [] [] t113306 = true := by
  decide +kernel
def t113305 : CertTree := (.conflictDup 4 6 6 8)
theorem t113305_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,10,5,0,9,2] [] [] t113305 = true := by
  decide +kernel
def t113304 : CertTree := (.conflictDup 1 3 9 11)
theorem t113304_ok : checkTreeNode 12 85 11 [3,1,10,6,7,8,0,5,0,9,2] [] [] t113304 = true := by
  decide +kernel
def t113303 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t113303_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,5,0,9,2] [10] [] t113303 = true := by
  decide +kernel
def t113302 : CertTree := (.conflictDup 3 6 8 11)
theorem t113302_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,5,9,10,2] [] [] t113302 = true := by
  decide +kernel
def t113301 : CertTree := (.conflictDup 4 6 6 8)
theorem t113301_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,10,5,9,0,2] [] [] t113301 = true := by
  decide +kernel
def t113300 : CertTree := (.conflictDup 0 3 7 9)
theorem t113300_ok : checkTreeNode 12 85 11 [3,1,10,6,7,8,0,5,9,0,2] [] [] t113300 = true := by
  decide +kernel
def t113299 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113299_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,5,9,0,2] [10] [] t113299 = true := by
  decide +kernel
def t74571 : CertTree := (.branch false t113361 [(2,t113362),(4,t113363),(5,t113364),(8,t113365)])
theorem t74571_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,5,0,7,2] [] [] t74571 = true := by
  dsimp only [t74571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113361_ok,t113362_ok,t113363_ok,t113364_ok,t113365_ok]
  decide +kernel
def t74570 : CertTree := (.branch false t113356 [(2,t113357),(4,t113358),(6,t113359),(8,t113360)])
theorem t74570_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,5,0,7,2] [] [] t74570 = true := by
  dsimp only [t74570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113356_ok,t113357_ok,t113358_ok,t113359_ok,t113360_ok]
  decide +kernel
def t74569 : CertTree := (.branch false t113351 [(2,t113352),(5,t113353),(6,t113354),(8,t113355)])
theorem t74569_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,5,0,7,2] [] [] t74569 = true := by
  dsimp only [t74569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113351_ok,t113352_ok,t113353_ok,t113354_ok,t113355_ok]
  decide +kernel
def t74568 : CertTree := (.branch false t113347 [(2,t113348),(4,t113349),(6,t113350)])
theorem t74568_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,5,7,9,2] [] [] t74568 = true := by
  dsimp only [t74568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113347_ok,t113348_ok,t113349_ok,t113350_ok]
  decide +kernel
def t74567 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74567_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,9,5,7,0,2] [] [] t74567 = true := by
  decide +kernel
def t74566 : CertTree := (.branch false t113343 [(2,t113344),(6,t113345),(9,t113346)])
theorem t74566_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,0,5,7,0,2] [] [] t74566 = true := by
  dsimp only [t74566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113343_ok,t113344_ok,t113345_ok,t113346_ok]
  decide +kernel
def t74565 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t74565_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,0,5,7,0,2] [] [] t74565 = true := by
  decide +kernel
def t74564 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74564_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,5,7,0,2] [9] [] t74564 = true := by
  decide +kernel
def t74563 : CertTree := (.branch false t113339 [(2,t113340),(5,t113341),(6,t113342)])
theorem t74563_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,5,7,9,2] [] [] t74563 = true := by
  dsimp only [t74563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113339_ok,t113340_ok,t113341_ok,t113342_ok]
  decide +kernel
def t74562 : CertTree := (.conflictDup 3 5 6 8)
theorem t74562_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,9,5,7,0,2] [] [] t74562 = true := by
  decide +kernel
def t74561 : CertTree := (.branch false t113335 [(2,t113336),(6,t113337),(9,t113338)])
theorem t74561_ok : checkTreeNode 12 85 10 [3,1,0,6,8,9,0,5,7,0,2] [] [] t74561 = true := by
  dsimp only [t74561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113335_ok,t113336_ok,t113337_ok,t113338_ok]
  decide +kernel
def t74560 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74560_ok : checkTreeNode 12 85 10 [3,1,9,6,8,0,0,5,7,0,2] [] [] t74560 = true := by
  decide +kernel
def t74559 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74559_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,5,7,0,2] [9] [] t74559 = true := by
  decide +kernel
def t74558 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t74558_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,7,5,9,8,2] [] [] t74558 = true := by
  decide +kernel
def t74557 : CertTree := (.advance 9 11 t113334)
theorem t74557_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,7,5,0,8,2] [] [] t74557 = true := by
  dsimp only [t74557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113334_ok]
  decide +kernel
def t74556 : CertTree := (.advance 9 11 t113333)
theorem t74556_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,7,5,0,8,2] [] [] t74556 = true := by
  dsimp only [t74556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113333_ok]
  decide +kernel
def t74555 : CertTree := (.conflictDup 1 3 9 11)
theorem t74555_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,7,5,0,8,2] [] [] t74555 = true := by
  decide +kernel
def t74554 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74554_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,7,5,0,8,2] [9] [] t74554 = true := by
  decide +kernel
def t74553 : CertTree := (.branch false t113329 [(2,t113330),(4,t113331),(8,t113332)])
theorem t74553_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,7,5,0,9,2] [] [] t74553 = true := by
  dsimp only [t74553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113329_ok,t113330_ok,t113331_ok,t113332_ok]
  decide +kernel
def t74552 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74552_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,7,5,9,0,2] [] [] t74552 = true := by
  decide +kernel
def t74551 : CertTree := (.conflictDup 3 5 5 7)
theorem t74551_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,7,5,0,0,2] [] [] t74551 = true := by
  decide +kernel
def t74550 : CertTree := (.conflictDup 2 4 5 7)
theorem t74550_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,7,5,0,0,2] [] [] t74550 = true := by
  decide +kernel
def t74549 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74549_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,7,5,0,0,2] [9] [] t74549 = true := by
  decide +kernel
def t74548 : CertTree := (.advance 9 11 t113328)
theorem t74548_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,5,9,8,2] [] [] t74548 = true := by
  dsimp only [t74548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113328_ok]
  decide +kernel
def t74547 : CertTree := (.advance 9 11 t113327)
theorem t74547_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,9,5,0,8,2] [] [] t74547 = true := by
  dsimp only [t74547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113327_ok]
  decide +kernel
def t74546 : CertTree := (.advance 9 11 t113326)
theorem t74546_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,0,5,0,8,2] [] [] t74546 = true := by
  dsimp only [t74546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113326_ok]
  decide +kernel
def t74545 : CertTree := (.conflictDup 1 3 9 11)
theorem t74545_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,0,5,0,8,2] [] [] t74545 = true := by
  decide +kernel
def t74544 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74544_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,5,0,8,2] [9] [] t74544 = true := by
  decide +kernel
def t74543 : CertTree := (.branch false t113322 [(2,t113323),(4,t113324),(6,t113325)])
theorem t74543_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,5,8,9,2] [] [] t74543 = true := by
  dsimp only [t74543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113322_ok,t113323_ok,t113324_ok,t113325_ok]
  decide +kernel
def t74542 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74542_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,9,5,8,0,2] [] [] t74542 = true := by
  decide +kernel
def t74541 : CertTree := (.branch false t113318 [(2,t113319),(6,t113320),(9,t113321)])
theorem t74541_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,0,5,8,0,2] [] [] t74541 = true := by
  dsimp only [t74541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113318_ok,t113319_ok,t113320_ok,t113321_ok]
  decide +kernel
def t74540 : CertTree := (.conflictDup 0 3 7 9)
theorem t74540_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,0,5,8,0,2] [] [] t74540 = true := by
  decide +kernel
def t74539 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74539_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,5,8,0,2] [9] [] t74539 = true := by
  decide +kernel
def t74538 : CertTree := (.branch false t113314 [(2,t113315),(4,t113316),(8,t113317)])
theorem t74538_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,8,5,0,9,2] [] [] t74538 = true := by
  dsimp only [t74538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113314_ok,t113315_ok,t113316_ok,t113317_ok]
  decide +kernel
def t74537 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74537_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,8,5,9,0,2] [] [] t74537 = true := by
  decide +kernel
def t74536 : CertTree := (.conflictDup 3 5 5 7)
theorem t74536_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,8,5,0,0,2] [] [] t74536 = true := by
  decide +kernel
def t74535 : CertTree := (.conflictDup 0 3 6 8)
theorem t74535_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,8,5,0,0,2] [] [] t74535 = true := by
  decide +kernel
def t74534 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74534_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,8,5,0,0,2] [9] [] t74534 = true := by
  decide +kernel
def t74533 : CertTree := (.branch false t113310 [(2,t113311),(6,t113312),(8,t113313)])
theorem t74533_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,0,5,0,9,2] [] [] t74533 = true := by
  dsimp only [t74533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113310_ok,t113311_ok,t113312_ok,t113313_ok]
  decide +kernel
def t74532 : CertTree := (.conflictDup 3 5 7 9)
theorem t74532_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,0,5,9,0,2] [] [] t74532 = true := by
  decide +kernel
def t74531 : CertTree := (.conflictDup 3 5 6 8)
theorem t74531_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,9,5,0,0,2] [] [] t74531 = true := by
  decide +kernel
def t74530 : CertTree := (.conflictDup 2 4 4 6)
theorem t74530_ok : checkTreeNode 12 85 10 [3,1,9,6,8,7,0,5,0,0,2] [] [] t74530 = true := by
  decide +kernel
def t74529 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74529_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,0,5,0,0,2] [9] [] t74529 = true := by
  decide +kernel
def t74528 : CertTree := (.advance 9 11 t113309)
theorem t74528_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,0,5,9,8,2] [] [] t74528 = true := by
  dsimp only [t74528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113309_ok]
  decide +kernel
def t74527 : CertTree := (.advance 9 11 t113308)
theorem t74527_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,9,5,0,8,2] [] [] t74527 = true := by
  dsimp only [t74527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113308_ok]
  decide +kernel
def t74526 : CertTree := (.advance 9 11 t113307)
theorem t74526_ok : checkTreeNode 12 85 10 [3,1,0,6,7,9,0,5,0,8,2] [] [] t74526 = true := by
  dsimp only [t74526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113307_ok]
  decide +kernel
def t74525 : CertTree := (.conflictDup 1 3 9 11)
theorem t74525_ok : checkTreeNode 12 85 10 [3,1,9,6,7,0,0,5,0,8,2] [] [] t74525 = true := by
  decide +kernel
def t74524 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t74524_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,0,5,0,8,2] [9] [] t74524 = true := by
  decide +kernel
def t74523 : CertTree := (.branch false t113303 [(2,t113304),(6,t113305),(8,t113306)])
theorem t74523_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,0,5,0,9,2] [] [] t74523 = true := by
  dsimp only [t74523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113303_ok,t113304_ok,t113305_ok,t113306_ok]
  decide +kernel
def t74522 : CertTree := (.branch false t113299 [(2,t113300),(6,t113301),(9,t113302)])
theorem t74522_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,0,5,9,0,2] [] [] t74522 = true := by
  dsimp only [t74522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113299_ok,t113300_ok,t113301_ok,t113302_ok]
  decide +kernel
def t74521 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t74521_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,9,5,0,0,2] [] [] t74521 = true := by
  decide +kernel
def t74520 : CertTree := (.conflictDup 2 4 4 6)
theorem t74520_ok : checkTreeNode 12 85 10 [3,1,9,6,7,8,0,5,0,0,2] [] [] t74520 = true := by
  decide +kernel
def t74519 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74519_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,0,5,0,0,2] [9] [] t74519 = true := by
  decide +kernel
def t40131 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t40131_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,5,8,7,2] [] [] t40131 = true := by
  decide +kernel
def t40130 : CertTree := (.advance 9 11 t74571)
theorem t40130_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,8,5,0,7,2] [] [] t40130 = true := by
  dsimp only [t40130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74571_ok]
  decide +kernel
def t40129 : CertTree := (.advance 9 11 t74570)
theorem t40129_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,0,5,0,7,2] [] [] t40129 = true := by
  dsimp only [t40129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74570_ok]
  decide +kernel
def t40128 : CertTree := (.advance 9 11 t74569)
theorem t40128_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,0,5,0,7,2] [] [] t40128 = true := by
  dsimp only [t40128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74569_ok]
  decide +kernel
def t40127 : CertTree := (.conflictDup 1 3 9 11)
theorem t40127_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,0,5,0,7,2] [] [] t40127 = true := by
  decide +kernel
def t40126 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t40126_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,5,0,7,2] [8] [] t40126 = true := by
  decide +kernel
def t40125 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] [])
theorem t40125_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,5,7,8,2] [] [] t40125 = true := by
  decide +kernel
def t40124 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40124_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,8,5,7,0,2] [] [] t40124 = true := by
  decide +kernel
def t40123 : CertTree := (.branch false t74564 [(2,t74565),(4,t74566),(6,t74567),(9,t74568)])
theorem t40123_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,0,5,7,0,2] [] [] t40123 = true := by
  dsimp only [t40123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74564_ok,t74565_ok,t74566_ok,t74567_ok,t74568_ok]
  decide +kernel
def t40122 : CertTree := (.branch false t74559 [(2,t74560),(5,t74561),(6,t74562),(9,t74563)])
theorem t40122_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,0,5,7,0,2] [] [] t40122 = true := by
  dsimp only [t40122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74559_ok,t74560_ok,t74561_ok,t74562_ok,t74563_ok]
  decide +kernel
def t40121 : CertTree := (.conflictDup 0 3 7 9)
theorem t40121_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,0,5,7,0,2] [] [] t40121 = true := by
  decide +kernel
def t40120 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t40120_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,5,7,0,2] [8] [] t40120 = true := by
  decide +kernel
def t40119 : CertTree := (.branch false t74554 [(2,t74555),(4,t74556),(5,t74557),(8,t74558)])
theorem t40119_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,7,5,0,8,2] [] [] t40119 = true := by
  dsimp only [t40119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74554_ok,t74555_ok,t74556_ok,t74557_ok,t74558_ok]
  decide +kernel
def t40118 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40118_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,7,5,8,0,2] [] [] t40118 = true := by
  decide +kernel
def t40117 : CertTree := (.branch false t74549 [(2,t74550),(4,t74551),(8,t74552),(9,t74553)])
theorem t40117_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,7,5,0,0,2] [] [] t40117 = true := by
  dsimp only [t40117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74549_ok,t74550_ok,t74551_ok,t74552_ok,t74553_ok]
  decide +kernel
def t40116 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40116_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,7,5,0,0,2] [] [] t40116 = true := by
  decide +kernel
def t40115 : CertTree := (.conflictDup 0 3 6 8)
theorem t40115_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,7,5,0,0,2] [] [] t40115 = true := by
  decide +kernel
def t40114 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40114_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,7,5,0,0,2] [8] [] t40114 = true := by
  decide +kernel
def t40113 : CertTree := (.branch false t74544 [(2,t74545),(4,t74546),(6,t74547),(8,t74548)])
theorem t40113_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,0,5,0,8,2] [] [] t40113 = true := by
  dsimp only [t40113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74544_ok,t74545_ok,t74546_ok,t74547_ok,t74548_ok]
  decide +kernel
def t40112 : CertTree := (.branch false t74539 [(2,t74540),(4,t74541),(6,t74542),(9,t74543)])
theorem t40112_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,0,5,8,0,2] [] [] t40112 = true := by
  dsimp only [t40112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74539_ok,t74540_ok,t74541_ok,t74542_ok,t74543_ok]
  decide +kernel
def t40111 : CertTree := (.branch false t74534 [(2,t74535),(4,t74536),(8,t74537),(9,t74538)])
theorem t40111_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,8,5,0,0,2] [] [] t40111 = true := by
  dsimp only [t40111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74534_ok,t74535_ok,t74536_ok,t74537_ok,t74538_ok]
  decide +kernel
def t40110 : CertTree := (.branch false t74529 [(2,t74530),(6,t74531),(8,t74532),(9,t74533)])
theorem t40110_ok : checkTreeNode 12 85 9 [3,1,0,6,8,7,0,5,0,0,2] [] [] t40110 = true := by
  dsimp only [t40110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74529_ok,t74530_ok,t74531_ok,t74532_ok,t74533_ok]
  decide +kernel
def t40109 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t40109_ok : checkTreeNode 12 85 9 [3,1,8,6,0,7,0,5,0,0,2] [] [] t40109 = true := by
  decide +kernel
def t40108 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40108_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,0,5,0,0,2] [8] [] t40108 = true := by
  decide +kernel
def t40107 : CertTree := (.branch false t74524 [(2,t74525),(5,t74526),(6,t74527),(8,t74528)])
theorem t40107_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,0,5,0,8,2] [] [] t40107 = true := by
  dsimp only [t40107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74524_ok,t74525_ok,t74526_ok,t74527_ok,t74528_ok]
  decide +kernel
def t40106 : CertTree := (.conflictDup 3 5 7 9)
theorem t40106_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,0,5,8,0,2] [] [] t40106 = true := by
  decide +kernel
def t40105 : CertTree := (.conflictDup 3 5 6 8)
theorem t40105_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,8,5,0,0,2] [] [] t40105 = true := by
  decide +kernel
def t40104 : CertTree := (.branch false t74519 [(2,t74520),(6,t74521),(8,t74522),(9,t74523)])
theorem t40104_ok : checkTreeNode 12 85 9 [3,1,0,6,7,8,0,5,0,0,2] [] [] t40104 = true := by
  dsimp only [t40104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74519_ok,t74520_ok,t74521_ok,t74522_ok,t74523_ok]
  decide +kernel
def t40103 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t40103_ok : checkTreeNode 12 85 9 [3,1,8,6,7,0,0,5,0,0,2] [] [] t40103 = true := by
  decide +kernel
def t40102 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t40102_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,0,5,0,0,2] [8] [] t40102 = true := by
  decide +kernel
def t19783 : CertTree := (.branch false t40126 [(2,t40127),(4,t40128),(5,t40129),(6,t40130),(8,t40131)])
theorem t19783_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,5,0,7,2] [] [] t19783 = true := by
  dsimp only [t19783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40126_ok,t40127_ok,t40128_ok,t40129_ok,t40130_ok,t40131_ok]
  decide +kernel
def t19782 : CertTree := (.branch false t40120 [(2,t40121),(4,t40122),(5,t40123),(6,t40124),(9,t40125)])
theorem t19782_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,5,7,0,2] [] [] t19782 = true := by
  dsimp only [t19782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40120_ok,t40121_ok,t40122_ok,t40123_ok,t40124_ok,t40125_ok]
  decide +kernel
def t19781 : CertTree := (.branch false t40114 [(2,t40115),(4,t40116),(5,t40117),(8,t40118),(9,t40119)])
theorem t19781_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,7,5,0,0,2] [] [] t19781 = true := by
  dsimp only [t19781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40114_ok,t40115_ok,t40116_ok,t40117_ok,t40118_ok,t40119_ok]
  decide +kernel
def t19780 : CertTree := (.branch false t40108 [(2,t40109),(4,t40110),(6,t40111),(8,t40112),(9,t40113)])
theorem t19780_ok : checkTreeNode 12 85 8 [3,1,0,6,0,7,0,5,0,0,2] [] [] t19780 = true := by
  dsimp only [t19780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40108_ok,t40109_ok,t40110_ok,t40111_ok,t40112_ok,t40113_ok]
  decide +kernel
def t19779 : CertTree := (.branch false t40102 [(2,t40103),(5,t40104),(6,t40105),(8,t40106),(9,t40107)])
theorem t19779_ok : checkTreeNode 12 85 8 [3,1,0,6,7,0,0,5,0,0,2] [] [] t19779 = true := by
  dsimp only [t19779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40102_ok,t40103_ok,t40104_ok,t40105_ok,t40106_ok,t40107_ok]
  decide +kernel
def t19778 : CertTree := (.dual 10000 [(64,p 0x2eb96941344f18a40c51852882942),(1019,p 0xbae5a504d13c62902946),(63,p 0xbae4a504d13c62902946),(128,p 0x5d725282289e2948),(382,p 0x172d292279a2948),(382,p 0x5c94a479a314a),(64,p 0x5494a479a314a),(382,p 0xa52879a294a)] [])
theorem t19778_ok : checkTreeNode 12 85 8 [3,1,7,6,0,0,0,5,0,0,2] [] [] t19778 = true := by
  decide +kernel
def t19777 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t19777_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,5,0,0,2] [7] [] t19777 = true := by
  decide +kernel
def t9083 : CertTree := (.branch false t19777 [(2,t19778),(4,t19779),(5,t19780),(6,t19781),(8,t19782),(9,t19783)])
theorem t9083_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,0,5,0,0,2] [] [] t9083 = true := by
  dsimp only [t9083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19777_ok,t19778_ok,t19779_ok,t19780_ok,t19781_ok,t19782_ok,t19783_ok]
  decide +kernel
end Pure12L85
