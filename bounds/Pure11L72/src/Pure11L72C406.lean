import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220566 : CertTree := (.conflictDup 0 3 7 10)
theorem t220566_ok : checkTreeNode 11 72 15 [1,3,14,2,8,9,11,5,7,6] [] [] t220566 = true := by
  decide +kernel
def t220565 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220565_ok : checkTreeNode 11 72 15 [1,3,0,2,8,9,11,5,7,6] [14] [] t220565 = true := by
  decide +kernel
def t208261 : CertTree := (.branch false t220565 [(2,t220566)])
theorem t208261_ok : checkTreeNode 11 72 14 [1,3,0,2,8,9,11,5,7,6] [] [] t208261 = true := by
  dsimp only [t208261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220565_ok,t220566_ok]
  decide +kernel
def t185019 : CertTree := (.advance 8 10 t208261)
theorem t185019_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,11,5,7,6] [] [] t185019 = true := by
  dsimp only [t185019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208261_ok]
  decide +kernel
def t185018 : CertTree := (.conflictDup 2 4 8 10)
theorem t185018_ok : checkTreeNode 11 72 13 [1,3,12,2,9,7,10,5,8,6] [] [] t185018 = true := by
  decide +kernel
def t185017 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185017_ok : checkTreeNode 11 72 13 [1,3,0,2,9,7,10,5,8,6] [12] [] t185017 = true := by
  decide +kernel
def t185016 : CertTree := (.conflictDup 2 4 8 10)
theorem t185016_ok : checkTreeNode 11 72 13 [1,3,12,2,7,11,10,5,8,6] [] [] t185016 = true := by
  decide +kernel
def t185015 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185015_ok : checkTreeNode 11 72 13 [1,3,0,2,7,11,10,5,8,6] [12] [] t185015 = true := by
  decide +kernel
def t185014 : CertTree := (.conflictDup 0 3 8 10)
theorem t185014_ok : checkTreeNode 11 72 13 [1,3,12,2,7,11,8,5,10,6] [] [] t185014 = true := by
  decide +kernel
def t185013 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t185013_ok : checkTreeNode 11 72 13 [1,3,0,2,7,11,8,5,10,6] [12] [] t185013 = true := by
  decide +kernel
def t185012 : CertTree := (.conflictDup 4 6 6 9)
theorem t185012_ok : checkTreeNode 11 72 13 [1,3,0,2,8,12,9,5,6,7] [] [] t185012 = true := by
  decide +kernel
def t185011 : CertTree := (.conflictDup 0 4 7 10)
theorem t185011_ok : checkTreeNode 11 72 13 [1,3,12,2,8,0,9,5,6,7] [] [] t185011 = true := by
  decide +kernel
def t185010 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185010_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,9,5,6,7] [12] [] t185010 = true := by
  decide +kernel
def t185009 : CertTree := (.conflictDup 4 6 6 8)
theorem t185009_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,12,5,6,7] [] [] t185009 = true := by
  decide +kernel
def t185008 : CertTree := (.conflictDup 0 4 7 10)
theorem t185008_ok : checkTreeNode 11 72 13 [1,3,12,2,8,9,0,5,6,7] [] [] t185008 = true := by
  decide +kernel
def t185007 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185007_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,0,5,6,7] [12] [] t185007 = true := by
  decide +kernel
def t185006 : CertTree := (.conflictDup 4 6 7 10)
theorem t185006_ok : checkTreeNode 11 72 13 [1,3,0,2,7,12,10,5,6,8] [] [] t185006 = true := by
  decide +kernel
def t185005 : CertTree := (.conflictDup 2 4 8 10)
theorem t185005_ok : checkTreeNode 11 72 13 [1,3,12,2,7,0,10,5,6,8] [] [] t185005 = true := by
  decide +kernel
def t185004 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185004_ok : checkTreeNode 11 72 13 [1,3,0,2,7,0,10,5,6,8] [12] [] t185004 = true := by
  decide +kernel
def t185003 : CertTree := (.conflictDup 4 6 6 9)
theorem t185003_ok : checkTreeNode 11 72 13 [1,3,0,2,8,12,6,5,9,7] [] [] t185003 = true := by
  decide +kernel
def t185002 : CertTree := (.conflictDup 0 3 8 10)
theorem t185002_ok : checkTreeNode 11 72 13 [1,3,12,2,8,0,6,5,9,7] [] [] t185002 = true := by
  decide +kernel
def t185001 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185001_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,6,5,9,7] [12] [] t185001 = true := by
  decide +kernel
def t153093 : CertTree := (.conflictDup 3 6 6 9)
theorem t153093_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,9,5,7,6] [] [] t153093 = true := by
  decide +kernel
def t153092 : CertTree := (.conflictDup 2 4 8 10)
theorem t153092_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,9,5,7,6] [] [] t153092 = true := by
  decide +kernel
def t153091 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153091_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,9,5,7,6] [11] [] t153091 = true := by
  decide +kernel
def t153090 : CertTree := (.advance 7 9 t185019)
theorem t153090_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,11,5,7,6] [] [] t153090 = true := by
  dsimp only [t153090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185019_ok]
  decide +kernel
def t153089 : CertTree := (.conflictDup 2 4 8 10)
theorem t153089_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,0,5,7,6] [] [] t153089 = true := by
  decide +kernel
def t153088 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153088_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,0,5,7,6] [11] [] t153088 = true := by
  decide +kernel
def t153087 : CertTree := (.conflictDup 3 6 6 9)
theorem t153087_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,7,5,9,6] [] [] t153087 = true := by
  decide +kernel
def t153086 : CertTree := (.conflictDup 0 3 8 10)
theorem t153086_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,7,5,9,6] [] [] t153086 = true := by
  decide +kernel
def t153085 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153085_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,7,5,9,6] [11] [] t153085 = true := by
  decide +kernel
def t153084 : CertTree := (.branch false t185017 [(2,t185018)])
theorem t153084_ok : checkTreeNode 11 72 12 [1,3,0,2,9,7,10,5,8,6] [] [] t153084 = true := by
  dsimp only [t153084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185017_ok,t185018_ok]
  decide +kernel
def t153083 : CertTree := (.conflictDup 3 6 8 10)
theorem t153083_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,9,5,11,6] [] [] t153083 = true := by
  decide +kernel
def t153082 : CertTree := (.conflictDup 1 3 6 8)
theorem t153082_ok : checkTreeNode 11 72 12 [1,3,11,2,8,7,9,5,0,6] [] [] t153082 = true := by
  decide +kernel
def t153081 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t153081_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,9,5,0,6] [11] [] t153081 = true := by
  decide +kernel
def t153080 : CertTree := (.branch false t185015 [(2,t185016)])
theorem t153080_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,10,5,8,6] [] [] t153080 = true := by
  dsimp only [t153080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185015_ok,t185016_ok]
  decide +kernel
def t153079 : CertTree := (.conflictDup 1 3 8 10)
theorem t153079_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,10,5,8,6] [] [] t153079 = true := by
  decide +kernel
def t153078 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153078_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,10,5,8,6] [11] [] t153078 = true := by
  decide +kernel
def t153077 : CertTree := (.branch false t185013 [(2,t185014)])
theorem t153077_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,8,5,10,6] [] [] t153077 = true := by
  dsimp only [t153077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185013_ok,t185014_ok]
  decide +kernel
def t153076 : CertTree := (.conflictDup 1 4 8 10)
theorem t153076_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,8,5,10,6] [] [] t153076 = true := by
  decide +kernel
def t153075 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153075_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,8,5,10,6] [11] [] t153075 = true := by
  decide +kernel
def t153074 : CertTree := (.branch false t185010 [(2,t185011),(5,t185012)])
theorem t153074_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,9,5,6,7] [] [] t153074 = true := by
  dsimp only [t153074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185010_ok,t185011_ok,t185012_ok]
  decide +kernel
def t153073 : CertTree := (.branch false t185007 [(2,t185008),(6,t185009)])
theorem t153073_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,0,5,6,7] [] [] t153073 = true := by
  dsimp only [t153073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185007_ok,t185008_ok,t185009_ok]
  decide +kernel
def t153072 : CertTree := (.branch false t185004 [(2,t185005),(5,t185006)])
theorem t153072_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,10,5,6,8] [] [] t153072 = true := by
  dsimp only [t153072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185004_ok,t185005_ok,t185006_ok]
  decide +kernel
def t153071 : CertTree := (.branch false t185001 [(2,t185002),(5,t185003)])
theorem t153071_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,6,5,9,7] [] [] t153071 = true := by
  dsimp only [t153071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185001_ok,t185002_ok,t185003_ok]
  decide +kernel
def t153070 : CertTree := (.conflictDup 5 7 7 10)
theorem t153070_ok : checkTreeNode 11 72 12 [1,3,0,2,6,11,10,5,9,7] [] [] t153070 = true := by
  decide +kernel
def t153069 : CertTree := (.conflictDup 1 4 8 10)
theorem t153069_ok : checkTreeNode 11 72 12 [1,3,11,2,6,0,10,5,9,7] [] [] t153069 = true := by
  decide +kernel
def t153068 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153068_ok : checkTreeNode 11 72 12 [1,3,0,2,6,0,10,5,9,7] [11] [] t153068 = true := by
  decide +kernel
def t115117 : CertTree := (.conflictDup 4 6 7 10)
theorem t115117_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,9,5,7,6] [] [] t115117 = true := by
  decide +kernel
def t115116 : CertTree := (.conflictDup 1 3 8 10)
theorem t115116_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,9,5,7,6] [] [] t115116 = true := by
  decide +kernel
def t115115 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115115_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,9,5,7,6] [10] [] t115115 = true := by
  decide +kernel
def t115114 : CertTree := (.conflictDup 5 7 7 10)
theorem t115114_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,10,5,7,6] [] [] t115114 = true := by
  decide +kernel
def t115113 : CertTree := (.conflictDup 1 3 8 10)
theorem t115113_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,0,5,7,6] [] [] t115113 = true := by
  decide +kernel
def t115112 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115112_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,0,5,7,6] [10] [] t115112 = true := by
  decide +kernel
def t115111 : CertTree := (.branch false t153091 [(2,t153092),(5,t153093)])
theorem t115111_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,9,5,7,6] [] [] t115111 = true := by
  dsimp only [t115111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153091_ok,t153092_ok,t153093_ok]
  decide +kernel
def t115110 : CertTree := (.branch false t153088 [(2,t153089),(6,t153090)])
theorem t115110_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,0,5,7,6] [] [] t115110 = true := by
  dsimp only [t115110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153088_ok,t153089_ok,t153090_ok]
  decide +kernel
def t115109 : CertTree := (.conflictDup 4 6 7 10)
theorem t115109_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,7,5,8,6] [] [] t115109 = true := by
  decide +kernel
def t115108 : CertTree := (.conflictDup 0 3 8 10)
theorem t115108_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,7,5,8,6] [] [] t115108 = true := by
  decide +kernel
def t115107 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115107_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,7,5,8,6] [10] [] t115107 = true := by
  decide +kernel
def t115106 : CertTree := (.conflictDup 4 6 7 10)
theorem t115106_ok : checkTreeNode 11 72 11 [1,3,0,2,9,10,7,5,8,6] [] [] t115106 = true := by
  decide +kernel
def t115105 : CertTree := (.conflictDup 0 3 8 10)
theorem t115105_ok : checkTreeNode 11 72 11 [1,3,10,2,9,0,7,5,8,6] [] [] t115105 = true := by
  decide +kernel
def t115104 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115104_ok : checkTreeNode 11 72 11 [1,3,0,2,9,0,7,5,8,6] [10] [] t115104 = true := by
  decide +kernel
def t115103 : CertTree := (.conflictDup 5 7 7 9)
theorem t115103_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,7,5,10,6] [] [] t115103 = true := by
  decide +kernel
def t115102 : CertTree := (.conflictDup 2 4 6 8)
theorem t115102_ok : checkTreeNode 11 72 11 [1,3,10,2,9,8,7,5,0,6] [] [] t115102 = true := by
  decide +kernel
def t115101 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115101_ok : checkTreeNode 11 72 11 [1,3,0,2,9,8,7,5,0,6] [10] [] t115101 = true := by
  decide +kernel
def t115100 : CertTree := (.branch false t153085 [(2,t153086),(5,t153087)])
theorem t115100_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,7,5,9,6] [] [] t115100 = true := by
  dsimp only [t115100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153085_ok,t153086_ok,t153087_ok]
  decide +kernel
def t115099 : CertTree := (.advance 3 5 t153084)
theorem t115099_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,10,5,8,6] [] [] t115099 = true := by
  dsimp only [t115099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153084_ok]
  decide +kernel
def t115098 : CertTree := (.conflictDup 0 3 8 10)
theorem t115098_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,0,5,8,6] [] [] t115098 = true := by
  decide +kernel
def t115097 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115097_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,0,5,8,6] [10] [] t115097 = true := by
  decide +kernel
def t115096 : CertTree := (.conflictDup 4 6 8 10)
theorem t115096_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,8,5,10,6] [] [] t115096 = true := by
  decide +kernel
def t115095 : CertTree := (.conflictDup 1 3 6 8)
theorem t115095_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,8,5,0,6] [] [] t115095 = true := by
  decide +kernel
def t115094 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t115094_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,8,5,0,6] [10] [] t115094 = true := by
  decide +kernel
def t115093 : CertTree := (.branch false t153081 [(2,t153082),(8,t153083)])
theorem t115093_ok : checkTreeNode 11 72 11 [1,3,0,2,8,7,9,5,0,6] [] [] t115093 = true := by
  dsimp only [t115093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153081_ok,t153082_ok,t153083_ok]
  decide +kernel
def t115092 : CertTree := (.branch false t153078 [(2,t153079),(5,t153080)])
theorem t115092_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,10,5,8,6] [] [] t115092 = true := by
  dsimp only [t115092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153078_ok,t153079_ok,t153080_ok]
  decide +kernel
def t115091 : CertTree := (.conflictDup 3 6 7 10)
theorem t115091_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,0,5,8,6] [] [] t115091 = true := by
  decide +kernel
def t115090 : CertTree := (.conflictDup 0 3 8 10)
theorem t115090_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,0,5,8,6] [] [] t115090 = true := by
  decide +kernel
def t115089 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115089_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,0,5,8,6] [10] [] t115089 = true := by
  decide +kernel
def t115088 : CertTree := (.branch false t153075 [(2,t153076),(5,t153077)])
theorem t115088_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,5,10,6] [] [] t115088 = true := by
  dsimp only [t115088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153075_ok,t153076_ok,t153077_ok]
  decide +kernel
def t115087 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t115087_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,8,5,0,6] [] [] t115087 = true := by
  decide +kernel
def t115086 : CertTree := (.conflictDup 1 3 6 8)
theorem t115086_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,8,5,0,6] [] [] t115086 = true := by
  decide +kernel
def t115085 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115085_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,5,0,6] [10] [] t115085 = true := by
  decide +kernel
def t115084 : CertTree := (.conflictDup 4 6 7 9)
theorem t115084_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,5,10,6] [] [] t115084 = true := by
  decide +kernel
def t115083 : CertTree := (.conflictDup 4 6 6 8)
theorem t115083_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,10,5,0,6] [] [] t115083 = true := by
  decide +kernel
def t115082 : CertTree := (.conflictDup 1 4 4 6)
theorem t115082_ok : checkTreeNode 11 72 11 [1,3,10,2,7,8,0,5,0,6] [] [] t115082 = true := by
  decide +kernel
def t115081 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115081_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,5,0,6] [10] [] t115081 = true := by
  decide +kernel
def t115080 : CertTree := (.conflictDup 4 6 7 10)
theorem t115080_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,9,5,6,7] [] [] t115080 = true := by
  decide +kernel
def t115079 : CertTree := (.conflictDup 1 3 8 10)
theorem t115079_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,9,5,6,7] [] [] t115079 = true := by
  decide +kernel
def t115078 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115078_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,9,5,6,7] [10] [] t115078 = true := by
  decide +kernel
def t115077 : CertTree := (.advance 7 9 t153074)
theorem t115077_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,9,5,6,7] [] [] t115077 = true := by
  dsimp only [t115077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153074_ok]
  decide +kernel
def t115076 : CertTree := (.advance 7 9 t153073)
theorem t115076_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,0,5,6,7] [] [] t115076 = true := by
  dsimp only [t115076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153073_ok]
  decide +kernel
def t115075 : CertTree := (.conflictDup 4 6 7 10)
theorem t115075_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,7,5,6,8] [] [] t115075 = true := by
  decide +kernel
def t115074 : CertTree := (.conflictDup 0 3 8 10)
theorem t115074_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,7,5,6,8] [] [] t115074 = true := by
  decide +kernel
def t115073 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115073_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,7,5,6,8] [10] [] t115073 = true := by
  decide +kernel
def t115072 : CertTree := (.advance 7 9 t153072)
theorem t115072_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,10,5,6,8] [] [] t115072 = true := by
  dsimp only [t115072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153072_ok]
  decide +kernel
def t115071 : CertTree := (.conflictDup 3 6 7 10)
theorem t115071_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,0,5,6,8] [] [] t115071 = true := by
  decide +kernel
def t115070 : CertTree := (.conflictDup 0 3 8 10)
theorem t115070_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,0,5,6,8] [] [] t115070 = true := by
  decide +kernel
def t115069 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115069_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,0,5,6,8] [10] [] t115069 = true := by
  decide +kernel
def t115068 : CertTree := (.advance 6 8 t153071)
theorem t115068_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,6,5,9,7] [] [] t115068 = true := by
  dsimp only [t115068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153071_ok]
  decide +kernel
def t115067 : CertTree := (.branch false t153068 [(2,t153069),(5,t153070)])
theorem t115067_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,10,5,9,7] [] [] t115067 = true := by
  dsimp only [t115067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153068_ok,t153069_ok,t153070_ok]
  decide +kernel
def t115066 : CertTree := (.conflictDup 4 6 8 10)
theorem t115066_ok : checkTreeNode 11 72 11 [1,3,0,2,6,10,0,5,9,7] [] [] t115066 = true := by
  decide +kernel
def t115065 : CertTree := (.conflictDup 0 4 8 10)
theorem t115065_ok : checkTreeNode 11 72 11 [1,3,10,2,6,0,0,5,9,7] [] [] t115065 = true := by
  decide +kernel
def t115064 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115064_ok : checkTreeNode 11 72 11 [1,3,0,2,6,0,0,5,9,7] [10] [] t115064 = true := by
  decide +kernel
def t76538 : CertTree := (.branch false t115115 [(2,t115116),(4,t115117)])
theorem t76538_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,9,5,7,6] [] [] t76538 = true := by
  dsimp only [t76538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115115_ok,t115116_ok,t115117_ok]
  decide +kernel
def t76537 : CertTree := (.branch false t115112 [(2,t115113),(6,t115114)])
theorem t76537_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,0,5,7,6] [] [] t76537 = true := by
  dsimp only [t76537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115112_ok,t115113_ok,t115114_ok]
  decide +kernel
def t76536 : CertTree := (.conflictDup 0 3 8 10)
theorem t76536_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,0,5,7,6] [] [] t76536 = true := by
  decide +kernel
def t76535 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76535_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,0,5,7,6] [9] [] t76535 = true := by
  decide +kernel
def t76534 : CertTree := (.advance 3 5 t115111)
theorem t76534_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,9,5,7,6] [] [] t76534 = true := by
  dsimp only [t76534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115111_ok]
  decide +kernel
def t76533 : CertTree := (.advance 3 5 t115110)
theorem t76533_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,0,5,7,6] [] [] t76533 = true := by
  dsimp only [t76533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115110_ok]
  decide +kernel
def t76532 : CertTree := (.conflictDup 0 3 8 10)
theorem t76532_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,0,5,7,6] [] [] t76532 = true := by
  decide +kernel
def t76531 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76531_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,0,5,7,6] [9] [] t76531 = true := by
  decide +kernel
def t76530 : CertTree := (.branch false t115107 [(2,t115108),(4,t115109)])
theorem t76530_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,7,5,8,6] [] [] t76530 = true := by
  dsimp only [t76530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115107_ok,t115108_ok,t115109_ok]
  decide +kernel
def t76529 : CertTree := (.branch false t115104 [(2,t115105),(5,t115106)])
theorem t76529_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,7,5,8,6] [] [] t76529 = true := by
  dsimp only [t76529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115104_ok,t115105_ok,t115106_ok]
  decide +kernel
def t76528 : CertTree := (.conflictDup 1 4 8 10)
theorem t76528_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,7,5,8,6] [] [] t76528 = true := by
  decide +kernel
def t76527 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76527_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,7,5,8,6] [9] [] t76527 = true := by
  decide +kernel
def t76526 : CertTree := (.conflictDup 5 7 8 10)
theorem t76526_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,5,9,6] [] [] t76526 = true := by
  decide +kernel
def t76525 : CertTree := (.branch false t115101 [(2,t115102),(8,t115103)])
theorem t76525_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,7,5,0,6] [] [] t76525 = true := by
  dsimp only [t76525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115101_ok,t115102_ok,t115103_ok]
  decide +kernel
def t76524 : CertTree := (.conflictDup 1 3 6 8)
theorem t76524_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,7,5,0,6] [] [] t76524 = true := by
  decide +kernel
def t76523 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76523_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,5,0,6] [9] [] t76523 = true := by
  decide +kernel
def t76522 : CertTree := (.advance 3 5 t115100)
theorem t76522_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,5,9,6] [] [] t76522 = true := by
  dsimp only [t76522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115100_ok]
  decide +kernel
def t76521 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t76521_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,7,5,0,6] [] [] t76521 = true := by
  decide +kernel
def t76520 : CertTree := (.conflictDup 1 3 6 8)
theorem t76520_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,7,5,0,6] [] [] t76520 = true := by
  decide +kernel
def t76519 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t76519_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,5,0,6] [9] [] t76519 = true := by
  decide +kernel
def t76518 : CertTree := (.conflictDup 6 8 8 10)
theorem t76518_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,9,5,8,6] [] [] t76518 = true := by
  decide +kernel
def t76517 : CertTree := (.branch false t115097 [(2,t115098),(6,t115099)])
theorem t76517_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,0,5,8,6] [] [] t76517 = true := by
  dsimp only [t76517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115097_ok,t115098_ok,t115099_ok]
  decide +kernel
def t76516 : CertTree := (.conflictDup 1 4 8 10)
theorem t76516_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,0,5,8,6] [] [] t76516 = true := by
  decide +kernel
def t76515 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76515_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,0,5,8,6] [9] [] t76515 = true := by
  decide +kernel
def t76514 : CertTree := (.conflictDup 5 7 8 10)
theorem t76514_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,5,9,6] [] [] t76514 = true := by
  decide +kernel
def t76513 : CertTree := (.branch false t115094 [(2,t115095),(8,t115096)])
theorem t76513_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,8,5,0,6] [] [] t76513 = true := by
  dsimp only [t76513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115094_ok,t115095_ok,t115096_ok]
  decide +kernel
def t76512 : CertTree := (.conflictDup 0 3 6 8)
theorem t76512_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,8,5,0,6] [] [] t76512 = true := by
  decide +kernel
def t76511 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76511_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,5,0,6] [9] [] t76511 = true := by
  decide +kernel
def t76510 : CertTree := (.conflictDup 4 6 8 10)
theorem t76510_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,5,9,6] [] [] t76510 = true := by
  decide +kernel
def t76509 : CertTree := (.advance 3 5 t115093)
theorem t76509_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,9,5,0,6] [] [] t76509 = true := by
  dsimp only [t76509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115093_ok]
  decide +kernel
def t76508 : CertTree := (.conflictDup 0 4 4 6)
theorem t76508_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,0,5,0,6] [] [] t76508 = true := by
  decide +kernel
def t76507 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76507_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,5,0,6] [9] [] t76507 = true := by
  decide +kernel
def t76506 : CertTree := (.branch false t115089 [(2,t115090),(5,t115091),(6,t115092)])
theorem t76506_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,0,5,8,6] [] [] t76506 = true := by
  dsimp only [t76506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115089_ok,t115090_ok,t115091_ok,t115092_ok]
  decide +kernel
def t76505 : CertTree := (.branch false t115085 [(2,t115086),(5,t115087),(8,t115088)])
theorem t76505_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,8,5,0,6] [] [] t76505 = true := by
  dsimp only [t76505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115085_ok,t115086_ok,t115087_ok,t115088_ok]
  decide +kernel
def t76504 : CertTree := (.branch false t115081 [(2,t115082),(6,t115083),(8,t115084)])
theorem t76504_ok : checkTreeNode 11 72 10 [1,3,0,2,7,8,0,5,0,6] [] [] t76504 = true := by
  dsimp only [t76504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115081_ok,t115082_ok,t115083_ok,t115084_ok]
  decide +kernel
def t76503 : CertTree := (.branch false t115078 [(2,t115079),(4,t115080)])
theorem t76503_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,9,5,6,7] [] [] t76503 = true := by
  dsimp only [t76503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115078_ok,t115079_ok,t115080_ok]
  decide +kernel
def t76502 : CertTree := (.conflictDup 3 5 7 9)
theorem t76502_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,0,5,6,7] [] [] t76502 = true := by
  decide +kernel
def t76501 : CertTree := (.conflictDup 0 3 8 10)
theorem t76501_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,0,5,6,7] [] [] t76501 = true := by
  decide +kernel
def t76500 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76500_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,0,5,6,7] [9] [] t76500 = true := by
  decide +kernel
def t76499 : CertTree := (.advance 3 5 t115077)
theorem t76499_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,9,5,6,7] [] [] t76499 = true := by
  dsimp only [t76499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115077_ok]
  decide +kernel
def t76498 : CertTree := (.advance 3 5 t115076)
theorem t76498_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,0,5,6,7] [] [] t76498 = true := by
  dsimp only [t76498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115076_ok]
  decide +kernel
def t76497 : CertTree := (.conflictDup 0 3 8 10)
theorem t76497_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,0,5,6,7] [] [] t76497 = true := by
  decide +kernel
def t76496 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t76496_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,0,5,6,7] [9] [] t76496 = true := by
  decide +kernel
def t76495 : CertTree := (.branch false t115073 [(2,t115074),(4,t115075)])
theorem t76495_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,7,5,6,8] [] [] t76495 = true := by
  dsimp only [t76495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115073_ok,t115074_ok,t115075_ok]
  decide +kernel
def t76494 : CertTree := (.conflictDup 3 5 7 9)
theorem t76494_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,7,5,6,8] [] [] t76494 = true := by
  decide +kernel
def t76493 : CertTree := (.conflictDup 1 4 8 10)
theorem t76493_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,7,5,6,8] [] [] t76493 = true := by
  decide +kernel
def t76492 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76492_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,7,5,6,8] [9] [] t76492 = true := by
  decide +kernel
def t76491 : CertTree := (.conflictDup 6 8 8 10)
theorem t76491_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,9,5,6,8] [] [] t76491 = true := by
  decide +kernel
def t76490 : CertTree := (.conflictDup 3 5 7 9)
theorem t76490_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,0,5,6,8] [] [] t76490 = true := by
  decide +kernel
def t76489 : CertTree := (.conflictDup 1 4 8 10)
theorem t76489_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,0,5,6,8] [] [] t76489 = true := by
  decide +kernel
def t76488 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76488_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,0,5,6,8] [9] [] t76488 = true := by
  decide +kernel
def t76487 : CertTree := (.conflictDup 4 6 8 10)
theorem t76487_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,5,6,9] [] [] t76487 = true := by
  decide +kernel
def t76486 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t76486_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,9,5,6,0] [] [] t76486 = true := by
  decide +kernel
def t76485 : CertTree := (.conflictDup 2 4 7 9)
theorem t76485_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,0,5,6,0] [] [] t76485 = true := by
  decide +kernel
def t76484 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t76484_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,5,6,0] [9] [] t76484 = true := by
  decide +kernel
def t76483 : CertTree := (.branch false t115069 [(2,t115070),(5,t115071),(6,t115072)])
theorem t76483_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,0,5,6,8] [] [] t76483 = true := by
  dsimp only [t76483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115069_ok,t115070_ok,t115071_ok,t115072_ok]
  decide +kernel
def t76482 : CertTree := (.conflictDup 5 7 8 10)
theorem t76482_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,6,5,8,7] [] [] t76482 = true := by
  decide +kernel
def t76481 : CertTree := (.conflictDup 3 5 6 8)
theorem t76481_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,6,5,8,7] [] [] t76481 = true := by
  decide +kernel
def t76480 : CertTree := (.conflictDup 0 4 8 10)
theorem t76480_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,6,5,8,7] [] [] t76480 = true := by
  decide +kernel
def t76479 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76479_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,6,5,8,7] [9] [] t76479 = true := by
  decide +kernel
def t76478 : CertTree := (.conflictDup 5 7 7 9)
theorem t76478_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,5,9,7] [] [] t76478 = true := by
  decide +kernel
def t76477 : CertTree := (.conflictDup 3 5 6 8)
theorem t76477_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,6,5,0,7] [] [] t76477 = true := by
  decide +kernel
def t76476 : CertTree := (.conflictDup 2 4 6 8)
theorem t76476_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,6,5,0,7] [] [] t76476 = true := by
  decide +kernel
def t76475 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76475_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,6,5,0,7] [9] [] t76475 = true := by
  decide +kernel
def t76474 : CertTree := (.advance 3 5 t115068)
theorem t76474_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,5,9,7] [] [] t76474 = true := by
  dsimp only [t76474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115068_ok]
  decide +kernel
def t76473 : CertTree := (.dual 4998 [(345,p 0xa94940a49c4a4c34518828c2),(172,p 0x54a4a0524e2c518828c2)] [])
theorem t76473_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,6,5,0,7] [] [] t76473 = true := by
  decide +kernel
def t76472 : CertTree := (.conflictDup 2 4 6 8)
theorem t76472_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,6,5,0,7] [] [] t76472 = true := by
  decide +kernel
def t76471 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t76471_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,6,5,0,7] [9] [] t76471 = true := by
  decide +kernel
def t76470 : CertTree := (.conflictDup 5 7 8 10)
theorem t76470_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,6,5,7,8] [] [] t76470 = true := by
  decide +kernel
def t76469 : CertTree := (.conflictDup 3 5 6 8)
theorem t76469_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,6,5,7,8] [] [] t76469 = true := by
  decide +kernel
def t76468 : CertTree := (.conflictDup 0 4 8 10)
theorem t76468_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,6,5,7,8] [] [] t76468 = true := by
  decide +kernel
def t76467 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76467_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,6,5,7,8] [9] [] t76467 = true := by
  decide +kernel
def t76466 : CertTree := (.conflictDup 5 7 8 10)
theorem t76466_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,9,5,8,7] [] [] t76466 = true := by
  decide +kernel
def t76465 : CertTree := (.conflictDup 4 6 8 10)
theorem t76465_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,0,5,8,7] [] [] t76465 = true := by
  decide +kernel
def t76464 : CertTree := (.conflictDup 0 4 8 10)
theorem t76464_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,0,5,8,7] [] [] t76464 = true := by
  decide +kernel
def t76463 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76463_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,0,5,8,7] [9] [] t76463 = true := by
  decide +kernel
def t76462 : CertTree := (.conflictDup 5 7 7 9)
theorem t76462_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,5,9,7] [] [] t76462 = true := by
  decide +kernel
def t76461 : CertTree := (.dual 4998 [(345,p 0xa94940a49c4a4c34518828c2),(172,p 0x54a4a0524e2c518828c2)] [])
theorem t76461_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,8,5,0,7] [] [] t76461 = true := by
  decide +kernel
def t76460 : CertTree := (.conflictDup 0 3 6 8)
theorem t76460_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,8,5,0,7] [] [] t76460 = true := by
  decide +kernel
def t76459 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76459_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,8,5,0,7] [9] [] t76459 = true := by
  decide +kernel
def t76458 : CertTree := (.conflictDup 3 6 8 10)
theorem t76458_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,5,9,7] [] [] t76458 = true := by
  decide +kernel
def t76457 : CertTree := (.conflictDup 4 6 6 8)
theorem t76457_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,9,5,0,7] [] [] t76457 = true := by
  decide +kernel
def t76456 : CertTree := (.conflictDup 1 4 4 6)
theorem t76456_ok : checkTreeNode 11 72 10 [1,3,9,2,8,6,0,5,0,7] [] [] t76456 = true := by
  decide +kernel
def t76455 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t76455_ok : checkTreeNode 11 72 10 [1,3,0,2,8,6,0,5,0,7] [9] [] t76455 = true := by
  decide +kernel
def t76454 : CertTree := (.conflictDup 5 7 8 10)
theorem t76454_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,9,5,7,8] [] [] t76454 = true := by
  decide +kernel
def t76453 : CertTree := (.conflictDup 4 6 8 10)
theorem t76453_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,0,5,7,8] [] [] t76453 = true := by
  decide +kernel
def t76452 : CertTree := (.conflictDup 0 4 8 10)
theorem t76452_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,0,5,7,8] [] [] t76452 = true := by
  decide +kernel
def t76451 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76451_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,0,5,7,8] [9] [] t76451 = true := by
  decide +kernel
def t76450 : CertTree := (.branch false t115064 [(2,t115065),(5,t115066),(6,t115067)])
theorem t76450_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,5,9,7] [] [] t76450 = true := by
  dsimp only [t76450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115064_ok,t115065_ok,t115066_ok,t115067_ok]
  decide +kernel
def t76449 : CertTree := (.dual 4999 [(345,p 0x54a4a0524e4c8314418834518828c2),(172,p 0x54a4a0524e44731439882c518828c2)] [])
theorem t76449_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,9,5,0,7] [] [] t76449 = true := by
  decide +kernel
def t76448 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t76448_ok : checkTreeNode 11 72 10 [1,3,0,2,6,9,0,5,0,7] [] [] t76448 = true := by
  decide +kernel
def t76447 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t76447_ok : checkTreeNode 11 72 10 [1,3,9,2,6,0,0,5,0,7] [] [] t76447 = true := by
  decide +kernel
def t76446 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t76446_ok : checkTreeNode 11 72 10 [1,3,0,2,6,0,0,5,0,7] [9] [] t76446 = true := by
  decide +kernel
def t43525 : CertTree := (.conflictDup 6 8 8 10)
theorem t43525_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,8,5,7,6] [] [] t43525 = true := by
  decide +kernel
def t43524 : CertTree := (.branch false t76535 [(2,t76536),(4,t76537),(6,t76538)])
theorem t43524_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,0,5,7,6] [] [] t43524 = true := by
  dsimp only [t43524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76535_ok,t76536_ok,t76537_ok,t76538_ok]
  decide +kernel
def t43523 : CertTree := (.branch false t76531 [(2,t76532),(5,t76533),(6,t76534)])
theorem t43523_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,0,5,7,6] [] [] t43523 = true := by
  dsimp only [t43523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76531_ok,t76532_ok,t76533_ok,t76534_ok]
  decide +kernel
def t43522 : CertTree := (.conflictDup 1 4 8 10)
theorem t43522_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,0,5,7,6] [] [] t43522 = true := by
  decide +kernel
def t43521 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43521_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,0,5,7,6] [8] [] t43521 = true := by
  decide +kernel
def t43520 : CertTree := (.branch false t76527 [(2,t76528),(4,t76529),(5,t76530)])
theorem t43520_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,5,8,6] [] [] t43520 = true := by
  dsimp only [t43520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76527_ok,t76528_ok,t76529_ok,t76530_ok]
  decide +kernel
def t43519 : CertTree := (.branch false t76523 [(2,t76524),(4,t76525),(8,t76526)])
theorem t43519_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,7,5,0,6] [] [] t43519 = true := by
  dsimp only [t43519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76523_ok,t76524_ok,t76525_ok,t76526_ok]
  decide +kernel
def t43518 : CertTree := (.branch false t76519 [(2,t76520),(5,t76521),(8,t76522)])
theorem t43518_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,7,5,0,6] [] [] t43518 = true := by
  dsimp only [t43518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76519_ok,t76520_ok,t76521_ok,t76522_ok]
  decide +kernel
def t43517 : CertTree := (.conflictDup 0 3 6 8)
theorem t43517_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,7,5,0,6] [] [] t43517 = true := by
  decide +kernel
def t43516 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43516_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,5,0,6] [8] [] t43516 = true := by
  decide +kernel
def t43515 : CertTree := (.branch false t76515 [(2,t76516),(4,t76517),(6,t76518)])
theorem t43515_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,5,8,6] [] [] t43515 = true := by
  dsimp only [t43515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76515_ok,t76516_ok,t76517_ok,t76518_ok]
  decide +kernel
def t43514 : CertTree := (.branch false t76511 [(2,t76512),(4,t76513),(8,t76514)])
theorem t43514_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,8,5,0,6] [] [] t43514 = true := by
  dsimp only [t43514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76511_ok,t76512_ok,t76513_ok,t76514_ok]
  decide +kernel
def t43513 : CertTree := (.branch false t76507 [(2,t76508),(6,t76509),(8,t76510)])
theorem t43513_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,0,5,0,6] [] [] t43513 = true := by
  dsimp only [t43513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76507_ok,t76508_ok,t76509_ok,t76510_ok]
  decide +kernel
def t43512 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43512_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,0,5,0,6] [] [] t43512 = true := by
  decide +kernel
def t43511 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43511_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,5,0,6] [8] [] t43511 = true := by
  decide +kernel
def t43510 : CertTree := (.advance 3 5 t76506)
theorem t43510_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,5,8,6] [] [] t43510 = true := by
  dsimp only [t43510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76506_ok]
  decide +kernel
def t43509 : CertTree := (.advance 3 5 t76505)
theorem t43509_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,8,5,0,6] [] [] t43509 = true := by
  dsimp only [t43509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76505_ok]
  decide +kernel
def t43508 : CertTree := (.advance 3 5 t76504)
theorem t43508_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,0,5,0,6] [] [] t43508 = true := by
  dsimp only [t43508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76504_ok]
  decide +kernel
def t43507 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t43507_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,0,5,0,6] [] [] t43507 = true := by
  decide +kernel
def t43506 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t43506_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,5,0,6] [8] [] t43506 = true := by
  decide +kernel
def t43505 : CertTree := (.conflictDup 6 8 8 10)
theorem t43505_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,8,5,6,7] [] [] t43505 = true := by
  decide +kernel
def t43504 : CertTree := (.branch false t76500 [(2,t76501),(4,t76502),(6,t76503)])
theorem t43504_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,0,5,6,7] [] [] t43504 = true := by
  dsimp only [t43504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76500_ok,t76501_ok,t76502_ok,t76503_ok]
  decide +kernel
def t43503 : CertTree := (.branch false t76496 [(2,t76497),(5,t76498),(6,t76499)])
theorem t43503_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,0,5,6,7] [] [] t43503 = true := by
  dsimp only [t43503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76496_ok,t76497_ok,t76498_ok,t76499_ok]
  decide +kernel
def t43502 : CertTree := (.conflictDup 1 4 8 10)
theorem t43502_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,0,5,6,7] [] [] t43502 = true := by
  decide +kernel
def t43501 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43501_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,0,5,6,7] [8] [] t43501 = true := by
  decide +kernel
def t43500 : CertTree := (.branch false t76492 [(2,t76493),(4,t76494),(5,t76495)])
theorem t43500_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,5,6,8] [] [] t43500 = true := by
  dsimp only [t43500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76492_ok,t76493_ok,t76494_ok,t76495_ok]
  decide +kernel
def t43499 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t43499_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,7,5,6,0] [] [] t43499 = true := by
  decide +kernel
def t43498 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43498_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,7,5,6,0] [] [] t43498 = true := by
  decide +kernel
def t43497 : CertTree := (.conflictDup 1 3 7 9)
theorem t43497_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,7,5,6,0] [] [] t43497 = true := by
  decide +kernel
def t43496 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t43496_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,5,6,0] [8] [] t43496 = true := by
  decide +kernel
def t43495 : CertTree := (.branch false t76488 [(2,t76489),(4,t76490),(6,t76491)])
theorem t43495_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,5,6,8] [] [] t43495 = true := by
  dsimp only [t43495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76488_ok,t76489_ok,t76490_ok,t76491_ok]
  decide +kernel
def t43494 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43494_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,8,5,6,0] [] [] t43494 = true := by
  decide +kernel
def t43493 : CertTree := (.branch false t76484 [(2,t76485),(6,t76486),(9,t76487)])
theorem t43493_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,0,5,6,0] [] [] t43493 = true := by
  dsimp only [t43493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76484_ok,t76485_ok,t76486_ok,t76487_ok]
  decide +kernel
def t43492 : CertTree := (.conflictDup 1 3 7 9)
theorem t43492_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,0,5,6,0] [] [] t43492 = true := by
  decide +kernel
def t43491 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43491_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,5,6,0] [8] [] t43491 = true := by
  decide +kernel
def t43490 : CertTree := (.advance 3 5 t76483)
theorem t43490_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,5,6,8] [] [] t43490 = true := by
  dsimp only [t43490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76483_ok]
  decide +kernel
def t43489 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43489_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,8,5,6,0] [] [] t43489 = true := by
  decide +kernel
def t43488 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730839441c834618830c2),(6667,p 0x5294)] [])
theorem t43488_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,0,5,6,0] [] [] t43488 = true := by
  decide +kernel
def t43487 : CertTree := (.conflictDup 1 3 7 9)
theorem t43487_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,0,5,6,0] [] [] t43487 = true := by
  decide +kernel
def t43486 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t43486_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,5,6,0] [8] [] t43486 = true := by
  decide +kernel
def t43485 : CertTree := (.branch false t76479 [(2,t76480),(4,t76481),(5,t76482)])
theorem t43485_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,5,8,7] [] [] t43485 = true := by
  dsimp only [t43485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76479_ok,t76480_ok,t76481_ok,t76482_ok]
  decide +kernel
def t43484 : CertTree := (.branch false t76475 [(2,t76476),(4,t76477),(8,t76478)])
theorem t43484_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,6,5,0,7] [] [] t43484 = true := by
  dsimp only [t43484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76475_ok,t76476_ok,t76477_ok,t76478_ok]
  decide +kernel
def t43483 : CertTree := (.branch false t76471 [(2,t76472),(5,t76473),(8,t76474)])
theorem t43483_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,6,5,0,7] [] [] t43483 = true := by
  dsimp only [t43483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76471_ok,t76472_ok,t76473_ok,t76474_ok]
  decide +kernel
def t43482 : CertTree := (.conflictDup 1 3 6 8)
theorem t43482_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,6,5,0,7] [] [] t43482 = true := by
  decide +kernel
def t43481 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43481_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,5,0,7] [8] [] t43481 = true := by
  decide +kernel
def t43480 : CertTree := (.branch false t76467 [(2,t76468),(4,t76469),(5,t76470)])
theorem t43480_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,5,7,8] [] [] t43480 = true := by
  dsimp only [t43480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76467_ok,t76468_ok,t76469_ok,t76470_ok]
  decide +kernel
def t43479 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t43479_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,6,5,7,0] [] [] t43479 = true := by
  decide +kernel
def t43478 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43478_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,6,5,7,0] [] [] t43478 = true := by
  decide +kernel
def t43477 : CertTree := (.conflictDup 0 3 7 9)
theorem t43477_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,6,5,7,0] [] [] t43477 = true := by
  decide +kernel
def t43476 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t43476_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,6,5,7,0] [8] [] t43476 = true := by
  decide +kernel
def t43475 : CertTree := (.branch false t76463 [(2,t76464),(4,t76465),(6,t76466)])
theorem t43475_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,5,8,7] [] [] t43475 = true := by
  dsimp only [t43475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76463_ok,t76464_ok,t76465_ok,t76466_ok]
  decide +kernel
def t43474 : CertTree := (.branch false t76459 [(2,t76460),(4,t76461),(8,t76462)])
theorem t43474_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,8,5,0,7] [] [] t43474 = true := by
  dsimp only [t43474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76459_ok,t76460_ok,t76461_ok,t76462_ok]
  decide +kernel
def t43473 : CertTree := (.branch false t76455 [(2,t76456),(6,t76457),(8,t76458)])
theorem t43473_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,0,5,0,7] [] [] t43473 = true := by
  dsimp only [t43473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76455_ok,t76456_ok,t76457_ok,t76458_ok]
  decide +kernel
def t43472 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43472_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,0,5,0,7] [] [] t43472 = true := by
  decide +kernel
def t43471 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t43471_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,5,0,7] [8] [] t43471 = true := by
  decide +kernel
def t43470 : CertTree := (.branch false t76451 [(2,t76452),(4,t76453),(6,t76454)])
theorem t43470_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,5,7,8] [] [] t43470 = true := by
  dsimp only [t43470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76451_ok,t76452_ok,t76453_ok,t76454_ok]
  decide +kernel
def t43469 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43469_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,8,5,7,0] [] [] t43469 = true := by
  decide +kernel
def t43468 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t43468_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,0,5,7,0] [] [] t43468 = true := by
  decide +kernel
def t43467 : CertTree := (.conflictDup 0 3 7 9)
theorem t43467_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,0,5,7,0] [] [] t43467 = true := by
  decide +kernel
def t43466 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t43466_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,0,5,7,0] [8] [] t43466 = true := by
  decide +kernel
def t43465 : CertTree := (.branch false t76446 [(2,t76447),(5,t76448),(6,t76449),(8,t76450)])
theorem t43465_ok : checkTreeNode 11 72 9 [1,3,0,2,6,0,0,5,0,7] [] [] t43465 = true := by
  dsimp only [t43465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76446_ok,t76447_ok,t76448_ok,t76449_ok,t76450_ok]
  decide +kernel
def t21231 : CertTree := (.branch false t43521 [(2,t43522),(4,t43523),(5,t43524),(6,t43525)])
theorem t21231_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,5,7,6] [] [] t21231 = true := by
  dsimp only [t21231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43521_ok,t43522_ok,t43523_ok,t43524_ok,t43525_ok]
  decide +kernel
def t21230 : CertTree := (.branch false t43516 [(2,t43517),(4,t43518),(5,t43519),(8,t43520)])
theorem t21230_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,7,5,0,6] [] [] t21230 = true := by
  dsimp only [t21230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43516_ok,t43517_ok,t43518_ok,t43519_ok,t43520_ok]
  decide +kernel
def t21229 : CertTree := (.branch false t43511 [(2,t43512),(4,t43513),(6,t43514),(8,t43515)])
theorem t21229_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,0,5,0,6] [] [] t21229 = true := by
  dsimp only [t21229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43511_ok,t43512_ok,t43513_ok,t43514_ok,t43515_ok]
  decide +kernel
def t21228 : CertTree := (.branch false t43506 [(2,t43507),(5,t43508),(6,t43509),(8,t43510)])
theorem t21228_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,0,5,0,6] [] [] t21228 = true := by
  dsimp only [t21228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43506_ok,t43507_ok,t43508_ok,t43509_ok,t43510_ok]
  decide +kernel
def t21227 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21227_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,0,5,0,6] [] [] t21227 = true := by
  decide +kernel
def t21226 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t21226_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,5,0,6] [7] [] t21226 = true := by
  decide +kernel
def t21225 : CertTree := (.branch false t43501 [(2,t43502),(4,t43503),(5,t43504),(6,t43505)])
theorem t21225_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,5,6,7] [] [] t21225 = true := by
  dsimp only [t21225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43501_ok,t43502_ok,t43503_ok,t43504_ok,t43505_ok]
  decide +kernel
def t21224 : CertTree := (.branch false t43496 [(2,t43497),(4,t43498),(5,t43499),(9,t43500)])
theorem t21224_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,7,5,6,0] [] [] t21224 = true := by
  dsimp only [t21224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43496_ok,t43497_ok,t43498_ok,t43499_ok,t43500_ok]
  decide +kernel
def t21223 : CertTree := (.branch false t43491 [(2,t43492),(4,t43493),(6,t43494),(9,t43495)])
theorem t21223_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,0,5,6,0] [] [] t21223 = true := by
  dsimp only [t21223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43491_ok,t43492_ok,t43493_ok,t43494_ok,t43495_ok]
  decide +kernel
def t21222 : CertTree := (.branch false t43486 [(2,t43487),(5,t43488),(6,t43489),(9,t43490)])
theorem t21222_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,0,5,6,0] [] [] t21222 = true := by
  dsimp only [t21222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43486_ok,t43487_ok,t43488_ok,t43489_ok,t43490_ok]
  decide +kernel
def t21221 : CertTree := (.conflictDup 0 3 7 9)
theorem t21221_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,0,5,6,0] [] [] t21221 = true := by
  decide +kernel
def t21220 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t21220_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,5,6,0] [7] [] t21220 = true := by
  decide +kernel
def t21219 : CertTree := (.branch false t43481 [(2,t43482),(4,t43483),(5,t43484),(8,t43485)])
theorem t21219_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,5,0,7] [] [] t21219 = true := by
  dsimp only [t21219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43481_ok,t43482_ok,t43483_ok,t43484_ok,t43485_ok]
  decide +kernel
def t21218 : CertTree := (.branch false t43476 [(2,t43477),(4,t43478),(5,t43479),(9,t43480)])
theorem t21218_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,5,7,0] [] [] t21218 = true := by
  dsimp only [t21218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43476_ok,t43477_ok,t43478_ok,t43479_ok,t43480_ok]
  decide +kernel
def t21217 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21217_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,6,5,0,0] [] [] t21217 = true := by
  decide +kernel
def t21216 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t21216_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,6,5,0,0] [] [] t21216 = true := by
  decide +kernel
def t21215 : CertTree := (.conflictDup 0 3 6 8)
theorem t21215_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,6,5,0,0] [] [] t21215 = true := by
  decide +kernel
def t21214 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t21214_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,6,5,0,0] [7] [] t21214 = true := by
  decide +kernel
def t21213 : CertTree := (.branch false t43471 [(2,t43472),(4,t43473),(6,t43474),(8,t43475)])
theorem t21213_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,5,0,7] [] [] t21213 = true := by
  dsimp only [t21213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43471_ok,t43472_ok,t43473_ok,t43474_ok,t43475_ok]
  decide +kernel
def t21212 : CertTree := (.branch false t43466 [(2,t43467),(4,t43468),(6,t43469),(9,t43470)])
theorem t21212_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,5,7,0] [] [] t21212 = true := by
  dsimp only [t21212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43466_ok,t43467_ok,t43468_ok,t43469_ok,t43470_ok]
  decide +kernel
def t21211 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21211_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,7,5,0,0] [] [] t21211 = true := by
  decide +kernel
def t21210 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21210_ok : checkTreeNode 11 72 8 [1,3,0,2,7,6,0,5,0,0] [] [] t21210 = true := by
  decide +kernel
def t21209 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21209_ok : checkTreeNode 11 72 8 [1,3,7,2,0,6,0,5,0,0] [] [] t21209 = true := by
  decide +kernel
def t21208 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21208_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,0,5,0,0] [7] [] t21208 = true := by
  decide +kernel
def t21207 : CertTree := (.advance 3 5 t43465)
theorem t21207_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,5,0,7] [] [] t21207 = true := by
  dsimp only [t21207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43465_ok]
  decide +kernel
def t21206 : CertTree := (.dual 10000 [(282,p 0x15294914a4154c8314418834618830c2),(565,p 0x15294914a4154c831441882c518828c2),(170,p 0x15294914a4133c631431882c518828c2),(6102,p 0x5294)] [])
theorem t21206_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,5,7,0] [] [] t21206 = true := by
  decide +kernel
def t21205 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t21205_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,7,5,0,0] [] [] t21205 = true := by
  decide +kernel
def t21204 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21204_ok : checkTreeNode 11 72 8 [1,3,0,2,6,7,0,5,0,0] [] [] t21204 = true := by
  decide +kernel
def t21203 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t21203_ok : checkTreeNode 11 72 8 [1,3,7,2,6,0,0,5,0,0] [] [] t21203 = true := by
  decide +kernel
def t21202 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t21202_ok : checkTreeNode 11 72 8 [1,3,0,2,6,0,0,5,0,0] [7] [] t21202 = true := by
  decide +kernel
def t7863 : CertTree := (.branch false t21226 [(2,t21227),(4,t21228),(5,t21229),(6,t21230),(8,t21231)])
theorem t7863_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,5,0,6] [] [] t7863 = true := by
  dsimp only [t7863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21226_ok,t21227_ok,t21228_ok,t21229_ok,t21230_ok,t21231_ok]
  decide +kernel
def t7862 : CertTree := (.branch false t21220 [(2,t21221),(4,t21222),(5,t21223),(6,t21224),(9,t21225)])
theorem t7862_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,5,6,0] [] [] t7862 = true := by
  dsimp only [t7862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21220_ok,t21221_ok,t21222_ok,t21223_ok,t21224_ok,t21225_ok]
  decide +kernel
def t7861 : CertTree := (.branch false t21214 [(2,t21215),(4,t21216),(5,t21217),(8,t21218),(9,t21219)])
theorem t7861_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,6,5,0,0] [] [] t7861 = true := by
  dsimp only [t7861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21214_ok,t21215_ok,t21216_ok,t21217_ok,t21218_ok,t21219_ok]
  decide +kernel
def t7860 : CertTree := (.branch false t21208 [(2,t21209),(4,t21210),(6,t21211),(8,t21212),(9,t21213)])
theorem t7860_ok : checkTreeNode 11 72 7 [1,3,0,2,0,6,0,5,0,0] [] [] t7860 = true := by
  dsimp only [t7860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21208_ok,t21209_ok,t21210_ok,t21211_ok,t21212_ok,t21213_ok]
  decide +kernel
def t7859 : CertTree := (.branch false t21202 [(2,t21203),(5,t21204),(6,t21205),(8,t21206),(9,t21207)])
theorem t7859_ok : checkTreeNode 11 72 7 [1,3,0,2,6,0,0,5,0,0] [] [] t7859 = true := by
  dsimp only [t7859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21202_ok,t21203_ok,t21204_ok,t21205_ok,t21206_ok,t21207_ok]
  decide +kernel
def t7858 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t7858_ok : checkTreeNode 11 72 7 [1,3,6,2,0,0,0,5,0,0] [] [] t7858 = true := by
  decide +kernel
def t7857 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t7857_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,5,0,0] [6] [] t7857 = true := by
  decide +kernel
def t2261 : CertTree := (.branch false t7857 [(2,t7858),(4,t7859),(5,t7860),(6,t7861),(8,t7862),(9,t7863)])
theorem t2261_ok : checkTreeNode 11 72 6 [1,3,0,2,0,0,0,5,0,0] [] [] t2261 = true := by
  dsimp only [t2261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7857_ok,t7858_ok,t7859_ok,t7860_ok,t7861_ok,t7862_ok,t7863_ok]
  decide +kernel
end Pure11L72
