import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230445 : CertTree := (.conflictDup 1 3 6 10)
theorem t230445_ok : checkTreeNode 11 72 19 [1,5,18,13,3,8,4,10,7,2] [] [] t230445 = true := by
  decide +kernel
def t230444 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230444_ok : checkTreeNode 11 72 19 [1,5,0,13,3,8,4,10,7,2] [18] [] t230444 = true := by
  decide +kernel
def t230081 : CertTree := (.branch false t230444 [(2,t230445)])
theorem t230081_ok : checkTreeNode 11 72 18 [1,5,0,13,3,8,4,10,7,2] [] [] t230081 = true := by
  dsimp only [t230081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230444_ok,t230445_ok]
  decide +kernel
def t230080 : CertTree := (.conflictDup 2 4 7 9)
theorem t230080_ok : checkTreeNode 11 72 18 [1,5,14,10,3,8,4,17,7,2] [16] [] t230080 = true := by
  decide +kernel
def t230079 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230079_ok : checkTreeNode 11 72 18 [1,5,14,10,3,8,4,0,7,2] [17,16] [] t230079 = true := by
  decide +kernel
def t230078 : CertTree := (.conflictDup 0 3 7 9)
theorem t230078_ok : checkTreeNode 11 72 18 [1,5,17,7,3,8,4,9,14,2] [] [] t230078 = true := by
  decide +kernel
def t230077 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230077_ok : checkTreeNode 11 72 18 [1,5,0,7,3,8,4,9,14,2] [17] [] t230077 = true := by
  decide +kernel
def t229177 : CertTree := (.advance 7 9 t230081)
theorem t229177_ok : checkTreeNode 11 72 17 [1,5,0,13,3,8,4,10,7,2] [] [] t229177 = true := by
  dsimp only [t229177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230081_ok]
  decide +kernel
def t229176 : CertTree := (.conflictDup 3 7 7 10)
theorem t229176_ok : checkTreeNode 11 72 17 [1,5,14,10,3,8,4,16,7,2] [] [] t229176 = true := by
  decide +kernel
def t229175 : CertTree := (.branch false t230079 [(7,t230080)])
theorem t229175_ok : checkTreeNode 11 72 17 [1,5,14,10,3,8,4,0,7,2] [16] [] t229175 = true := by
  dsimp only [t229175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230079_ok,t230080_ok]
  decide +kernel
def t229174 : CertTree := (.conflictDup 2 4 7 10)
theorem t229174_ok : checkTreeNode 11 72 17 [1,5,16,8,3,10,4,15,7,2] [12] [] t229174 = true := by
  decide +kernel
def t229173 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229173_ok : checkTreeNode 11 72 17 [1,5,0,8,3,10,4,15,7,2] [16,12] [] t229173 = true := by
  decide +kernel
def t229172 : CertTree := (.branch false t230077 [(2,t230078)])
theorem t229172_ok : checkTreeNode 11 72 17 [1,5,0,7,3,8,4,9,14,2] [] [] t229172 = true := by
  dsimp only [t229172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230077_ok,t230078_ok]
  decide +kernel
def t227070 : CertTree := (.conflictDup 2 5 7 10)
theorem t227070_ok : checkTreeNode 11 72 16 [1,6,15,5,3,10,4,12,9,2] [] [] t227070 = true := by
  decide +kernel
def t227069 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t227069_ok : checkTreeNode 11 72 16 [1,6,0,5,3,10,4,12,9,2] [15] [] t227069 = true := by
  decide +kernel
def t227068 : CertTree := (.advance 3 5 t229177)
theorem t227068_ok : checkTreeNode 11 72 16 [1,5,0,13,3,8,4,10,7,2] [] [] t227068 = true := by
  dsimp only [t227068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229177_ok]
  decide +kernel
def t227067 : CertTree := (.branch false t229175 [(7,t229176)])
theorem t227067_ok : checkTreeNode 11 72 16 [1,5,14,10,3,8,4,0,7,2] [] [] t227067 = true := by
  dsimp only [t227067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229175_ok,t229176_ok]
  decide +kernel
def t227066 : CertTree := (.branch false t229173 [(2,t229174)])
theorem t227066_ok : checkTreeNode 11 72 16 [1,5,0,8,3,10,4,15,7,2] [12] [] t227066 = true := by
  dsimp only [t227066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229173_ok,t229174_ok]
  decide +kernel
def t227065 : CertTree := (.conflictDup 0 3 3 6)
theorem t227065_ok : checkTreeNode 11 72 16 [1,5,15,8,3,10,4,0,7,2] [12] [] t227065 = true := by
  decide +kernel
def t227064 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227064_ok : checkTreeNode 11 72 16 [1,5,0,8,3,10,4,0,7,2] [15,12] [] t227064 = true := by
  decide +kernel
def t227063 : CertTree := (.advance 8 10 t229172)
theorem t227063_ok : checkTreeNode 11 72 16 [1,5,0,7,3,8,4,9,14,2] [] [] t227063 = true := by
  dsimp only [t227063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229172_ok]
  decide +kernel
def t223086 : CertTree := (.conflictDup 4 6 6 9)
theorem t223086_ok : checkTreeNode 11 72 15 [1,11,0,5,3,14,4,6,7,2] [] [] t223086 = true := by
  decide +kernel
def t223085 : CertTree := (.conflictDup 2 4 6 10)
theorem t223085_ok : checkTreeNode 11 72 15 [1,11,14,5,3,0,4,6,7,2] [] [] t223085 = true := by
  decide +kernel
def t223084 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t223084_ok : checkTreeNode 11 72 15 [1,11,0,5,3,0,4,6,7,2] [14] [] t223084 = true := by
  decide +kernel
def t223083 : CertTree := (.branch false t227069 [(2,t227070)])
theorem t223083_ok : checkTreeNode 11 72 15 [1,6,0,5,3,10,4,12,9,2] [] [] t223083 = true := by
  dsimp only [t223083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227069_ok,t227070_ok]
  decide +kernel
def t223082 : CertTree := (.conflictDup 4 6 7 10)
theorem t223082_ok : checkTreeNode 11 72 15 [1,7,5,0,3,14,4,6,9,2] [] [] t223082 = true := by
  decide +kernel
def t223081 : CertTree := (.conflictDup 3 5 7 10)
theorem t223081_ok : checkTreeNode 11 72 15 [1,7,5,14,3,0,4,6,9,2] [] [] t223081 = true := by
  decide +kernel
def t223080 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t223080_ok : checkTreeNode 11 72 15 [1,7,5,0,3,0,4,6,9,2] [14] [] t223080 = true := by
  decide +kernel
def t223079 : CertTree := (.conflictDup 4 6 7 9)
theorem t223079_ok : checkTreeNode 11 72 15 [1,6,5,0,3,14,4,9,8,2] [] [] t223079 = true := by
  decide +kernel
def t223078 : CertTree := (.conflictDup 2 4 7 10)
theorem t223078_ok : checkTreeNode 11 72 15 [1,6,5,14,3,0,4,9,8,2] [] [] t223078 = true := by
  decide +kernel
def t223077 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t223077_ok : checkTreeNode 11 72 15 [1,6,5,0,3,0,4,9,8,2] [14] [] t223077 = true := by
  decide +kernel
def t223076 : CertTree := (.advance 4 7 t227068)
theorem t223076_ok : checkTreeNode 11 72 15 [1,5,0,13,3,8,4,10,7,2] [] [] t223076 = true := by
  dsimp only [t223076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227068_ok]
  decide +kernel
def t223075 : CertTree := (.conflictDup 3 6 7 9)
theorem t223075_ok : checkTreeNode 11 72 15 [1,5,0,10,3,8,4,14,7,2] [] [] t223075 = true := by
  decide +kernel
def t223074 : CertTree := (.advance 4 7 t227067)
theorem t223074_ok : checkTreeNode 11 72 15 [1,5,14,10,3,8,4,0,7,2] [] [] t223074 = true := by
  dsimp only [t223074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227067_ok]
  decide +kernel
def t223073 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t223073_ok : checkTreeNode 11 72 15 [1,5,0,10,3,8,4,0,7,2] [14] [] t223073 = true := by
  decide +kernel
def t223072 : CertTree := (.branch false t227064 [(2,t227065),(7,t227066)])
theorem t223072_ok : checkTreeNode 11 72 15 [1,5,0,8,3,10,4,0,7,2] [12] [] t223072 = true := by
  dsimp only [t223072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227064_ok,t227065_ok,t227066_ok]
  decide +kernel
def t223071 : CertTree := (.conflictDup 2 4 7 10)
theorem t223071_ok : checkTreeNode 11 72 15 [1,5,14,8,3,12,4,13,7,2] [10] [] t223071 = true := by
  decide +kernel
def t223070 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223070_ok : checkTreeNode 11 72 15 [1,5,0,8,3,12,4,13,7,2] [14,10] [] t223070 = true := by
  decide +kernel
def t223069 : CertTree := (.conflictDup 4 6 7 10)
theorem t223069_ok : checkTreeNode 11 72 15 [1,5,0,9,3,14,4,7,8,2] [13] [] t223069 = true := by
  decide +kernel
def t223068 : CertTree := (.conflictDup 1 3 6 9)
theorem t223068_ok : checkTreeNode 11 72 15 [1,5,14,9,3,0,4,7,8,2] [13] [] t223068 = true := by
  decide +kernel
def t223067 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t223067_ok : checkTreeNode 11 72 15 [1,5,0,9,3,0,4,7,8,2] [14,13] [] t223067 = true := by
  decide +kernel
def t223066 : CertTree := (.advance 4 7 t227063)
theorem t223066_ok : checkTreeNode 11 72 15 [1,5,0,7,3,8,4,9,14,2] [] [] t223066 = true := by
  dsimp only [t223066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227063_ok]
  decide +kernel
def t223065 : CertTree := (.conflictDup 2 4 5 8)
theorem t223065_ok : checkTreeNode 11 72 15 [1,5,14,7,3,8,4,9,0,2] [] [] t223065 = true := by
  decide +kernel
def t223064 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t223064_ok : checkTreeNode 11 72 15 [1,5,0,7,3,8,4,9,0,2] [14] [] t223064 = true := by
  decide +kernel
def t213674 : CertTree := (.branch false t223084 [(2,t223085),(5,t223086)])
theorem t213674_ok : checkTreeNode 11 72 14 [1,11,0,5,3,0,4,6,7,2] [] [] t213674 = true := by
  dsimp only [t213674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223084_ok,t223085_ok,t223086_ok]
  decide +kernel
def t213673 : CertTree := (.advance 5 7 t223083)
theorem t213673_ok : checkTreeNode 11 72 14 [1,6,0,5,3,10,4,12,9,2] [] [] t213673 = true := by
  dsimp only [t213673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223083_ok]
  decide +kernel
def t213672 : CertTree := (.branch false t223080 [(3,t223081),(5,t223082)])
theorem t213672_ok : checkTreeNode 11 72 14 [1,7,5,0,3,0,4,6,9,2] [] [] t213672 = true := by
  dsimp only [t213672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223080_ok,t223081_ok,t223082_ok]
  decide +kernel
def t213671 : CertTree := (.branch false t223077 [(3,t223078),(5,t223079)])
theorem t213671_ok : checkTreeNode 11 72 14 [1,6,5,0,3,0,4,9,8,2] [] [] t213671 = true := by
  dsimp only [t213671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223077_ok,t223078_ok,t223079_ok]
  decide +kernel
def t213670 : CertTree := (.advance 6 8 t223076)
theorem t213670_ok : checkTreeNode 11 72 14 [1,5,0,13,3,8,4,10,7,2] [] [] t213670 = true := by
  dsimp only [t213670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223076_ok]
  decide +kernel
def t213669 : CertTree := (.conflictDup 0 3 7 10)
theorem t213669_ok : checkTreeNode 11 72 14 [1,5,13,0,3,8,4,10,7,2] [] [] t213669 = true := by
  decide +kernel
def t213668 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t213668_ok : checkTreeNode 11 72 14 [1,5,0,0,3,8,4,10,7,2] [13] [] t213668 = true := by
  decide +kernel
def t213667 : CertTree := (.branch false t223073 [(2,t223074),(7,t223075)])
theorem t213667_ok : checkTreeNode 11 72 14 [1,5,0,10,3,8,4,0,7,2] [] [] t213667 = true := by
  dsimp only [t213667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223073_ok,t223074_ok,t223075_ok]
  decide +kernel
def t213666 : CertTree := (.conflictDup 5 7 7 9)
theorem t213666_ok : checkTreeNode 11 72 14 [1,5,0,8,3,13,4,10,7,2] [12] [] t213666 = true := by
  decide +kernel
def t213665 : CertTree := (.conflictDup 0 3 7 10)
theorem t213665_ok : checkTreeNode 11 72 14 [1,5,13,8,3,0,4,10,7,2] [12] [] t213665 = true := by
  decide +kernel
def t213664 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213664_ok : checkTreeNode 11 72 14 [1,5,0,8,3,0,4,10,7,2] [13,12] [] t213664 = true := by
  decide +kernel
def t213663 : CertTree := (.advance 5 7 t223072)
theorem t213663_ok : checkTreeNode 11 72 14 [1,5,0,8,3,10,4,0,7,2] [12] [] t213663 = true := by
  dsimp only [t213663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223072_ok]
  decide +kernel
def t213662 : CertTree := (.conflictDup 4 6 6 8)
theorem t213662_ok : checkTreeNode 11 72 14 [1,5,0,8,3,13,4,12,7,2] [10] [] t213662 = true := by
  decide +kernel
def t213661 : CertTree := (.conflictDup 2 4 7 10)
theorem t213661_ok : checkTreeNode 11 72 14 [1,5,13,8,3,0,4,12,7,2] [10] [] t213661 = true := by
  decide +kernel
def t213660 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213660_ok : checkTreeNode 11 72 14 [1,5,0,8,3,0,4,12,7,2] [13,10] [] t213660 = true := by
  decide +kernel
def t213659 : CertTree := (.branch false t223070 [(2,t223071)])
theorem t213659_ok : checkTreeNode 11 72 14 [1,5,0,8,3,12,4,13,7,2] [10] [] t213659 = true := by
  dsimp only [t213659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223070_ok,t223071_ok]
  decide +kernel
def t213658 : CertTree := (.conflictDup 0 3 4 7)
theorem t213658_ok : checkTreeNode 11 72 14 [1,5,13,8,3,12,4,0,7,2] [10] [] t213658 = true := by
  decide +kernel
def t213657 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213657_ok : checkTreeNode 11 72 14 [1,5,0,8,3,12,4,0,7,2] [13,10] [] t213657 = true := by
  decide +kernel
def t213656 : CertTree := (.conflictDup 5 7 7 10)
theorem t213656_ok : checkTreeNode 11 72 14 [1,5,0,9,3,13,4,7,8,2] [] [] t213656 = true := by
  decide +kernel
def t213655 : CertTree := (.conflictDup 0 3 6 9)
theorem t213655_ok : checkTreeNode 11 72 14 [1,5,13,9,3,0,4,7,8,2] [] [] t213655 = true := by
  decide +kernel
def t213654 : CertTree := (.branch false t223067 [(2,t223068),(5,t223069)])
theorem t213654_ok : checkTreeNode 11 72 14 [1,5,0,9,3,0,4,7,8,2] [13] [] t213654 = true := by
  dsimp only [t213654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223067_ok,t223068_ok,t223069_ok]
  decide +kernel
def t213653 : CertTree := (.conflictDup 5 7 7 9)
theorem t213653_ok : checkTreeNode 11 72 14 [1,5,0,7,3,13,4,8,9,2] [] [] t213653 = true := by
  decide +kernel
def t213652 : CertTree := (.conflictDup 0 3 7 10)
theorem t213652_ok : checkTreeNode 11 72 14 [1,5,13,7,3,0,4,8,9,2] [] [] t213652 = true := by
  decide +kernel
def t213651 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t213651_ok : checkTreeNode 11 72 14 [1,5,0,7,3,0,4,8,9,2] [13] [] t213651 = true := by
  decide +kernel
def t213650 : CertTree := (.branch false t223064 [(2,t223065),(8,t223066)])
theorem t213650_ok : checkTreeNode 11 72 14 [1,5,0,7,3,8,4,9,0,2] [] [] t213650 = true := by
  dsimp only [t213650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223064_ok,t223065_ok,t223066_ok]
  decide +kernel
def t194914 : CertTree := (.advance 7 9 t213674)
theorem t194914_ok : checkTreeNode 11 72 13 [1,11,0,5,3,0,4,6,7,2] [] [] t194914 = true := by
  dsimp only [t194914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213674_ok]
  decide +kernel
def t194913 : CertTree := (.conflictDup 4 7 7 9)
theorem t194913_ok : checkTreeNode 11 72 13 [1,6,0,5,3,12,4,10,9,2] [] [] t194913 = true := by
  decide +kernel
def t194912 : CertTree := (.conflictDup 0 3 7 9)
theorem t194912_ok : checkTreeNode 11 72 13 [1,6,12,5,3,0,4,10,9,2] [] [] t194912 = true := by
  decide +kernel
def t194911 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t194911_ok : checkTreeNode 11 72 13 [1,6,0,5,3,0,4,10,9,2] [12] [] t194911 = true := by
  decide +kernel
def t194910 : CertTree := (.advance 4 6 t213673)
theorem t194910_ok : checkTreeNode 11 72 13 [1,6,0,5,3,10,4,12,9,2] [] [] t194910 = true := by
  dsimp only [t194910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213673_ok]
  decide +kernel
def t194909 : CertTree := (.conflictDup 2 4 4 7)
theorem t194909_ok : checkTreeNode 11 72 13 [1,6,12,5,3,10,4,0,9,2] [] [] t194909 = true := by
  decide +kernel
def t194908 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t194908_ok : checkTreeNode 11 72 13 [1,6,0,5,3,10,4,0,9,2] [12] [] t194908 = true := by
  decide +kernel
def t194907 : CertTree := (.conflictDup 1 4 7 9)
theorem t194907_ok : checkTreeNode 11 72 13 [1,6,10,5,3,0,4,12,9,2] [] [] t194907 = true := by
  decide +kernel
def t194906 : CertTree := (.conflictDup 1 3 5 7)
theorem t194906_ok : checkTreeNode 11 72 13 [1,6,10,5,3,12,4,0,9,2] [] [] t194906 = true := by
  decide +kernel
def t194905 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194905_ok : checkTreeNode 11 72 13 [1,6,10,5,3,0,4,0,9,2] [12] [] t194905 = true := by
  decide +kernel
def t194904 : CertTree := (.advance 0 3 t213672)
theorem t194904_ok : checkTreeNode 11 72 13 [1,7,5,0,3,0,4,6,9,2] [] [] t194904 = true := by
  dsimp only [t194904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213672_ok]
  decide +kernel
def t194903 : CertTree := (.advance 6 8 t213671)
theorem t194903_ok : checkTreeNode 11 72 13 [1,6,5,0,3,0,4,9,8,2] [] [] t194903 = true := by
  dsimp only [t194903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213671_ok]
  decide +kernel
def t194902 : CertTree := (.branch false t213668 [(2,t213669),(3,t213670)])
theorem t194902_ok : checkTreeNode 11 72 13 [1,5,0,0,3,8,4,10,7,2] [] [] t194902 = true := by
  dsimp only [t194902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213668_ok,t213669_ok,t213670_ok]
  decide +kernel
def t194901 : CertTree := (.advance 3 5 t213667)
theorem t194901_ok : checkTreeNode 11 72 13 [1,5,0,10,3,8,4,0,7,2] [] [] t194901 = true := by
  dsimp only [t194901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213667_ok]
  decide +kernel
def t194900 : CertTree := (.conflictDup 4 7 7 10)
theorem t194900_ok : checkTreeNode 11 72 13 [1,5,0,8,3,12,4,10,7,2] [] [] t194900 = true := by
  decide +kernel
def t194899 : CertTree := (.conflictDup 1 3 7 9)
theorem t194899_ok : checkTreeNode 11 72 13 [1,5,12,8,3,0,4,10,7,2] [] [] t194899 = true := by
  decide +kernel
def t194898 : CertTree := (.branch false t213664 [(2,t213665),(5,t213666)])
theorem t194898_ok : checkTreeNode 11 72 13 [1,5,0,8,3,0,4,10,7,2] [12] [] t194898 = true := by
  dsimp only [t194898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213664_ok,t213665_ok,t213666_ok]
  decide +kernel
def t194897 : CertTree := (.conflictDup 3 6 7 10)
theorem t194897_ok : checkTreeNode 11 72 13 [1,5,0,8,3,10,4,12,7,2] [] [] t194897 = true := by
  decide +kernel
def t194896 : CertTree := (.conflictDup 1 3 4 7)
theorem t194896_ok : checkTreeNode 11 72 13 [1,5,12,8,3,10,4,0,7,2] [] [] t194896 = true := by
  decide +kernel
def t194895 : CertTree := (.advance 4 6 t213663)
theorem t194895_ok : checkTreeNode 11 72 13 [1,5,0,8,3,10,4,0,7,2] [12] [] t194895 = true := by
  dsimp only [t194895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213663_ok]
  decide +kernel
def t194894 : CertTree := (.conflictDup 2 5 7 10)
theorem t194894_ok : checkTreeNode 11 72 13 [1,5,10,8,3,0,4,12,7,2] [] [] t194894 = true := by
  decide +kernel
def t194893 : CertTree := (.conflictDup 0 3 5 7)
theorem t194893_ok : checkTreeNode 11 72 13 [1,5,10,8,3,12,4,0,7,2] [] [] t194893 = true := by
  decide +kernel
def t194892 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194892_ok : checkTreeNode 11 72 13 [1,5,10,8,3,0,4,0,7,2] [12] [] t194892 = true := by
  decide +kernel
def t194891 : CertTree := (.branch false t213660 [(2,t213661),(5,t213662)])
theorem t194891_ok : checkTreeNode 11 72 13 [1,5,0,8,3,0,4,12,7,2] [10] [] t194891 = true := by
  dsimp only [t194891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213660_ok,t213661_ok,t213662_ok]
  decide +kernel
def t194890 : CertTree := (.branch false t213657 [(2,t213658),(7,t213659)])
theorem t194890_ok : checkTreeNode 11 72 13 [1,5,0,8,3,12,4,0,7,2] [10] [] t194890 = true := by
  dsimp only [t194890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213657_ok,t213658_ok,t213659_ok]
  decide +kernel
def t194889 : CertTree := (.dual 10000 [(1111,p 0x2a520e4483143988),(556,p 0x21081a318a)] [])
theorem t194889_ok : checkTreeNode 11 72 13 [1,5,12,8,3,0,4,0,7,2] [10] [] t194889 = true := by
  decide +kernel
def t194888 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t194888_ok : checkTreeNode 11 72 13 [1,5,0,8,3,0,4,0,7,2] [12,10] [] t194888 = true := by
  decide +kernel
def t194887 : CertTree := (.conflictDup 4 6 6 8)
theorem t194887_ok : checkTreeNode 11 72 13 [1,5,0,10,3,12,4,11,7,2] [8] [] t194887 = true := by
  decide +kernel
def t194886 : CertTree := (.conflictDup 0 3 7 9)
theorem t194886_ok : checkTreeNode 11 72 13 [1,5,12,10,3,0,4,11,7,2] [8] [] t194886 = true := by
  decide +kernel
def t194885 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194885_ok : checkTreeNode 11 72 13 [1,5,0,10,3,0,4,11,7,2] [12,8] [] t194885 = true := by
  decide +kernel
def t194884 : CertTree := (.dual 8 [(1,p 0x2c318818c2),(3,p 0x18c6)] [])
theorem t194884_ok : checkTreeNode 11 72 13 [1,5,0,10,3,11,4,12,7,2] [8] [] t194884 = true := by
  decide +kernel
def t194883 : CertTree := (.conflictDup 0 3 4 7)
theorem t194883_ok : checkTreeNode 11 72 13 [1,5,12,10,3,11,4,0,7,2] [8] [] t194883 = true := by
  decide +kernel
def t194882 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194882_ok : checkTreeNode 11 72 13 [1,5,0,10,3,11,4,0,7,2] [12,8] [] t194882 = true := by
  decide +kernel
def t194881 : CertTree := (.branch false t213654 [(2,t213655),(5,t213656)])
theorem t194881_ok : checkTreeNode 11 72 13 [1,5,0,9,3,0,4,7,8,2] [] [] t194881 = true := by
  dsimp only [t194881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213654_ok,t213655_ok,t213656_ok]
  decide +kernel
def t194880 : CertTree := (.branch false t213651 [(2,t213652),(5,t213653)])
theorem t194880_ok : checkTreeNode 11 72 13 [1,5,0,7,3,0,4,8,9,2] [] [] t194880 = true := by
  dsimp only [t194880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213651_ok,t213652_ok,t213653_ok]
  decide +kernel
def t194879 : CertTree := (.advance 6 8 t213650)
theorem t194879_ok : checkTreeNode 11 72 13 [1,5,0,7,3,8,4,9,0,2] [] [] t194879 = true := by
  dsimp only [t194879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213650_ok]
  decide +kernel
def t194878 : CertTree := (.conflictDup 1 5 7 10)
theorem t194878_ok : checkTreeNode 11 72 13 [1,5,8,7,3,0,4,12,9,2] [] [] t194878 = true := by
  decide +kernel
def t194877 : CertTree := (.conflictDup 2 4 4 6)
theorem t194877_ok : checkTreeNode 11 72 13 [1,5,8,7,3,12,4,0,9,2] [] [] t194877 = true := by
  decide +kernel
def t194876 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194876_ok : checkTreeNode 11 72 13 [1,5,8,7,3,0,4,0,9,2] [12] [] t194876 = true := by
  decide +kernel
def t166118 : CertTree := (.dual 5 [(1,p 0xb1c318818c2),(1,p 0x1618c6),(1,p 0x1218c6)] [])
theorem t166118_ok : checkTreeNode 11 72 12 [1,6,0,0,3,5,4,10,11,2] [] [] t166118 = true := by
  decide +kernel
def t166117 : CertTree := (.conflictDup 3 5 6 8)
theorem t166117_ok : checkTreeNode 11 72 12 [1,6,0,11,3,5,4,10,0,2] [] [] t166117 = true := by
  decide +kernel
def t166116 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t166116_ok : checkTreeNode 11 72 12 [1,6,11,0,3,5,4,10,0,2] [] [] t166116 = true := by
  decide +kernel
def t166115 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t166115_ok : checkTreeNode 11 72 12 [1,6,0,0,3,5,4,10,0,2] [11] [] t166115 = true := by
  decide +kernel
def t166114 : CertTree := (.conflictDup 5 7 7 10)
theorem t166114_ok : checkTreeNode 11 72 12 [1,0,0,5,3,11,4,6,7,2] [] [] t166114 = true := by
  decide +kernel
def t166113 : CertTree := (.conflictDup 2 5 6 10)
theorem t166113_ok : checkTreeNode 11 72 12 [1,0,11,5,3,0,4,6,7,2] [] [] t166113 = true := by
  decide +kernel
def t166112 : CertTree := (.advance 0 2 t194914)
theorem t166112_ok : checkTreeNode 11 72 12 [1,11,0,5,3,0,4,6,7,2] [] [] t166112 = true := by
  dsimp only [t166112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194914_ok]
  decide +kernel
def t166111 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t166111_ok : checkTreeNode 11 72 12 [1,0,0,5,3,0,4,6,7,2] [11] [] t166111 = true := by
  decide +kernel
def t166110 : CertTree := (.branch false t194911 [(2,t194912),(5,t194913)])
theorem t166110_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,4,10,9,2] [] [] t166110 = true := by
  dsimp only [t166110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194911_ok,t194912_ok,t194913_ok]
  decide +kernel
def t166109 : CertTree := (.branch false t194908 [(2,t194909),(7,t194910)])
theorem t166109_ok : checkTreeNode 11 72 12 [1,6,0,5,3,10,4,0,9,2] [] [] t166109 = true := by
  dsimp only [t166109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194908_ok,t194909_ok,t194910_ok]
  decide +kernel
def t166108 : CertTree := (.branch false t194905 [(5,t194906),(7,t194907)])
theorem t166108_ok : checkTreeNode 11 72 12 [1,6,10,5,3,0,4,0,9,2] [] [] t166108 = true := by
  dsimp only [t166108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194905_ok,t194906_ok,t194907_ok]
  decide +kernel
def t166107 : CertTree := (.conflictDup 3 6 7 9)
theorem t166107_ok : checkTreeNode 11 72 12 [1,6,0,5,3,11,4,9,10,2] [] [] t166107 = true := by
  decide +kernel
def t166106 : CertTree := (.conflictDup 2 5 7 9)
theorem t166106_ok : checkTreeNode 11 72 12 [1,6,11,5,3,0,4,9,10,2] [] [] t166106 = true := by
  decide +kernel
def t166105 : CertTree := (.dual 9998 [(667,p 0x4c731439882c518820c2),(666,p 0x44731439882c418820c2)] [])
theorem t166105_ok : checkTreeNode 11 72 12 [1,6,0,5,3,0,4,9,10,2] [11] [] t166105 = true := by
  decide +kernel
def t166104 : CertTree := (.conflictDup 6 8 8 10)
theorem t166104_ok : checkTreeNode 11 72 12 [1,6,10,5,3,0,4,9,11,2] [] [] t166104 = true := by
  decide +kernel
def t166103 : CertTree := (.conflictDup 1 5 5 8)
theorem t166103_ok : checkTreeNode 11 72 12 [1,6,10,5,3,11,4,9,0,2] [] [] t166103 = true := by
  decide +kernel
def t166102 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t166102_ok : checkTreeNode 11 72 12 [1,6,10,5,3,0,4,9,0,2] [11] [] t166102 = true := by
  decide +kernel
def t166101 : CertTree := (.conflictDup 5 7 8 10)
theorem t166101_ok : checkTreeNode 11 72 12 [1,6,0,5,3,9,4,10,11,2] [] [] t166101 = true := by
  decide +kernel
def t166100 : CertTree := (.conflictDup 0 4 5 8)
theorem t166100_ok : checkTreeNode 11 72 12 [1,6,11,5,3,9,4,10,0,2] [] [] t166100 = true := by
  decide +kernel
def t166099 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166099_ok : checkTreeNode 11 72 12 [1,6,0,5,3,9,4,10,0,2] [11] [] t166099 = true := by
  decide +kernel
def t166098 : CertTree := (.advance 1 3 t194904)
theorem t166098_ok : checkTreeNode 11 72 12 [1,7,5,0,3,0,4,6,9,2] [] [] t166098 = true := by
  dsimp only [t166098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194904_ok]
  decide +kernel
def t166097 : CertTree := (.advance 0 3 t194903)
theorem t166097_ok : checkTreeNode 11 72 12 [1,6,5,0,3,0,4,9,8,2] [] [] t166097 = true := by
  dsimp only [t166097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194903_ok]
  decide +kernel
def t166096 : CertTree := (.conflictDup 5 7 7 9)
theorem t166096_ok : checkTreeNode 11 72 12 [1,5,0,10,3,11,4,8,7,2] [] [] t166096 = true := by
  decide +kernel
def t166095 : CertTree := (.conflictDup 0 3 7 10)
theorem t166095_ok : checkTreeNode 11 72 12 [1,5,11,10,3,0,4,8,7,2] [] [] t166095 = true := by
  decide +kernel
def t166094 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t166094_ok : checkTreeNode 11 72 12 [1,5,0,10,3,0,4,8,7,2] [11] [] t166094 = true := by
  decide +kernel
def t166093 : CertTree := (.advance 5 7 t194902)
theorem t166093_ok : checkTreeNode 11 72 12 [1,5,0,0,3,8,4,10,7,2] [] [] t166093 = true := by
  dsimp only [t166093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194902_ok]
  decide +kernel
def t166092 : CertTree := (.advance 5 7 t194901)
theorem t166092_ok : checkTreeNode 11 72 12 [1,5,0,10,3,8,4,0,7,2] [] [] t166092 = true := by
  dsimp only [t166092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194901_ok]
  decide +kernel
def t166091 : CertTree := (.branch false t194898 [(2,t194899),(5,t194900)])
theorem t166091_ok : checkTreeNode 11 72 12 [1,5,0,8,3,0,4,10,7,2] [] [] t166091 = true := by
  dsimp only [t166091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194898_ok,t194899_ok,t194900_ok]
  decide +kernel
def t166090 : CertTree := (.branch false t194895 [(2,t194896),(7,t194897)])
theorem t166090_ok : checkTreeNode 11 72 12 [1,5,0,8,3,10,4,0,7,2] [] [] t166090 = true := by
  dsimp only [t166090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194895_ok,t194896_ok,t194897_ok]
  decide +kernel
def t166089 : CertTree := (.branch false t194892 [(5,t194893),(7,t194894)])
theorem t166089_ok : checkTreeNode 11 72 12 [1,5,10,8,3,0,4,0,7,2] [] [] t166089 = true := by
  dsimp only [t166089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194892_ok,t194893_ok,t194894_ok]
  decide +kernel
def t166088 : CertTree := (.branch false t194888 [(2,t194889),(5,t194890),(7,t194891)])
theorem t166088_ok : checkTreeNode 11 72 12 [1,5,0,8,3,0,4,0,7,2] [10] [] t166088 = true := by
  dsimp only [t166088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194888_ok,t194889_ok,t194890_ok,t194891_ok]
  decide +kernel
def t166087 : CertTree := (.dual 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] [])
theorem t166087_ok : checkTreeNode 11 72 12 [1,5,8,0,3,0,4,11,7,2] [10] [] t166087 = true := by
  decide +kernel
def t166086 : CertTree := (.conflictDup 0 3 4 6)
theorem t166086_ok : checkTreeNode 11 72 12 [1,5,8,0,3,11,4,0,7,2] [10] [] t166086 = true := by
  decide +kernel
def t166085 : CertTree := (.conflictDup 0 3 3 5)
theorem t166085_ok : checkTreeNode 11 72 12 [1,5,8,11,3,0,4,0,7,2] [10] [] t166085 = true := by
  decide +kernel
def t166084 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t166084_ok : checkTreeNode 11 72 12 [1,5,8,0,3,0,4,0,7,2] [11,10] [] t166084 = true := by
  decide +kernel
def t166083 : CertTree := (.branch false t194885 [(2,t194886),(5,t194887)])
theorem t166083_ok : checkTreeNode 11 72 12 [1,5,0,10,3,0,4,11,7,2] [8] [] t166083 = true := by
  dsimp only [t166083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194885_ok,t194886_ok,t194887_ok]
  decide +kernel
def t166082 : CertTree := (.branch false t194882 [(2,t194883),(7,t194884)])
theorem t166082_ok : checkTreeNode 11 72 12 [1,5,0,10,3,11,4,0,7,2] [8] [] t166082 = true := by
  dsimp only [t166082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194882_ok,t194883_ok,t194884_ok]
  decide +kernel
def t166081 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t166081_ok : checkTreeNode 11 72 12 [1,5,11,10,3,0,4,0,7,2] [8] [] t166081 = true := by
  decide +kernel
def t166080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t166080_ok : checkTreeNode 11 72 12 [1,5,0,10,3,0,4,0,7,2] [11,8] [] t166080 = true := by
  decide +kernel
def t166079 : CertTree := (.conflictDup 1 3 6 8)
theorem t166079_ok : checkTreeNode 11 72 12 [1,5,10,0,3,0,4,11,7,2] [8] [] t166079 = true := by
  decide +kernel
def t166078 : CertTree := (.conflictDup 1 3 5 7)
theorem t166078_ok : checkTreeNode 11 72 12 [1,5,10,0,3,11,4,0,7,2] [8] [] t166078 = true := by
  decide +kernel
def t166077 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t166077_ok : checkTreeNode 11 72 12 [1,5,10,11,3,0,4,0,7,2] [8] [] t166077 = true := by
  decide +kernel
def t166076 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t166076_ok : checkTreeNode 11 72 12 [1,5,10,0,3,0,4,0,7,2] [11,8] [] t166076 = true := by
  decide +kernel
def t166075 : CertTree := (.advance 3 5 t194881)
theorem t166075_ok : checkTreeNode 11 72 12 [1,5,0,9,3,0,4,7,8,2] [] [] t166075 = true := by
  dsimp only [t166075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194881_ok]
  decide +kernel
def t166074 : CertTree := (.advance 6 8 t194880)
theorem t166074_ok : checkTreeNode 11 72 12 [1,5,0,7,3,0,4,8,9,2] [] [] t166074 = true := by
  dsimp only [t166074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194880_ok]
  decide +kernel
def t166073 : CertTree := (.conflictDup 1 4 7 10)
theorem t166073_ok : checkTreeNode 11 72 12 [1,5,9,7,3,0,4,8,11,2] [] [] t166073 = true := by
  decide +kernel
def t166072 : CertTree := (.conflictDup 0 3 5 7)
theorem t166072_ok : checkTreeNode 11 72 12 [1,5,9,7,3,11,4,8,0,2] [] [] t166072 = true := by
  decide +kernel
def t166071 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t166071_ok : checkTreeNode 11 72 12 [1,5,9,7,3,0,4,8,0,2] [11] [] t166071 = true := by
  decide +kernel
def t166070 : CertTree := (.advance 5 7 t194879)
theorem t166070_ok : checkTreeNode 11 72 12 [1,5,0,7,3,8,4,9,0,2] [] [] t166070 = true := by
  dsimp only [t166070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194879_ok]
  decide +kernel
def t166069 : CertTree := (.branch false t194876 [(5,t194877),(7,t194878)])
theorem t166069_ok : checkTreeNode 11 72 12 [1,5,8,7,3,0,4,0,9,2] [] [] t166069 = true := by
  dsimp only [t166069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194876_ok,t194877_ok,t194878_ok]
  decide +kernel
def t129543 : CertTree := (.conflictDup 4 7 8 10)
theorem t129543_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,4,0,10,2] [] [] t129543 = true := by
  decide +kernel
def t129542 : CertTree := (.branch false t166115 [(2,t166116),(3,t166117),(8,t166118)])
theorem t129542_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,4,10,0,2] [] [] t129542 = true := by
  dsimp only [t129542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166115_ok,t166116_ok,t166117_ok,t166118_ok]
  decide +kernel
def t129541 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t129541_ok : checkTreeNode 11 72 11 [1,6,0,10,3,5,4,0,0,2] [] [] t129541 = true := by
  decide +kernel
def t129540 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t129540_ok : checkTreeNode 11 72 11 [1,6,10,0,3,5,4,0,0,2] [] [] t129540 = true := by
  decide +kernel
def t129539 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t129539_ok : checkTreeNode 11 72 11 [1,6,0,0,3,5,4,0,0,2] [10] [] t129539 = true := by
  decide +kernel
def t129538 : CertTree := (.branch false t166111 [(1,t166112),(2,t166113),(5,t166114)])
theorem t129538_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,4,6,7,2] [] [] t129538 = true := by
  dsimp only [t129538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166111_ok,t166112_ok,t166113_ok,t166114_ok]
  decide +kernel
def t129537 : CertTree := (.conflictDup 2 5 6 8)
theorem t129537_ok : checkTreeNode 11 72 11 [1,0,6,5,3,0,4,10,7,2] [] [] t129537 = true := by
  decide +kernel
def t129536 : CertTree := (.conflictDup 2 5 5 7)
theorem t129536_ok : checkTreeNode 11 72 11 [1,0,6,5,3,10,4,0,7,2] [] [] t129536 = true := by
  decide +kernel
def t129535 : CertTree := (.conflictDup 0 2 2 4)
theorem t129535_ok : checkTreeNode 11 72 11 [1,10,6,5,3,0,4,0,7,2] [] [] t129535 = true := by
  decide +kernel
def t129534 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t129534_ok : checkTreeNode 11 72 11 [1,0,6,5,3,0,4,0,7,2] [10] [] t129534 = true := by
  decide +kernel
def t129533 : CertTree := (.advance 8 10 t166110)
theorem t129533_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,4,10,9,2] [] [] t129533 = true := by
  dsimp only [t129533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166110_ok]
  decide +kernel
def t129532 : CertTree := (.advance 8 10 t166109)
theorem t129532_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,4,0,9,2] [] [] t129532 = true := by
  dsimp only [t129532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166109_ok]
  decide +kernel
def t129531 : CertTree := (.advance 8 10 t166108)
theorem t129531_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,4,0,9,2] [] [] t129531 = true := by
  dsimp only [t129531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166108_ok]
  decide +kernel
def t129530 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t129530_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,4,0,9,2] [10] [] t129530 = true := by
  decide +kernel
def t129529 : CertTree := (.branch false t166105 [(2,t166106),(5,t166107)])
theorem t129529_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,4,9,10,2] [] [] t129529 = true := by
  dsimp only [t129529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166105_ok,t166106_ok,t166107_ok]
  decide +kernel
def t129528 : CertTree := (.conflictDup 4 6 6 8)
theorem t129528_ok : checkTreeNode 11 72 11 [1,6,0,5,3,10,4,9,0,2] [] [] t129528 = true := by
  decide +kernel
def t129527 : CertTree := (.branch false t166102 [(5,t166103),(8,t166104)])
theorem t129527_ok : checkTreeNode 11 72 11 [1,6,10,5,3,0,4,9,0,2] [] [] t129527 = true := by
  dsimp only [t129527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166102_ok,t166103_ok,t166104_ok]
  decide +kernel
def t129526 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t129526_ok : checkTreeNode 11 72 11 [1,6,0,5,3,0,4,9,0,2] [10] [] t129526 = true := by
  decide +kernel
def t129525 : CertTree := (.conflictDup 4 6 8 10)
theorem t129525_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,4,0,10,2] [] [] t129525 = true := by
  decide +kernel
def t129524 : CertTree := (.branch false t166099 [(2,t166100),(8,t166101)])
theorem t129524_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,4,10,0,2] [] [] t129524 = true := by
  dsimp only [t129524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166099_ok,t166100_ok,t166101_ok]
  decide +kernel
def t129523 : CertTree := (.conflictDup 1 3 4 7)
theorem t129523_ok : checkTreeNode 11 72 11 [1,6,10,5,3,9,4,0,0,2] [] [] t129523 = true := by
  decide +kernel
def t129522 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t129522_ok : checkTreeNode 11 72 11 [1,6,0,5,3,9,4,0,0,2] [10] [] t129522 = true := by
  decide +kernel
def t129521 : CertTree := (.advance 8 10 t166098)
theorem t129521_ok : checkTreeNode 11 72 11 [1,7,5,0,3,0,4,6,9,2] [] [] t129521 = true := by
  dsimp only [t129521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166098_ok]
  decide +kernel
def t129520 : CertTree := (.advance 1 3 t166097)
theorem t129520_ok : checkTreeNode 11 72 11 [1,6,5,0,3,0,4,9,8,2] [] [] t129520 = true := by
  dsimp only [t129520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166097_ok]
  decide +kernel
def t129519 : CertTree := (.conflictDup 4 7 7 10)
theorem t129519_ok : checkTreeNode 11 72 11 [1,5,0,0,3,10,4,8,7,2] [] [] t129519 = true := by
  decide +kernel
def t129518 : CertTree := (.branch false t166094 [(2,t166095),(5,t166096)])
theorem t129518_ok : checkTreeNode 11 72 11 [1,5,0,10,3,0,4,8,7,2] [] [] t129518 = true := by
  dsimp only [t129518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166094_ok,t166095_ok,t166096_ok]
  decide +kernel
def t129517 : CertTree := (.conflictDup 1 3 7 9)
theorem t129517_ok : checkTreeNode 11 72 11 [1,5,10,0,3,0,4,8,7,2] [] [] t129517 = true := by
  decide +kernel
def t129516 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t129516_ok : checkTreeNode 11 72 11 [1,5,0,0,3,0,4,8,7,2] [10] [] t129516 = true := by
  decide +kernel
def t129515 : CertTree := (.advance 4 6 t166093)
theorem t129515_ok : checkTreeNode 11 72 11 [1,5,0,0,3,8,4,10,7,2] [] [] t129515 = true := by
  dsimp only [t129515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166093_ok]
  decide +kernel
def t129514 : CertTree := (.advance 4 6 t166092)
theorem t129514_ok : checkTreeNode 11 72 11 [1,5,0,10,3,8,4,0,7,2] [] [] t129514 = true := by
  dsimp only [t129514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166092_ok]
  decide +kernel
def t129513 : CertTree := (.conflictDup 1 3 4 7)
theorem t129513_ok : checkTreeNode 11 72 11 [1,5,10,0,3,8,4,0,7,2] [] [] t129513 = true := by
  decide +kernel
def t129512 : CertTree := (.dual 10001 [(1667,p 0xa90838b1c318818c2),(833,p 0x10840b1c318818c2),(2500,p 0x21081618c6)] [])
theorem t129512_ok : checkTreeNode 11 72 11 [1,5,0,0,3,8,4,0,7,2] [10] [] t129512 = true := by
  decide +kernel
def t129511 : CertTree := (.advance 3 5 t166091)
theorem t129511_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,4,10,7,2] [] [] t129511 = true := by
  dsimp only [t129511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166091_ok]
  decide +kernel
def t129510 : CertTree := (.advance 3 5 t166090)
theorem t129510_ok : checkTreeNode 11 72 11 [1,5,0,8,3,10,4,0,7,2] [] [] t129510 = true := by
  dsimp only [t129510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166090_ok]
  decide +kernel
def t129509 : CertTree := (.advance 3 5 t166089)
theorem t129509_ok : checkTreeNode 11 72 11 [1,5,10,8,3,0,4,0,7,2] [] [] t129509 = true := by
  dsimp only [t129509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166089_ok]
  decide +kernel
def t129508 : CertTree := (.advance 3 5 t166088)
theorem t129508_ok : checkTreeNode 11 72 11 [1,5,0,8,3,0,4,0,7,2] [10] [] t129508 = true := by
  dsimp only [t129508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166088_ok]
  decide +kernel
def t129507 : CertTree := (.conflictDup 0 3 6 8)
theorem t129507_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,4,10,7,2] [] [] t129507 = true := by
  decide +kernel
def t129506 : CertTree := (.conflictDup 0 3 5 7)
theorem t129506_ok : checkTreeNode 11 72 11 [1,5,8,0,3,10,4,0,7,2] [] [] t129506 = true := by
  decide +kernel
def t129505 : CertTree := (.conflictDup 1 3 3 5)
theorem t129505_ok : checkTreeNode 11 72 11 [1,5,8,10,3,0,4,0,7,2] [] [] t129505 = true := by
  decide +kernel
def t129504 : CertTree := (.branch false t166084 [(3,t166085),(5,t166086),(7,t166087)])
theorem t129504_ok : checkTreeNode 11 72 11 [1,5,8,0,3,0,4,0,7,2] [10] [] t129504 = true := by
  dsimp only [t129504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166084_ok,t166085_ok,t166086_ok,t166087_ok]
  decide +kernel
def t129503 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t129503_ok : checkTreeNode 11 72 11 [1,5,0,0,3,0,4,10,7,2] [8] [] t129503 = true := by
  decide +kernel
def t129502 : CertTree := (.dual 10001 [(1667,p 0xa90838b1c318818c2),(833,p 0x10840b1c318818c2),(2500,p 0x21081618c6)] [])
theorem t129502_ok : checkTreeNode 11 72 11 [1,5,0,0,3,10,4,0,7,2] [8] [] t129502 = true := by
  decide +kernel
def t129501 : CertTree := (.branch false t166080 [(2,t166081),(5,t166082),(7,t166083)])
theorem t129501_ok : checkTreeNode 11 72 11 [1,5,0,10,3,0,4,0,7,2] [8] [] t129501 = true := by
  dsimp only [t129501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166080_ok,t166081_ok,t166082_ok,t166083_ok]
  decide +kernel
def t129500 : CertTree := (.branch false t166076 [(3,t166077),(5,t166078),(7,t166079)])
theorem t129500_ok : checkTreeNode 11 72 11 [1,5,10,0,3,0,4,0,7,2] [8] [] t129500 = true := by
  dsimp only [t129500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166076_ok,t166077_ok,t166078_ok,t166079_ok]
  decide +kernel
def t129499 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129499_ok : checkTreeNode 11 72 11 [1,5,0,0,3,0,4,0,7,2] [10,8] [] t129499 = true := by
  decide +kernel
def t129498 : CertTree := (.advance 6 8 t166075)
theorem t129498_ok : checkTreeNode 11 72 11 [1,5,0,9,3,0,4,7,8,2] [] [] t129498 = true := by
  dsimp only [t129498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166075_ok]
  decide +kernel
def t129497 : CertTree := (.conflictDup 3 5 8 10)
theorem t129497_ok : checkTreeNode 11 72 11 [1,5,8,9,3,0,4,7,10,2] [] [] t129497 = true := by
  decide +kernel
def t129496 : CertTree := (.conflictDup 0 3 5 7)
theorem t129496_ok : checkTreeNode 11 72 11 [1,5,8,9,3,10,4,7,0,2] [] [] t129496 = true := by
  decide +kernel
def t129495 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t129495_ok : checkTreeNode 11 72 11 [1,5,8,9,3,0,4,7,0,2] [10] [] t129495 = true := by
  decide +kernel
def t129494 : CertTree := (.advance 8 10 t166074)
theorem t129494_ok : checkTreeNode 11 72 11 [1,5,0,7,3,0,4,8,9,2] [] [] t129494 = true := by
  dsimp only [t129494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166074_ok]
  decide +kernel
def t129493 : CertTree := (.branch false t166071 [(5,t166072),(8,t166073)])
theorem t129493_ok : checkTreeNode 11 72 11 [1,5,9,7,3,0,4,8,0,2] [] [] t129493 = true := by
  dsimp only [t129493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166071_ok,t166072_ok,t166073_ok]
  decide +kernel
def t129492 : CertTree := (.advance 4 6 t166070)
theorem t129492_ok : checkTreeNode 11 72 11 [1,5,0,7,3,8,4,9,0,2] [] [] t129492 = true := by
  dsimp only [t129492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166070_ok]
  decide +kernel
def t129491 : CertTree := (.advance 8 10 t166069)
theorem t129491_ok : checkTreeNode 11 72 11 [1,5,8,7,3,0,4,0,9,2] [] [] t129491 = true := by
  dsimp only [t129491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166069_ok]
  decide +kernel
def t89977 : CertTree := (.branch false t129539 [(2,t129540),(3,t129541),(7,t129542),(8,t129543)])
theorem t89977_ok : checkTreeNode 11 72 10 [1,6,0,0,3,5,4,0,0,2] [] [] t89977 = true := by
  dsimp only [t89977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129539_ok,t129540_ok,t129541_ok,t129542_ok,t129543_ok]
  decide +kernel
def t89976 : CertTree := (.advance 6 8 t129538)
theorem t89976_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,4,6,7,2] [] [] t89976 = true := by
  dsimp only [t89976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129538_ok]
  decide +kernel
def t89975 : CertTree := (.conflictDup 2 5 7 9)
theorem t89975_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,4,6,9,2] [] [] t89975 = true := by
  decide +kernel
def t89974 : CertTree := (.conflictDup 2 4 4 6)
theorem t89974_ok : checkTreeNode 11 72 10 [1,0,7,5,3,9,4,6,0,2] [] [] t89974 = true := by
  decide +kernel
def t89973 : CertTree := (.conflictDup 0 2 6 8)
theorem t89973_ok : checkTreeNode 11 72 10 [1,9,7,5,3,0,4,6,0,2] [] [] t89973 = true := by
  decide +kernel
def t89972 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t89972_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,4,6,0,2] [9] [] t89972 = true := by
  decide +kernel
def t89971 : CertTree := (.branch false t129534 [(1,t129535),(5,t129536),(7,t129537)])
theorem t89971_ok : checkTreeNode 11 72 10 [1,0,6,5,3,0,4,0,7,2] [] [] t89971 = true := by
  dsimp only [t89971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129534_ok,t129535_ok,t129536_ok,t129537_ok]
  decide +kernel
def t89970 : CertTree := (.branch false t129530 [(2,t129531),(5,t129532),(7,t129533)])
theorem t89970_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,4,0,9,2] [] [] t89970 = true := by
  dsimp only [t89970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129530_ok,t129531_ok,t129532_ok,t129533_ok]
  decide +kernel
def t89969 : CertTree := (.branch false t129526 [(2,t129527),(5,t129528),(8,t129529)])
theorem t89969_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,4,9,0,2] [] [] t89969 = true := by
  dsimp only [t89969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129526_ok,t129527_ok,t129528_ok,t129529_ok]
  decide +kernel
def t89968 : CertTree := (.branch false t129522 [(2,t129523),(7,t129524),(8,t129525)])
theorem t89968_ok : checkTreeNode 11 72 10 [1,6,0,5,3,9,4,0,0,2] [] [] t89968 = true := by
  dsimp only [t89968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129522_ok,t129523_ok,t129524_ok,t129525_ok]
  decide +kernel
def t89967 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t89967_ok : checkTreeNode 11 72 10 [1,6,9,5,3,0,4,0,0,2] [] [] t89967 = true := by
  decide +kernel
def t89966 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t89966_ok : checkTreeNode 11 72 10 [1,6,0,5,3,0,4,0,0,2] [9] [] t89966 = true := by
  decide +kernel
def t89965 : CertTree := (.conflictDup 5 7 7 9)
theorem t89965_ok : checkTreeNode 11 72 10 [1,0,5,0,3,9,4,7,6,2] [] [] t89965 = true := by
  decide +kernel
def t89964 : CertTree := (.conflictDup 2 5 6 9)
theorem t89964_ok : checkTreeNode 11 72 10 [1,0,5,9,3,0,4,7,6,2] [] [] t89964 = true := by
  decide +kernel
def t89963 : CertTree := (.conflictDup 0 3 7 10)
theorem t89963_ok : checkTreeNode 11 72 10 [1,9,5,0,3,0,4,7,6,2] [] [] t89963 = true := by
  decide +kernel
def t89962 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t89962_ok : checkTreeNode 11 72 10 [1,0,5,0,3,0,4,7,6,2] [9] [] t89962 = true := by
  decide +kernel
def t89961 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t89961_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,4,9,6,2] [] [] t89961 = true := by
  decide +kernel
def t89960 : CertTree := (.conflictDup 2 4 4 7)
theorem t89960_ok : checkTreeNode 11 72 10 [1,0,5,9,3,7,4,0,6,2] [] [] t89960 = true := by
  decide +kernel
def t89959 : CertTree := (.conflictDup 1 3 4 7)
theorem t89959_ok : checkTreeNode 11 72 10 [1,9,5,0,3,7,4,0,6,2] [] [] t89959 = true := by
  decide +kernel
def t89958 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t89958_ok : checkTreeNode 11 72 10 [1,0,5,0,3,7,4,0,6,2] [9] [] t89958 = true := by
  decide +kernel
def t89957 : CertTree := (.conflictDup 2 5 7 9)
theorem t89957_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,4,9,6,2] [] [] t89957 = true := by
  decide +kernel
def t89956 : CertTree := (.conflictDup 2 4 4 6)
theorem t89956_ok : checkTreeNode 11 72 10 [1,0,5,7,3,9,4,0,6,2] [] [] t89956 = true := by
  decide +kernel
def t89955 : CertTree := (.conflictDup 0 2 3 5)
theorem t89955_ok : checkTreeNode 11 72 10 [1,9,5,7,3,0,4,0,6,2] [] [] t89955 = true := by
  decide +kernel
def t89954 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t89954_ok : checkTreeNode 11 72 10 [1,0,5,7,3,0,4,0,6,2] [9] [] t89954 = true := by
  decide +kernel
def t89953 : CertTree := (.advance 6 8 t129521)
theorem t89953_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,4,6,9,2] [] [] t89953 = true := by
  dsimp only [t89953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129521_ok]
  decide +kernel
def t89952 : CertTree := (.conflictDup 0 3 5 7)
theorem t89952_ok : checkTreeNode 11 72 10 [1,7,5,0,3,9,4,6,0,2] [] [] t89952 = true := by
  decide +kernel
def t89951 : CertTree := (.conflictDup 1 3 3 5)
theorem t89951_ok : checkTreeNode 11 72 10 [1,7,5,9,3,0,4,6,0,2] [] [] t89951 = true := by
  decide +kernel
def t89950 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t89950_ok : checkTreeNode 11 72 10 [1,7,5,0,3,0,4,6,0,2] [9] [] t89950 = true := by
  decide +kernel
def t89949 : CertTree := (.advance 8 10 t129520)
theorem t89949_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,4,9,8,2] [] [] t89949 = true := by
  dsimp only [t89949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129520_ok]
  decide +kernel
def t89948 : CertTree := (.conflictDup 0 3 4 6)
theorem t89948_ok : checkTreeNode 11 72 10 [1,6,5,0,3,9,4,0,8,2] [] [] t89948 = true := by
  decide +kernel
def t89947 : CertTree := (.conflictDup 0 3 3 5)
theorem t89947_ok : checkTreeNode 11 72 10 [1,6,5,9,3,0,4,0,8,2] [] [] t89947 = true := by
  decide +kernel
def t89946 : CertTree := (.dual 10000 [(588,p 0x2a520e44731468a41852082902),(1177,p 0xa90838f1cc5162106),(588,p 0x22420e3c63142908)] [])
theorem t89946_ok : checkTreeNode 11 72 10 [1,6,5,0,3,0,4,0,8,2] [9] [] t89946 = true := by
  decide +kernel
def t89945 : CertTree := (.branch false t129516 [(2,t129517),(3,t129518),(5,t129519)])
theorem t89945_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,4,8,7,2] [] [] t89945 = true := by
  dsimp only [t89945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129516_ok,t129517_ok,t129518_ok,t129519_ok]
  decide +kernel
def t89944 : CertTree := (.branch false t129512 [(2,t129513),(3,t129514),(7,t129515)])
theorem t89944_ok : checkTreeNode 11 72 10 [1,5,0,0,3,8,4,0,7,2] [] [] t89944 = true := by
  dsimp only [t89944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129512_ok,t129513_ok,t129514_ok,t129515_ok]
  decide +kernel
def t89943 : CertTree := (.branch false t129508 [(2,t129509),(5,t129510),(7,t129511)])
theorem t89943_ok : checkTreeNode 11 72 10 [1,5,0,8,3,0,4,0,7,2] [] [] t89943 = true := by
  dsimp only [t89943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129508_ok,t129509_ok,t129510_ok,t129511_ok]
  decide +kernel
def t89942 : CertTree := (.branch false t129504 [(3,t129505),(5,t129506),(7,t129507)])
theorem t89942_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,4,0,7,2] [] [] t89942 = true := by
  dsimp only [t89942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129504_ok,t129505_ok,t129506_ok,t129507_ok]
  decide +kernel
def t89941 : CertTree := (.branch false t129499 [(2,t129500),(3,t129501),(5,t129502),(7,t129503)])
theorem t89941_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,4,0,7,2] [8] [] t89941 = true := by
  dsimp only [t89941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129499_ok,t129500_ok,t129501_ok,t129502_ok,t129503_ok]
  decide +kernel
def t89940 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t89940_ok : checkTreeNode 11 72 10 [1,5,0,0,3,9,4,7,8,2] [] [] t89940 = true := by
  decide +kernel
def t89939 : CertTree := (.advance 8 10 t129498)
theorem t89939_ok : checkTreeNode 11 72 10 [1,5,0,9,3,0,4,7,8,2] [] [] t89939 = true := by
  dsimp only [t89939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129498_ok]
  decide +kernel
def t89938 : CertTree := (.conflictDup 0 3 7 9)
theorem t89938_ok : checkTreeNode 11 72 10 [1,5,9,0,3,0,4,7,8,2] [] [] t89938 = true := by
  decide +kernel
def t89937 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t89937_ok : checkTreeNode 11 72 10 [1,5,0,0,3,0,4,7,8,2] [9] [] t89937 = true := by
  decide +kernel
def t89936 : CertTree := (.conflictDup 6 8 8 10)
theorem t89936_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,4,7,9,2] [] [] t89936 = true := by
  decide +kernel
def t89935 : CertTree := (.conflictDup 1 3 5 7)
theorem t89935_ok : checkTreeNode 11 72 10 [1,5,8,0,3,9,4,7,0,2] [] [] t89935 = true := by
  decide +kernel
def t89934 : CertTree := (.branch false t129495 [(5,t129496),(8,t129497)])
theorem t89934_ok : checkTreeNode 11 72 10 [1,5,8,9,3,0,4,7,0,2] [] [] t89934 = true := by
  dsimp only [t89934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129495_ok,t129496_ok,t129497_ok]
  decide +kernel
def t89933 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t89933_ok : checkTreeNode 11 72 10 [1,5,8,0,3,0,4,7,0,2] [9] [] t89933 = true := by
  decide +kernel
def t89932 : CertTree := (.conflictDup 5 7 8 10)
theorem t89932_ok : checkTreeNode 11 72 10 [1,5,0,0,3,7,4,8,9,2] [] [] t89932 = true := by
  decide +kernel
def t89931 : CertTree := (.conflictDup 3 5 6 8)
theorem t89931_ok : checkTreeNode 11 72 10 [1,5,0,9,3,7,4,8,0,2] [] [] t89931 = true := by
  decide +kernel
def t89930 : CertTree := (.conflictDup 1 3 4 7)
theorem t89930_ok : checkTreeNode 11 72 10 [1,5,9,0,3,7,4,8,0,2] [] [] t89930 = true := by
  decide +kernel
def t89929 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t89929_ok : checkTreeNode 11 72 10 [1,5,0,0,3,7,4,8,0,2] [9] [] t89929 = true := by
  decide +kernel
def t89928 : CertTree := (.advance 3 5 t129494)
theorem t89928_ok : checkTreeNode 11 72 10 [1,5,0,7,3,0,4,8,9,2] [] [] t89928 = true := by
  dsimp only [t89928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129494_ok]
  decide +kernel
def t89927 : CertTree := (.conflictDup 4 6 6 8)
theorem t89927_ok : checkTreeNode 11 72 10 [1,5,0,7,3,9,4,8,0,2] [] [] t89927 = true := by
  decide +kernel
def t89926 : CertTree := (.advance 3 5 t129493)
theorem t89926_ok : checkTreeNode 11 72 10 [1,5,9,7,3,0,4,8,0,2] [] [] t89926 = true := by
  dsimp only [t89926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129493_ok]
  decide +kernel
def t89925 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314398834518828c2),(1,p 0xa4a4318c)] [])
theorem t89925_ok : checkTreeNode 11 72 10 [1,5,0,7,3,0,4,8,0,2] [9] [] t89925 = true := by
  decide +kernel
def t89924 : CertTree := (.conflictDup 4 6 8 10)
theorem t89924_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,4,0,9,2] [] [] t89924 = true := by
  decide +kernel
def t89923 : CertTree := (.advance 3 5 t129492)
theorem t89923_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,4,9,0,2] [] [] t89923 = true := by
  dsimp only [t89923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129492_ok]
  decide +kernel
def t89922 : CertTree := (.conflictDup 0 3 4 7)
theorem t89922_ok : checkTreeNode 11 72 10 [1,5,9,7,3,8,4,0,0,2] [] [] t89922 = true := by
  decide +kernel
def t89921 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t89921_ok : checkTreeNode 11 72 10 [1,5,0,7,3,8,4,0,0,2] [9] [] t89921 = true := by
  decide +kernel
def t89920 : CertTree := (.advance 3 5 t129491)
theorem t89920_ok : checkTreeNode 11 72 10 [1,5,8,7,3,0,4,0,9,2] [] [] t89920 = true := by
  dsimp only [t89920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129491_ok]
  decide +kernel
def t89919 : CertTree := (.conflictDup 1 3 6 8)
theorem t89919_ok : checkTreeNode 11 72 10 [1,5,8,7,3,0,4,9,0,2] [] [] t89919 = true := by
  decide +kernel
def t89918 : CertTree := (.conflictDup 1 3 5 7)
theorem t89918_ok : checkTreeNode 11 72 10 [1,5,8,7,3,9,4,0,0,2] [] [] t89918 = true := by
  decide +kernel
def t89917 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t89917_ok : checkTreeNode 11 72 10 [1,5,8,7,3,0,4,0,0,2] [9] [] t89917 = true := by
  decide +kernel
def t89916 : CertTree := (.conflictDup 0 3 6 8)
theorem t89916_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,4,9,8,2] [] [] t89916 = true := by
  decide +kernel
def t89915 : CertTree := (.conflictDup 0 3 5 7)
theorem t89915_ok : checkTreeNode 11 72 10 [1,5,7,0,3,9,4,0,8,2] [] [] t89915 = true := by
  decide +kernel
def t89914 : CertTree := (.conflictDup 1 3 3 5)
theorem t89914_ok : checkTreeNode 11 72 10 [1,5,7,9,3,0,4,0,8,2] [] [] t89914 = true := by
  decide +kernel
def t89913 : CertTree := (.dual 10000 [(588,p 0x2a520e44731468a41852082902),(1177,p 0xa90838f1cc5162106),(588,p 0x22420e3c63142908)] [])
theorem t89913_ok : checkTreeNode 11 72 10 [1,5,7,0,3,0,4,0,8,2] [9] [] t89913 = true := by
  decide +kernel
def t89912 : CertTree := (.conflictDup 3 5 8 10)
theorem t89912_ok : checkTreeNode 11 72 10 [1,5,7,8,3,0,4,0,9,2] [] [] t89912 = true := by
  decide +kernel
def t89911 : CertTree := (.conflictDup 0 3 6 8)
theorem t89911_ok : checkTreeNode 11 72 10 [1,5,7,8,3,0,4,9,0,2] [] [] t89911 = true := by
  decide +kernel
def t89910 : CertTree := (.conflictDup 0 3 5 7)
theorem t89910_ok : checkTreeNode 11 72 10 [1,5,7,8,3,9,4,0,0,2] [] [] t89910 = true := by
  decide +kernel
def t89909 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t89909_ok : checkTreeNode 11 72 10 [1,5,7,8,3,0,4,0,0,2] [9] [] t89909 = true := by
  decide +kernel
def t54167 : CertTree := (.advance 5 7 t89977)
theorem t54167_ok : checkTreeNode 11 72 9 [1,6,0,0,3,5,4,0,0,2] [] [] t54167 = true := by
  dsimp only [t54167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89977_ok]
  decide +kernel
def t54166 : CertTree := (.advance 8 10 t89976)
theorem t54166_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,4,6,7,2] [] [] t54166 = true := by
  dsimp only [t54166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89976_ok]
  decide +kernel
def t54165 : CertTree := (.branch false t89972 [(1,t89973),(5,t89974),(8,t89975)])
theorem t54165_ok : checkTreeNode 11 72 9 [1,0,7,5,3,0,4,6,0,2] [] [] t54165 = true := by
  dsimp only [t54165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89972_ok,t89973_ok,t89974_ok,t89975_ok]
  decide +kernel
def t54164 : CertTree := (.advance 8 10 t89971)
theorem t54164_ok : checkTreeNode 11 72 9 [1,0,6,5,3,0,4,0,7,2] [] [] t54164 = true := by
  dsimp only [t54164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89971_ok]
  decide +kernel
def t54163 : CertTree := (.branch false t89966 [(2,t89967),(5,t89968),(7,t89969),(8,t89970)])
theorem t54163_ok : checkTreeNode 11 72 9 [1,6,0,5,3,0,4,0,0,2] [] [] t54163 = true := by
  dsimp only [t54163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89966_ok,t89967_ok,t89968_ok,t89969_ok,t89970_ok]
  decide +kernel
def t54162 : CertTree := (.branch false t89962 [(1,t89963),(3,t89964),(5,t89965)])
theorem t54162_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,4,7,6,2] [] [] t54162 = true := by
  dsimp only [t54162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89962_ok,t89963_ok,t89964_ok,t89965_ok]
  decide +kernel
def t54161 : CertTree := (.branch false t89958 [(1,t89959),(3,t89960),(7,t89961)])
theorem t54161_ok : checkTreeNode 11 72 9 [1,0,5,0,3,7,4,0,6,2] [] [] t54161 = true := by
  dsimp only [t54161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89958_ok,t89959_ok,t89960_ok,t89961_ok]
  decide +kernel
def t54160 : CertTree := (.branch false t89954 [(1,t89955),(5,t89956),(7,t89957)])
theorem t54160_ok : checkTreeNode 11 72 9 [1,0,5,7,3,0,4,0,6,2] [] [] t54160 = true := by
  dsimp only [t54160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89954_ok,t89955_ok,t89956_ok,t89957_ok]
  decide +kernel
def t54159 : CertTree := (.conflictDup 4 7 7 10)
theorem t54159_ok : checkTreeNode 11 72 9 [1,0,5,0,3,8,4,6,7,2] [] [] t54159 = true := by
  decide +kernel
def t54158 : CertTree := (.conflictDup 2 4 7 9)
theorem t54158_ok : checkTreeNode 11 72 9 [1,0,5,8,3,0,4,6,7,2] [] [] t54158 = true := by
  decide +kernel
def t54157 : CertTree := (.conflictDup 0 2 8 10)
theorem t54157_ok : checkTreeNode 11 72 9 [1,8,5,0,3,0,4,6,7,2] [] [] t54157 = true := by
  decide +kernel
def t54156 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t54156_ok : checkTreeNode 11 72 9 [1,0,5,0,3,0,4,6,7,2] [8] [] t54156 = true := by
  decide +kernel
def t54155 : CertTree := (.branch false t89950 [(3,t89951),(5,t89952),(8,t89953)])
theorem t54155_ok : checkTreeNode 11 72 9 [1,7,5,0,3,0,4,6,0,2] [] [] t54155 = true := by
  dsimp only [t54155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89950_ok,t89951_ok,t89952_ok,t89953_ok]
  decide +kernel
def t54154 : CertTree := (.conflictDup 5 7 8 10)
theorem t54154_ok : checkTreeNode 11 72 9 [1,0,5,0,3,6,4,7,8,2] [] [] t54154 = true := by
  decide +kernel
def t54153 : CertTree := (.conflictDup 3 5 6 8)
theorem t54153_ok : checkTreeNode 11 72 9 [1,0,5,8,3,6,4,7,0,2] [] [] t54153 = true := by
  decide +kernel
def t54152 : CertTree := (.conflictDup 1 3 4 7)
theorem t54152_ok : checkTreeNode 11 72 9 [1,8,5,0,3,6,4,7,0,2] [] [] t54152 = true := by
  decide +kernel
def t54151 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54151_ok : checkTreeNode 11 72 9 [1,0,5,0,3,6,4,7,0,2] [8] [] t54151 = true := by
  decide +kernel
def t54150 : CertTree := (.branch false t89946 [(3,t89947),(5,t89948),(7,t89949)])
theorem t54150_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,4,0,8,2] [] [] t54150 = true := by
  dsimp only [t54150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89946_ok,t89947_ok,t89948_ok,t89949_ok]
  decide +kernel
def t54149 : CertTree := (.conflictDup 0 3 6 8)
theorem t54149_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,4,8,0,2] [] [] t54149 = true := by
  decide +kernel
def t54148 : CertTree := (.conflictDup 0 3 5 7)
theorem t54148_ok : checkTreeNode 11 72 9 [1,6,5,0,3,8,4,0,0,2] [] [] t54148 = true := by
  decide +kernel
def t54147 : CertTree := (.conflictDup 1 3 3 5)
theorem t54147_ok : checkTreeNode 11 72 9 [1,6,5,8,3,0,4,0,0,2] [] [] t54147 = true := by
  decide +kernel
def t54146 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54146_ok : checkTreeNode 11 72 9 [1,6,5,0,3,0,4,0,0,2] [8] [] t54146 = true := by
  decide +kernel
def t54145 : CertTree := (.advance 8 10 t89945)
theorem t54145_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,4,8,7,2] [] [] t54145 = true := by
  dsimp only [t54145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89945_ok]
  decide +kernel
def t54144 : CertTree := (.advance 8 10 t89944)
theorem t54144_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,4,0,7,2] [] [] t54144 = true := by
  dsimp only [t54144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89944_ok]
  decide +kernel
def t54143 : CertTree := (.advance 8 10 t89943)
theorem t54143_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,4,0,7,2] [] [] t54143 = true := by
  dsimp only [t54143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89943_ok]
  decide +kernel
def t54142 : CertTree := (.advance 8 10 t89942)
theorem t54142_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,4,0,7,2] [] [] t54142 = true := by
  dsimp only [t54142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89942_ok]
  decide +kernel
def t54141 : CertTree := (.advance 8 10 t89941)
theorem t54141_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,4,0,7,2] [8] [] t54141 = true := by
  dsimp only [t54141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89941_ok]
  decide +kernel
def t54140 : CertTree := (.branch false t89937 [(2,t89938),(3,t89939),(5,t89940)])
theorem t54140_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,4,7,8,2] [] [] t54140 = true := by
  dsimp only [t54140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89937_ok,t89938_ok,t89939_ok,t89940_ok]
  decide +kernel
def t54139 : CertTree := (.conflictDup 4 6 6 8)
theorem t54139_ok : checkTreeNode 11 72 9 [1,5,0,0,3,8,4,7,0,2] [] [] t54139 = true := by
  decide +kernel
def t54138 : CertTree := (.conflictDup 3 5 6 8)
theorem t54138_ok : checkTreeNode 11 72 9 [1,5,0,8,3,0,4,7,0,2] [] [] t54138 = true := by
  decide +kernel
def t54137 : CertTree := (.branch false t89933 [(3,t89934),(5,t89935),(8,t89936)])
theorem t54137_ok : checkTreeNode 11 72 9 [1,5,8,0,3,0,4,7,0,2] [] [] t54137 = true := by
  dsimp only [t54137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89933_ok,t89934_ok,t89935_ok,t89936_ok]
  decide +kernel
def t54136 : CertTree := (.dual 10002 [(741,p 0xa94940a49c990628f2c518828c2),(1111,p 0x54a4a078c628b1c318818c2),(370,p 0x94a42108)] [])
theorem t54136_ok : checkTreeNode 11 72 9 [1,5,0,0,3,0,4,7,0,2] [8] [] t54136 = true := by
  decide +kernel
def t54135 : CertTree := (.conflictDup 4 6 8 10)
theorem t54135_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,4,0,8,2] [] [] t54135 = true := by
  decide +kernel
def t54134 : CertTree := (.branch false t89929 [(2,t89930),(3,t89931),(8,t89932)])
theorem t54134_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,4,8,0,2] [] [] t54134 = true := by
  dsimp only [t54134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89929_ok,t89930_ok,t89931_ok,t89932_ok]
  decide +kernel
def t54133 : CertTree := (.conflictDup 3 5 5 7)
theorem t54133_ok : checkTreeNode 11 72 9 [1,5,0,8,3,7,4,0,0,2] [] [] t54133 = true := by
  decide +kernel
def t54132 : CertTree := (.conflictDup 0 3 4 7)
theorem t54132_ok : checkTreeNode 11 72 9 [1,5,8,0,3,7,4,0,0,2] [] [] t54132 = true := by
  decide +kernel
def t54131 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t54131_ok : checkTreeNode 11 72 9 [1,5,0,0,3,7,4,0,0,2] [8] [] t54131 = true := by
  decide +kernel
def t54130 : CertTree := (.conflictDup 3 5 8 10)
theorem t54130_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,4,0,8,2] [] [] t54130 = true := by
  decide +kernel
def t54129 : CertTree := (.branch false t89925 [(2,t89926),(5,t89927),(8,t89928)])
theorem t54129_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,4,8,0,2] [] [] t54129 = true := by
  dsimp only [t54129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89925_ok,t89926_ok,t89927_ok,t89928_ok]
  decide +kernel
def t54128 : CertTree := (.branch false t89921 [(2,t89922),(7,t89923),(8,t89924)])
theorem t54128_ok : checkTreeNode 11 72 9 [1,5,0,7,3,8,4,0,0,2] [] [] t54128 = true := by
  dsimp only [t54128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89921_ok,t89922_ok,t89923_ok,t89924_ok]
  decide +kernel
def t54127 : CertTree := (.branch false t89917 [(5,t89918),(7,t89919),(8,t89920)])
theorem t54127_ok : checkTreeNode 11 72 9 [1,5,8,7,3,0,4,0,0,2] [] [] t54127 = true := by
  dsimp only [t54127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89917_ok,t89918_ok,t89919_ok,t89920_ok]
  decide +kernel
def t54126 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t54126_ok : checkTreeNode 11 72 9 [1,5,0,7,3,0,4,0,0,2] [8] [] t54126 = true := by
  decide +kernel
def t54125 : CertTree := (.branch false t89913 [(3,t89914),(5,t89915),(7,t89916)])
theorem t54125_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,4,0,8,2] [] [] t54125 = true := by
  dsimp only [t54125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89913_ok,t89914_ok,t89915_ok,t89916_ok]
  decide +kernel
def t54124 : CertTree := (.conflictDup 1 3 6 8)
theorem t54124_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,4,8,0,2] [] [] t54124 = true := by
  decide +kernel
def t54123 : CertTree := (.conflictDup 1 3 5 7)
theorem t54123_ok : checkTreeNode 11 72 9 [1,5,7,0,3,8,4,0,0,2] [] [] t54123 = true := by
  decide +kernel
def t54122 : CertTree := (.branch false t89909 [(5,t89910),(7,t89911),(8,t89912)])
theorem t54122_ok : checkTreeNode 11 72 9 [1,5,7,8,3,0,4,0,0,2] [] [] t54122 = true := by
  dsimp only [t54122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89909_ok,t89910_ok,t89911_ok,t89912_ok]
  decide +kernel
def t54121 : CertTree := (.dual 10001 [(909,p 0xaaa520e44831468a41852082902),(455,p 0xaa2420e3c73142908),(909,p 0xaa2420e3463142108)] [])
theorem t54121_ok : checkTreeNode 11 72 9 [1,5,7,0,3,0,4,0,0,2] [8] [] t54121 = true := by
  decide +kernel
def t27830 : CertTree := (.conflictDup 5 7 8 10)
theorem t27830_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,4,0,7,2] [] [] t27830 = true := by
  decide +kernel
def t27829 : CertTree := (.dual 10004 [(556,p 0x54a4a0524e29261492911c83162882),(833,p 0x2a525014840e1882),(555,p 0x525214840e1882)] [])
theorem t27829_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,4,7,0,2] [] [] t27829 = true := by
  decide +kernel
def t27828 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27828_ok : checkTreeNode 11 72 8 [1,0,6,7,3,5,4,0,0,2] [] [] t27828 = true := by
  decide +kernel
def t27827 : CertTree := (.conflictDup 0 2 4 6)
theorem t27827_ok : checkTreeNode 11 72 8 [1,7,6,0,3,5,4,0,0,2] [] [] t27827 = true := by
  decide +kernel
def t27826 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27826_ok : checkTreeNode 11 72 8 [1,0,6,0,3,5,4,0,0,2] [7] [] t27826 = true := by
  decide +kernel
def t27825 : CertTree := (.advance 4 6 t54167)
theorem t27825_ok : checkTreeNode 11 72 8 [1,6,0,0,3,5,4,0,0,2] [] [] t27825 = true := by
  dsimp only [t27825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54167_ok]
  decide +kernel
def t27824 : CertTree := (.advance 3 5 t54166)
theorem t27824_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,4,6,7,2] [] [] t27824 = true := by
  dsimp only [t27824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54166_ok]
  decide +kernel
def t27823 : CertTree := (.conflictDup 4 6 6 8)
theorem t27823_ok : checkTreeNode 11 72 8 [1,0,0,5,3,7,4,6,0,2] [] [] t27823 = true := by
  decide +kernel
def t27822 : CertTree := (.advance 3 5 t54165)
theorem t27822_ok : checkTreeNode 11 72 8 [1,0,7,5,3,0,4,6,0,2] [] [] t27822 = true := by
  dsimp only [t27822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54165_ok]
  decide +kernel
def t27821 : CertTree := (.conflictDup 0 2 3 5)
theorem t27821_ok : checkTreeNode 11 72 8 [1,7,0,5,3,0,4,6,0,2] [] [] t27821 = true := by
  decide +kernel
def t27820 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t27820_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,4,6,0,2] [7] [] t27820 = true := by
  decide +kernel
def t27819 : CertTree := (.advance 3 5 t54164)
theorem t27819_ok : checkTreeNode 11 72 8 [1,0,6,5,3,0,4,0,7,2] [] [] t27819 = true := by
  dsimp only [t27819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54164_ok]
  decide +kernel
def t27818 : CertTree := (.conflictDup 2 4 6 8)
theorem t27818_ok : checkTreeNode 11 72 8 [1,0,6,5,3,0,4,7,0,2] [] [] t27818 = true := by
  decide +kernel
def t27817 : CertTree := (.conflictDup 2 4 5 7)
theorem t27817_ok : checkTreeNode 11 72 8 [1,0,6,5,3,7,4,0,0,2] [] [] t27817 = true := by
  decide +kernel
def t27816 : CertTree := (.conflictDup 0 2 3 5)
theorem t27816_ok : checkTreeNode 11 72 8 [1,7,6,5,3,0,4,0,0,2] [] [] t27816 = true := by
  decide +kernel
def t27815 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27815_ok : checkTreeNode 11 72 8 [1,0,6,5,3,0,4,0,0,2] [7] [] t27815 = true := by
  decide +kernel
def t27814 : CertTree := (.advance 3 5 t54163)
theorem t27814_ok : checkTreeNode 11 72 8 [1,6,0,5,3,0,4,0,0,2] [] [] t27814 = true := by
  dsimp only [t27814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54163_ok]
  decide +kernel
def t27813 : CertTree := (.advance 8 10 t54162)
theorem t27813_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,4,7,6,2] [] [] t27813 = true := by
  dsimp only [t27813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54162_ok]
  decide +kernel
def t27812 : CertTree := (.advance 8 10 t54161)
theorem t27812_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,4,0,6,2] [] [] t27812 = true := by
  dsimp only [t27812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54161_ok]
  decide +kernel
def t27811 : CertTree := (.advance 8 10 t54160)
theorem t27811_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,4,0,6,2] [] [] t27811 = true := by
  dsimp only [t27811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54160_ok]
  decide +kernel
def t27810 : CertTree := (.conflictDup 0 2 8 10)
theorem t27810_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,4,0,6,2] [] [] t27810 = true := by
  decide +kernel
def t27809 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d1483122082),(1,p 0x4c841c78e628b10830e1882)] [])
theorem t27809_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,4,0,6,2] [7] [] t27809 = true := by
  decide +kernel
def t27808 : CertTree := (.branch false t54156 [(1,t54157),(3,t54158),(5,t54159)])
theorem t27808_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,4,6,7,2] [] [] t27808 = true := by
  dsimp only [t27808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54156_ok,t54157_ok,t54158_ok,t54159_ok]
  decide +kernel
def t27807 : CertTree := (.conflictDup 4 6 6 8)
theorem t27807_ok : checkTreeNode 11 72 8 [1,0,5,0,3,7,4,6,0,2] [] [] t27807 = true := by
  decide +kernel
def t27806 : CertTree := (.conflictDup 3 5 6 8)
theorem t27806_ok : checkTreeNode 11 72 8 [1,0,5,7,3,0,4,6,0,2] [] [] t27806 = true := by
  decide +kernel
def t27805 : CertTree := (.advance 0 2 t54155)
theorem t27805_ok : checkTreeNode 11 72 8 [1,7,5,0,3,0,4,6,0,2] [] [] t27805 = true := by
  dsimp only [t27805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54155_ok]
  decide +kernel
def t27804 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t27804_ok : checkTreeNode 11 72 8 [1,0,5,0,3,0,4,6,0,2] [7] [] t27804 = true := by
  decide +kernel
def t27803 : CertTree := (.conflictDup 4 6 8 10)
theorem t27803_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,4,0,7,2] [] [] t27803 = true := by
  decide +kernel
def t27802 : CertTree := (.branch false t54151 [(1,t54152),(3,t54153),(8,t54154)])
theorem t27802_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,4,7,0,2] [] [] t27802 = true := by
  dsimp only [t27802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54151_ok,t54152_ok,t54153_ok,t54154_ok]
  decide +kernel
def t27801 : CertTree := (.conflictDup 3 5 5 7)
theorem t27801_ok : checkTreeNode 11 72 8 [1,0,5,7,3,6,4,0,0,2] [] [] t27801 = true := by
  decide +kernel
def t27800 : CertTree := (.conflictDup 0 3 4 7)
theorem t27800_ok : checkTreeNode 11 72 8 [1,7,5,0,3,6,4,0,0,2] [] [] t27800 = true := by
  decide +kernel
def t27799 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27799_ok : checkTreeNode 11 72 8 [1,0,5,0,3,6,4,0,0,2] [7] [] t27799 = true := by
  decide +kernel
def t27798 : CertTree := (.conflictDup 3 5 8 10)
theorem t27798_ok : checkTreeNode 11 72 8 [1,0,5,6,3,0,4,0,7,2] [] [] t27798 = true := by
  decide +kernel
def t27797 : CertTree := (.conflictDup 2 4 6 8)
theorem t27797_ok : checkTreeNode 11 72 8 [1,0,5,6,3,0,4,7,0,2] [] [] t27797 = true := by
  decide +kernel
def t27796 : CertTree := (.conflictDup 2 4 5 7)
theorem t27796_ok : checkTreeNode 11 72 8 [1,0,5,6,3,7,4,0,0,2] [] [] t27796 = true := by
  decide +kernel
def t27795 : CertTree := (.dual 10000 [(833,p 0xaaa520e4483143988),(834,p 0x55521071e398a)] [])
theorem t27795_ok : checkTreeNode 11 72 8 [1,7,5,6,3,0,4,0,0,2] [] [] t27795 = true := by
  decide +kernel
def t27794 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t27794_ok : checkTreeNode 11 72 8 [1,0,5,6,3,0,4,0,0,2] [7] [] t27794 = true := by
  decide +kernel
def t27793 : CertTree := (.branch false t54146 [(3,t54147),(5,t54148),(7,t54149),(8,t54150)])
theorem t27793_ok : checkTreeNode 11 72 8 [1,6,5,0,3,0,4,0,0,2] [] [] t27793 = true := by
  dsimp only [t27793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54146_ok,t54147_ok,t54148_ok,t54149_ok,t54150_ok]
  decide +kernel
def t27792 : CertTree := (.branch false t54141 [(2,t54142),(3,t54143),(5,t54144),(7,t54145)])
theorem t27792_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,4,0,7,2] [] [] t27792 = true := by
  dsimp only [t27792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54141_ok,t54142_ok,t54143_ok,t54144_ok,t54145_ok]
  decide +kernel
def t27791 : CertTree := (.branch false t54136 [(2,t54137),(3,t54138),(5,t54139),(8,t54140)])
theorem t27791_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,4,7,0,2] [] [] t27791 = true := by
  dsimp only [t27791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54136_ok,t54137_ok,t54138_ok,t54139_ok,t54140_ok]
  decide +kernel
def t27790 : CertTree := (.branch false t54131 [(2,t54132),(3,t54133),(7,t54134),(8,t54135)])
theorem t27790_ok : checkTreeNode 11 72 8 [1,5,0,0,3,7,4,0,0,2] [] [] t27790 = true := by
  dsimp only [t27790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54131_ok,t54132_ok,t54133_ok,t54134_ok,t54135_ok]
  decide +kernel
def t27789 : CertTree := (.branch false t54126 [(2,t54127),(5,t54128),(7,t54129),(8,t54130)])
theorem t27789_ok : checkTreeNode 11 72 8 [1,5,0,7,3,0,4,0,0,2] [] [] t27789 = true := by
  dsimp only [t27789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54126_ok,t54127_ok,t54128_ok,t54129_ok,t54130_ok]
  decide +kernel
def t27788 : CertTree := (.branch false t54121 [(3,t54122),(5,t54123),(7,t54124),(8,t54125)])
theorem t27788_ok : checkTreeNode 11 72 8 [1,5,7,0,3,0,4,0,0,2] [] [] t27788 = true := by
  dsimp only [t27788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54121_ok,t54122_ok,t54123_ok,t54124_ok,t54125_ok]
  decide +kernel
def t27787 : CertTree := (.dual 10000 [(833,p 0x1554a41c890628f2c518828c2),(834,p 0x1554841c78e628b1c318818c2)] [])
theorem t27787_ok : checkTreeNode 11 72 8 [1,5,0,0,3,0,4,0,0,2] [7] [] t27787 = true := by
  decide +kernel
def t11528 : CertTree := (.conflictDup 4 6 8 10)
theorem t11528_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,4,0,6,2] [] [] t11528 = true := by
  decide +kernel
def t11527 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11527_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,4,6,0,2] [] [] t11527 = true := by
  decide +kernel
def t11526 : CertTree := (.conflictDup 3 5 5 7)
theorem t11526_ok : checkTreeNode 11 72 7 [1,0,0,6,3,5,4,0,0,2] [] [] t11526 = true := by
  decide +kernel
def t11525 : CertTree := (.branch false t27826 [(1,t27827),(3,t27828),(7,t27829),(8,t27830)])
theorem t11525_ok : checkTreeNode 11 72 7 [1,0,6,0,3,5,4,0,0,2] [] [] t11525 = true := by
  dsimp only [t11525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27826_ok,t27827_ok,t27828_ok,t27829_ok,t27830_ok]
  decide +kernel
def t11524 : CertTree := (.advance 0 2 t27825)
theorem t11524_ok : checkTreeNode 11 72 7 [1,6,0,0,3,5,4,0,0,2] [] [] t11524 = true := by
  dsimp only [t11524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27825_ok]
  decide +kernel
def t11523 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t11523_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,4,0,0,2] [6] [] t11523 = true := by
  decide +kernel
def t11522 : CertTree := (.conflictDup 3 5 8 10)
theorem t11522_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,4,0,6,2] [] [] t11522 = true := by
  decide +kernel
def t11521 : CertTree := (.branch false t27820 [(1,t27821),(2,t27822),(5,t27823),(8,t27824)])
theorem t11521_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,4,6,0,2] [] [] t11521 = true := by
  dsimp only [t11521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27820_ok,t27821_ok,t27822_ok,t27823_ok,t27824_ok]
  decide +kernel
def t11520 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11520_ok : checkTreeNode 11 72 7 [1,0,0,5,3,6,4,0,0,2] [] [] t11520 = true := by
  decide +kernel
def t11519 : CertTree := (.branch false t27815 [(1,t27816),(5,t27817),(7,t27818),(8,t27819)])
theorem t11519_ok : checkTreeNode 11 72 7 [1,0,6,5,3,0,4,0,0,2] [] [] t11519 = true := by
  dsimp only [t11519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27815_ok,t27816_ok,t27817_ok,t27818_ok,t27819_ok]
  decide +kernel
def t11518 : CertTree := (.advance 0 2 t27814)
theorem t11518_ok : checkTreeNode 11 72 7 [1,6,0,5,3,0,4,0,0,2] [] [] t11518 = true := by
  dsimp only [t11518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27814_ok]
  decide +kernel
def t11517 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t11517_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,4,0,0,2] [6] [] t11517 = true := by
  decide +kernel
def t11516 : CertTree := (.branch false t27809 [(1,t27810),(3,t27811),(5,t27812),(7,t27813)])
theorem t11516_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,4,0,6,2] [] [] t11516 = true := by
  dsimp only [t11516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27809_ok,t27810_ok,t27811_ok,t27812_ok,t27813_ok]
  decide +kernel
def t11515 : CertTree := (.branch false t27804 [(1,t27805),(3,t27806),(5,t27807),(8,t27808)])
theorem t11515_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,4,6,0,2] [] [] t11515 = true := by
  dsimp only [t11515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27804_ok,t27805_ok,t27806_ok,t27807_ok,t27808_ok]
  decide +kernel
def t11514 : CertTree := (.branch false t27799 [(1,t27800),(3,t27801),(7,t27802),(8,t27803)])
theorem t11514_ok : checkTreeNode 11 72 7 [1,0,5,0,3,6,4,0,0,2] [] [] t11514 = true := by
  dsimp only [t11514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27799_ok,t27800_ok,t27801_ok,t27802_ok,t27803_ok]
  decide +kernel
def t11513 : CertTree := (.branch false t27794 [(1,t27795),(5,t27796),(7,t27797),(8,t27798)])
theorem t11513_ok : checkTreeNode 11 72 7 [1,0,5,6,3,0,4,0,0,2] [] [] t11513 = true := by
  dsimp only [t11513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27794_ok,t27795_ok,t27796_ok,t27797_ok,t27798_ok]
  decide +kernel
def t11512 : CertTree := (.advance 0 2 t27793)
theorem t11512_ok : checkTreeNode 11 72 7 [1,6,5,0,3,0,4,0,0,2] [] [] t11512 = true := by
  dsimp only [t11512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27793_ok]
  decide +kernel
def t11511 : CertTree := (.dual 5001 [(682,p 0x1554a41c88e628d1483122082),(227,p 0x1521081e398a10840e1882)] [])
theorem t11511_ok : checkTreeNode 11 72 7 [1,0,5,0,3,0,4,0,0,2] [6] [] t11511 = true := by
  decide +kernel
def t11510 : CertTree := (.branch false t27787 [(2,t27788),(3,t27789),(5,t27790),(7,t27791),(8,t27792)])
theorem t11510_ok : checkTreeNode 11 72 7 [1,5,0,0,3,0,4,0,0,2] [] [] t11510 = true := by
  dsimp only [t11510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27787_ok,t27788_ok,t27789_ok,t27790_ok,t27791_ok,t27792_ok]
  decide +kernel
def t3650 : CertTree := (.branch false t11523 [(1,t11524),(2,t11525),(3,t11526),(7,t11527),(8,t11528)])
theorem t3650_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,4,0,0,2] [] [] t3650 = true := by
  dsimp only [t3650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11523_ok,t11524_ok,t11525_ok,t11526_ok,t11527_ok,t11528_ok]
  decide +kernel
def t3649 : CertTree := (.branch false t11517 [(1,t11518),(2,t11519),(5,t11520),(7,t11521),(8,t11522)])
theorem t3649_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,4,0,0,2] [] [] t3649 = true := by
  dsimp only [t3649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11517_ok,t11518_ok,t11519_ok,t11520_ok,t11521_ok,t11522_ok]
  decide +kernel
def t3648 : CertTree := (.branch false t11511 [(1,t11512),(3,t11513),(5,t11514),(7,t11515),(8,t11516)])
theorem t3648_ok : checkTreeNode 11 72 6 [1,0,5,0,3,0,4,0,0,2] [] [] t3648 = true := by
  dsimp only [t3648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11511_ok,t11512_ok,t11513_ok,t11514_ok,t11515_ok,t11516_ok]
  decide +kernel
def t3647 : CertTree := (.advance 0 2 t11510)
theorem t3647_ok : checkTreeNode 11 72 6 [1,5,0,0,3,0,4,0,0,2] [] [] t3647 = true := by
  dsimp only [t3647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11510_ok]
  decide +kernel
end Pure11L72
