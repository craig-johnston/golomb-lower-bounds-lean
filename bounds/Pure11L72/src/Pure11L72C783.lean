import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230135 : CertTree := (.conflictDup 4 7 7 10)
theorem t230135_ok : checkTreeNode 11 72 18 [1,6,9,11,10,4,8,17,3,2] [13] [] t230135 = true := by
  decide +kernel
def t230134 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230134_ok : checkTreeNode 11 72 18 [1,6,9,11,10,4,8,0,3,2] [17,13] [] t230134 = true := by
  decide +kernel
def t230133 : CertTree := (.conflictDup 1 3 6 9)
theorem t230133_ok : checkTreeNode 11 72 18 [1,6,17,10,8,4,9,11,3,2] [15] [] t230133 = true := by
  decide +kernel
def t230132 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230132_ok : checkTreeNode 11 72 18 [1,6,0,10,8,4,9,11,3,2] [17,15] [] t230132 = true := by
  decide +kernel
def t230131 : CertTree := (.conflictDup 4 7 7 10)
theorem t230131_ok : checkTreeNode 11 72 18 [1,6,9,11,8,4,10,17,3,2] [13] [] t230131 = true := by
  decide +kernel
def t230130 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230130_ok : checkTreeNode 11 72 18 [1,6,9,11,8,4,10,0,3,2] [17,13] [] t230130 = true := by
  decide +kernel
def t229358 : CertTree := (.branch false t230134 [(7,t230135)])
theorem t229358_ok : checkTreeNode 11 72 17 [1,6,9,11,10,4,8,0,3,2] [13] [] t229358 = true := by
  dsimp only [t229358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230134_ok,t230135_ok]
  decide +kernel
def t229357 : CertTree := (.branch false t230132 [(2,t230133)])
theorem t229357_ok : checkTreeNode 11 72 17 [1,6,0,10,8,4,9,11,3,2] [15] [] t229357 = true := by
  dsimp only [t229357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230132_ok,t230133_ok]
  decide +kernel
def t229356 : CertTree := (.branch false t230130 [(7,t230131)])
theorem t229356_ok : checkTreeNode 11 72 17 [1,6,9,11,8,4,10,0,3,2] [13] [] t229356 = true := by
  dsimp only [t229356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230130_ok,t230131_ok]
  decide +kernel
def t229355 : CertTree := (.conflictDup 2 4 6 9)
theorem t229355_ok : checkTreeNode 11 72 17 [1,6,16,8,10,4,9,12,3,2] [11] [] t229355 = true := by
  decide +kernel
def t229354 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229354_ok : checkTreeNode 11 72 17 [1,6,0,8,10,4,9,12,3,2] [16,11] [] t229354 = true := by
  decide +kernel
def t227411 : CertTree := (.conflictDup 2 4 7 10)
theorem t227411_ok : checkTreeNode 11 72 16 [1,6,11,9,10,4,8,15,3,2] [13] [] t227411 = true := by
  decide +kernel
def t227410 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227410_ok : checkTreeNode 11 72 16 [1,6,11,9,10,4,8,0,3,2] [15,13] [] t227410 = true := by
  decide +kernel
def t227409 : CertTree := (.conflictDup 2 4 6 9)
theorem t227409_ok : checkTreeNode 11 72 16 [1,6,15,9,10,4,8,13,3,2] [11] [] t227409 = true := by
  decide +kernel
def t227408 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227408_ok : checkTreeNode 11 72 16 [1,6,0,9,10,4,8,13,3,2] [15,11] [] t227408 = true := by
  decide +kernel
def t227407 : CertTree := (.advance 0 3 t229358)
theorem t227407_ok : checkTreeNode 11 72 16 [1,6,9,11,10,4,8,0,3,2] [13] [] t227407 = true := by
  dsimp only [t227407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229358_ok]
  decide +kernel
def t227406 : CertTree := (.conflictDup 2 4 6 10)
theorem t227406_ok : checkTreeNode 11 72 16 [1,6,15,10,8,4,9,11,3,2] [] [] t227406 = true := by
  decide +kernel
def t227405 : CertTree := (.advance 7 10 t229357)
theorem t227405_ok : checkTreeNode 11 72 16 [1,6,0,10,8,4,9,11,3,2] [15] [] t227405 = true := by
  dsimp only [t227405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229357_ok]
  decide +kernel
def t227404 : CertTree := (.conflictDup 2 5 5 10)
theorem t227404_ok : checkTreeNode 11 72 16 [1,6,15,9,8,4,10,13,3,2] [11] [] t227404 = true := by
  decide +kernel
def t227403 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227403_ok : checkTreeNode 11 72 16 [1,6,0,9,8,4,10,13,3,2] [15,11] [] t227403 = true := by
  decide +kernel
def t227402 : CertTree := (.advance 0 3 t229356)
theorem t227402_ok : checkTreeNode 11 72 16 [1,6,9,11,8,4,10,0,3,2] [13] [] t227402 = true := by
  dsimp only [t227402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229356_ok]
  decide +kernel
def t227401 : CertTree := (.branch false t229354 [(2,t229355)])
theorem t227401_ok : checkTreeNode 11 72 16 [1,6,0,8,10,4,9,12,3,2] [11] [] t227401 = true := by
  dsimp only [t227401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229354_ok,t229355_ok]
  decide +kernel
def t227400 : CertTree := (.conflictDup 2 4 7 10)
theorem t227400_ok : checkTreeNode 11 72 16 [1,6,12,8,9,4,10,15,3,2] [11] [] t227400 = true := by
  decide +kernel
def t227399 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227399_ok : checkTreeNode 11 72 16 [1,6,12,8,9,4,10,0,3,2] [15,11] [] t227399 = true := by
  decide +kernel
def t223771 : CertTree := (.branch false t227410 [(7,t227411)])
theorem t223771_ok : checkTreeNode 11 72 15 [1,6,11,9,10,4,8,0,3,2] [13] [] t223771 = true := by
  dsimp only [t223771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227410_ok,t227411_ok]
  decide +kernel
def t223770 : CertTree := (.branch false t227408 [(2,t227409)])
theorem t223770_ok : checkTreeNode 11 72 15 [1,6,0,9,10,4,8,13,3,2] [11] [] t223770 = true := by
  dsimp only [t223770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227408_ok,t227409_ok]
  decide +kernel
def t223769 : CertTree := (.conflictDup 2 4 7 10)
theorem t223769_ok : checkTreeNode 11 72 15 [1,6,10,9,11,4,8,14,3,2] [13] [] t223769 = true := by
  decide +kernel
def t223768 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223768_ok : checkTreeNode 11 72 15 [1,6,10,9,11,4,8,0,3,2] [14,13] [] t223768 = true := by
  decide +kernel
def t223767 : CertTree := (.advance 1 3 t227407)
theorem t223767_ok : checkTreeNode 11 72 15 [1,6,9,11,10,4,8,0,3,2] [13] [] t223767 = true := by
  dsimp only [t223767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227407_ok]
  decide +kernel
def t223766 : CertTree := (.branch false t227405 [(2,t227406)])
theorem t223766_ok : checkTreeNode 11 72 15 [1,6,0,10,8,4,9,11,3,2] [] [] t223766 = true := by
  dsimp only [t223766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227405_ok,t227406_ok]
  decide +kernel
def t223765 : CertTree := (.branch false t227403 [(2,t227404)])
theorem t223765_ok : checkTreeNode 11 72 15 [1,6,0,9,8,4,10,13,3,2] [11] [] t223765 = true := by
  dsimp only [t223765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227403_ok,t227404_ok]
  decide +kernel
def t223764 : CertTree := (.conflictDup 1 4 6 10)
theorem t223764_ok : checkTreeNode 11 72 15 [1,6,14,9,8,4,11,13,3,2] [10] [] t223764 = true := by
  decide +kernel
def t223763 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223763_ok : checkTreeNode 11 72 15 [1,6,0,9,8,4,11,13,3,2] [14,10] [] t223763 = true := by
  decide +kernel
def t223762 : CertTree := (.conflictDup 1 3 7 10)
theorem t223762_ok : checkTreeNode 11 72 15 [1,6,13,9,8,4,11,14,3,2] [10] [] t223762 = true := by
  decide +kernel
def t223761 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223761_ok : checkTreeNode 11 72 15 [1,6,13,9,8,4,11,0,3,2] [14,10] [] t223761 = true := by
  decide +kernel
def t223760 : CertTree := (.advance 1 3 t227402)
theorem t223760_ok : checkTreeNode 11 72 15 [1,6,9,11,8,4,10,0,3,2] [13] [] t223760 = true := by
  dsimp only [t223760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227402_ok]
  decide +kernel
def t223759 : CertTree := (.advance 7 9 t227401)
theorem t223759_ok : checkTreeNode 11 72 15 [1,6,0,8,10,4,9,12,3,2] [11] [] t223759 = true := by
  dsimp only [t223759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227401_ok]
  decide +kernel
def t223758 : CertTree := (.branch false t227399 [(7,t227400)])
theorem t223758_ok : checkTreeNode 11 72 15 [1,6,12,8,9,4,10,0,3,2] [11] [] t223758 = true := by
  dsimp only [t223758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227399_ok,t227400_ok]
  decide +kernel
def t223757 : CertTree := (.conflictDup 0 3 7 10)
theorem t223757_ok : checkTreeNode 11 72 15 [1,6,12,8,9,4,11,14,3,2] [10] [] t223757 = true := by
  decide +kernel
def t223756 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223756_ok : checkTreeNode 11 72 15 [1,6,12,8,9,4,11,0,3,2] [14,10] [] t223756 = true := by
  decide +kernel
def t215112 : CertTree := (.conflictDup 0 3 7 10)
theorem t215112_ok : checkTreeNode 11 72 14 [1,6,11,9,10,4,8,13,3,2] [] [] t215112 = true := by
  decide +kernel
def t215111 : CertTree := (.advance 4 6 t223771)
theorem t215111_ok : checkTreeNode 11 72 14 [1,6,11,9,10,4,8,0,3,2] [13] [] t215111 = true := by
  dsimp only [t215111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223771_ok]
  decide +kernel
def t215110 : CertTree := (.advance 4 6 t223770)
theorem t215110_ok : checkTreeNode 11 72 14 [1,6,0,9,10,4,8,13,3,2] [11] [] t215110 = true := by
  dsimp only [t215110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223770_ok]
  decide +kernel
def t215109 : CertTree := (.conflictDup 2 4 4 7)
theorem t215109_ok : checkTreeNode 11 72 14 [1,6,13,9,10,4,8,0,3,2] [11] [] t215109 = true := by
  decide +kernel
def t215108 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215108_ok : checkTreeNode 11 72 14 [1,6,0,9,10,4,8,0,3,2] [13,11] [] t215108 = true := by
  decide +kernel
def t215107 : CertTree := (.conflictDup 1 3 7 9)
theorem t215107_ok : checkTreeNode 11 72 14 [1,6,10,9,11,4,8,13,3,2] [] [] t215107 = true := by
  decide +kernel
def t215106 : CertTree := (.branch false t223768 [(7,t223769)])
theorem t215106_ok : checkTreeNode 11 72 14 [1,6,10,9,11,4,8,0,3,2] [13] [] t215106 = true := by
  dsimp only [t215106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223768_ok,t223769_ok]
  decide +kernel
def t215105 : CertTree := (.conflictDup 1 3 7 9)
theorem t215105_ok : checkTreeNode 11 72 14 [1,6,10,9,0,4,8,13,3,2] [11] [] t215105 = true := by
  decide +kernel
def t215104 : CertTree := (.conflictDup 1 4 4 7)
theorem t215104_ok : checkTreeNode 11 72 14 [1,6,10,9,13,4,8,0,3,2] [11] [] t215104 = true := by
  decide +kernel
def t215103 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215103_ok : checkTreeNode 11 72 14 [1,6,10,9,0,4,8,0,3,2] [13,11] [] t215103 = true := by
  decide +kernel
def t215102 : CertTree := (.conflictDup 3 6 6 9)
theorem t215102_ok : checkTreeNode 11 72 14 [1,6,0,9,11,4,8,13,3,2] [10] [] t215102 = true := by
  decide +kernel
def t215101 : CertTree := (.conflictDup 0 3 3 5)
theorem t215101_ok : checkTreeNode 11 72 14 [1,6,13,9,11,4,8,0,3,2] [10] [] t215101 = true := by
  decide +kernel
def t215100 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215100_ok : checkTreeNode 11 72 14 [1,6,0,9,11,4,8,0,3,2] [13,10] [] t215100 = true := by
  decide +kernel
def t215099 : CertTree := (.conflictDup 0 3 7 10)
theorem t215099_ok : checkTreeNode 11 72 14 [1,6,11,9,0,4,8,13,3,2] [10] [] t215099 = true := by
  decide +kernel
def t215098 : CertTree := (.conflictDup 1 3 4 6)
theorem t215098_ok : checkTreeNode 11 72 14 [1,6,11,9,13,4,8,0,3,2] [10] [] t215098 = true := by
  decide +kernel
def t215097 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215097_ok : checkTreeNode 11 72 14 [1,6,11,9,0,4,8,0,3,2] [13,10] [] t215097 = true := by
  decide +kernel
def t215096 : CertTree := (.conflictDup 0 3 7 9)
theorem t215096_ok : checkTreeNode 11 72 14 [1,6,9,11,10,4,8,13,3,2] [] [] t215096 = true := by
  decide +kernel
def t215095 : CertTree := (.advance 4 6 t223767)
theorem t215095_ok : checkTreeNode 11 72 14 [1,6,9,11,10,4,8,0,3,2] [13] [] t215095 = true := by
  dsimp only [t215095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223767_ok]
  decide +kernel
def t215094 : CertTree := (.conflictDup 0 3 7 9)
theorem t215094_ok : checkTreeNode 11 72 14 [1,6,9,10,0,4,8,13,3,2] [11] [] t215094 = true := by
  decide +kernel
def t215093 : CertTree := (.conflictDup 1 4 4 7)
theorem t215093_ok : checkTreeNode 11 72 14 [1,6,9,10,13,4,8,0,3,2] [11] [] t215093 = true := by
  decide +kernel
def t215092 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215092_ok : checkTreeNode 11 72 14 [1,6,9,10,0,4,8,0,3,2] [13,11] [] t215092 = true := by
  decide +kernel
def t215091 : CertTree := (.advance 7 9 t223766)
theorem t215091_ok : checkTreeNode 11 72 14 [1,6,0,10,8,4,9,11,3,2] [] [] t215091 = true := by
  dsimp only [t215091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223766_ok]
  decide +kernel
def t215090 : CertTree := (.advance 5 7 t223765)
theorem t215090_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,10,13,3,2] [11] [] t215090 = true := by
  dsimp only [t215090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223765_ok]
  decide +kernel
def t215089 : CertTree := (.conflictDup 2 4 4 7)
theorem t215089_ok : checkTreeNode 11 72 14 [1,6,13,9,8,4,10,0,3,2] [11] [] t215089 = true := by
  decide +kernel
def t215088 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215088_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,10,0,3,2] [13,11] [] t215088 = true := by
  decide +kernel
def t215087 : CertTree := (.branch false t223763 [(2,t223764)])
theorem t215087_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,11,13,3,2] [10] [] t215087 = true := by
  dsimp only [t215087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223763_ok,t223764_ok]
  decide +kernel
def t215086 : CertTree := (.branch false t223761 [(7,t223762)])
theorem t215086_ok : checkTreeNode 11 72 14 [1,6,13,9,8,4,11,0,3,2] [10] [] t215086 = true := by
  dsimp only [t215086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223761_ok,t223762_ok]
  decide +kernel
def t215085 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215085_ok : checkTreeNode 11 72 14 [1,6,0,9,8,4,11,0,3,2] [13,10] [] t215085 = true := by
  decide +kernel
def t215084 : CertTree := (.conflictDup 0 3 7 9)
theorem t215084_ok : checkTreeNode 11 72 14 [1,6,9,11,8,4,10,13,3,2] [] [] t215084 = true := by
  decide +kernel
def t215083 : CertTree := (.advance 5 7 t223760)
theorem t215083_ok : checkTreeNode 11 72 14 [1,6,9,11,8,4,10,0,3,2] [13] [] t215083 = true := by
  dsimp only [t215083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223760_ok]
  decide +kernel
def t215082 : CertTree := (.conflictDup 0 4 6 9)
theorem t215082_ok : checkTreeNode 11 72 14 [1,6,10,8,11,4,13,9,3,2] [] [] t215082 = true := by
  decide +kernel
def t215081 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215081_ok : checkTreeNode 11 72 14 [1,6,10,8,11,4,0,9,3,2] [13] [] t215081 = true := by
  decide +kernel
def t215080 : CertTree := (.advance 4 6 t223759)
theorem t215080_ok : checkTreeNode 11 72 14 [1,6,0,8,10,4,9,12,3,2] [11] [] t215080 = true := by
  dsimp only [t215080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223759_ok]
  decide +kernel
def t215079 : CertTree := (.advance 5 7 t223758)
theorem t215079_ok : checkTreeNode 11 72 14 [1,6,12,8,9,4,10,0,3,2] [11] [] t215079 = true := by
  dsimp only [t215079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223758_ok]
  decide +kernel
def t215078 : CertTree := (.branch false t223756 [(7,t223757)])
theorem t215078_ok : checkTreeNode 11 72 14 [1,6,12,8,9,4,11,0,3,2] [10] [] t215078 = true := by
  dsimp only [t215078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223756_ok,t223757_ok]
  decide +kernel
def t215077 : CertTree := (.conflictDup 1 3 7 10)
theorem t215077_ok : checkTreeNode 11 72 14 [1,6,12,9,11,4,10,13,3,2] [8] [] t215077 = true := by
  decide +kernel
def t215076 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215076_ok : checkTreeNode 11 72 14 [1,6,12,9,11,4,10,0,3,2] [13,8] [] t215076 = true := by
  decide +kernel
def t197296 : CertTree := (.conflictDup 3 5 6 9)
theorem t197296_ok : checkTreeNode 11 72 13 [1,6,0,9,12,4,10,8,3,2] [] [] t197296 = true := by
  decide +kernel
def t197295 : CertTree := (.conflictDup 2 4 6 9)
theorem t197295_ok : checkTreeNode 11 72 13 [1,6,12,9,0,4,10,8,3,2] [] [] t197295 = true := by
  decide +kernel
def t197294 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t197294_ok : checkTreeNode 11 72 13 [1,6,0,9,0,4,10,8,3,2] [12] [] t197294 = true := by
  decide +kernel
def t197293 : CertTree := (.conflictDup 3 6 6 9)
theorem t197293_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,12,8,3,2] [] [] t197293 = true := by
  decide +kernel
def t197292 : CertTree := (.conflictDup 0 3 3 5)
theorem t197292_ok : checkTreeNode 11 72 13 [1,6,12,9,10,4,0,8,3,2] [] [] t197292 = true := by
  decide +kernel
def t197291 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t197291_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,0,8,3,2] [12] [] t197291 = true := by
  decide +kernel
def t197290 : CertTree := (.conflictDup 1 4 6 10)
theorem t197290_ok : checkTreeNode 11 72 13 [1,6,10,9,0,4,12,8,3,2] [] [] t197290 = true := by
  decide +kernel
def t197289 : CertTree := (.conflictDup 1 3 4 6)
theorem t197289_ok : checkTreeNode 11 72 13 [1,6,10,9,12,4,0,8,3,2] [] [] t197289 = true := by
  decide +kernel
def t197288 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t197288_ok : checkTreeNode 11 72 13 [1,6,10,9,0,4,0,8,3,2] [12] [] t197288 = true := by
  decide +kernel
def t197287 : CertTree := (.conflictDup 1 4 6 10)
theorem t197287_ok : checkTreeNode 11 72 13 [1,6,9,10,0,4,12,8,3,2] [] [] t197287 = true := by
  decide +kernel
def t197286 : CertTree := (.conflictDup 0 3 4 6)
theorem t197286_ok : checkTreeNode 11 72 13 [1,6,9,10,12,4,0,8,3,2] [] [] t197286 = true := by
  decide +kernel
def t197285 : CertTree := (.dual 8 [(1,p 0x2239cc3452902946),(1,p 0x447398314a),(2,p 0x739c294a)] [])
theorem t197285_ok : checkTreeNode 11 72 13 [1,6,9,10,0,4,0,8,3,2] [12] [] t197285 = true := by
  decide +kernel
def t197284 : CertTree := (.branch false t215111 [(7,t215112)])
theorem t197284_ok : checkTreeNode 11 72 13 [1,6,11,9,10,4,8,0,3,2] [] [] t197284 = true := by
  dsimp only [t197284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215111_ok,t215112_ok]
  decide +kernel
def t197283 : CertTree := (.branch false t215108 [(2,t215109),(7,t215110)])
theorem t197283_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,8,0,3,2] [11] [] t197283 = true := by
  dsimp only [t197283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215108_ok,t215109_ok,t215110_ok]
  decide +kernel
def t197282 : CertTree := (.branch false t215106 [(7,t215107)])
theorem t197282_ok : checkTreeNode 11 72 13 [1,6,10,9,11,4,8,0,3,2] [] [] t197282 = true := by
  dsimp only [t197282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215106_ok,t215107_ok]
  decide +kernel
def t197281 : CertTree := (.branch false t215103 [(4,t215104),(7,t215105)])
theorem t197281_ok : checkTreeNode 11 72 13 [1,6,10,9,0,4,8,0,3,2] [11] [] t197281 = true := by
  dsimp only [t197281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215103_ok,t215104_ok,t215105_ok]
  decide +kernel
def t197280 : CertTree := (.branch false t215100 [(2,t215101),(7,t215102)])
theorem t197280_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,8,0,3,2] [10] [] t197280 = true := by
  dsimp only [t197280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215100_ok,t215101_ok,t215102_ok]
  decide +kernel
def t197279 : CertTree := (.branch false t215097 [(4,t215098),(7,t215099)])
theorem t197279_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,8,0,3,2] [10] [] t197279 = true := by
  dsimp only [t197279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215097_ok,t215098_ok,t215099_ok]
  decide +kernel
def t197278 : CertTree := (.branch false t215095 [(7,t215096)])
theorem t197278_ok : checkTreeNode 11 72 13 [1,6,9,11,10,4,8,0,3,2] [] [] t197278 = true := by
  dsimp only [t197278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215095_ok,t215096_ok]
  decide +kernel
def t197277 : CertTree := (.branch false t215092 [(4,t215093),(7,t215094)])
theorem t197277_ok : checkTreeNode 11 72 13 [1,6,9,10,0,4,8,0,3,2] [11] [] t197277 = true := by
  dsimp only [t197277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215092_ok,t215093_ok,t215094_ok]
  decide +kernel
def t197276 : CertTree := (.advance 5 7 t215091)
theorem t197276_ok : checkTreeNode 11 72 13 [1,6,0,10,8,4,9,11,3,2] [] [] t197276 = true := by
  dsimp only [t197276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215091_ok]
  decide +kernel
def t197275 : CertTree := (.branch false t215088 [(2,t215089),(7,t215090)])
theorem t197275_ok : checkTreeNode 11 72 13 [1,6,0,9,8,4,10,0,3,2] [11] [] t197275 = true := by
  dsimp only [t197275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215088_ok,t215089_ok,t215090_ok]
  decide +kernel
def t197274 : CertTree := (.branch false t215085 [(2,t215086),(7,t215087)])
theorem t197274_ok : checkTreeNode 11 72 13 [1,6,0,9,8,4,11,0,3,2] [10] [] t197274 = true := by
  dsimp only [t197274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215085_ok,t215086_ok,t215087_ok]
  decide +kernel
def t197273 : CertTree := (.branch false t215083 [(7,t215084)])
theorem t197273_ok : checkTreeNode 11 72 13 [1,6,9,11,8,4,10,0,3,2] [] [] t197273 = true := by
  dsimp only [t197273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215083_ok,t215084_ok]
  decide +kernel
def t197272 : CertTree := (.branch false t215081 [(6,t215082)])
theorem t197272_ok : checkTreeNode 11 72 13 [1,6,10,8,11,4,0,9,3,2] [] [] t197272 = true := by
  dsimp only [t197272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215081_ok,t215082_ok]
  decide +kernel
def t197271 : CertTree := (.advance 5 7 t215080)
theorem t197271_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,9,12,3,2] [11] [] t197271 = true := by
  dsimp only [t197271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215080_ok]
  decide +kernel
def t197270 : CertTree := (.conflictDup 1 3 3 5)
theorem t197270_ok : checkTreeNode 11 72 13 [1,6,12,8,10,4,9,0,3,2] [11] [] t197270 = true := by
  decide +kernel
def t197269 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197269_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,9,0,3,2] [12,11] [] t197269 = true := by
  decide +kernel
def t197268 : CertTree := (.conflictDup 0 3 7 10)
theorem t197268_ok : checkTreeNode 11 72 13 [1,6,10,8,0,4,9,12,3,2] [11] [] t197268 = true := by
  decide +kernel
def t197267 : CertTree := (.conflictDup 0 4 4 7)
theorem t197267_ok : checkTreeNode 11 72 13 [1,6,10,8,12,4,9,0,3,2] [11] [] t197267 = true := by
  decide +kernel
def t197266 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197266_ok : checkTreeNode 11 72 13 [1,6,10,8,0,4,9,0,3,2] [12,11] [] t197266 = true := by
  decide +kernel
def t197265 : CertTree := (.conflictDup 4 6 7 9)
theorem t197265_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,9,12,3,2] [10] [] t197265 = true := by
  decide +kernel
def t197264 : CertTree := (.conflictDup 0 3 3 5)
theorem t197264_ok : checkTreeNode 11 72 13 [1,6,12,8,11,4,9,0,3,2] [10] [] t197264 = true := by
  decide +kernel
def t197263 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197263_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,9,0,3,2] [12,10] [] t197263 = true := by
  decide +kernel
def t197262 : CertTree := (.conflictDup 1 3 7 10)
theorem t197262_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,9,12,3,2] [10] [] t197262 = true := by
  decide +kernel
def t197261 : CertTree := (.conflictDup 1 4 4 7)
theorem t197261_ok : checkTreeNode 11 72 13 [1,6,11,8,12,4,9,0,3,2] [10] [] t197261 = true := by
  decide +kernel
def t197260 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197260_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,9,0,3,2] [12,10] [] t197260 = true := by
  decide +kernel
def t197259 : CertTree := (.conflictDup 3 5 7 10)
theorem t197259_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,10,12,3,2] [11] [] t197259 = true := by
  decide +kernel
def t197258 : CertTree := (.advance 4 6 t215079)
theorem t197258_ok : checkTreeNode 11 72 13 [1,6,12,8,9,4,10,0,3,2] [11] [] t197258 = true := by
  dsimp only [t197258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215079_ok]
  decide +kernel
def t197257 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197257_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,10,0,3,2] [12,11] [] t197257 = true := by
  decide +kernel
def t197256 : CertTree := (.conflictDup 3 5 7 10)
theorem t197256_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,11,12,3,2] [10] [] t197256 = true := by
  decide +kernel
def t197255 : CertTree := (.advance 4 6 t215078)
theorem t197255_ok : checkTreeNode 11 72 13 [1,6,12,8,9,4,11,0,3,2] [10] [] t197255 = true := by
  dsimp only [t197255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215078_ok]
  decide +kernel
def t197254 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197254_ok : checkTreeNode 11 72 13 [1,6,0,8,9,4,11,0,3,2] [12,10] [] t197254 = true := by
  decide +kernel
def t197253 : CertTree := (.conflictDup 2 4 7 10)
theorem t197253_ok : checkTreeNode 11 72 13 [1,6,9,8,0,4,10,12,3,2] [11] [] t197253 = true := by
  decide +kernel
def t197252 : CertTree := (.conflictDup 0 3 4 6)
theorem t197252_ok : checkTreeNode 11 72 13 [1,6,9,8,12,4,10,0,3,2] [11] [] t197252 = true := by
  decide +kernel
def t197251 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197251_ok : checkTreeNode 11 72 13 [1,6,9,8,0,4,10,0,3,2] [12,11] [] t197251 = true := by
  decide +kernel
def t197250 : CertTree := (.conflictDup 4 6 7 9)
theorem t197250_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,10,12,3,2] [9] [] t197250 = true := by
  decide +kernel
def t197249 : CertTree := (.conflictDup 0 3 3 5)
theorem t197249_ok : checkTreeNode 11 72 13 [1,6,12,8,11,4,10,0,3,2] [9] [] t197249 = true := by
  decide +kernel
def t197248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197248_ok : checkTreeNode 11 72 13 [1,6,0,8,11,4,10,0,3,2] [12,9] [] t197248 = true := by
  decide +kernel
def t197247 : CertTree := (.conflictDup 1 3 7 10)
theorem t197247_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,10,12,3,2] [9] [] t197247 = true := by
  decide +kernel
def t197246 : CertTree := (.conflictDup 0 4 4 7)
theorem t197246_ok : checkTreeNode 11 72 13 [1,6,11,8,12,4,10,0,3,2] [9] [] t197246 = true := by
  decide +kernel
def t197245 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197245_ok : checkTreeNode 11 72 13 [1,6,11,8,0,4,10,0,3,2] [12,9] [] t197245 = true := by
  decide +kernel
def t197244 : CertTree := (.conflictDup 5 7 7 9)
theorem t197244_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,11,12,3,2] [9] [] t197244 = true := by
  decide +kernel
def t197243 : CertTree := (.conflictDup 1 3 3 5)
theorem t197243_ok : checkTreeNode 11 72 13 [1,6,12,8,10,4,11,0,3,2] [9] [] t197243 = true := by
  decide +kernel
def t197242 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197242_ok : checkTreeNode 11 72 13 [1,6,0,8,10,4,11,0,3,2] [12,9] [] t197242 = true := by
  decide +kernel
def t197241 : CertTree := (.conflictDup 4 6 7 9)
theorem t197241_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,10,12,3,2] [8] [] t197241 = true := by
  decide +kernel
def t197240 : CertTree := (.branch false t215076 [(7,t215077)])
theorem t197240_ok : checkTreeNode 11 72 13 [1,6,12,9,11,4,10,0,3,2] [8] [] t197240 = true := by
  dsimp only [t197240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215076_ok,t215077_ok]
  decide +kernel
def t197239 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197239_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,10,0,3,2] [12,8] [] t197239 = true := by
  decide +kernel
def t197238 : CertTree := (.conflictDup 1 3 7 10)
theorem t197238_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,10,12,3,2] [8] [] t197238 = true := by
  decide +kernel
def t197237 : CertTree := (.conflictDup 1 4 4 7)
theorem t197237_ok : checkTreeNode 11 72 13 [1,6,11,9,12,4,10,0,3,2] [8] [] t197237 = true := by
  decide +kernel
def t197236 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197236_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,10,0,3,2] [12,8] [] t197236 = true := by
  decide +kernel
def t197235 : CertTree := (.conflictDup 5 7 7 9)
theorem t197235_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,11,12,3,2] [8] [] t197235 = true := by
  decide +kernel
def t197234 : CertTree := (.conflictDup 0 3 3 5)
theorem t197234_ok : checkTreeNode 11 72 13 [1,6,12,9,10,4,11,0,3,2] [8] [] t197234 = true := by
  decide +kernel
def t197233 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197233_ok : checkTreeNode 11 72 13 [1,6,0,9,10,4,11,0,3,2] [12,8] [] t197233 = true := by
  decide +kernel
def t169019 : CertTree := (.branch false t197294 [(2,t197295),(4,t197296)])
theorem t169019_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,10,8,3,2] [] [] t169019 = true := by
  dsimp only [t169019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197294_ok,t197295_ok,t197296_ok]
  decide +kernel
def t169018 : CertTree := (.branch false t197291 [(2,t197292),(6,t197293)])
theorem t169018_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,0,8,3,2] [] [] t169018 = true := by
  dsimp only [t169018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197291_ok,t197292_ok,t197293_ok]
  decide +kernel
def t169017 : CertTree := (.branch false t197288 [(4,t197289),(6,t197290)])
theorem t169017_ok : checkTreeNode 11 72 12 [1,6,10,9,0,4,0,8,3,2] [] [] t169017 = true := by
  dsimp only [t169017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197288_ok,t197289_ok,t197290_ok]
  decide +kernel
def t169016 : CertTree := (.branch false t197285 [(4,t197286),(6,t197287)])
theorem t169016_ok : checkTreeNode 11 72 12 [1,6,9,10,0,4,0,8,3,2] [] [] t169016 = true := by
  dsimp only [t169016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197285_ok,t197286_ok,t197287_ok]
  decide +kernel
def t169015 : CertTree := (.conflictDup 3 5 6 8)
theorem t169015_ok : checkTreeNode 11 72 12 [1,6,0,10,9,4,8,11,3,2] [] [] t169015 = true := by
  decide +kernel
def t169014 : CertTree := (.conflictDup 2 4 4 7)
theorem t169014_ok : checkTreeNode 11 72 12 [1,6,11,10,9,4,8,0,3,2] [] [] t169014 = true := by
  decide +kernel
def t169013 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t169013_ok : checkTreeNode 11 72 12 [1,6,0,10,9,4,8,0,3,2] [11] [] t169013 = true := by
  decide +kernel
def t169012 : CertTree := (.conflictDup 1 3 7 10)
theorem t169012_ok : checkTreeNode 11 72 12 [1,6,10,0,9,4,8,11,3,2] [] [] t169012 = true := by
  decide +kernel
def t169011 : CertTree := (.conflictDup 2 4 4 7)
theorem t169011_ok : checkTreeNode 11 72 12 [1,6,10,11,9,4,8,0,3,2] [] [] t169011 = true := by
  decide +kernel
def t169010 : CertTree := (.dual 10000 [(3333,p 0xa4202108),(6667,p 0x2108)] [])
theorem t169010_ok : checkTreeNode 11 72 12 [1,6,10,0,9,4,8,0,3,2] [11] [] t169010 = true := by
  decide +kernel
def t169009 : CertTree := (.conflictDup 4 6 7 10)
theorem t169009_ok : checkTreeNode 11 72 12 [1,6,0,9,11,4,8,10,3,2] [] [] t169009 = true := by
  decide +kernel
def t169008 : CertTree := (.conflictDup 0 3 6 8)
theorem t169008_ok : checkTreeNode 11 72 12 [1,6,11,9,0,4,8,10,3,2] [] [] t169008 = true := by
  decide +kernel
def t169007 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t169007_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,8,10,3,2] [11] [] t169007 = true := by
  decide +kernel
def t169006 : CertTree := (.conflictDup 4 6 7 9)
theorem t169006_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,8,11,3,2] [] [] t169006 = true := by
  decide +kernel
def t169005 : CertTree := (.advance 5 7 t197284)
theorem t169005_ok : checkTreeNode 11 72 12 [1,6,11,9,10,4,8,0,3,2] [] [] t169005 = true := by
  dsimp only [t169005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197284_ok]
  decide +kernel
def t169004 : CertTree := (.advance 5 7 t197283)
theorem t169004_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,8,0,3,2] [11] [] t169004 = true := by
  dsimp only [t169004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197283_ok]
  decide +kernel
def t169003 : CertTree := (.conflictDup 1 3 7 10)
theorem t169003_ok : checkTreeNode 11 72 12 [1,6,10,9,0,4,8,11,3,2] [] [] t169003 = true := by
  decide +kernel
def t169002 : CertTree := (.advance 5 7 t197282)
theorem t169002_ok : checkTreeNode 11 72 12 [1,6,10,9,11,4,8,0,3,2] [] [] t169002 = true := by
  dsimp only [t169002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197282_ok]
  decide +kernel
def t169001 : CertTree := (.advance 5 7 t197281)
theorem t169001_ok : checkTreeNode 11 72 12 [1,6,10,9,0,4,8,0,3,2] [11] [] t169001 = true := by
  dsimp only [t169001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197281_ok]
  decide +kernel
def t169000 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t169000_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,8,11,3,2] [10] [] t169000 = true := by
  decide +kernel
def t168999 : CertTree := (.advance 5 7 t197280)
theorem t168999_ok : checkTreeNode 11 72 12 [1,6,0,9,11,4,8,0,3,2] [10] [] t168999 = true := by
  dsimp only [t168999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197280_ok]
  decide +kernel
def t168998 : CertTree := (.advance 5 7 t197279)
theorem t168998_ok : checkTreeNode 11 72 12 [1,6,11,9,0,4,8,0,3,2] [10] [] t168998 = true := by
  dsimp only [t168998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197279_ok]
  decide +kernel
def t168997 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168997_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,8,0,3,2] [11,10] [] t168997 = true := by
  decide +kernel
def t168996 : CertTree := (.conflictDup 0 3 7 10)
theorem t168996_ok : checkTreeNode 11 72 12 [1,6,9,0,10,4,8,11,3,2] [] [] t168996 = true := by
  decide +kernel
def t168995 : CertTree := (.advance 5 7 t197278)
theorem t168995_ok : checkTreeNode 11 72 12 [1,6,9,11,10,4,8,0,3,2] [] [] t168995 = true := by
  dsimp only [t168995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197278_ok]
  decide +kernel
def t168994 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t168994_ok : checkTreeNode 11 72 12 [1,6,9,0,10,4,8,0,3,2] [11] [] t168994 = true := by
  decide +kernel
def t168993 : CertTree := (.conflictDup 0 3 7 10)
theorem t168993_ok : checkTreeNode 11 72 12 [1,6,9,10,0,4,8,11,3,2] [] [] t168993 = true := by
  decide +kernel
def t168992 : CertTree := (.conflictDup 1 3 4 6)
theorem t168992_ok : checkTreeNode 11 72 12 [1,6,9,10,11,4,8,0,3,2] [] [] t168992 = true := by
  decide +kernel
def t168991 : CertTree := (.advance 5 7 t197277)
theorem t168991_ok : checkTreeNode 11 72 12 [1,6,9,10,0,4,8,0,3,2] [11] [] t168991 = true := by
  dsimp only [t168991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197277_ok]
  decide +kernel
def t168990 : CertTree := (.advance 4 6 t197276)
theorem t168990_ok : checkTreeNode 11 72 12 [1,6,0,10,8,4,9,11,3,2] [] [] t168990 = true := by
  dsimp only [t168990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197276_ok]
  decide +kernel
def t168989 : CertTree := (.conflictDup 2 4 4 7)
theorem t168989_ok : checkTreeNode 11 72 12 [1,6,11,10,8,4,9,0,3,2] [] [] t168989 = true := by
  decide +kernel
def t168988 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t168988_ok : checkTreeNode 11 72 12 [1,6,0,10,8,4,9,0,3,2] [11] [] t168988 = true := by
  decide +kernel
def t168987 : CertTree := (.conflictDup 1 3 7 10)
theorem t168987_ok : checkTreeNode 11 72 12 [1,6,10,0,8,4,9,11,3,2] [] [] t168987 = true := by
  decide +kernel
def t168986 : CertTree := (.conflictDup 2 4 4 7)
theorem t168986_ok : checkTreeNode 11 72 12 [1,6,10,11,8,4,9,0,3,2] [] [] t168986 = true := by
  decide +kernel
def t168985 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t168985_ok : checkTreeNode 11 72 12 [1,6,10,0,8,4,9,0,3,2] [11] [] t168985 = true := by
  decide +kernel
def t168984 : CertTree := (.conflictDup 5 7 7 10)
theorem t168984_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,11,10,3,2] [] [] t168984 = true := by
  decide +kernel
def t168983 : CertTree := (.conflictDup 1 3 3 5)
theorem t168983_ok : checkTreeNode 11 72 12 [1,6,11,9,8,4,0,10,3,2] [] [] t168983 = true := by
  decide +kernel
def t168982 : CertTree := (.dual 10001 [(1667,p 0x1e39cc24318818c2),(3333,p 0x3c739818c6)] [])
theorem t168982_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,0,10,3,2] [11] [] t168982 = true := by
  decide +kernel
def t168981 : CertTree := (.conflictDup 5 7 7 9)
theorem t168981_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,10,11,3,2] [] [] t168981 = true := by
  decide +kernel
def t168980 : CertTree := (.conflictDup 1 3 3 5)
theorem t168980_ok : checkTreeNode 11 72 12 [1,6,11,9,8,4,10,0,3,2] [] [] t168980 = true := by
  decide +kernel
def t168979 : CertTree := (.advance 4 6 t197275)
theorem t168979_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,10,0,3,2] [11] [] t168979 = true := by
  dsimp only [t168979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197275_ok]
  decide +kernel
def t168978 : CertTree := (.dual 10001 [(1667,p 0x1e39cc24318818c2),(3333,p 0x3c739818c6)] [])
theorem t168978_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,0,11,3,2] [10] [] t168978 = true := by
  decide +kernel
def t168977 : CertTree := (.advance 4 6 t197274)
theorem t168977_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,11,0,3,2] [10] [] t168977 = true := by
  dsimp only [t168977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197274_ok]
  decide +kernel
def t168976 : CertTree := (.conflictDup 1 3 3 5)
theorem t168976_ok : checkTreeNode 11 72 12 [1,6,11,9,8,4,0,0,3,2] [10] [] t168976 = true := by
  decide +kernel
def t168975 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168975_ok : checkTreeNode 11 72 12 [1,6,0,9,8,4,0,0,3,2] [11,10] [] t168975 = true := by
  decide +kernel
def t168974 : CertTree := (.conflictDup 0 3 7 10)
theorem t168974_ok : checkTreeNode 11 72 12 [1,6,9,0,8,4,10,11,3,2] [] [] t168974 = true := by
  decide +kernel
def t168973 : CertTree := (.advance 4 6 t197273)
theorem t168973_ok : checkTreeNode 11 72 12 [1,6,9,11,8,4,10,0,3,2] [] [] t168973 = true := by
  dsimp only [t168973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197273_ok]
  decide +kernel
def t168972 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t168972_ok : checkTreeNode 11 72 12 [1,6,9,0,8,4,10,0,3,2] [11] [] t168972 = true := by
  decide +kernel
def t168971 : CertTree := (.conflictDup 0 3 7 10)
theorem t168971_ok : checkTreeNode 11 72 12 [1,6,9,10,8,4,0,11,3,2] [] [] t168971 = true := by
  decide +kernel
def t168970 : CertTree := (.conflictDup 1 3 5 7)
theorem t168970_ok : checkTreeNode 11 72 12 [1,6,9,10,8,4,11,0,3,2] [] [] t168970 = true := by
  decide +kernel
def t168969 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t168969_ok : checkTreeNode 11 72 12 [1,6,9,10,8,4,0,0,3,2] [11] [] t168969 = true := by
  decide +kernel
def t168968 : CertTree := (.conflictDup 0 4 6 10)
theorem t168968_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,11,9,3,2] [] [] t168968 = true := by
  decide +kernel
def t168967 : CertTree := (.advance 7 9 t197272)
theorem t168967_ok : checkTreeNode 11 72 12 [1,6,10,8,11,4,0,9,3,2] [] [] t168967 = true := by
  dsimp only [t168967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197272_ok]
  decide +kernel
def t168966 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t168966_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,0,9,3,2] [11] [] t168966 = true := by
  decide +kernel
def t168965 : CertTree := (.conflictDup 4 6 7 9)
theorem t168965_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,9,11,3,2] [] [] t168965 = true := by
  decide +kernel
def t168964 : CertTree := (.conflictDup 0 3 3 5)
theorem t168964_ok : checkTreeNode 11 72 12 [1,6,11,8,10,4,9,0,3,2] [] [] t168964 = true := by
  decide +kernel
def t168963 : CertTree := (.branch false t197269 [(2,t197270),(7,t197271)])
theorem t168963_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,9,0,3,2] [11] [] t168963 = true := by
  dsimp only [t168963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197269_ok,t197270_ok,t197271_ok]
  decide +kernel
def t168962 : CertTree := (.conflictDup 1 3 7 10)
theorem t168962_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,9,11,3,2] [] [] t168962 = true := by
  decide +kernel
def t168961 : CertTree := (.conflictDup 1 4 4 7)
theorem t168961_ok : checkTreeNode 11 72 12 [1,6,10,8,11,4,9,0,3,2] [] [] t168961 = true := by
  decide +kernel
def t168960 : CertTree := (.branch false t197266 [(4,t197267),(7,t197268)])
theorem t168960_ok : checkTreeNode 11 72 12 [1,6,10,8,0,4,9,0,3,2] [11] [] t168960 = true := by
  dsimp only [t168960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197266_ok,t197267_ok,t197268_ok]
  decide +kernel
def t168959 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t168959_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,9,11,3,2] [10] [] t168959 = true := by
  decide +kernel
def t168958 : CertTree := (.branch false t197263 [(2,t197264),(7,t197265)])
theorem t168958_ok : checkTreeNode 11 72 12 [1,6,0,8,11,4,9,0,3,2] [10] [] t168958 = true := by
  dsimp only [t168958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197263_ok,t197264_ok,t197265_ok]
  decide +kernel
def t168957 : CertTree := (.branch false t197260 [(4,t197261),(7,t197262)])
theorem t168957_ok : checkTreeNode 11 72 12 [1,6,11,8,0,4,9,0,3,2] [10] [] t168957 = true := by
  dsimp only [t168957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197260_ok,t197261_ok,t197262_ok]
  decide +kernel
def t168956 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168956_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,9,0,3,2] [11,10] [] t168956 = true := by
  decide +kernel
def t168955 : CertTree := (.conflictDup 5 7 7 9)
theorem t168955_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,10,11,3,2] [] [] t168955 = true := by
  decide +kernel
def t168954 : CertTree := (.conflictDup 1 3 3 5)
theorem t168954_ok : checkTreeNode 11 72 12 [1,6,11,8,9,4,10,0,3,2] [] [] t168954 = true := by
  decide +kernel
def t168953 : CertTree := (.branch false t197257 [(2,t197258),(7,t197259)])
theorem t168953_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,10,0,3,2] [11] [] t168953 = true := by
  dsimp only [t168953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197257_ok,t197258_ok,t197259_ok]
  decide +kernel
def t168952 : CertTree := (.dual 10001 [(1667,p 0x1e39cc24318818c2),(3333,p 0x3c739818c6)] [])
theorem t168952_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,0,11,3,2] [10] [] t168952 = true := by
  decide +kernel
def t168951 : CertTree := (.branch false t197254 [(2,t197255),(7,t197256)])
theorem t168951_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,11,0,3,2] [10] [] t168951 = true := by
  dsimp only [t168951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197254_ok,t197255_ok,t197256_ok]
  decide +kernel
def t168950 : CertTree := (.conflictDup 1 3 3 5)
theorem t168950_ok : checkTreeNode 11 72 12 [1,6,11,8,9,4,0,0,3,2] [10] [] t168950 = true := by
  decide +kernel
def t168949 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168949_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,0,0,3,2] [11,10] [] t168949 = true := by
  decide +kernel
def t168948 : CertTree := (.conflictDup 0 3 7 10)
theorem t168948_ok : checkTreeNode 11 72 12 [1,6,9,8,0,4,10,11,3,2] [] [] t168948 = true := by
  decide +kernel
def t168947 : CertTree := (.conflictDup 1 3 4 6)
theorem t168947_ok : checkTreeNode 11 72 12 [1,6,9,8,11,4,10,0,3,2] [] [] t168947 = true := by
  decide +kernel
def t168946 : CertTree := (.branch false t197251 [(4,t197252),(7,t197253)])
theorem t168946_ok : checkTreeNode 11 72 12 [1,6,9,8,0,4,10,0,3,2] [11] [] t168946 = true := by
  dsimp only [t168946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197251_ok,t197252_ok,t197253_ok]
  decide +kernel
def t168945 : CertTree := (.conflictDup 0 3 7 10)
theorem t168945_ok : checkTreeNode 11 72 12 [1,6,9,8,10,4,0,11,3,2] [] [] t168945 = true := by
  decide +kernel
def t168944 : CertTree := (.conflictDup 1 3 5 7)
theorem t168944_ok : checkTreeNode 11 72 12 [1,6,9,8,10,4,11,0,3,2] [] [] t168944 = true := by
  decide +kernel
def t168943 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t168943_ok : checkTreeNode 11 72 12 [1,6,9,8,10,4,0,0,3,2] [11] [] t168943 = true := by
  decide +kernel
def t168942 : CertTree := (.conflictDup 5 7 7 10)
theorem t168942_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,11,10,3,2] [9] [] t168942 = true := by
  decide +kernel
def t168941 : CertTree := (.conflictDup 4 6 7 10)
theorem t168941_ok : checkTreeNode 11 72 12 [1,6,0,8,11,4,0,10,3,2] [9] [] t168941 = true := by
  decide +kernel
def t168940 : CertTree := (.dual 3 [(1,p 0xf1ce61a2948)] [])
theorem t168940_ok : checkTreeNode 11 72 12 [1,6,11,8,0,4,0,10,3,2] [9] [] t168940 = true := by
  decide +kernel
def t168939 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t168939_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,0,10,3,2] [11,9] [] t168939 = true := by
  decide +kernel
def t168938 : CertTree := (.conflictDup 5 7 7 9)
theorem t168938_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,10,11,3,2] [9] [] t168938 = true := by
  decide +kernel
def t168937 : CertTree := (.branch false t197248 [(2,t197249),(7,t197250)])
theorem t168937_ok : checkTreeNode 11 72 12 [1,6,0,8,11,4,10,0,3,2] [9] [] t168937 = true := by
  dsimp only [t168937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197248_ok,t197249_ok,t197250_ok]
  decide +kernel
def t168936 : CertTree := (.branch false t197245 [(4,t197246),(7,t197247)])
theorem t168936_ok : checkTreeNode 11 72 12 [1,6,11,8,0,4,10,0,3,2] [9] [] t168936 = true := by
  dsimp only [t168936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197245_ok,t197246_ok,t197247_ok]
  decide +kernel
def t168935 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168935_ok : checkTreeNode 11 72 12 [1,6,0,8,0,4,10,0,3,2] [11,9] [] t168935 = true := by
  decide +kernel
def t168934 : CertTree := (.conflictDup 4 6 7 9)
theorem t168934_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,0,11,3,2] [9] [] t168934 = true := by
  decide +kernel
def t168933 : CertTree := (.branch false t197242 [(2,t197243),(7,t197244)])
theorem t168933_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,11,0,3,2] [9] [] t168933 = true := by
  dsimp only [t168933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197242_ok,t197243_ok,t197244_ok]
  decide +kernel
def t168932 : CertTree := (.conflictDup 0 3 3 5)
theorem t168932_ok : checkTreeNode 11 72 12 [1,6,11,8,10,4,0,0,3,2] [9] [] t168932 = true := by
  decide +kernel
def t168931 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168931_ok : checkTreeNode 11 72 12 [1,6,0,8,10,4,0,0,3,2] [11,9] [] t168931 = true := by
  decide +kernel
def t168930 : CertTree := (.conflictDup 1 3 7 9)
theorem t168930_ok : checkTreeNode 11 72 12 [1,6,8,10,0,4,9,11,3,2] [] [] t168930 = true := by
  decide +kernel
def t168929 : CertTree := (.conflictDup 1 4 4 7)
theorem t168929_ok : checkTreeNode 11 72 12 [1,6,8,10,11,4,9,0,3,2] [] [] t168929 = true := by
  decide +kernel
def t168928 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t168928_ok : checkTreeNode 11 72 12 [1,6,8,10,0,4,9,0,3,2] [11] [] t168928 = true := by
  decide +kernel
def t168927 : CertTree := (.conflictDup 1 3 7 9)
theorem t168927_ok : checkTreeNode 11 72 12 [1,6,8,10,9,4,0,11,3,2] [] [] t168927 = true := by
  decide +kernel
def t168926 : CertTree := (.conflictDup 0 3 5 7)
theorem t168926_ok : checkTreeNode 11 72 12 [1,6,8,10,9,4,11,0,3,2] [] [] t168926 = true := by
  decide +kernel
def t168925 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t168925_ok : checkTreeNode 11 72 12 [1,6,8,10,9,4,0,0,3,2] [11] [] t168925 = true := by
  decide +kernel
def t168924 : CertTree := (.conflictDup 5 7 7 9)
theorem t168924_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,10,11,3,2] [8] [] t168924 = true := by
  decide +kernel
def t168923 : CertTree := (.branch false t197239 [(2,t197240),(7,t197241)])
theorem t168923_ok : checkTreeNode 11 72 12 [1,6,0,9,11,4,10,0,3,2] [8] [] t168923 = true := by
  dsimp only [t168923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197239_ok,t197240_ok,t197241_ok]
  decide +kernel
def t168922 : CertTree := (.branch false t197236 [(4,t197237),(7,t197238)])
theorem t168922_ok : checkTreeNode 11 72 12 [1,6,11,9,0,4,10,0,3,2] [8] [] t168922 = true := by
  dsimp only [t168922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197236_ok,t197237_ok,t197238_ok]
  decide +kernel
def t168921 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t168921_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,10,0,3,2] [11,8] [] t168921 = true := by
  decide +kernel
def t168920 : CertTree := (.conflictDup 4 6 7 9)
theorem t168920_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,0,11,3,2] [8] [] t168920 = true := by
  decide +kernel
def t168919 : CertTree := (.branch false t197233 [(2,t197234),(7,t197235)])
theorem t168919_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,11,0,3,2] [8] [] t168919 = true := by
  dsimp only [t168919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197233_ok,t197234_ok,t197235_ok]
  decide +kernel
def t168918 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t168918_ok : checkTreeNode 11 72 12 [1,6,11,9,10,4,0,0,3,2] [8] [] t168918 = true := by
  decide +kernel
def t168917 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t168917_ok : checkTreeNode 11 72 12 [1,6,0,9,10,4,0,0,3,2] [11,8] [] t168917 = true := by
  decide +kernel
def t132342 : CertTree := (.advance 7 9 t169019)
theorem t132342_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,10,8,3,2] [] [] t132342 = true := by
  dsimp only [t132342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169019_ok]
  decide +kernel
def t132341 : CertTree := (.advance 7 9 t169018)
theorem t132341_ok : checkTreeNode 11 72 11 [1,6,0,9,10,4,0,8,3,2] [] [] t132341 = true := by
  dsimp only [t132341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169018_ok]
  decide +kernel
def t132340 : CertTree := (.advance 7 9 t169017)
theorem t132340_ok : checkTreeNode 11 72 11 [1,6,10,9,0,4,0,8,3,2] [] [] t132340 = true := by
  dsimp only [t132340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169017_ok]
  decide +kernel
def t132339 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t132339_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,0,8,3,2] [10] [] t132339 = true := by
  decide +kernel
def t132338 : CertTree := (.dual 10000 [(1667,p 0x6922106),(6666,p 0x162108)] [])
theorem t132338_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,10,8,3,2] [] [] t132338 = true := by
  decide +kernel
def t132337 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t132337_ok : checkTreeNode 11 72 11 [1,6,9,0,10,4,0,8,3,2] [] [] t132337 = true := by
  decide +kernel
def t132336 : CertTree := (.advance 7 9 t169016)
theorem t132336_ok : checkTreeNode 11 72 11 [1,6,9,10,0,4,0,8,3,2] [] [] t132336 = true := by
  dsimp only [t132336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169016_ok]
  decide +kernel
def t132335 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t132335_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,0,8,3,2] [10] [] t132335 = true := by
  decide +kernel
def t132334 : CertTree := (.conflictDup 4 6 7 9)
theorem t132334_ok : checkTreeNode 11 72 11 [1,6,0,0,9,4,8,10,3,2] [] [] t132334 = true := by
  decide +kernel
def t132333 : CertTree := (.branch false t169013 [(2,t169014),(7,t169015)])
theorem t132333_ok : checkTreeNode 11 72 11 [1,6,0,10,9,4,8,0,3,2] [] [] t132333 = true := by
  dsimp only [t132333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169013_ok,t169014_ok,t169015_ok]
  decide +kernel
def t132332 : CertTree := (.branch false t169010 [(3,t169011),(7,t169012)])
theorem t132332_ok : checkTreeNode 11 72 11 [1,6,10,0,9,4,8,0,3,2] [] [] t132332 = true := by
  dsimp only [t132332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169010_ok,t169011_ok,t169012_ok]
  decide +kernel
def t132331 : CertTree := (.dual 2 [(1,p 0x25081218c6),(1,p 0x1218c6)] [])
theorem t132331_ok : checkTreeNode 11 72 11 [1,6,0,0,9,4,8,0,3,2] [10] [] t132331 = true := by
  decide +kernel
def t132330 : CertTree := (.branch false t169007 [(2,t169008),(4,t169009)])
theorem t132330_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,8,10,3,2] [] [] t132330 = true := by
  dsimp only [t132330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169007_ok,t169008_ok,t169009_ok]
  decide +kernel
def t132329 : CertTree := (.branch false t169004 [(2,t169005),(7,t169006)])
theorem t132329_ok : checkTreeNode 11 72 11 [1,6,0,9,10,4,8,0,3,2] [] [] t132329 = true := by
  dsimp only [t132329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169004_ok,t169005_ok,t169006_ok]
  decide +kernel
def t132328 : CertTree := (.branch false t169001 [(4,t169002),(7,t169003)])
theorem t132328_ok : checkTreeNode 11 72 11 [1,6,10,9,0,4,8,0,3,2] [] [] t132328 = true := by
  dsimp only [t132328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169001_ok,t169002_ok,t169003_ok]
  decide +kernel
def t132327 : CertTree := (.branch false t168997 [(2,t168998),(4,t168999),(7,t169000)])
theorem t132327_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,8,0,3,2] [10] [] t132327 = true := by
  dsimp only [t132327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168997_ok,t168998_ok,t168999_ok,t169000_ok]
  decide +kernel
def t132326 : CertTree := (.conflictDup 1 3 7 10)
theorem t132326_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,8,10,3,2] [] [] t132326 = true := by
  decide +kernel
def t132325 : CertTree := (.branch false t168994 [(3,t168995),(7,t168996)])
theorem t132325_ok : checkTreeNode 11 72 11 [1,6,9,0,10,4,8,0,3,2] [] [] t132325 = true := by
  dsimp only [t132325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168994_ok,t168995_ok,t168996_ok]
  decide +kernel
def t132324 : CertTree := (.branch false t168991 [(4,t168992),(7,t168993)])
theorem t132324_ok : checkTreeNode 11 72 11 [1,6,9,10,0,4,8,0,3,2] [] [] t132324 = true := by
  dsimp only [t132324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168991_ok,t168992_ok,t168993_ok]
  decide +kernel
def t132323 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t132323_ok : checkTreeNode 11 72 11 [1,6,9,0,0,4,8,0,3,2] [10] [] t132323 = true := by
  decide +kernel
def t132322 : CertTree := (.conflictDup 5 7 7 9)
theorem t132322_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,9,10,3,2] [] [] t132322 = true := by
  decide +kernel
def t132321 : CertTree := (.branch false t168988 [(2,t168989),(7,t168990)])
theorem t132321_ok : checkTreeNode 11 72 11 [1,6,0,10,8,4,9,0,3,2] [] [] t132321 = true := by
  dsimp only [t132321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168988_ok,t168989_ok,t168990_ok]
  decide +kernel
def t132320 : CertTree := (.branch false t168985 [(3,t168986),(7,t168987)])
theorem t132320_ok : checkTreeNode 11 72 11 [1,6,10,0,8,4,9,0,3,2] [] [] t132320 = true := by
  dsimp only [t132320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168985_ok,t168986_ok,t168987_ok]
  decide +kernel
def t132319 : CertTree := (.dual 2 [(1,p 0x25081218c6),(1,p 0x1218c6)] [])
theorem t132319_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,9,0,3,2] [10] [] t132319 = true := by
  decide +kernel
def t132318 : CertTree := (.branch false t168982 [(2,t168983),(6,t168984)])
theorem t132318_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,10,3,2] [] [] t132318 = true := by
  dsimp only [t132318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168982_ok,t168983_ok,t168984_ok]
  decide +kernel
def t132317 : CertTree := (.branch false t168979 [(2,t168980),(7,t168981)])
theorem t132317_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,10,0,3,2] [] [] t132317 = true := by
  dsimp only [t132317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168979_ok,t168980_ok,t168981_ok]
  decide +kernel
def t132316 : CertTree := (.conflictDup 0 3 3 5)
theorem t132316_ok : checkTreeNode 11 72 11 [1,6,10,9,8,4,0,0,3,2] [] [] t132316 = true := by
  decide +kernel
def t132315 : CertTree := (.branch false t168975 [(2,t168976),(6,t168977),(7,t168978)])
theorem t132315_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,0,3,2] [10] [] t132315 = true := by
  dsimp only [t132315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168975_ok,t168976_ok,t168977_ok,t168978_ok]
  decide +kernel
def t132314 : CertTree := (.conflictDup 1 3 7 10)
theorem t132314_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,10,3,2] [] [] t132314 = true := by
  decide +kernel
def t132313 : CertTree := (.branch false t168972 [(3,t168973),(7,t168974)])
theorem t132313_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,10,0,3,2] [] [] t132313 = true := by
  dsimp only [t132313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168972_ok,t168973_ok,t168974_ok]
  decide +kernel
def t132312 : CertTree := (.branch false t168969 [(6,t168970),(7,t168971)])
theorem t132312_ok : checkTreeNode 11 72 11 [1,6,9,10,8,4,0,0,3,2] [] [] t132312 = true := by
  dsimp only [t132312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168969_ok,t168970_ok,t168971_ok]
  decide +kernel
def t132311 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t132311_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,0,3,2] [10] [] t132311 = true := by
  decide +kernel
def t132310 : CertTree := (.conflictDup 5 7 7 10)
theorem t132310_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,10,9,3,2] [] [] t132310 = true := by
  decide +kernel
def t132309 : CertTree := (.conflictDup 4 6 7 10)
theorem t132309_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,0,9,3,2] [] [] t132309 = true := by
  decide +kernel
def t132308 : CertTree := (.branch false t168966 [(4,t168967),(6,t168968)])
theorem t132308_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,0,9,3,2] [] [] t132308 = true := by
  dsimp only [t132308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168966_ok,t168967_ok,t168968_ok]
  decide +kernel
def t132307 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t132307_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,9,3,2] [10] [] t132307 = true := by
  decide +kernel
def t132306 : CertTree := (.conflictDup 5 7 7 9)
theorem t132306_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,9,10,3,2] [] [] t132306 = true := by
  decide +kernel
def t132305 : CertTree := (.branch false t168963 [(2,t168964),(7,t168965)])
theorem t132305_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,9,0,3,2] [] [] t132305 = true := by
  dsimp only [t132305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168963_ok,t168964_ok,t168965_ok]
  decide +kernel
def t132304 : CertTree := (.branch false t168960 [(4,t168961),(7,t168962)])
theorem t132304_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,9,0,3,2] [] [] t132304 = true := by
  dsimp only [t132304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168960_ok,t168961_ok,t168962_ok]
  decide +kernel
def t132303 : CertTree := (.branch false t168956 [(2,t168957),(4,t168958),(7,t168959)])
theorem t132303_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,9,0,3,2] [10] [] t132303 = true := by
  dsimp only [t132303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168956_ok,t168957_ok,t168958_ok,t168959_ok]
  decide +kernel
def t132302 : CertTree := (.conflictDup 4 6 7 9)
theorem t132302_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,10,3,2] [] [] t132302 = true := by
  decide +kernel
def t132301 : CertTree := (.branch false t168953 [(2,t168954),(7,t168955)])
theorem t132301_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,10,0,3,2] [] [] t132301 = true := by
  dsimp only [t132301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168953_ok,t168954_ok,t168955_ok]
  decide +kernel
def t132300 : CertTree := (.conflictDup 0 3 3 5)
theorem t132300_ok : checkTreeNode 11 72 11 [1,6,10,8,9,4,0,0,3,2] [] [] t132300 = true := by
  decide +kernel
def t132299 : CertTree := (.branch false t168949 [(2,t168950),(6,t168951),(7,t168952)])
theorem t132299_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,0,3,2] [10] [] t132299 = true := by
  dsimp only [t132299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168949_ok,t168950_ok,t168951_ok,t168952_ok]
  decide +kernel
def t132298 : CertTree := (.conflictDup 1 3 7 10)
theorem t132298_ok : checkTreeNode 11 72 11 [1,6,9,8,0,4,0,10,3,2] [] [] t132298 = true := by
  decide +kernel
def t132297 : CertTree := (.branch false t168946 [(4,t168947),(7,t168948)])
theorem t132297_ok : checkTreeNode 11 72 11 [1,6,9,8,0,4,10,0,3,2] [] [] t132297 = true := by
  dsimp only [t132297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168946_ok,t168947_ok,t168948_ok]
  decide +kernel
def t132296 : CertTree := (.branch false t168943 [(6,t168944),(7,t168945)])
theorem t132296_ok : checkTreeNode 11 72 11 [1,6,9,8,10,4,0,0,3,2] [] [] t132296 = true := by
  dsimp only [t132296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168943_ok,t168944_ok,t168945_ok]
  decide +kernel
def t132295 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132295_ok : checkTreeNode 11 72 11 [1,6,9,8,0,4,0,0,3,2] [10] [] t132295 = true := by
  decide +kernel
def t132294 : CertTree := (.branch false t168939 [(2,t168940),(4,t168941),(6,t168942)])
theorem t132294_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,10,3,2] [9] [] t132294 = true := by
  dsimp only [t132294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168939_ok,t168940_ok,t168941_ok,t168942_ok]
  decide +kernel
def t132293 : CertTree := (.branch false t168935 [(2,t168936),(4,t168937),(7,t168938)])
theorem t132293_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,10,0,3,2] [9] [] t132293 = true := by
  dsimp only [t132293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168935_ok,t168936_ok,t168937_ok,t168938_ok]
  decide +kernel
def t132292 : CertTree := (.branch false t168931 [(2,t168932),(6,t168933),(7,t168934)])
theorem t132292_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,0,0,3,2] [9] [] t132292 = true := by
  dsimp only [t132292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168931_ok,t168932_ok,t168933_ok,t168934_ok]
  decide +kernel
def t132291 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132291_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,0,0,3,2] [9] [] t132291 = true := by
  decide +kernel
def t132290 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132290_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,0,3,2] [10,9] [] t132290 = true := by
  decide +kernel
def t132289 : CertTree := (.conflictDup 0 3 7 10)
theorem t132289_ok : checkTreeNode 11 72 11 [1,6,8,0,0,4,9,10,3,2] [] [] t132289 = true := by
  decide +kernel
def t132288 : CertTree := (.conflictDup 1 3 4 6)
theorem t132288_ok : checkTreeNode 11 72 11 [1,6,8,0,10,4,9,0,3,2] [] [] t132288 = true := by
  decide +kernel
def t132287 : CertTree := (.branch false t168928 [(4,t168929),(7,t168930)])
theorem t132287_ok : checkTreeNode 11 72 11 [1,6,8,10,0,4,9,0,3,2] [] [] t132287 = true := by
  dsimp only [t132287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168928_ok,t168929_ok,t168930_ok]
  decide +kernel
def t132286 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t132286_ok : checkTreeNode 11 72 11 [1,6,8,0,0,4,9,0,3,2] [10] [] t132286 = true := by
  decide +kernel
def t132285 : CertTree := (.conflictDup 0 3 7 10)
theorem t132285_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,0,10,3,2] [] [] t132285 = true := by
  decide +kernel
def t132284 : CertTree := (.conflictDup 1 3 5 7)
theorem t132284_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,10,0,3,2] [] [] t132284 = true := by
  decide +kernel
def t132283 : CertTree := (.branch false t168925 [(6,t168926),(7,t168927)])
theorem t132283_ok : checkTreeNode 11 72 11 [1,6,8,10,9,4,0,0,3,2] [] [] t132283 = true := by
  dsimp only [t132283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168925_ok,t168926_ok,t168927_ok]
  decide +kernel
def t132282 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t132282_ok : checkTreeNode 11 72 11 [1,6,8,0,9,4,0,0,3,2] [10] [] t132282 = true := by
  decide +kernel
def t132281 : CertTree := (.conflictDup 0 3 7 10)
theorem t132281_ok : checkTreeNode 11 72 11 [1,6,8,9,0,4,0,10,3,2] [] [] t132281 = true := by
  decide +kernel
def t132280 : CertTree := (.conflictDup 1 3 5 7)
theorem t132280_ok : checkTreeNode 11 72 11 [1,6,8,9,0,4,10,0,3,2] [] [] t132280 = true := by
  decide +kernel
def t132279 : CertTree := (.conflictDup 1 3 4 6)
theorem t132279_ok : checkTreeNode 11 72 11 [1,6,8,9,10,4,0,0,3,2] [] [] t132279 = true := by
  decide +kernel
def t132278 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132278_ok : checkTreeNode 11 72 11 [1,6,8,9,0,4,0,0,3,2] [10] [] t132278 = true := by
  decide +kernel
def t132277 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t132277_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,0,10,3,2] [8] [] t132277 = true := by
  decide +kernel
def t132276 : CertTree := (.branch false t168921 [(2,t168922),(4,t168923),(7,t168924)])
theorem t132276_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,10,0,3,2] [8] [] t132276 = true := by
  dsimp only [t132276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168921_ok,t168922_ok,t168923_ok,t168924_ok]
  decide +kernel
def t132275 : CertTree := (.branch false t168917 [(2,t168918),(6,t168919),(7,t168920)])
theorem t132275_ok : checkTreeNode 11 72 11 [1,6,0,9,10,4,0,0,3,2] [8] [] t132275 = true := by
  dsimp only [t132275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168917_ok,t168918_ok,t168919_ok,t168920_ok]
  decide +kernel
def t132274 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t132274_ok : checkTreeNode 11 72 11 [1,6,10,9,0,4,0,0,3,2] [8] [] t132274 = true := by
  decide +kernel
def t132273 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132273_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,0,0,3,2] [10,8] [] t132273 = true := by
  decide +kernel
def t92616 : CertTree := (.conflictDup 5 7 7 10)
theorem t92616_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,9,8,3,2] [] [] t92616 = true := by
  decide +kernel
def t92615 : CertTree := (.conflictDup 4 6 7 10)
theorem t92615_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,0,8,3,2] [] [] t92615 = true := by
  decide +kernel
def t92614 : CertTree := (.branch false t132339 [(2,t132340),(4,t132341),(6,t132342)])
theorem t92614_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,0,8,3,2] [] [] t92614 = true := by
  dsimp only [t92614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132339_ok,t132340_ok,t132341_ok,t132342_ok]
  decide +kernel
def t92613 : CertTree := (.branch false t132335 [(3,t132336),(4,t132337),(6,t132338)])
theorem t92613_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,0,8,3,2] [] [] t92613 = true := by
  dsimp only [t92613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132335_ok,t132336_ok,t132337_ok,t132338_ok]
  decide +kernel
def t92612 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t92612_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,0,8,3,2] [9] [] t92612 = true := by
  decide +kernel
def t92611 : CertTree := (.conflictDup 5 7 7 9)
theorem t92611_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,8,9,3,2] [] [] t92611 = true := by
  decide +kernel
def t92610 : CertTree := (.branch false t132331 [(2,t132332),(3,t132333),(7,t132334)])
theorem t92610_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,8,0,3,2] [] [] t92610 = true := by
  dsimp only [t92610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132331_ok,t132332_ok,t132333_ok,t132334_ok]
  decide +kernel
def t92609 : CertTree := (.branch false t132327 [(2,t132328),(4,t132329),(7,t132330)])
theorem t92609_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,8,0,3,2] [] [] t92609 = true := by
  dsimp only [t92609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132327_ok,t132328_ok,t132329_ok,t132330_ok]
  decide +kernel
def t92608 : CertTree := (.branch false t132323 [(3,t132324),(4,t132325),(7,t132326)])
theorem t92608_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,8,0,3,2] [] [] t92608 = true := by
  dsimp only [t92608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132323_ok,t132324_ok,t132325_ok,t132326_ok]
  decide +kernel
def t92607 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t92607_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,8,0,3,2] [9] [] t92607 = true := by
  decide +kernel
def t92606 : CertTree := (.conflictDup 4 6 7 9)
theorem t92606_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,9,3,2] [] [] t92606 = true := by
  decide +kernel
def t92605 : CertTree := (.branch false t132319 [(2,t132320),(3,t132321),(7,t132322)])
theorem t92605_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,9,0,3,2] [] [] t92605 = true := by
  dsimp only [t92605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132319_ok,t132320_ok,t132321_ok,t132322_ok]
  decide +kernel
def t92604 : CertTree := (.branch false t132315 [(2,t132316),(6,t132317),(7,t132318)])
theorem t92604_ok : checkTreeNode 11 72 10 [1,6,0,9,8,4,0,0,3,2] [] [] t92604 = true := by
  dsimp only [t92604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132315_ok,t132316_ok,t132317_ok,t132318_ok]
  decide +kernel
def t92603 : CertTree := (.branch false t132311 [(3,t132312),(6,t132313),(7,t132314)])
theorem t92603_ok : checkTreeNode 11 72 10 [1,6,9,0,8,4,0,0,3,2] [] [] t92603 = true := by
  dsimp only [t92603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132311_ok,t132312_ok,t132313_ok,t132314_ok]
  decide +kernel
def t92602 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t92602_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,0,3,2] [9] [] t92602 = true := by
  decide +kernel
def t92601 : CertTree := (.branch false t132307 [(2,t132308),(4,t132309),(6,t132310)])
theorem t92601_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,9,3,2] [] [] t92601 = true := by
  dsimp only [t92601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132307_ok,t132308_ok,t132309_ok,t132310_ok]
  decide +kernel
def t92600 : CertTree := (.branch false t132303 [(2,t132304),(4,t132305),(7,t132306)])
theorem t92600_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,9,0,3,2] [] [] t92600 = true := by
  dsimp only [t92600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132303_ok,t132304_ok,t132305_ok,t132306_ok]
  decide +kernel
def t92599 : CertTree := (.branch false t132299 [(2,t132300),(6,t132301),(7,t132302)])
theorem t92599_ok : checkTreeNode 11 72 10 [1,6,0,8,9,4,0,0,3,2] [] [] t92599 = true := by
  dsimp only [t92599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132299_ok,t132300_ok,t132301_ok,t132302_ok]
  decide +kernel
def t92598 : CertTree := (.branch false t132295 [(4,t132296),(6,t132297),(7,t132298)])
theorem t92598_ok : checkTreeNode 11 72 10 [1,6,9,8,0,4,0,0,3,2] [] [] t92598 = true := by
  dsimp only [t92598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132295_ok,t132296_ok,t132297_ok,t132298_ok]
  decide +kernel
def t92597 : CertTree := (.branch false t132290 [(2,t132291),(4,t132292),(6,t132293),(7,t132294)])
theorem t92597_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,0,3,2] [9] [] t92597 = true := by
  dsimp only [t92597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132290_ok,t132291_ok,t132292_ok,t132293_ok,t132294_ok]
  decide +kernel
def t92596 : CertTree := (.conflictDup 1 3 7 10)
theorem t92596_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,0,9,3,2] [] [] t92596 = true := by
  decide +kernel
def t92595 : CertTree := (.branch false t132286 [(3,t132287),(4,t132288),(7,t132289)])
theorem t92595_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,9,0,3,2] [] [] t92595 = true := by
  dsimp only [t92595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132286_ok,t132287_ok,t132288_ok,t132289_ok]
  decide +kernel
def t92594 : CertTree := (.branch false t132282 [(3,t132283),(6,t132284),(7,t132285)])
theorem t92594_ok : checkTreeNode 11 72 10 [1,6,8,0,9,4,0,0,3,2] [] [] t92594 = true := by
  dsimp only [t92594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132282_ok,t132283_ok,t132284_ok,t132285_ok]
  decide +kernel
def t92593 : CertTree := (.branch false t132278 [(4,t132279),(6,t132280),(7,t132281)])
theorem t92593_ok : checkTreeNode 11 72 10 [1,6,8,9,0,4,0,0,3,2] [] [] t92593 = true := by
  dsimp only [t92593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132278_ok,t132279_ok,t132280_ok,t132281_ok]
  decide +kernel
def t92592 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(3334,p 0x1ce7162108)] [])
theorem t92592_ok : checkTreeNode 11 72 10 [1,6,8,0,0,4,0,0,3,2] [9] [] t92592 = true := by
  decide +kernel
def t92591 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t92591_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,0,9,3,2] [8] [] t92591 = true := by
  decide +kernel
def t92590 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t92590_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,9,0,3,2] [8] [] t92590 = true := by
  decide +kernel
def t92589 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t92589_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,0,0,3,2] [8] [] t92589 = true := by
  decide +kernel
def t92588 : CertTree := (.branch false t132273 [(2,t132274),(4,t132275),(6,t132276),(7,t132277)])
theorem t92588_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,0,0,3,2] [8] [] t92588 = true := by
  dsimp only [t92588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132273_ok,t132274_ok,t132275_ok,t132276_ok,t132277_ok]
  decide +kernel
def t92587 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(3334,p 0x1ce7162108)] [])
theorem t92587_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,0,0,3,2] [8] [] t92587 = true := by
  decide +kernel
def t92586 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t92586_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,0,0,3,2] [9,8] [] t92586 = true := by
  decide +kernel
def t56014 : CertTree := (.branch false t92612 [(2,t92613),(3,t92614),(4,t92615),(6,t92616)])
theorem t56014_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,8,3,2] [] [] t56014 = true := by
  dsimp only [t56014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92612_ok,t92613_ok,t92614_ok,t92615_ok,t92616_ok]
  decide +kernel
def t56013 : CertTree := (.branch false t92607 [(2,t92608),(3,t92609),(4,t92610),(7,t92611)])
theorem t56013_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,8,0,3,2] [] [] t56013 = true := by
  dsimp only [t56013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92607_ok,t92608_ok,t92609_ok,t92610_ok,t92611_ok]
  decide +kernel
def t56012 : CertTree := (.branch false t92602 [(2,t92603),(3,t92604),(6,t92605),(7,t92606)])
theorem t56012_ok : checkTreeNode 11 72 9 [1,6,0,0,8,4,0,0,3,2] [] [] t56012 = true := by
  dsimp only [t56012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92602_ok,t92603_ok,t92604_ok,t92605_ok,t92606_ok]
  decide +kernel
def t56011 : CertTree := (.branch false t92597 [(2,t92598),(4,t92599),(6,t92600),(7,t92601)])
theorem t56011_ok : checkTreeNode 11 72 9 [1,6,0,8,0,4,0,0,3,2] [] [] t56011 = true := by
  dsimp only [t56011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92597_ok,t92598_ok,t92599_ok,t92600_ok,t92601_ok]
  decide +kernel
def t56010 : CertTree := (.branch false t92592 [(3,t92593),(4,t92594),(6,t92595),(7,t92596)])
theorem t56010_ok : checkTreeNode 11 72 9 [1,6,8,0,0,4,0,0,3,2] [] [] t56010 = true := by
  dsimp only [t56010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92592_ok,t92593_ok,t92594_ok,t92595_ok,t92596_ok]
  decide +kernel
def t56009 : CertTree := (.branch false t92586 [(2,t92587),(3,t92588),(4,t92589),(6,t92590),(7,t92591)])
theorem t56009_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,0,3,2] [8] [] t56009 = true := by
  dsimp only [t56009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92586_ok,t92587_ok,t92588_ok,t92589_ok,t92590_ok,t92591_ok]
  decide +kernel
def t28908 : CertTree := (.branch false t56009 [(2,t56010),(3,t56011),(4,t56012),(6,t56013),(7,t56014)])
theorem t28908_ok : checkTreeNode 11 72 8 [1,6,0,0,0,4,0,0,3,2] [] [] t28908 = true := by
  dsimp only [t28908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56009_ok,t56010_ok,t56011_ok,t56012_ok,t56013_ok,t56014_ok]
  decide +kernel
def t12068 : CertTree := (.advance 0 2 t28908)
theorem t12068_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,0,0,3,2] [] [] t12068 = true := by
  dsimp only [t12068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28908_ok]
  decide +kernel
end Pure11L72
