import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230586 : CertTree := (.conflictDup 2 5 7 9)
theorem t230586_ok : checkTreeNode 11 72 20 [1,7,9,11,3,10,5,19,4,2] [12] [] t230586 = true := by
  decide +kernel
def t230585 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230585_ok : checkTreeNode 11 72 20 [1,7,9,11,3,10,5,0,4,2] [19,12] [] t230585 = true := by
  decide +kernel
def t230452 : CertTree := (.branch false t230585 [(7,t230586)])
theorem t230452_ok : checkTreeNode 11 72 19 [1,7,9,11,3,10,5,0,4,2] [12] [] t230452 = true := by
  dsimp only [t230452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230585_ok,t230586_ok]
  decide +kernel
def t230087 : CertTree := (.conflictDup 3 6 7 10)
theorem t230087_ok : checkTreeNode 11 72 18 [1,8,11,13,3,7,5,17,4,2] [14] [] t230087 = true := by
  decide +kernel
def t230086 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230086_ok : checkTreeNode 11 72 18 [1,8,11,13,3,7,5,0,4,2] [17,14] [] t230086 = true := by
  decide +kernel
def t230085 : CertTree := (.advance 4 7 t230452)
theorem t230085_ok : checkTreeNode 11 72 18 [1,7,9,11,3,10,5,0,4,2] [12] [] t230085 = true := by
  dsimp only [t230085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230452_ok]
  decide +kernel
def t229200 : CertTree := (.conflictDup 1 3 6 10)
theorem t229200_ok : checkTreeNode 11 72 17 [1,8,16,11,3,7,5,13,4,2] [] [] t229200 = true := by
  decide +kernel
def t229199 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229199_ok : checkTreeNode 11 72 17 [1,8,0,11,3,7,5,13,4,2] [16] [] t229199 = true := by
  decide +kernel
def t229198 : CertTree := (.branch false t230086 [(7,t230087)])
theorem t229198_ok : checkTreeNode 11 72 17 [1,8,11,13,3,7,5,0,4,2] [14] [] t229198 = true := by
  dsimp only [t229198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230086_ok,t230087_ok]
  decide +kernel
def t229197 : CertTree := (.conflictDup 0 3 7 9)
theorem t229197_ok : checkTreeNode 11 72 17 [1,8,11,14,3,7,5,16,4,2] [13] [] t229197 = true := by
  decide +kernel
def t229196 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229196_ok : checkTreeNode 11 72 17 [1,8,11,14,3,7,5,0,4,2] [16,13] [] t229196 = true := by
  decide +kernel
def t229195 : CertTree := (.conflictDup 3 6 7 10)
theorem t229195_ok : checkTreeNode 11 72 17 [1,7,11,10,3,9,5,16,4,2] [15] [] t229195 = true := by
  decide +kernel
def t229194 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229194_ok : checkTreeNode 11 72 17 [1,7,11,10,3,9,5,0,4,2] [16,15] [] t229194 = true := by
  decide +kernel
def t229193 : CertTree := (.advance 0 3 t230085)
theorem t229193_ok : checkTreeNode 11 72 17 [1,7,9,11,3,10,5,0,4,2] [12] [] t229193 = true := by
  dsimp only [t229193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230085_ok]
  decide +kernel
def t229192 : CertTree := (.conflictDup 0 3 7 9)
theorem t229192_ok : checkTreeNode 11 72 17 [1,7,12,11,3,10,5,16,4,2] [9] [] t229192 = true := by
  decide +kernel
def t229191 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229191_ok : checkTreeNode 11 72 17 [1,7,12,11,3,10,5,0,4,2] [16,9] [] t229191 = true := by
  decide +kernel
def t227092 : CertTree := (.conflictDup 3 6 6 9)
theorem t227092_ok : checkTreeNode 11 72 16 [1,12,8,14,3,7,15,5,4,2] [] [] t227092 = true := by
  decide +kernel
def t227091 : CertTree := (.dual 1 [] [])
theorem t227091_ok : checkTreeNode 11 72 16 [1,12,8,14,3,7,0,5,4,2] [15] [] t227091 = true := by
  decide +kernel
def t227090 : CertTree := (.branch false t229199 [(2,t229200)])
theorem t227090_ok : checkTreeNode 11 72 16 [1,8,0,11,3,7,5,13,4,2] [] [] t227090 = true := by
  dsimp only [t227090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229199_ok,t229200_ok]
  decide +kernel
def t227089 : CertTree := (.advance 3 5 t229198)
theorem t227089_ok : checkTreeNode 11 72 16 [1,8,11,13,3,7,5,0,4,2] [14] [] t227089 = true := by
  dsimp only [t227089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229198_ok]
  decide +kernel
def t227088 : CertTree := (.branch false t229196 [(7,t229197)])
theorem t227088_ok : checkTreeNode 11 72 16 [1,8,11,14,3,7,5,0,4,2] [13] [] t227088 = true := by
  dsimp only [t227088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229196_ok,t229197_ok]
  decide +kernel
def t227087 : CertTree := (.conflictDup 2 4 7 10)
theorem t227087_ok : checkTreeNode 11 72 16 [1,7,11,10,3,9,5,15,4,2] [] [] t227087 = true := by
  decide +kernel
def t227086 : CertTree := (.branch false t229194 [(7,t229195)])
theorem t227086_ok : checkTreeNode 11 72 16 [1,7,11,10,3,9,5,0,4,2] [15] [] t227086 = true := by
  dsimp only [t227086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229194_ok,t229195_ok]
  decide +kernel
def t227085 : CertTree := (.conflictDup 0 3 7 9)
theorem t227085_ok : checkTreeNode 11 72 16 [1,7,11,13,3,9,5,15,4,2] [10] [] t227085 = true := by
  decide +kernel
def t227084 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227084_ok : checkTreeNode 11 72 16 [1,7,11,13,3,9,5,0,4,2] [15,10] [] t227084 = true := by
  decide +kernel
def t227083 : CertTree := (.conflictDup 0 3 7 10)
theorem t227083_ok : checkTreeNode 11 72 16 [1,7,13,9,3,11,5,15,4,2] [10] [] t227083 = true := by
  decide +kernel
def t227082 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227082_ok : checkTreeNode 11 72 16 [1,7,13,9,3,11,5,0,4,2] [15,10] [] t227082 = true := by
  decide +kernel
def t227081 : CertTree := (.advance 1 3 t229193)
theorem t227081_ok : checkTreeNode 11 72 16 [1,7,9,11,3,10,5,0,4,2] [12] [] t227081 = true := by
  dsimp only [t227081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229193_ok]
  decide +kernel
def t227080 : CertTree := (.branch false t229191 [(7,t229192)])
theorem t227080_ok : checkTreeNode 11 72 16 [1,7,12,11,3,10,5,0,4,2] [9] [] t227080 = true := by
  dsimp only [t227080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229191_ok,t229192_ok]
  decide +kernel
def t223132 : CertTree := (.conflictDup 0 3 5 7)
theorem t223132_ok : checkTreeNode 11 72 15 [1,12,8,0,3,7,14,5,4,2] [] [] t223132 = true := by
  decide +kernel
def t223131 : CertTree := (.branch false t227091 [(6,t227092)])
theorem t223131_ok : checkTreeNode 11 72 15 [1,12,8,14,3,7,0,5,4,2] [] [] t223131 = true := by
  dsimp only [t223131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227091_ok,t227092_ok]
  decide +kernel
def t223130 : CertTree := (.dual 1 [] [])
theorem t223130_ok : checkTreeNode 11 72 15 [1,12,8,0,3,7,0,5,4,2] [14] [] t223130 = true := by
  decide +kernel
def t223129 : CertTree := (.conflictDup 2 4 6 9)
theorem t223129_ok : checkTreeNode 11 72 15 [1,7,10,13,3,12,14,5,4,2] [] [] t223129 = true := by
  decide +kernel
def t223128 : CertTree := (.dual 1 [] [])
theorem t223128_ok : checkTreeNode 11 72 15 [1,7,10,13,3,12,0,5,4,2] [14] [] t223128 = true := by
  decide +kernel
def t223127 : CertTree := (.conflictDup 2 5 6 10)
theorem t223127_ok : checkTreeNode 11 72 15 [1,7,10,12,3,13,14,5,4,2] [] [] t223127 = true := by
  decide +kernel
def t223126 : CertTree := (.dual 1 [] [])
theorem t223126_ok : checkTreeNode 11 72 15 [1,7,10,12,3,13,0,5,4,2] [14] [] t223126 = true := by
  decide +kernel
def t223125 : CertTree := (.advance 4 7 t227090)
theorem t223125_ok : checkTreeNode 11 72 15 [1,8,0,11,3,7,5,13,4,2] [] [] t223125 = true := by
  dsimp only [t223125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227090_ok]
  decide +kernel
def t223124 : CertTree := (.conflictDup 0 3 7 10)
theorem t223124_ok : checkTreeNode 11 72 15 [1,8,11,13,3,7,5,14,4,2] [] [] t223124 = true := by
  decide +kernel
def t223123 : CertTree := (.advance 4 7 t227089)
theorem t223123_ok : checkTreeNode 11 72 15 [1,8,11,13,3,7,5,0,4,2] [14] [] t223123 = true := by
  dsimp only [t223123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227089_ok]
  decide +kernel
def t223122 : CertTree := (.conflictDup 0 3 7 10)
theorem t223122_ok : checkTreeNode 11 72 15 [1,8,11,0,3,7,5,14,4,2] [13] [] t223122 = true := by
  decide +kernel
def t223121 : CertTree := (.advance 4 7 t227088)
theorem t223121_ok : checkTreeNode 11 72 15 [1,8,11,14,3,7,5,0,4,2] [13] [] t223121 = true := by
  dsimp only [t223121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227088_ok]
  decide +kernel
def t223120 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t223120_ok : checkTreeNode 11 72 15 [1,8,11,0,3,7,5,0,4,2] [14,13] [] t223120 = true := by
  decide +kernel
def t223119 : CertTree := (.branch false t227086 [(7,t227087)])
theorem t223119_ok : checkTreeNode 11 72 15 [1,7,11,10,3,9,5,0,4,2] [] [] t223119 = true := by
  dsimp only [t223119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227086_ok,t227087_ok]
  decide +kernel
def t223118 : CertTree := (.branch false t227084 [(7,t227085)])
theorem t223118_ok : checkTreeNode 11 72 15 [1,7,11,13,3,9,5,0,4,2] [10] [] t223118 = true := by
  dsimp only [t223118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227084_ok,t227085_ok]
  decide +kernel
def t223117 : CertTree := (.conflictDup 4 7 7 9)
theorem t223117_ok : checkTreeNode 11 72 15 [1,7,0,9,3,10,5,14,4,2] [11] [] t223117 = true := by
  decide +kernel
def t223116 : CertTree := (.conflictDup 0 3 3 6)
theorem t223116_ok : checkTreeNode 11 72 15 [1,7,14,9,3,10,5,0,4,2] [11] [] t223116 = true := by
  decide +kernel
def t223115 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223115_ok : checkTreeNode 11 72 15 [1,7,0,9,3,10,5,0,4,2] [14,11] [] t223115 = true := by
  decide +kernel
def t223114 : CertTree := (.branch false t227082 [(7,t227083)])
theorem t223114_ok : checkTreeNode 11 72 15 [1,7,13,9,3,11,5,0,4,2] [10] [] t223114 = true := by
  dsimp only [t223114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227082_ok,t227083_ok]
  decide +kernel
def t223113 : CertTree := (.advance 5 7 t227081)
theorem t223113_ok : checkTreeNode 11 72 15 [1,7,9,11,3,10,5,0,4,2] [12] [] t223113 = true := by
  dsimp only [t223113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227081_ok]
  decide +kernel
def t223112 : CertTree := (.advance 5 7 t227080)
theorem t223112_ok : checkTreeNode 11 72 15 [1,7,12,11,3,10,5,0,4,2] [9] [] t223112 = true := by
  dsimp only [t223112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227080_ok]
  decide +kernel
def t223111 : CertTree := (.conflictDup 4 7 7 10)
theorem t223111_ok : checkTreeNode 11 72 15 [1,7,11,10,3,12,5,14,4,2] [9] [] t223111 = true := by
  decide +kernel
def t223110 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223110_ok : checkTreeNode 11 72 15 [1,7,11,10,3,12,5,0,4,2] [14,9] [] t223110 = true := by
  decide +kernel
def t213785 : CertTree := (.conflictDup 3 6 6 10)
theorem t213785_ok : checkTreeNode 11 72 14 [1,0,8,13,3,7,12,5,4,2] [] [] t213785 = true := by
  decide +kernel
def t213784 : CertTree := (.conflictDup 1 3 6 9)
theorem t213784_ok : checkTreeNode 11 72 14 [1,13,8,0,3,7,12,5,4,2] [] [] t213784 = true := by
  decide +kernel
def t213783 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t213783_ok : checkTreeNode 11 72 14 [1,0,8,0,3,7,12,5,4,2] [13] [] t213783 = true := by
  decide +kernel
def t213782 : CertTree := (.conflictDup 3 6 6 9)
theorem t213782_ok : checkTreeNode 11 72 14 [1,0,8,12,3,7,13,5,4,2] [] [] t213782 = true := by
  decide +kernel
def t213781 : CertTree := (.conflictDup 0 3 3 6)
theorem t213781_ok : checkTreeNode 11 72 14 [1,13,8,12,3,7,0,5,4,2] [] [] t213781 = true := by
  decide +kernel
def t213780 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t213780_ok : checkTreeNode 11 72 14 [1,0,8,12,3,7,0,5,4,2] [13] [] t213780 = true := by
  decide +kernel
def t213779 : CertTree := (.branch false t223130 [(3,t223131),(6,t223132)])
theorem t213779_ok : checkTreeNode 11 72 14 [1,12,8,0,3,7,0,5,4,2] [] [] t213779 = true := by
  dsimp only [t213779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223130_ok,t223131_ok,t223132_ok]
  decide +kernel
def t213778 : CertTree := (.conflictDup 3 6 6 10)
theorem t213778_ok : checkTreeNode 11 72 14 [1,0,8,7,3,13,12,5,4,2] [] [] t213778 = true := by
  decide +kernel
def t213777 : CertTree := (.conflictDup 1 3 6 9)
theorem t213777_ok : checkTreeNode 11 72 14 [1,13,8,7,3,0,12,5,4,2] [] [] t213777 = true := by
  decide +kernel
def t213776 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213776_ok : checkTreeNode 11 72 14 [1,0,8,7,3,0,12,5,4,2] [13] [] t213776 = true := by
  decide +kernel
def t213775 : CertTree := (.conflictDup 0 3 6 8)
theorem t213775_ok : checkTreeNode 11 72 14 [1,7,10,0,3,12,13,5,4,2] [] [] t213775 = true := by
  decide +kernel
def t213774 : CertTree := (.branch false t223128 [(6,t223129)])
theorem t213774_ok : checkTreeNode 11 72 14 [1,7,10,13,3,12,0,5,4,2] [] [] t213774 = true := by
  dsimp only [t213774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223128_ok,t223129_ok]
  decide +kernel
def t213773 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t213773_ok : checkTreeNode 11 72 14 [1,7,10,0,3,12,0,5,4,2] [13] [] t213773 = true := by
  decide +kernel
def t213772 : CertTree := (.conflictDup 2 4 6 9)
theorem t213772_ok : checkTreeNode 11 72 14 [1,7,10,12,3,0,13,5,4,2] [] [] t213772 = true := by
  decide +kernel
def t213771 : CertTree := (.branch false t223126 [(6,t223127)])
theorem t213771_ok : checkTreeNode 11 72 14 [1,7,10,12,3,13,0,5,4,2] [] [] t213771 = true := by
  dsimp only [t213771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223126_ok,t223127_ok]
  decide +kernel
def t213770 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t213770_ok : checkTreeNode 11 72 14 [1,7,10,12,3,0,0,5,4,2] [13] [] t213770 = true := by
  decide +kernel
def t213769 : CertTree := (.conflictDup 2 4 7 9)
theorem t213769_ok : checkTreeNode 11 72 14 [1,0,9,8,3,7,5,13,4,2] [] [] t213769 = true := by
  decide +kernel
def t213768 : CertTree := (.conflictDup 0 3 3 7)
theorem t213768_ok : checkTreeNode 11 72 14 [1,13,9,8,3,7,5,0,4,2] [] [] t213768 = true := by
  decide +kernel
def t213767 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213767_ok : checkTreeNode 11 72 14 [1,0,9,8,3,7,5,0,4,2] [13] [] t213767 = true := by
  decide +kernel
def t213766 : CertTree := (.advance 3 5 t223125)
theorem t213766_ok : checkTreeNode 11 72 14 [1,8,0,11,3,7,5,13,4,2] [] [] t213766 = true := by
  dsimp only [t213766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223125_ok]
  decide +kernel
def t213765 : CertTree := (.conflictDup 1 3 3 6)
theorem t213765_ok : checkTreeNode 11 72 14 [1,8,13,11,3,7,5,0,4,2] [] [] t213765 = true := by
  decide +kernel
def t213764 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c318818c2),(3,p 0x18c6)] [])
theorem t213764_ok : checkTreeNode 11 72 14 [1,8,0,11,3,7,5,0,4,2] [13] [] t213764 = true := by
  decide +kernel
def t213763 : CertTree := (.conflictDup 1 3 7 10)
theorem t213763_ok : checkTreeNode 11 72 14 [1,8,11,0,3,7,5,13,4,2] [] [] t213763 = true := by
  decide +kernel
def t213762 : CertTree := (.branch false t223123 [(7,t223124)])
theorem t213762_ok : checkTreeNode 11 72 14 [1,8,11,13,3,7,5,0,4,2] [] [] t213762 = true := by
  dsimp only [t213762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223123_ok,t223124_ok]
  decide +kernel
def t213761 : CertTree := (.branch false t223120 [(3,t223121),(7,t223122)])
theorem t213761_ok : checkTreeNode 11 72 14 [1,8,11,0,3,7,5,0,4,2] [13] [] t213761 = true := by
  dsimp only [t213761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223120_ok,t223121_ok,t223122_ok]
  decide +kernel
def t213760 : CertTree := (.conflictDup 4 6 6 8)
theorem t213760_ok : checkTreeNode 11 72 14 [1,8,0,7,3,13,5,11,4,2] [12] [] t213760 = true := by
  decide +kernel
def t213759 : CertTree := (.conflictDup 0 3 6 10)
theorem t213759_ok : checkTreeNode 11 72 14 [1,8,13,7,3,0,5,11,4,2] [12] [] t213759 = true := by
  decide +kernel
def t213758 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213758_ok : checkTreeNode 11 72 14 [1,8,0,7,3,0,5,11,4,2] [13,12] [] t213758 = true := by
  decide +kernel
def t213757 : CertTree := (.conflictDup 4 7 7 10)
theorem t213757_ok : checkTreeNode 11 72 14 [1,8,0,7,3,11,5,13,4,2] [12] [] t213757 = true := by
  decide +kernel
def t213756 : CertTree := (.conflictDup 1 3 3 6)
theorem t213756_ok : checkTreeNode 11 72 14 [1,8,13,7,3,11,5,0,4,2] [12] [] t213756 = true := by
  decide +kernel
def t213755 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213755_ok : checkTreeNode 11 72 14 [1,8,0,7,3,11,5,0,4,2] [13,12] [] t213755 = true := by
  decide +kernel
def t213754 : CertTree := (.conflictDup 5 7 7 10)
theorem t213754_ok : checkTreeNode 11 72 14 [1,8,0,7,3,13,5,12,4,2] [11] [] t213754 = true := by
  decide +kernel
def t213753 : CertTree := (.conflictDup 2 5 6 10)
theorem t213753_ok : checkTreeNode 11 72 14 [1,8,13,7,3,0,5,12,4,2] [11] [] t213753 = true := by
  decide +kernel
def t213752 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213752_ok : checkTreeNode 11 72 14 [1,8,0,7,3,0,5,12,4,2] [13,11] [] t213752 = true := by
  decide +kernel
def t213751 : CertTree := (.conflictDup 5 7 7 9)
theorem t213751_ok : checkTreeNode 11 72 14 [1,8,0,7,3,12,5,13,4,2] [11] [] t213751 = true := by
  decide +kernel
def t213750 : CertTree := (.conflictDup 2 4 4 7)
theorem t213750_ok : checkTreeNode 11 72 14 [1,8,13,7,3,12,5,0,4,2] [11] [] t213750 = true := by
  decide +kernel
def t213749 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213749_ok : checkTreeNode 11 72 14 [1,8,0,7,3,12,5,0,4,2] [13,11] [] t213749 = true := by
  decide +kernel
def t213748 : CertTree := (.advance 5 7 t223119)
theorem t213748_ok : checkTreeNode 11 72 14 [1,7,11,10,3,9,5,0,4,2] [] [] t213748 = true := by
  dsimp only [t213748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223119_ok]
  decide +kernel
def t213747 : CertTree := (.conflictDup 0 3 7 10)
theorem t213747_ok : checkTreeNode 11 72 14 [1,7,11,0,3,9,5,13,4,2] [10] [] t213747 = true := by
  decide +kernel
def t213746 : CertTree := (.advance 5 7 t223118)
theorem t213746_ok : checkTreeNode 11 72 14 [1,7,11,13,3,9,5,0,4,2] [10] [] t213746 = true := by
  dsimp only [t213746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223118_ok]
  decide +kernel
def t213745 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t213745_ok : checkTreeNode 11 72 14 [1,7,11,0,3,9,5,0,4,2] [13,10] [] t213745 = true := by
  decide +kernel
def t213744 : CertTree := (.branch false t223115 [(2,t223116),(7,t223117)])
theorem t213744_ok : checkTreeNode 11 72 14 [1,7,0,9,3,10,5,0,4,2] [11] [] t213744 = true := by
  dsimp only [t213744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223115_ok,t223116_ok,t223117_ok]
  decide +kernel
def t213743 : CertTree := (.conflictDup 4 7 7 10)
theorem t213743_ok : checkTreeNode 11 72 14 [1,7,0,9,3,11,5,13,4,2] [10] [] t213743 = true := by
  decide +kernel
def t213742 : CertTree := (.advance 4 6 t223114)
theorem t213742_ok : checkTreeNode 11 72 14 [1,7,13,9,3,11,5,0,4,2] [10] [] t213742 = true := by
  dsimp only [t213742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223114_ok]
  decide +kernel
def t213741 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213741_ok : checkTreeNode 11 72 14 [1,7,0,9,3,11,5,0,4,2] [13,10] [] t213741 = true := by
  decide +kernel
def t213740 : CertTree := (.conflictDup 0 3 7 10)
theorem t213740_ok : checkTreeNode 11 72 14 [1,7,11,9,3,0,5,13,4,2] [10] [] t213740 = true := by
  decide +kernel
def t213739 : CertTree := (.conflictDup 1 3 5 7)
theorem t213739_ok : checkTreeNode 11 72 14 [1,7,11,9,3,13,5,0,4,2] [10] [] t213739 = true := by
  decide +kernel
def t213738 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t213738_ok : checkTreeNode 11 72 14 [1,7,11,9,3,0,5,0,4,2] [13,10] [] t213738 = true := by
  decide +kernel
def t213737 : CertTree := (.advance 3 5 t223113)
theorem t213737_ok : checkTreeNode 11 72 14 [1,7,9,11,3,10,5,0,4,2] [12] [] t213737 = true := by
  dsimp only [t213737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223113_ok]
  decide +kernel
def t213736 : CertTree := (.advance 3 5 t223112)
theorem t213736_ok : checkTreeNode 11 72 14 [1,7,12,11,3,10,5,0,4,2] [9] [] t213736 = true := by
  dsimp only [t213736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223112_ok]
  decide +kernel
def t213735 : CertTree := (.branch false t223110 [(7,t223111)])
theorem t213735_ok : checkTreeNode 11 72 14 [1,7,11,10,3,12,5,0,4,2] [9] [] t213735 = true := by
  dsimp only [t213735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223110_ok,t223111_ok]
  decide +kernel
def t213734 : CertTree := (.conflictDup 4 7 7 10)
theorem t213734_ok : checkTreeNode 11 72 14 [1,7,10,12,3,11,5,13,4,2] [9] [] t213734 = true := by
  decide +kernel
def t213733 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t213733_ok : checkTreeNode 11 72 14 [1,7,10,12,3,11,5,0,4,2] [13,9] [] t213733 = true := by
  decide +kernel
def t195078 : CertTree := (.branch false t213783 [(1,t213784),(3,t213785)])
theorem t195078_ok : checkTreeNode 11 72 13 [1,0,8,0,3,7,12,5,4,2] [] [] t195078 = true := by
  dsimp only [t195078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213783_ok,t213784_ok,t213785_ok]
  decide +kernel
def t195077 : CertTree := (.branch false t213780 [(1,t213781),(6,t213782)])
theorem t195077_ok : checkTreeNode 11 72 13 [1,0,8,12,3,7,0,5,4,2] [] [] t195077 = true := by
  dsimp only [t195077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213780_ok,t213781_ok,t213782_ok]
  decide +kernel
def t195076 : CertTree := (.advance 0 2 t213779)
theorem t195076_ok : checkTreeNode 11 72 13 [1,12,8,0,3,7,0,5,4,2] [] [] t195076 = true := by
  dsimp only [t195076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213779_ok]
  decide +kernel
def t195075 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t195075_ok : checkTreeNode 11 72 13 [1,0,8,0,3,7,0,5,4,2] [12] [] t195075 = true := by
  decide +kernel
def t195074 : CertTree := (.branch false t213776 [(1,t213777),(5,t213778)])
theorem t195074_ok : checkTreeNode 11 72 13 [1,0,8,7,3,0,12,5,4,2] [] [] t195074 = true := by
  dsimp only [t195074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213776_ok,t213777_ok,t213778_ok]
  decide +kernel
def t195073 : CertTree := (.conflictDup 2 4 4 6)
theorem t195073_ok : checkTreeNode 11 72 13 [1,0,8,7,3,12,0,5,4,2] [] [] t195073 = true := by
  decide +kernel
def t195072 : CertTree := (.dual 1 [(1,p 0x1e318c)] [])
theorem t195072_ok : checkTreeNode 11 72 13 [1,12,8,7,3,0,0,5,4,2] [] [] t195072 = true := by
  decide +kernel
def t195071 : CertTree := (.dual 16 [(1,p 0x154c9314318818c3162882),(2,p 0x4cd18c50e1082),(1,p 0xd18c50a1082)] [])
theorem t195071_ok : checkTreeNode 11 72 13 [1,0,8,7,3,0,0,5,4,2] [12] [] t195071 = true := by
  decide +kernel
def t195070 : CertTree := (.conflictDup 4 6 6 8)
theorem t195070_ok : checkTreeNode 11 72 13 [1,7,0,0,3,12,10,5,4,2] [] [] t195070 = true := by
  decide +kernel
def t195069 : CertTree := (.conflictDup 3 5 6 8)
theorem t195069_ok : checkTreeNode 11 72 13 [1,7,0,12,3,0,10,5,4,2] [] [] t195069 = true := by
  decide +kernel
def t195068 : CertTree := (.conflictDup 1 3 6 9)
theorem t195068_ok : checkTreeNode 11 72 13 [1,7,12,0,3,0,10,5,4,2] [] [] t195068 = true := by
  decide +kernel
def t195067 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t195067_ok : checkTreeNode 11 72 13 [1,7,0,0,3,0,10,5,4,2] [12] [] t195067 = true := by
  decide +kernel
def t195066 : CertTree := (.conflictDup 1 3 6 8)
theorem t195066_ok : checkTreeNode 11 72 13 [1,7,10,0,3,0,12,5,4,2] [] [] t195066 = true := by
  decide +kernel
def t195065 : CertTree := (.branch false t213773 [(3,t213774),(6,t213775)])
theorem t195065_ok : checkTreeNode 11 72 13 [1,7,10,0,3,12,0,5,4,2] [] [] t195065 = true := by
  dsimp only [t195065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213773_ok,t213774_ok,t213775_ok]
  decide +kernel
def t195064 : CertTree := (.branch false t213770 [(5,t213771),(6,t213772)])
theorem t195064_ok : checkTreeNode 11 72 13 [1,7,10,12,3,0,0,5,4,2] [] [] t195064 = true := by
  dsimp only [t195064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213770_ok,t213771_ok,t213772_ok]
  decide +kernel
def t195063 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t195063_ok : checkTreeNode 11 72 13 [1,7,10,0,3,0,0,5,4,2] [12] [] t195063 = true := by
  decide +kernel
def t195062 : CertTree := (.branch false t213767 [(1,t213768),(7,t213769)])
theorem t195062_ok : checkTreeNode 11 72 13 [1,0,9,8,3,7,5,0,4,2] [] [] t195062 = true := by
  dsimp only [t195062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213767_ok,t213768_ok,t213769_ok]
  decide +kernel
def t195061 : CertTree := (.branch false t213764 [(2,t213765),(7,t213766)])
theorem t195061_ok : checkTreeNode 11 72 13 [1,8,0,11,3,7,5,0,4,2] [] [] t195061 = true := by
  dsimp only [t195061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213764_ok,t213765_ok,t213766_ok]
  decide +kernel
def t195060 : CertTree := (.branch false t213761 [(3,t213762),(7,t213763)])
theorem t195060_ok : checkTreeNode 11 72 13 [1,8,11,0,3,7,5,0,4,2] [] [] t195060 = true := by
  dsimp only [t195060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213761_ok,t213762_ok,t213763_ok]
  decide +kernel
def t195059 : CertTree := (.conflictDup 5 7 7 10)
theorem t195059_ok : checkTreeNode 11 72 13 [1,8,0,7,3,12,5,11,4,2] [] [] t195059 = true := by
  decide +kernel
def t195058 : CertTree := (.conflictDup 2 5 6 10)
theorem t195058_ok : checkTreeNode 11 72 13 [1,8,12,7,3,0,5,11,4,2] [] [] t195058 = true := by
  decide +kernel
def t195057 : CertTree := (.branch false t213758 [(2,t213759),(5,t213760)])
theorem t195057_ok : checkTreeNode 11 72 13 [1,8,0,7,3,0,5,11,4,2] [12] [] t195057 = true := by
  dsimp only [t195057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213758_ok,t213759_ok,t213760_ok]
  decide +kernel
def t195056 : CertTree := (.conflictDup 5 7 7 9)
theorem t195056_ok : checkTreeNode 11 72 13 [1,8,0,7,3,11,5,12,4,2] [] [] t195056 = true := by
  decide +kernel
def t195055 : CertTree := (.conflictDup 2 4 4 7)
theorem t195055_ok : checkTreeNode 11 72 13 [1,8,12,7,3,11,5,0,4,2] [] [] t195055 = true := by
  decide +kernel
def t195054 : CertTree := (.branch false t213755 [(2,t213756),(7,t213757)])
theorem t195054_ok : checkTreeNode 11 72 13 [1,8,0,7,3,11,5,0,4,2] [12] [] t195054 = true := by
  dsimp only [t195054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213755_ok,t213756_ok,t213757_ok]
  decide +kernel
def t195053 : CertTree := (.conflictDup 2 4 7 10)
theorem t195053_ok : checkTreeNode 11 72 13 [1,8,11,7,3,0,5,12,4,2] [] [] t195053 = true := by
  decide +kernel
def t195052 : CertTree := (.conflictDup 0 3 4 7)
theorem t195052_ok : checkTreeNode 11 72 13 [1,8,11,7,3,12,5,0,4,2] [] [] t195052 = true := by
  decide +kernel
def t195051 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t195051_ok : checkTreeNode 11 72 13 [1,8,11,7,3,0,5,0,4,2] [12] [] t195051 = true := by
  decide +kernel
def t195050 : CertTree := (.branch false t213752 [(2,t213753),(5,t213754)])
theorem t195050_ok : checkTreeNode 11 72 13 [1,8,0,7,3,0,5,12,4,2] [11] [] t195050 = true := by
  dsimp only [t195050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213752_ok,t213753_ok,t213754_ok]
  decide +kernel
def t195049 : CertTree := (.branch false t213749 [(2,t213750),(7,t213751)])
theorem t195049_ok : checkTreeNode 11 72 13 [1,8,0,7,3,12,5,0,4,2] [11] [] t195049 = true := by
  dsimp only [t195049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213749_ok,t213750_ok,t213751_ok]
  decide +kernel
def t195048 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t195048_ok : checkTreeNode 11 72 13 [1,8,12,7,3,0,5,0,4,2] [11] [] t195048 = true := by
  decide +kernel
def t195047 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t195047_ok : checkTreeNode 11 72 13 [1,8,0,7,3,0,5,0,4,2] [12,11] [] t195047 = true := by
  decide +kernel
def t195046 : CertTree := (.conflictDup 2 5 7 10)
theorem t195046_ok : checkTreeNode 11 72 13 [1,9,7,8,3,0,5,12,4,2] [] [] t195046 = true := by
  decide +kernel
def t195045 : CertTree := (.conflictDup 0 3 5 7)
theorem t195045_ok : checkTreeNode 11 72 13 [1,9,7,8,3,12,5,0,4,2] [] [] t195045 = true := by
  decide +kernel
def t195044 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t195044_ok : checkTreeNode 11 72 13 [1,9,7,8,3,0,5,0,4,2] [12] [] t195044 = true := by
  decide +kernel
def t195043 : CertTree := (.advance 3 5 t213748)
theorem t195043_ok : checkTreeNode 11 72 13 [1,7,11,10,3,9,5,0,4,2] [] [] t195043 = true := by
  dsimp only [t195043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213748_ok]
  decide +kernel
def t195042 : CertTree := (.branch false t213745 [(3,t213746),(7,t213747)])
theorem t195042_ok : checkTreeNode 11 72 13 [1,7,11,0,3,9,5,0,4,2] [10] [] t195042 = true := by
  dsimp only [t195042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213745_ok,t213746_ok,t213747_ok]
  decide +kernel
def t195041 : CertTree := (.advance 4 6 t213744)
theorem t195041_ok : checkTreeNode 11 72 13 [1,7,0,9,3,10,5,0,4,2] [11] [] t195041 = true := by
  dsimp only [t195041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213744_ok]
  decide +kernel
def t195040 : CertTree := (.branch false t213741 [(2,t213742),(7,t213743)])
theorem t195040_ok : checkTreeNode 11 72 13 [1,7,0,9,3,11,5,0,4,2] [10] [] t195040 = true := by
  dsimp only [t195040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213741_ok,t213742_ok,t213743_ok]
  decide +kernel
def t195039 : CertTree := (.branch false t213738 [(5,t213739),(7,t213740)])
theorem t195039_ok : checkTreeNode 11 72 13 [1,7,11,9,3,0,5,0,4,2] [10] [] t195039 = true := by
  dsimp only [t195039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213738_ok,t213739_ok,t213740_ok]
  decide +kernel
def t195038 : CertTree := (.conflictDup 4 7 7 10)
theorem t195038_ok : checkTreeNode 11 72 13 [1,7,9,11,3,10,5,12,4,2] [] [] t195038 = true := by
  decide +kernel
def t195037 : CertTree := (.advance 4 6 t213737)
theorem t195037_ok : checkTreeNode 11 72 13 [1,7,9,11,3,10,5,0,4,2] [12] [] t195037 = true := by
  dsimp only [t195037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213737_ok]
  decide +kernel
def t195036 : CertTree := (.conflictDup 4 7 7 10)
theorem t195036_ok : checkTreeNode 11 72 13 [1,7,9,0,3,10,5,12,4,2] [11] [] t195036 = true := by
  decide +kernel
def t195035 : CertTree := (.conflictDup 3 5 5 7)
theorem t195035_ok : checkTreeNode 11 72 13 [1,7,9,12,3,10,5,0,4,2] [11] [] t195035 = true := by
  decide +kernel
def t195034 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t195034_ok : checkTreeNode 11 72 13 [1,7,9,0,3,10,5,0,4,2] [12,11] [] t195034 = true := by
  decide +kernel
def t195033 : CertTree := (.conflictDup 1 3 7 9)
theorem t195033_ok : checkTreeNode 11 72 13 [1,7,9,11,3,0,5,12,4,2] [10] [] t195033 = true := by
  decide +kernel
def t195032 : CertTree := (.conflictDup 0 3 5 7)
theorem t195032_ok : checkTreeNode 11 72 13 [1,7,9,11,3,12,5,0,4,2] [10] [] t195032 = true := by
  decide +kernel
def t195031 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195031_ok : checkTreeNode 11 72 13 [1,7,9,11,3,0,5,0,4,2] [12,10] [] t195031 = true := by
  decide +kernel
def t195030 : CertTree := (.conflictDup 4 7 7 10)
theorem t195030_ok : checkTreeNode 11 72 13 [1,7,0,11,3,10,5,12,4,2] [9] [] t195030 = true := by
  decide +kernel
def t195029 : CertTree := (.advance 4 6 t213736)
theorem t195029_ok : checkTreeNode 11 72 13 [1,7,12,11,3,10,5,0,4,2] [9] [] t195029 = true := by
  dsimp only [t195029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213736_ok]
  decide +kernel
def t195028 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195028_ok : checkTreeNode 11 72 13 [1,7,0,11,3,10,5,0,4,2] [12,9] [] t195028 = true := by
  decide +kernel
def t195027 : CertTree := (.conflictDup 5 7 7 9)
theorem t195027_ok : checkTreeNode 11 72 13 [1,7,0,10,3,11,5,12,4,2] [9] [] t195027 = true := by
  decide +kernel
def t195026 : CertTree := (.conflictDup 1 3 4 7)
theorem t195026_ok : checkTreeNode 11 72 13 [1,7,12,10,3,11,5,0,4,2] [9] [] t195026 = true := by
  decide +kernel
def t195025 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195025_ok : checkTreeNode 11 72 13 [1,7,0,10,3,11,5,0,4,2] [12,9] [] t195025 = true := by
  decide +kernel
def t195024 : CertTree := (.conflictDup 1 3 7 10)
theorem t195024_ok : checkTreeNode 11 72 13 [1,7,11,10,3,0,5,12,4,2] [9] [] t195024 = true := by
  decide +kernel
def t195023 : CertTree := (.advance 3 5 t213735)
theorem t195023_ok : checkTreeNode 11 72 13 [1,7,11,10,3,12,5,0,4,2] [9] [] t195023 = true := by
  dsimp only [t195023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213735_ok]
  decide +kernel
def t195022 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195022_ok : checkTreeNode 11 72 13 [1,7,11,10,3,0,5,0,4,2] [12,9] [] t195022 = true := by
  decide +kernel
def t195021 : CertTree := (.conflictDup 0 3 7 10)
theorem t195021_ok : checkTreeNode 11 72 13 [1,7,10,0,3,11,5,12,4,2] [9] [] t195021 = true := by
  decide +kernel
def t195020 : CertTree := (.branch false t213733 [(7,t213734)])
theorem t195020_ok : checkTreeNode 11 72 13 [1,7,10,12,3,11,5,0,4,2] [9] [] t195020 = true := by
  dsimp only [t195020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213733_ok,t213734_ok]
  decide +kernel
def t195019 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t195019_ok : checkTreeNode 11 72 13 [1,7,10,0,3,11,5,0,4,2] [12,9] [] t195019 = true := by
  decide +kernel
def t195018 : CertTree := (.conflictDup 0 3 7 10)
theorem t195018_ok : checkTreeNode 11 72 13 [1,7,10,11,3,0,5,12,4,2] [9] [] t195018 = true := by
  decide +kernel
def t195017 : CertTree := (.conflictDup 1 3 5 7)
theorem t195017_ok : checkTreeNode 11 72 13 [1,7,10,11,3,12,5,0,4,2] [9] [] t195017 = true := by
  decide +kernel
def t195016 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t195016_ok : checkTreeNode 11 72 13 [1,7,10,11,3,0,5,0,4,2] [12,9] [] t195016 = true := by
  decide +kernel
def t166316 : CertTree := (.branch false t195075 [(1,t195076),(3,t195077),(6,t195078)])
theorem t166316_ok : checkTreeNode 11 72 12 [1,0,8,0,3,7,0,5,4,2] [] [] t166316 = true := by
  dsimp only [t166316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195075_ok,t195076_ok,t195077_ok,t195078_ok]
  decide +kernel
def t166315 : CertTree := (.branch false t195071 [(1,t195072),(5,t195073),(6,t195074)])
theorem t166315_ok : checkTreeNode 11 72 12 [1,0,8,7,3,0,0,5,4,2] [] [] t166315 = true := by
  dsimp only [t166315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195071_ok,t195072_ok,t195073_ok,t195074_ok]
  decide +kernel
def t166314 : CertTree := (.branch false t195067 [(2,t195068),(3,t195069),(5,t195070)])
theorem t166314_ok : checkTreeNode 11 72 12 [1,7,0,0,3,0,10,5,4,2] [] [] t166314 = true := by
  dsimp only [t166314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195067_ok,t195068_ok,t195069_ok,t195070_ok]
  decide +kernel
def t166313 : CertTree := (.branch false t195063 [(3,t195064),(5,t195065),(6,t195066)])
theorem t166313_ok : checkTreeNode 11 72 12 [1,7,10,0,3,0,0,5,4,2] [] [] t166313 = true := by
  dsimp only [t166313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195063_ok,t195064_ok,t195065_ok,t195066_ok]
  decide +kernel
def t166312 : CertTree := (.advance 5 7 t195062)
theorem t166312_ok : checkTreeNode 11 72 12 [1,0,9,8,3,7,5,0,4,2] [] [] t166312 = true := by
  dsimp only [t166312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195062_ok]
  decide +kernel
def t166311 : CertTree := (.conflictDup 4 7 7 9)
theorem t166311_ok : checkTreeNode 11 72 12 [1,8,0,0,3,7,5,11,4,2] [] [] t166311 = true := by
  decide +kernel
def t166310 : CertTree := (.advance 5 7 t195061)
theorem t166310_ok : checkTreeNode 11 72 12 [1,8,0,11,3,7,5,0,4,2] [] [] t166310 = true := by
  dsimp only [t166310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195061_ok]
  decide +kernel
def t166309 : CertTree := (.advance 5 7 t195060)
theorem t166309_ok : checkTreeNode 11 72 12 [1,8,11,0,3,7,5,0,4,2] [] [] t166309 = true := by
  dsimp only [t166309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195060_ok]
  decide +kernel
def t166308 : CertTree := (.dual 5 [(1,p 0x14840b1c318818c2),(1,p 0x25081618c6),(1,p 0x1218c6)] [])
theorem t166308_ok : checkTreeNode 11 72 12 [1,8,0,0,3,7,5,0,4,2] [11] [] t166308 = true := by
  decide +kernel
def t166307 : CertTree := (.conflictDup 4 7 7 10)
theorem t166307_ok : checkTreeNode 11 72 12 [1,0,8,7,3,9,5,11,4,2] [] [] t166307 = true := by
  decide +kernel
def t166306 : CertTree := (.conflictDup 0 2 4 6)
theorem t166306_ok : checkTreeNode 11 72 12 [1,11,8,7,3,9,5,0,4,2] [] [] t166306 = true := by
  decide +kernel
def t166305 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166305_ok : checkTreeNode 11 72 12 [1,0,8,7,3,9,5,0,4,2] [11] [] t166305 = true := by
  decide +kernel
def t166304 : CertTree := (.branch false t195057 [(2,t195058),(5,t195059)])
theorem t166304_ok : checkTreeNode 11 72 12 [1,8,0,7,3,0,5,11,4,2] [] [] t166304 = true := by
  dsimp only [t166304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195057_ok,t195058_ok,t195059_ok]
  decide +kernel
def t166303 : CertTree := (.branch false t195054 [(2,t195055),(7,t195056)])
theorem t166303_ok : checkTreeNode 11 72 12 [1,8,0,7,3,11,5,0,4,2] [] [] t166303 = true := by
  dsimp only [t166303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195054_ok,t195055_ok,t195056_ok]
  decide +kernel
def t166302 : CertTree := (.branch false t195051 [(5,t195052),(7,t195053)])
theorem t166302_ok : checkTreeNode 11 72 12 [1,8,11,7,3,0,5,0,4,2] [] [] t166302 = true := by
  dsimp only [t166302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195051_ok,t195052_ok,t195053_ok]
  decide +kernel
def t166301 : CertTree := (.branch false t195047 [(2,t195048),(5,t195049),(7,t195050)])
theorem t166301_ok : checkTreeNode 11 72 12 [1,8,0,7,3,0,5,0,4,2] [11] [] t166301 = true := by
  dsimp only [t166301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195047_ok,t195048_ok,t195049_ok,t195050_ok]
  decide +kernel
def t166300 : CertTree := (.branch false t195044 [(5,t195045),(7,t195046)])
theorem t166300_ok : checkTreeNode 11 72 12 [1,9,7,8,3,0,5,0,4,2] [] [] t166300 = true := by
  dsimp only [t166300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195044_ok,t195045_ok,t195046_ok]
  decide +kernel
def t166299 : CertTree := (.conflictDup 2 4 7 10)
theorem t166299_ok : checkTreeNode 11 72 12 [1,8,7,10,3,0,5,11,4,2] [] [] t166299 = true := by
  decide +kernel
def t166298 : CertTree := (.conflictDup 0 3 5 7)
theorem t166298_ok : checkTreeNode 11 72 12 [1,8,7,10,3,11,5,0,4,2] [] [] t166298 = true := by
  decide +kernel
def t166297 : CertTree := (.dual 10002 [(1429,p 0x2a520e3c73143988),(1428,p 0x8420318c)] [])
theorem t166297_ok : checkTreeNode 11 72 12 [1,8,7,10,3,0,5,0,4,2] [11] [] t166297 = true := by
  decide +kernel
def t166296 : CertTree := (.conflictDup 1 3 7 9)
theorem t166296_ok : checkTreeNode 11 72 12 [1,8,7,0,3,0,5,11,4,2] [10] [] t166296 = true := by
  decide +kernel
def t166295 : CertTree := (.conflictDup 0 3 5 7)
theorem t166295_ok : checkTreeNode 11 72 12 [1,8,7,0,3,11,5,0,4,2] [10] [] t166295 = true := by
  decide +kernel
def t166294 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t166294_ok : checkTreeNode 11 72 12 [1,8,7,11,3,0,5,0,4,2] [10] [] t166294 = true := by
  decide +kernel
def t166293 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t166293_ok : checkTreeNode 11 72 12 [1,8,7,0,3,0,5,0,4,2] [11,10] [] t166293 = true := by
  decide +kernel
def t166292 : CertTree := (.conflictDup 4 7 7 10)
theorem t166292_ok : checkTreeNode 11 72 12 [1,7,0,10,3,9,5,11,4,2] [] [] t166292 = true := by
  decide +kernel
def t166291 : CertTree := (.advance 4 6 t195043)
theorem t166291_ok : checkTreeNode 11 72 12 [1,7,11,10,3,9,5,0,4,2] [] [] t166291 = true := by
  dsimp only [t166291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195043_ok]
  decide +kernel
def t166290 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t166290_ok : checkTreeNode 11 72 12 [1,7,0,10,3,9,5,0,4,2] [11] [] t166290 = true := by
  decide +kernel
def t166289 : CertTree := (.conflictDup 4 7 7 10)
theorem t166289_ok : checkTreeNode 11 72 12 [1,7,0,0,3,9,5,11,4,2] [10] [] t166289 = true := by
  decide +kernel
def t166288 : CertTree := (.conflictDup 3 5 5 7)
theorem t166288_ok : checkTreeNode 11 72 12 [1,7,0,11,3,9,5,0,4,2] [10] [] t166288 = true := by
  decide +kernel
def t166287 : CertTree := (.advance 4 6 t195042)
theorem t166287_ok : checkTreeNode 11 72 12 [1,7,11,0,3,9,5,0,4,2] [10] [] t166287 = true := by
  dsimp only [t166287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195042_ok]
  decide +kernel
def t166286 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t166286_ok : checkTreeNode 11 72 12 [1,7,0,0,3,9,5,0,4,2] [11,10] [] t166286 = true := by
  decide +kernel
def t166285 : CertTree := (.conflictDup 5 7 7 10)
theorem t166285_ok : checkTreeNode 11 72 12 [1,7,0,9,3,11,5,10,4,2] [] [] t166285 = true := by
  decide +kernel
def t166284 : CertTree := (.conflictDup 0 3 6 9)
theorem t166284_ok : checkTreeNode 11 72 12 [1,7,11,9,3,0,5,10,4,2] [] [] t166284 = true := by
  decide +kernel
def t166283 : CertTree := (.dual 9 [(1,p 0x3c731431882c318818c2),(1,p 0x1e398a24318818c2)] [])
theorem t166283_ok : checkTreeNode 11 72 12 [1,7,0,9,3,0,5,10,4,2] [11] [] t166283 = true := by
  decide +kernel
def t166282 : CertTree := (.conflictDup 5 7 7 9)
theorem t166282_ok : checkTreeNode 11 72 12 [1,7,0,9,3,10,5,11,4,2] [] [] t166282 = true := by
  decide +kernel
def t166281 : CertTree := (.conflictDup 1 3 4 7)
theorem t166281_ok : checkTreeNode 11 72 12 [1,7,11,9,3,10,5,0,4,2] [] [] t166281 = true := by
  decide +kernel
def t166280 : CertTree := (.advance 3 5 t195041)
theorem t166280_ok : checkTreeNode 11 72 12 [1,7,0,9,3,10,5,0,4,2] [11] [] t166280 = true := by
  dsimp only [t166280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195041_ok]
  decide +kernel
def t166279 : CertTree := (.conflictDup 1 3 7 10)
theorem t166279_ok : checkTreeNode 11 72 12 [1,7,10,9,3,0,5,11,4,2] [] [] t166279 = true := by
  decide +kernel
def t166278 : CertTree := (.conflictDup 2 4 4 7)
theorem t166278_ok : checkTreeNode 11 72 12 [1,7,10,9,3,11,5,0,4,2] [] [] t166278 = true := by
  decide +kernel
def t166277 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t166277_ok : checkTreeNode 11 72 12 [1,7,10,9,3,0,5,0,4,2] [11] [] t166277 = true := by
  decide +kernel
def t166276 : CertTree := (.dual 9 [(1,p 0x3c731431882c318818c2),(1,p 0x1e398a24318818c2)] [])
theorem t166276_ok : checkTreeNode 11 72 12 [1,7,0,9,3,0,5,11,4,2] [10] [] t166276 = true := by
  decide +kernel
def t166275 : CertTree := (.advance 3 5 t195040)
theorem t166275_ok : checkTreeNode 11 72 12 [1,7,0,9,3,11,5,0,4,2] [10] [] t166275 = true := by
  dsimp only [t166275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195040_ok]
  decide +kernel
def t166274 : CertTree := (.advance 3 5 t195039)
theorem t166274_ok : checkTreeNode 11 72 12 [1,7,11,9,3,0,5,0,4,2] [10] [] t166274 = true := by
  dsimp only [t166274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195039_ok]
  decide +kernel
def t166273 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t166273_ok : checkTreeNode 11 72 12 [1,7,0,9,3,0,5,0,4,2] [11,10] [] t166273 = true := by
  decide +kernel
def t166272 : CertTree := (.conflictDup 0 3 7 10)
theorem t166272_ok : checkTreeNode 11 72 12 [1,7,9,0,3,10,5,11,4,2] [] [] t166272 = true := by
  decide +kernel
def t166271 : CertTree := (.branch false t195037 [(7,t195038)])
theorem t166271_ok : checkTreeNode 11 72 12 [1,7,9,11,3,10,5,0,4,2] [] [] t166271 = true := by
  dsimp only [t166271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195037_ok,t195038_ok]
  decide +kernel
def t166270 : CertTree := (.branch false t195034 [(3,t195035),(7,t195036)])
theorem t166270_ok : checkTreeNode 11 72 12 [1,7,9,0,3,10,5,0,4,2] [11] [] t166270 = true := by
  dsimp only [t166270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195034_ok,t195035_ok,t195036_ok]
  decide +kernel
def t166269 : CertTree := (.conflictDup 0 3 7 10)
theorem t166269_ok : checkTreeNode 11 72 12 [1,7,9,10,3,0,5,11,4,2] [] [] t166269 = true := by
  decide +kernel
def t166268 : CertTree := (.conflictDup 1 3 5 7)
theorem t166268_ok : checkTreeNode 11 72 12 [1,7,9,10,3,11,5,0,4,2] [] [] t166268 = true := by
  decide +kernel
def t166267 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t166267_ok : checkTreeNode 11 72 12 [1,7,9,10,3,0,5,0,4,2] [11] [] t166267 = true := by
  decide +kernel
def t166266 : CertTree := (.conflictDup 0 3 7 10)
theorem t166266_ok : checkTreeNode 11 72 12 [1,7,9,0,3,0,5,11,4,2] [10] [] t166266 = true := by
  decide +kernel
def t166265 : CertTree := (.conflictDup 1 3 5 7)
theorem t166265_ok : checkTreeNode 11 72 12 [1,7,9,0,3,11,5,0,4,2] [10] [] t166265 = true := by
  decide +kernel
def t166264 : CertTree := (.branch false t195031 [(5,t195032),(7,t195033)])
theorem t166264_ok : checkTreeNode 11 72 12 [1,7,9,11,3,0,5,0,4,2] [10] [] t166264 = true := by
  dsimp only [t166264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195031_ok,t195032_ok,t195033_ok]
  decide +kernel
def t166263 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t166263_ok : checkTreeNode 11 72 12 [1,7,9,0,3,0,5,0,4,2] [11,10] [] t166263 = true := by
  decide +kernel
def t166262 : CertTree := (.conflictDup 5 7 7 9)
theorem t166262_ok : checkTreeNode 11 72 12 [1,7,0,0,3,10,5,11,4,2] [9] [] t166262 = true := by
  decide +kernel
def t166261 : CertTree := (.branch false t195028 [(2,t195029),(7,t195030)])
theorem t166261_ok : checkTreeNode 11 72 12 [1,7,0,11,3,10,5,0,4,2] [9] [] t166261 = true := by
  dsimp only [t166261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195028_ok,t195029_ok,t195030_ok]
  decide +kernel
def t166260 : CertTree := (.conflictDup 1 3 4 7)
theorem t166260_ok : checkTreeNode 11 72 12 [1,7,11,0,3,10,5,0,4,2] [9] [] t166260 = true := by
  decide +kernel
def t166259 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t166259_ok : checkTreeNode 11 72 12 [1,7,0,0,3,10,5,0,4,2] [11,9] [] t166259 = true := by
  decide +kernel
def t166258 : CertTree := (.dual 8 [(1,p 0x1e398a2c318818c2),(1,p 0x1e398a1c318818c2)] [])
theorem t166258_ok : checkTreeNode 11 72 12 [1,7,0,10,3,0,5,11,4,2] [9] [] t166258 = true := by
  decide +kernel
def t166257 : CertTree := (.branch false t195025 [(2,t195026),(7,t195027)])
theorem t166257_ok : checkTreeNode 11 72 12 [1,7,0,10,3,11,5,0,4,2] [9] [] t166257 = true := by
  dsimp only [t166257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195025_ok,t195026_ok,t195027_ok]
  decide +kernel
def t166256 : CertTree := (.branch false t195022 [(5,t195023),(7,t195024)])
theorem t166256_ok : checkTreeNode 11 72 12 [1,7,11,10,3,0,5,0,4,2] [9] [] t166256 = true := by
  dsimp only [t166256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195022_ok,t195023_ok,t195024_ok]
  decide +kernel
def t166255 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t166255_ok : checkTreeNode 11 72 12 [1,7,0,10,3,0,5,0,4,2] [11,9] [] t166255 = true := by
  decide +kernel
def t166254 : CertTree := (.conflictDup 1 3 7 10)
theorem t166254_ok : checkTreeNode 11 72 12 [1,7,10,0,3,0,5,11,4,2] [9] [] t166254 = true := by
  decide +kernel
def t166253 : CertTree := (.branch false t195019 [(3,t195020),(7,t195021)])
theorem t166253_ok : checkTreeNode 11 72 12 [1,7,10,0,3,11,5,0,4,2] [9] [] t166253 = true := by
  dsimp only [t166253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195019_ok,t195020_ok,t195021_ok]
  decide +kernel
def t166252 : CertTree := (.branch false t195016 [(5,t195017),(7,t195018)])
theorem t166252_ok : checkTreeNode 11 72 12 [1,7,10,11,3,0,5,0,4,2] [9] [] t166252 = true := by
  dsimp only [t166252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195016_ok,t195017_ok,t195018_ok]
  decide +kernel
def t166251 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t166251_ok : checkTreeNode 11 72 12 [1,7,10,0,3,0,5,0,4,2] [11,9] [] t166251 = true := by
  decide +kernel
def t129794 : CertTree := (.dual 10003 [(385,p 0xf1883162882),(769,p 0xd14830e1882),(1923,p 0x10840a1082)] [])
theorem t129794_ok : checkTreeNode 11 72 11 [1,0,8,0,3,10,7,5,4,2] [] [] t129794 = true := by
  decide +kernel
def t129793 : CertTree := (.conflictDup 2 4 6 10)
theorem t129793_ok : checkTreeNode 11 72 11 [1,0,8,10,3,0,7,5,4,2] [] [] t129793 = true := by
  decide +kernel
def t129792 : CertTree := (.conflictDup 0 2 7 10)
theorem t129792_ok : checkTreeNode 11 72 11 [1,10,8,0,3,0,7,5,4,2] [] [] t129792 = true := by
  decide +kernel
def t129791 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t129791_ok : checkTreeNode 11 72 11 [1,0,8,0,3,0,7,5,4,2] [10] [] t129791 = true := by
  decide +kernel
def t129790 : CertTree := (.advance 7 10 t166316)
theorem t129790_ok : checkTreeNode 11 72 11 [1,0,8,0,3,7,0,5,4,2] [] [] t129790 = true := by
  dsimp only [t129790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166316_ok]
  decide +kernel
def t129789 : CertTree := (.advance 7 10 t166315)
theorem t129789_ok : checkTreeNode 11 72 11 [1,0,8,7,3,0,0,5,4,2] [] [] t129789 = true := by
  dsimp only [t129789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166315_ok]
  decide +kernel
def t129788 : CertTree := (.conflictDup 4 6 6 8)
theorem t129788_ok : checkTreeNode 11 72 11 [1,0,7,0,3,10,8,5,4,2] [] [] t129788 = true := by
  decide +kernel
def t129787 : CertTree := (.conflictDup 2 4 6 9)
theorem t129787_ok : checkTreeNode 11 72 11 [1,0,7,10,3,0,8,5,4,2] [] [] t129787 = true := by
  decide +kernel
def t129786 : CertTree := (.conflictDup 0 2 7 10)
theorem t129786_ok : checkTreeNode 11 72 11 [1,10,7,0,3,0,8,5,4,2] [] [] t129786 = true := by
  decide +kernel
def t129785 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t129785_ok : checkTreeNode 11 72 11 [1,0,7,0,3,0,8,5,4,2] [10] [] t129785 = true := by
  decide +kernel
def t129784 : CertTree := (.advance 7 10 t166314)
theorem t129784_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,10,5,4,2] [] [] t129784 = true := by
  dsimp only [t129784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166314_ok]
  decide +kernel
def t129783 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t129783_ok : checkTreeNode 11 72 11 [1,7,0,0,3,10,0,5,4,2] [] [] t129783 = true := by
  decide +kernel
def t129782 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t129782_ok : checkTreeNode 11 72 11 [1,7,0,10,3,0,0,5,4,2] [] [] t129782 = true := by
  decide +kernel
def t129781 : CertTree := (.advance 7 10 t166313)
theorem t129781_ok : checkTreeNode 11 72 11 [1,7,10,0,3,0,0,5,4,2] [] [] t129781 = true := by
  dsimp only [t129781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166313_ok]
  decide +kernel
def t129780 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t129780_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,0,5,4,2] [10] [] t129780 = true := by
  decide +kernel
def t129779 : CertTree := (.conflictDup 4 6 7 10)
theorem t129779_ok : checkTreeNode 11 72 11 [1,8,0,0,3,10,5,7,4,2] [] [] t129779 = true := by
  decide +kernel
def t129778 : CertTree := (.conflictDup 3 5 7 10)
theorem t129778_ok : checkTreeNode 11 72 11 [1,8,0,10,3,0,5,7,4,2] [] [] t129778 = true := by
  decide +kernel
def t129777 : CertTree := (.conflictDup 1 3 6 10)
theorem t129777_ok : checkTreeNode 11 72 11 [1,8,10,0,3,0,5,7,4,2] [] [] t129777 = true := by
  decide +kernel
def t129776 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129776_ok : checkTreeNode 11 72 11 [1,8,0,0,3,0,5,7,4,2] [10] [] t129776 = true := by
  decide +kernel
def t129775 : CertTree := (.advance 3 5 t166312)
theorem t129775_ok : checkTreeNode 11 72 11 [1,0,9,8,3,7,5,0,4,2] [] [] t129775 = true := by
  dsimp only [t129775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166312_ok]
  decide +kernel
def t129774 : CertTree := (.branch false t166308 [(2,t166309),(3,t166310),(7,t166311)])
theorem t129774_ok : checkTreeNode 11 72 11 [1,8,0,0,3,7,5,0,4,2] [] [] t129774 = true := by
  dsimp only [t129774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166308_ok,t166309_ok,t166310_ok,t166311_ok]
  decide +kernel
def t129773 : CertTree := (.branch false t166305 [(1,t166306),(7,t166307)])
theorem t129773_ok : checkTreeNode 11 72 11 [1,0,8,7,3,9,5,0,4,2] [] [] t129773 = true := by
  dsimp only [t129773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166305_ok,t166306_ok,t166307_ok]
  decide +kernel
def t129772 : CertTree := (.branch false t166301 [(2,t166302),(5,t166303),(7,t166304)])
theorem t129772_ok : checkTreeNode 11 72 11 [1,8,0,7,3,0,5,0,4,2] [] [] t129772 = true := by
  dsimp only [t129772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166301_ok,t166302_ok,t166303_ok,t166304_ok]
  decide +kernel
def t129771 : CertTree := (.conflictDup 5 7 7 9)
theorem t129771_ok : checkTreeNode 11 72 11 [1,0,7,8,3,9,5,10,4,2] [] [] t129771 = true := by
  decide +kernel
def t129770 : CertTree := (.conflictDup 1 3 4 7)
theorem t129770_ok : checkTreeNode 11 72 11 [1,10,7,8,3,9,5,0,4,2] [] [] t129770 = true := by
  decide +kernel
def t129769 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t129769_ok : checkTreeNode 11 72 11 [1,0,7,8,3,9,5,0,4,2] [10] [] t129769 = true := by
  decide +kernel
def t129768 : CertTree := (.advance 3 5 t166300)
theorem t129768_ok : checkTreeNode 11 72 11 [1,9,7,8,3,0,5,0,4,2] [] [] t129768 = true := by
  dsimp only [t129768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166300_ok]
  decide +kernel
def t129767 : CertTree := (.conflictDup 0 3 7 10)
theorem t129767_ok : checkTreeNode 11 72 11 [1,8,7,0,3,0,5,10,4,2] [] [] t129767 = true := by
  decide +kernel
def t129766 : CertTree := (.conflictDup 1 3 5 7)
theorem t129766_ok : checkTreeNode 11 72 11 [1,8,7,0,3,10,5,0,4,2] [] [] t129766 = true := by
  decide +kernel
def t129765 : CertTree := (.branch false t166297 [(5,t166298),(7,t166299)])
theorem t129765_ok : checkTreeNode 11 72 11 [1,8,7,10,3,0,5,0,4,2] [] [] t129765 = true := by
  dsimp only [t129765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166297_ok,t166298_ok,t166299_ok]
  decide +kernel
def t129764 : CertTree := (.branch false t166293 [(3,t166294),(5,t166295),(7,t166296)])
theorem t129764_ok : checkTreeNode 11 72 11 [1,8,7,0,3,0,5,0,4,2] [10] [] t129764 = true := by
  dsimp only [t129764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166293_ok,t166294_ok,t166295_ok,t166296_ok]
  decide +kernel
def t129763 : CertTree := (.conflictDup 5 7 7 10)
theorem t129763_ok : checkTreeNode 11 72 11 [1,7,0,0,3,10,5,9,4,2] [] [] t129763 = true := by
  decide +kernel
def t129762 : CertTree := (.conflictDup 3 5 7 9)
theorem t129762_ok : checkTreeNode 11 72 11 [1,7,0,10,3,0,5,9,4,2] [] [] t129762 = true := by
  decide +kernel
def t129761 : CertTree := (.conflictDup 0 3 6 9)
theorem t129761_ok : checkTreeNode 11 72 11 [1,7,10,0,3,0,5,9,4,2] [] [] t129761 = true := by
  decide +kernel
def t129760 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t129760_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,5,9,4,2] [10] [] t129760 = true := by
  decide +kernel
def t129759 : CertTree := (.conflictDup 5 7 7 9)
theorem t129759_ok : checkTreeNode 11 72 11 [1,7,0,0,3,9,5,10,4,2] [] [] t129759 = true := by
  decide +kernel
def t129758 : CertTree := (.branch false t166290 [(2,t166291),(7,t166292)])
theorem t129758_ok : checkTreeNode 11 72 11 [1,7,0,10,3,9,5,0,4,2] [] [] t129758 = true := by
  dsimp only [t129758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166290_ok,t166291_ok,t166292_ok]
  decide +kernel
def t129757 : CertTree := (.conflictDup 1 3 4 7)
theorem t129757_ok : checkTreeNode 11 72 11 [1,7,10,0,3,9,5,0,4,2] [] [] t129757 = true := by
  decide +kernel
def t129756 : CertTree := (.branch false t166286 [(2,t166287),(3,t166288),(7,t166289)])
theorem t129756_ok : checkTreeNode 11 72 11 [1,7,0,0,3,9,5,0,4,2] [10] [] t129756 = true := by
  dsimp only [t129756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166286_ok,t166287_ok,t166288_ok,t166289_ok]
  decide +kernel
def t129755 : CertTree := (.branch false t166283 [(2,t166284),(5,t166285)])
theorem t129755_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,5,10,4,2] [] [] t129755 = true := by
  dsimp only [t129755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166283_ok,t166284_ok,t166285_ok]
  decide +kernel
def t129754 : CertTree := (.branch false t166280 [(2,t166281),(7,t166282)])
theorem t129754_ok : checkTreeNode 11 72 11 [1,7,0,9,3,10,5,0,4,2] [] [] t129754 = true := by
  dsimp only [t129754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166280_ok,t166281_ok,t166282_ok]
  decide +kernel
def t129753 : CertTree := (.branch false t166277 [(5,t166278),(7,t166279)])
theorem t129753_ok : checkTreeNode 11 72 11 [1,7,10,9,3,0,5,0,4,2] [] [] t129753 = true := by
  dsimp only [t129753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166277_ok,t166278_ok,t166279_ok]
  decide +kernel
def t129752 : CertTree := (.branch false t166273 [(2,t166274),(5,t166275),(7,t166276)])
theorem t129752_ok : checkTreeNode 11 72 11 [1,7,0,9,3,0,5,0,4,2] [10] [] t129752 = true := by
  dsimp only [t129752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166273_ok,t166274_ok,t166275_ok,t166276_ok]
  decide +kernel
def t129751 : CertTree := (.conflictDup 1 3 7 10)
theorem t129751_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,5,10,4,2] [] [] t129751 = true := by
  decide +kernel
def t129750 : CertTree := (.branch false t166270 [(3,t166271),(7,t166272)])
theorem t129750_ok : checkTreeNode 11 72 11 [1,7,9,0,3,10,5,0,4,2] [] [] t129750 = true := by
  dsimp only [t129750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166270_ok,t166271_ok,t166272_ok]
  decide +kernel
def t129749 : CertTree := (.branch false t166267 [(5,t166268),(7,t166269)])
theorem t129749_ok : checkTreeNode 11 72 11 [1,7,9,10,3,0,5,0,4,2] [] [] t129749 = true := by
  dsimp only [t129749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166267_ok,t166268_ok,t166269_ok]
  decide +kernel
def t129748 : CertTree := (.branch false t166263 [(3,t166264),(5,t166265),(7,t166266)])
theorem t129748_ok : checkTreeNode 11 72 11 [1,7,9,0,3,0,5,0,4,2] [10] [] t129748 = true := by
  dsimp only [t129748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166263_ok,t166264_ok,t166265_ok,t166266_ok]
  decide +kernel
def t129747 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t129747_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,5,10,4,2] [9] [] t129747 = true := by
  decide +kernel
def t129746 : CertTree := (.branch false t166259 [(2,t166260),(3,t166261),(7,t166262)])
theorem t129746_ok : checkTreeNode 11 72 11 [1,7,0,0,3,10,5,0,4,2] [9] [] t129746 = true := by
  dsimp only [t129746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166259_ok,t166260_ok,t166261_ok,t166262_ok]
  decide +kernel
def t129745 : CertTree := (.branch false t166255 [(2,t166256),(5,t166257),(7,t166258)])
theorem t129745_ok : checkTreeNode 11 72 11 [1,7,0,10,3,0,5,0,4,2] [9] [] t129745 = true := by
  dsimp only [t129745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166255_ok,t166256_ok,t166257_ok,t166258_ok]
  decide +kernel
def t129744 : CertTree := (.branch false t166251 [(3,t166252),(5,t166253),(7,t166254)])
theorem t129744_ok : checkTreeNode 11 72 11 [1,7,10,0,3,0,5,0,4,2] [9] [] t129744 = true := by
  dsimp only [t129744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166251_ok,t166252_ok,t166253_ok,t166254_ok]
  decide +kernel
def t129743 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129743_ok : checkTreeNode 11 72 11 [1,7,0,0,3,0,5,0,4,2] [10,9] [] t129743 = true := by
  decide +kernel
def t90202 : CertTree := (.branch false t129791 [(1,t129792),(3,t129793),(5,t129794)])
theorem t90202_ok : checkTreeNode 11 72 10 [1,0,8,0,3,0,7,5,4,2] [] [] t90202 = true := by
  dsimp only [t90202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129791_ok,t129792_ok,t129793_ok,t129794_ok]
  decide +kernel
def t90201 : CertTree := (.advance 4 6 t129790)
theorem t90201_ok : checkTreeNode 11 72 10 [1,0,8,0,3,7,0,5,4,2] [] [] t90201 = true := by
  dsimp only [t90201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129790_ok]
  decide +kernel
def t90200 : CertTree := (.advance 3 5 t129789)
theorem t90200_ok : checkTreeNode 11 72 10 [1,0,8,7,3,0,0,5,4,2] [] [] t90200 = true := by
  dsimp only [t90200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129789_ok]
  decide +kernel
def t90199 : CertTree := (.branch false t129785 [(1,t129786),(3,t129787),(5,t129788)])
theorem t90199_ok : checkTreeNode 11 72 10 [1,0,7,0,3,0,8,5,4,2] [] [] t90199 = true := by
  dsimp only [t90199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129785_ok,t129786_ok,t129787_ok,t129788_ok]
  decide +kernel
def t90198 : CertTree := (.branch false t129780 [(2,t129781),(3,t129782),(5,t129783),(6,t129784)])
theorem t90198_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,0,5,4,2] [] [] t90198 = true := by
  dsimp only [t90198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129780_ok,t129781_ok,t129782_ok,t129783_ok,t129784_ok]
  decide +kernel
def t90197 : CertTree := (.conflictDup 4 6 6 8)
theorem t90197_ok : checkTreeNode 11 72 10 [1,0,8,0,3,9,5,7,4,2] [] [] t90197 = true := by
  decide +kernel
def t90196 : CertTree := (.conflictDup 3 5 6 8)
theorem t90196_ok : checkTreeNode 11 72 10 [1,0,8,9,3,0,5,7,4,2] [] [] t90196 = true := by
  decide +kernel
def t90195 : CertTree := (.conflictDup 0 3 6 10)
theorem t90195_ok : checkTreeNode 11 72 10 [1,9,8,0,3,0,5,7,4,2] [] [] t90195 = true := by
  decide +kernel
def t90194 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t90194_ok : checkTreeNode 11 72 10 [1,0,8,0,3,0,5,7,4,2] [9] [] t90194 = true := by
  decide +kernel
def t90193 : CertTree := (.branch false t129776 [(2,t129777),(3,t129778),(5,t129779)])
theorem t90193_ok : checkTreeNode 11 72 10 [1,8,0,0,3,0,5,7,4,2] [] [] t90193 = true := by
  dsimp only [t90193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129776_ok,t129777_ok,t129778_ok,t129779_ok]
  decide +kernel
def t90192 : CertTree := (.conflictDup 4 7 7 10)
theorem t90192_ok : checkTreeNode 11 72 10 [1,0,0,8,3,7,5,9,4,2] [] [] t90192 = true := by
  decide +kernel
def t90191 : CertTree := (.advance 4 6 t129775)
theorem t90191_ok : checkTreeNode 11 72 10 [1,0,9,8,3,7,5,0,4,2] [] [] t90191 = true := by
  dsimp only [t90191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129775_ok]
  decide +kernel
def t90190 : CertTree := (.conflictDup 0 2 4 6)
theorem t90190_ok : checkTreeNode 11 72 10 [1,9,0,8,3,7,5,0,4,2] [] [] t90190 = true := by
  decide +kernel
def t90189 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t90189_ok : checkTreeNode 11 72 10 [1,0,0,8,3,7,5,0,4,2] [9] [] t90189 = true := by
  decide +kernel
def t90188 : CertTree := (.conflictDup 4 7 7 10)
theorem t90188_ok : checkTreeNode 11 72 10 [1,0,8,0,3,7,5,9,4,2] [] [] t90188 = true := by
  decide +kernel
def t90187 : CertTree := (.conflictDup 3 5 5 7)
theorem t90187_ok : checkTreeNode 11 72 10 [1,0,8,9,3,7,5,0,4,2] [] [] t90187 = true := by
  decide +kernel
def t90186 : CertTree := (.conflictDup 0 2 4 6)
theorem t90186_ok : checkTreeNode 11 72 10 [1,9,8,0,3,7,5,0,4,2] [] [] t90186 = true := by
  decide +kernel
def t90185 : CertTree := (.dual 9998 [(517,p 0x2a520e290612828f1c83162882),(862,p 0xa92838b10830e1882),(1207,p 0x10840a1082)] [])
theorem t90185_ok : checkTreeNode 11 72 10 [1,0,8,0,3,7,5,0,4,2] [9] [] t90185 = true := by
  decide +kernel
def t90184 : CertTree := (.advance 4 6 t129774)
theorem t90184_ok : checkTreeNode 11 72 10 [1,8,0,0,3,7,5,0,4,2] [] [] t90184 = true := by
  dsimp only [t90184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129774_ok]
  decide +kernel
def t90183 : CertTree := (.conflictDup 5 7 7 10)
theorem t90183_ok : checkTreeNode 11 72 10 [1,0,0,7,3,9,5,8,4,2] [] [] t90183 = true := by
  decide +kernel
def t90182 : CertTree := (.conflictDup 2 5 6 10)
theorem t90182_ok : checkTreeNode 11 72 10 [1,0,9,7,3,0,5,8,4,2] [] [] t90182 = true := by
  decide +kernel
def t90181 : CertTree := (.conflictDup 0 2 3 5)
theorem t90181_ok : checkTreeNode 11 72 10 [1,9,0,7,3,0,5,8,4,2] [] [] t90181 = true := by
  decide +kernel
def t90180 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t90180_ok : checkTreeNode 11 72 10 [1,0,0,7,3,0,5,8,4,2] [9] [] t90180 = true := by
  decide +kernel
def t90179 : CertTree := (.conflictDup 5 7 7 9)
theorem t90179_ok : checkTreeNode 11 72 10 [1,0,0,7,3,8,5,9,4,2] [] [] t90179 = true := by
  decide +kernel
def t90178 : CertTree := (.conflictDup 2 4 4 7)
theorem t90178_ok : checkTreeNode 11 72 10 [1,0,9,7,3,8,5,0,4,2] [] [] t90178 = true := by
  decide +kernel
def t90177 : CertTree := (.conflictDup 0 2 3 5)
theorem t90177_ok : checkTreeNode 11 72 10 [1,9,0,7,3,8,5,0,4,2] [] [] t90177 = true := by
  decide +kernel
def t90176 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t90176_ok : checkTreeNode 11 72 10 [1,0,0,7,3,8,5,0,4,2] [9] [] t90176 = true := by
  decide +kernel
def t90175 : CertTree := (.conflictDup 2 4 7 10)
theorem t90175_ok : checkTreeNode 11 72 10 [1,0,8,7,3,0,5,9,4,2] [] [] t90175 = true := by
  decide +kernel
def t90174 : CertTree := (.advance 3 5 t129773)
theorem t90174_ok : checkTreeNode 11 72 10 [1,0,8,7,3,9,5,0,4,2] [] [] t90174 = true := by
  dsimp only [t90174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129773_ok]
  decide +kernel
def t90173 : CertTree := (.conflictDup 0 2 3 5)
theorem t90173_ok : checkTreeNode 11 72 10 [1,9,8,7,3,0,5,0,4,2] [] [] t90173 = true := by
  decide +kernel
def t90172 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t90172_ok : checkTreeNode 11 72 10 [1,0,8,7,3,0,5,0,4,2] [9] [] t90172 = true := by
  decide +kernel
def t90171 : CertTree := (.advance 3 5 t129772)
theorem t90171_ok : checkTreeNode 11 72 10 [1,8,0,7,3,0,5,0,4,2] [] [] t90171 = true := by
  dsimp only [t90171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129772_ok]
  decide +kernel
def t90170 : CertTree := (.conflictDup 5 7 7 10)
theorem t90170_ok : checkTreeNode 11 72 10 [1,0,7,0,3,9,5,8,4,2] [] [] t90170 = true := by
  decide +kernel
def t90169 : CertTree := (.conflictDup 3 5 7 9)
theorem t90169_ok : checkTreeNode 11 72 10 [1,0,7,9,3,0,5,8,4,2] [] [] t90169 = true := by
  decide +kernel
def t90168 : CertTree := (.conflictDup 0 3 6 9)
theorem t90168_ok : checkTreeNode 11 72 10 [1,9,7,0,3,0,5,8,4,2] [] [] t90168 = true := by
  decide +kernel
def t90167 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t90167_ok : checkTreeNode 11 72 10 [1,0,7,0,3,0,5,8,4,2] [9] [] t90167 = true := by
  decide +kernel
def t90166 : CertTree := (.conflictDup 5 7 7 9)
theorem t90166_ok : checkTreeNode 11 72 10 [1,0,7,0,3,8,5,9,4,2] [] [] t90166 = true := by
  decide +kernel
def t90165 : CertTree := (.conflictDup 2 4 4 7)
theorem t90165_ok : checkTreeNode 11 72 10 [1,0,7,9,3,8,5,0,4,2] [] [] t90165 = true := by
  decide +kernel
def t90164 : CertTree := (.conflictDup 1 3 4 7)
theorem t90164_ok : checkTreeNode 11 72 10 [1,9,7,0,3,8,5,0,4,2] [] [] t90164 = true := by
  decide +kernel
def t90163 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t90163_ok : checkTreeNode 11 72 10 [1,0,7,0,3,8,5,0,4,2] [9] [] t90163 = true := by
  decide +kernel
def t90162 : CertTree := (.conflictDup 2 4 7 10)
theorem t90162_ok : checkTreeNode 11 72 10 [1,0,7,8,3,0,5,9,4,2] [] [] t90162 = true := by
  decide +kernel
def t90161 : CertTree := (.branch false t129769 [(1,t129770),(7,t129771)])
theorem t90161_ok : checkTreeNode 11 72 10 [1,0,7,8,3,9,5,0,4,2] [] [] t90161 = true := by
  dsimp only [t90161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129769_ok,t129770_ok,t129771_ok]
  decide +kernel
def t90160 : CertTree := (.advance 0 2 t129768)
theorem t90160_ok : checkTreeNode 11 72 10 [1,9,7,8,3,0,5,0,4,2] [] [] t90160 = true := by
  dsimp only [t90160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129768_ok]
  decide +kernel
def t90159 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t90159_ok : checkTreeNode 11 72 10 [1,0,7,8,3,0,5,0,4,2] [9] [] t90159 = true := by
  decide +kernel
def t90158 : CertTree := (.branch false t129764 [(3,t129765),(5,t129766),(7,t129767)])
theorem t90158_ok : checkTreeNode 11 72 10 [1,8,7,0,3,0,5,0,4,2] [] [] t90158 = true := by
  dsimp only [t90158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129764_ok,t129765_ok,t129766_ok,t129767_ok]
  decide +kernel
def t90157 : CertTree := (.branch false t129760 [(2,t129761),(3,t129762),(5,t129763)])
theorem t90157_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,5,9,4,2] [] [] t90157 = true := by
  dsimp only [t90157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129760_ok,t129761_ok,t129762_ok,t129763_ok]
  decide +kernel
def t90156 : CertTree := (.branch false t129756 [(2,t129757),(3,t129758),(7,t129759)])
theorem t90156_ok : checkTreeNode 11 72 10 [1,7,0,0,3,9,5,0,4,2] [] [] t90156 = true := by
  dsimp only [t90156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129756_ok,t129757_ok,t129758_ok,t129759_ok]
  decide +kernel
def t90155 : CertTree := (.branch false t129752 [(2,t129753),(5,t129754),(7,t129755)])
theorem t90155_ok : checkTreeNode 11 72 10 [1,7,0,9,3,0,5,0,4,2] [] [] t90155 = true := by
  dsimp only [t90155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129752_ok,t129753_ok,t129754_ok,t129755_ok]
  decide +kernel
def t90154 : CertTree := (.branch false t129748 [(3,t129749),(5,t129750),(7,t129751)])
theorem t90154_ok : checkTreeNode 11 72 10 [1,7,9,0,3,0,5,0,4,2] [] [] t90154 = true := by
  dsimp only [t90154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129748_ok,t129749_ok,t129750_ok,t129751_ok]
  decide +kernel
def t90153 : CertTree := (.branch false t129743 [(2,t129744),(3,t129745),(5,t129746),(7,t129747)])
theorem t90153_ok : checkTreeNode 11 72 10 [1,7,0,0,3,0,5,0,4,2] [9] [] t90153 = true := by
  dsimp only [t90153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129743_ok,t129744_ok,t129745_ok,t129746_ok,t129747_ok]
  decide +kernel
def t54340 : CertTree := (.conflictDup 4 6 7 10)
theorem t54340_ok : checkTreeNode 11 72 9 [1,0,0,0,3,8,7,5,4,2] [] [] t54340 = true := by
  decide +kernel
def t54339 : CertTree := (.conflictDup 3 5 7 10)
theorem t54339_ok : checkTreeNode 11 72 9 [1,0,0,8,3,0,7,5,4,2] [] [] t54339 = true := by
  decide +kernel
def t54338 : CertTree := (.advance 7 9 t90202)
theorem t54338_ok : checkTreeNode 11 72 9 [1,0,8,0,3,0,7,5,4,2] [] [] t54338 = true := by
  dsimp only [t54338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90202_ok]
  decide +kernel
def t54337 : CertTree := (.conflictDup 0 2 7 9)
theorem t54337_ok : checkTreeNode 11 72 9 [1,8,0,0,3,0,7,5,4,2] [] [] t54337 = true := by
  decide +kernel
def t54336 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t54336_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,7,5,4,2] [8] [] t54336 = true := by
  decide +kernel
def t54335 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t54335_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,8,5,4,2] [] [] t54335 = true := by
  decide +kernel
def t54334 : CertTree := (.conflictDup 3 5 7 10)
theorem t54334_ok : checkTreeNode 11 72 9 [1,0,0,8,3,7,0,5,4,2] [] [] t54334 = true := by
  decide +kernel
def t54333 : CertTree := (.advance 7 9 t90201)
theorem t54333_ok : checkTreeNode 11 72 9 [1,0,8,0,3,7,0,5,4,2] [] [] t54333 = true := by
  dsimp only [t54333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90201_ok]
  decide +kernel
def t54332 : CertTree := (.conflictDup 0 2 7 9)
theorem t54332_ok : checkTreeNode 11 72 9 [1,8,0,0,3,7,0,5,4,2] [] [] t54332 = true := by
  decide +kernel
def t54331 : CertTree := (.dual 16 [(1,p 0x2a49cc24e51a6962882),(2,p 0x24e71638e1082),(1,p 0x1638a1082),(1,p 0x18c6)] [])
theorem t54331_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,0,5,4,2] [8] [] t54331 = true := by
  decide +kernel
def t54330 : CertTree := (.dual 2 [(1,p 0x34631448a1082)] [])
theorem t54330_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,8,5,4,2] [] [] t54330 = true := by
  decide +kernel
def t54329 : CertTree := (.conflictDup 4 6 7 10)
theorem t54329_ok : checkTreeNode 11 72 9 [1,0,0,7,3,8,0,5,4,2] [] [] t54329 = true := by
  decide +kernel
def t54328 : CertTree := (.advance 7 9 t90200)
theorem t54328_ok : checkTreeNode 11 72 9 [1,0,8,7,3,0,0,5,4,2] [] [] t54328 = true := by
  dsimp only [t54328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90200_ok]
  decide +kernel
def t54327 : CertTree := (.conflictDup 0 2 7 9)
theorem t54327_ok : checkTreeNode 11 72 9 [1,8,0,7,3,0,0,5,4,2] [] [] t54327 = true := by
  decide +kernel
def t54326 : CertTree := (.dual 2 [(1,p 0x44631838a1082),(1,p 0x631818c6)] [])
theorem t54326_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,0,5,4,2] [8] [] t54326 = true := by
  decide +kernel
def t54325 : CertTree := (.advance 7 9 t90199)
theorem t54325_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,8,5,4,2] [] [] t54325 = true := by
  dsimp only [t54325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90199_ok]
  decide +kernel
def t54324 : CertTree := (.conflictDup 4 6 7 10)
theorem t54324_ok : checkTreeNode 11 72 9 [1,0,7,0,3,8,0,5,4,2] [] [] t54324 = true := by
  decide +kernel
def t54323 : CertTree := (.conflictDup 3 5 7 10)
theorem t54323_ok : checkTreeNode 11 72 9 [1,0,7,8,3,0,0,5,4,2] [] [] t54323 = true := by
  decide +kernel
def t54322 : CertTree := (.conflictDup 0 2 7 9)
theorem t54322_ok : checkTreeNode 11 72 9 [1,8,7,0,3,0,0,5,4,2] [] [] t54322 = true := by
  decide +kernel
def t54321 : CertTree := (.dual 20 [(2,p 0x2a78e628d14830e1882),(2,p 0x2278c628b14830e1882),(1,p 0x79e318a14840e1882)] [])
theorem t54321_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,0,5,4,2] [8] [] t54321 = true := by
  decide +kernel
def t54320 : CertTree := (.advance 7 9 t90198)
theorem t54320_ok : checkTreeNode 11 72 9 [1,7,0,0,3,0,0,5,4,2] [] [] t54320 = true := by
  dsimp only [t54320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90198_ok]
  decide +kernel
def t54319 : CertTree := (.conflictDup 5 7 7 10)
theorem t54319_ok : checkTreeNode 11 72 9 [1,0,0,0,3,8,5,7,4,2] [] [] t54319 = true := by
  decide +kernel
def t54318 : CertTree := (.conflictDup 3 5 7 9)
theorem t54318_ok : checkTreeNode 11 72 9 [1,0,0,8,3,0,5,7,4,2] [] [] t54318 = true := by
  decide +kernel
def t54317 : CertTree := (.branch false t90194 [(1,t90195),(3,t90196),(5,t90197)])
theorem t54317_ok : checkTreeNode 11 72 9 [1,0,8,0,3,0,5,7,4,2] [] [] t54317 = true := by
  dsimp only [t54317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90194_ok,t90195_ok,t90196_ok,t90197_ok]
  decide +kernel
def t54316 : CertTree := (.advance 0 2 t90193)
theorem t54316_ok : checkTreeNode 11 72 9 [1,8,0,0,3,0,5,7,4,2] [] [] t54316 = true := by
  dsimp only [t54316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90193_ok]
  decide +kernel
def t54315 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t54315_ok : checkTreeNode 11 72 9 [1,0,0,0,3,0,5,7,4,2] [8] [] t54315 = true := by
  decide +kernel
def t54314 : CertTree := (.conflictDup 5 7 7 9)
theorem t54314_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,5,8,4,2] [] [] t54314 = true := by
  decide +kernel
def t54313 : CertTree := (.branch false t90189 [(1,t90190),(2,t90191),(7,t90192)])
theorem t54313_ok : checkTreeNode 11 72 9 [1,0,0,8,3,7,5,0,4,2] [] [] t54313 = true := by
  dsimp only [t54313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90189_ok,t90190_ok,t90191_ok,t90192_ok]
  decide +kernel
def t54312 : CertTree := (.branch false t90185 [(1,t90186),(3,t90187),(7,t90188)])
theorem t54312_ok : checkTreeNode 11 72 9 [1,0,8,0,3,7,5,0,4,2] [] [] t54312 = true := by
  dsimp only [t54312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90185_ok,t90186_ok,t90187_ok,t90188_ok]
  decide +kernel
def t54311 : CertTree := (.advance 0 2 t90184)
theorem t54311_ok : checkTreeNode 11 72 9 [1,8,0,0,3,7,5,0,4,2] [] [] t54311 = true := by
  dsimp only [t54311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90184_ok]
  decide +kernel
def t54310 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t54310_ok : checkTreeNode 11 72 9 [1,0,0,0,3,7,5,0,4,2] [8] [] t54310 = true := by
  decide +kernel
def t54309 : CertTree := (.branch false t90180 [(1,t90181),(2,t90182),(5,t90183)])
theorem t54309_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,5,8,4,2] [] [] t54309 = true := by
  dsimp only [t54309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90180_ok,t90181_ok,t90182_ok,t90183_ok]
  decide +kernel
def t54308 : CertTree := (.branch false t90176 [(1,t90177),(2,t90178),(7,t90179)])
theorem t54308_ok : checkTreeNode 11 72 9 [1,0,0,7,3,8,5,0,4,2] [] [] t54308 = true := by
  dsimp only [t54308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90176_ok,t90177_ok,t90178_ok,t90179_ok]
  decide +kernel
def t54307 : CertTree := (.branch false t90172 [(1,t90173),(5,t90174),(7,t90175)])
theorem t54307_ok : checkTreeNode 11 72 9 [1,0,8,7,3,0,5,0,4,2] [] [] t54307 = true := by
  dsimp only [t54307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90172_ok,t90173_ok,t90174_ok,t90175_ok]
  decide +kernel
def t54306 : CertTree := (.advance 0 2 t90171)
theorem t54306_ok : checkTreeNode 11 72 9 [1,8,0,7,3,0,5,0,4,2] [] [] t54306 = true := by
  dsimp only [t54306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90171_ok]
  decide +kernel
def t54305 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t54305_ok : checkTreeNode 11 72 9 [1,0,0,7,3,0,5,0,4,2] [8] [] t54305 = true := by
  decide +kernel
def t54304 : CertTree := (.branch false t90167 [(1,t90168),(3,t90169),(5,t90170)])
theorem t54304_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,5,8,4,2] [] [] t54304 = true := by
  dsimp only [t54304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90167_ok,t90168_ok,t90169_ok,t90170_ok]
  decide +kernel
def t54303 : CertTree := (.branch false t90163 [(1,t90164),(3,t90165),(7,t90166)])
theorem t54303_ok : checkTreeNode 11 72 9 [1,0,7,0,3,8,5,0,4,2] [] [] t54303 = true := by
  dsimp only [t54303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90163_ok,t90164_ok,t90165_ok,t90166_ok]
  decide +kernel
def t54302 : CertTree := (.branch false t90159 [(1,t90160),(5,t90161),(7,t90162)])
theorem t54302_ok : checkTreeNode 11 72 9 [1,0,7,8,3,0,5,0,4,2] [] [] t54302 = true := by
  dsimp only [t54302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90159_ok,t90160_ok,t90161_ok,t90162_ok]
  decide +kernel
def t54301 : CertTree := (.advance 0 2 t90158)
theorem t54301_ok : checkTreeNode 11 72 9 [1,8,7,0,3,0,5,0,4,2] [] [] t54301 = true := by
  dsimp only [t54301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90158_ok]
  decide +kernel
def t54300 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t54300_ok : checkTreeNode 11 72 9 [1,0,7,0,3,0,5,0,4,2] [8] [] t54300 = true := by
  decide +kernel
def t54299 : CertTree := (.branch false t90153 [(2,t90154),(3,t90155),(5,t90156),(7,t90157)])
theorem t54299_ok : checkTreeNode 11 72 9 [1,7,0,0,3,0,5,0,4,2] [] [] t54299 = true := by
  dsimp only [t54299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90153_ok,t90154_ok,t90155_ok,t90156_ok,t90157_ok]
  decide +kernel
def t27936 : CertTree := (.branch false t54336 [(1,t54337),(2,t54338),(3,t54339),(5,t54340)])
theorem t27936_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,7,5,4,2] [] [] t27936 = true := by
  dsimp only [t27936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54336_ok,t54337_ok,t54338_ok,t54339_ok,t54340_ok]
  decide +kernel
def t27935 : CertTree := (.branch false t54331 [(1,t54332),(2,t54333),(3,t54334),(6,t54335)])
theorem t27935_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,0,5,4,2] [] [] t27935 = true := by
  dsimp only [t27935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54331_ok,t54332_ok,t54333_ok,t54334_ok,t54335_ok]
  decide +kernel
def t27934 : CertTree := (.branch false t54326 [(1,t54327),(2,t54328),(5,t54329),(6,t54330)])
theorem t27934_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,0,5,4,2] [] [] t27934 = true := by
  dsimp only [t27934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54326_ok,t54327_ok,t54328_ok,t54329_ok,t54330_ok]
  decide +kernel
def t27933 : CertTree := (.branch false t54321 [(1,t54322),(3,t54323),(5,t54324),(6,t54325)])
theorem t27933_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,0,5,4,2] [] [] t27933 = true := by
  dsimp only [t27933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54321_ok,t54322_ok,t54323_ok,t54324_ok,t54325_ok]
  decide +kernel
def t27932 : CertTree := (.advance 0 2 t54320)
theorem t27932_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,0,5,4,2] [] [] t27932 = true := by
  dsimp only [t27932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54320_ok]
  decide +kernel
def t27931 : CertTree := (.dual 16 [(1,p 0x55324c51a6962882),(2,p 0x4cd18c51638e1082),(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t27931_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,0,5,4,2] [7] [] t27931 = true := by
  decide +kernel
def t27930 : CertTree := (.branch false t54315 [(1,t54316),(2,t54317),(3,t54318),(5,t54319)])
theorem t27930_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,5,7,4,2] [] [] t27930 = true := by
  dsimp only [t27930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54315_ok,t54316_ok,t54317_ok,t54318_ok,t54319_ok]
  decide +kernel
def t27929 : CertTree := (.branch false t54310 [(1,t54311),(2,t54312),(3,t54313),(7,t54314)])
theorem t27929_ok : checkTreeNode 11 72 8 [1,0,0,0,3,7,5,0,4,2] [] [] t27929 = true := by
  dsimp only [t27929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54310_ok,t54311_ok,t54312_ok,t54313_ok,t54314_ok]
  decide +kernel
def t27928 : CertTree := (.branch false t54305 [(1,t54306),(2,t54307),(5,t54308),(7,t54309)])
theorem t27928_ok : checkTreeNode 11 72 8 [1,0,0,7,3,0,5,0,4,2] [] [] t27928 = true := by
  dsimp only [t27928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54305_ok,t54306_ok,t54307_ok,t54308_ok,t54309_ok]
  decide +kernel
def t27927 : CertTree := (.branch false t54300 [(1,t54301),(3,t54302),(5,t54303),(7,t54304)])
theorem t27927_ok : checkTreeNode 11 72 8 [1,0,7,0,3,0,5,0,4,2] [] [] t27927 = true := by
  dsimp only [t27927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54300_ok,t54301_ok,t54302_ok,t54303_ok,t54304_ok]
  decide +kernel
def t27926 : CertTree := (.advance 0 2 t54299)
theorem t27926_ok : checkTreeNode 11 72 8 [1,7,0,0,3,0,5,0,4,2] [] [] t27926 = true := by
  dsimp only [t27926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54299_ok]
  decide +kernel
def t27925 : CertTree := (.dual 10002 [(1667,p 0xa94838f1cc51a58e1882),(1666,p 0x18c61238a1082)] [])
theorem t27925_ok : checkTreeNode 11 72 8 [1,0,0,0,3,0,5,0,4,2] [7] [] t27925 = true := by
  decide +kernel
def t11576 : CertTree := (.branch false t27931 [(1,t27932),(2,t27933),(3,t27934),(5,t27935),(6,t27936)])
theorem t11576_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,0,5,4,2] [] [] t11576 = true := by
  dsimp only [t11576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27931_ok,t27932_ok,t27933_ok,t27934_ok,t27935_ok,t27936_ok]
  decide +kernel
def t11575 : CertTree := (.branch false t27925 [(1,t27926),(2,t27927),(3,t27928),(5,t27929),(7,t27930)])
theorem t11575_ok : checkTreeNode 11 72 7 [1,0,0,0,3,0,5,0,4,2] [] [] t11575 = true := by
  dsimp only [t11575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27925_ok,t27926_ok,t27927_ok,t27928_ok,t27929_ok,t27930_ok]
  decide +kernel
def t3668 : CertTree := (.dual 10002 [(366,p 0x2aaaa51cc44f1883162882),(610,p 0x2aaaa41cc3cd1483122082),(244,p 0x2aa9e39cc34b10830e1882),(365,p 0xaaa78e730d14840e1882),(244,p 0xaa278e730d10840e1882)] [])
theorem t3668_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,0,0,2] [5] [] t3668 = true := by
  decide +kernel
def t3666 : CertTree := (.advance 8 10 t11576)
theorem t3666_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,0,5,4,2] [] [] t3666 = true := by
  dsimp only [t3666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11576_ok]
  decide +kernel
def t3665 : CertTree := (.advance 8 10 t11575)
theorem t3665_ok : checkTreeNode 11 72 6 [1,0,0,0,3,0,5,0,4,2] [] [] t3665 = true := by
  dsimp only [t3665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11575_ok]
  decide +kernel
end Pure11L72
