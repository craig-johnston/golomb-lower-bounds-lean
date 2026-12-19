import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230091 : CertTree := (.conflictDup 2 4 5 9)
theorem t230091_ok : checkTreeNode 11 72 18 [1,4,17,10,9,3,11,7,6,2] [16] [] t230091 = true := by
  decide +kernel
def t230090 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230090_ok : checkTreeNode 11 72 18 [1,4,0,10,9,3,11,7,6,2] [17,16] [] t230090 = true := by
  decide +kernel
def t229220 : CertTree := (.conflictDup 2 4 6 10)
theorem t229220_ok : checkTreeNode 11 72 17 [1,4,16,10,9,3,11,7,6,2] [] [] t229220 = true := by
  decide +kernel
def t229219 : CertTree := (.branch false t230090 [(2,t230091)])
theorem t229219_ok : checkTreeNode 11 72 17 [1,4,0,10,9,3,11,7,6,2] [16] [] t229219 = true := by
  dsimp only [t229219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230090_ok,t230091_ok]
  decide +kernel
def t229218 : CertTree := (.conflictDup 1 4 5 10)
theorem t229218_ok : checkTreeNode 11 72 17 [1,4,9,16,12,3,7,11,6,2] [] [] t229218 = true := by
  decide +kernel
def t229217 : CertTree := (.dual 1 [] [])
theorem t229217_ok : checkTreeNode 11 72 17 [1,4,9,0,12,3,7,11,6,2] [16] [] t229217 = true := by
  decide +kernel
def t229216 : CertTree := (.conflictDup 1 4 7 10)
theorem t229216_ok : checkTreeNode 11 72 17 [1,4,9,11,12,3,7,16,6,2] [] [] t229216 = true := by
  decide +kernel
def t229215 : CertTree := (.dual 1 [] [])
theorem t229215_ok : checkTreeNode 11 72 17 [1,4,9,11,12,3,7,0,6,2] [16] [] t229215 = true := by
  decide +kernel
def t229214 : CertTree := (.conflictDup 1 4 6 9)
theorem t229214_ok : checkTreeNode 11 72 17 [1,4,9,16,7,3,12,11,6,2] [] [] t229214 = true := by
  decide +kernel
def t229213 : CertTree := (.dual 1 [] [])
theorem t229213_ok : checkTreeNode 11 72 17 [1,4,9,0,7,3,12,11,6,2] [16] [] t229213 = true := by
  decide +kernel
def t229212 : CertTree := (.conflictDup 1 4 7 10)
theorem t229212_ok : checkTreeNode 11 72 17 [1,4,9,11,7,3,12,16,6,2] [] [] t229212 = true := by
  decide +kernel
def t229211 : CertTree := (.dual 1 [] [])
theorem t229211_ok : checkTreeNode 11 72 17 [1,4,9,11,7,3,12,0,6,2] [16] [] t229211 = true := by
  decide +kernel
def t229210 : CertTree := (.conflictDup 1 4 6 10)
theorem t229210_ok : checkTreeNode 11 72 17 [1,4,16,7,11,3,10,9,6,2] [12] [] t229210 = true := by
  decide +kernel
def t229209 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229209_ok : checkTreeNode 11 72 17 [1,4,0,7,11,3,10,9,6,2] [16,12] [] t229209 = true := by
  decide +kernel
def t227137 : CertTree := (.branch false t229219 [(2,t229220)])
theorem t227137_ok : checkTreeNode 11 72 16 [1,4,0,10,9,3,11,7,6,2] [] [] t227137 = true := by
  dsimp only [t227137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229219_ok,t229220_ok]
  decide +kernel
def t227136 : CertTree := (.conflictDup 3 6 7 10)
theorem t227136_ok : checkTreeNode 11 72 16 [1,4,13,11,9,3,7,15,6,2] [14] [] t227136 = true := by
  decide +kernel
def t227135 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227135_ok : checkTreeNode 11 72 16 [1,4,13,11,9,3,7,0,6,2] [15,14] [] t227135 = true := by
  decide +kernel
def t227134 : CertTree := (.conflictDup 3 6 7 10)
theorem t227134_ok : checkTreeNode 11 72 16 [1,4,13,9,11,3,7,15,6,2] [12] [] t227134 = true := by
  decide +kernel
def t227133 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227133_ok : checkTreeNode 11 72 16 [1,4,13,9,11,3,7,0,6,2] [15,12] [] t227133 = true := by
  decide +kernel
def t227132 : CertTree := (.branch false t229217 [(3,t229218)])
theorem t227132_ok : checkTreeNode 11 72 16 [1,4,9,0,12,3,7,11,6,2] [] [] t227132 = true := by
  dsimp only [t227132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229217_ok,t229218_ok]
  decide +kernel
def t227131 : CertTree := (.branch false t229215 [(7,t229216)])
theorem t227131_ok : checkTreeNode 11 72 16 [1,4,9,11,12,3,7,0,6,2] [] [] t227131 = true := by
  dsimp only [t227131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229215_ok,t229216_ok]
  decide +kernel
def t227130 : CertTree := (.conflictDup 0 3 7 10)
theorem t227130_ok : checkTreeNode 11 72 16 [1,4,15,9,7,3,11,12,6,2] [13] [] t227130 = true := by
  decide +kernel
def t227129 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227129_ok : checkTreeNode 11 72 16 [1,4,0,9,7,3,11,12,6,2] [15,13] [] t227129 = true := by
  decide +kernel
def t227128 : CertTree := (.conflictDup 4 7 7 9)
theorem t227128_ok : checkTreeNode 11 72 16 [1,4,13,9,7,3,11,15,6,2] [12] [] t227128 = true := by
  decide +kernel
def t227127 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227127_ok : checkTreeNode 11 72 16 [1,4,13,9,7,3,11,0,6,2] [15,12] [] t227127 = true := by
  decide +kernel
def t227126 : CertTree := (.branch false t229213 [(3,t229214)])
theorem t227126_ok : checkTreeNode 11 72 16 [1,4,9,0,7,3,12,11,6,2] [] [] t227126 = true := by
  dsimp only [t227126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229213_ok,t229214_ok]
  decide +kernel
def t227125 : CertTree := (.branch false t229211 [(7,t229212)])
theorem t227125_ok : checkTreeNode 11 72 16 [1,4,9,11,7,3,12,0,6,2] [] [] t227125 = true := by
  dsimp only [t227125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229211_ok,t229212_ok]
  decide +kernel
def t227124 : CertTree := (.branch false t229209 [(2,t229210)])
theorem t227124_ok : checkTreeNode 11 72 16 [1,4,0,7,11,3,10,9,6,2] [12] [] t227124 = true := by
  dsimp only [t227124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229209_ok,t229210_ok]
  decide +kernel
def t227123 : CertTree := (.conflictDup 2 4 7 9)
theorem t227123_ok : checkTreeNode 11 72 16 [1,4,14,7,10,3,9,15,6,2] [11] [] t227123 = true := by
  decide +kernel
def t227122 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227122_ok : checkTreeNode 11 72 16 [1,4,14,7,10,3,9,0,6,2] [15,11] [] t227122 = true := by
  decide +kernel
def t227121 : CertTree := (.conflictDup 4 7 7 10)
theorem t227121_ok : checkTreeNode 11 72 16 [1,4,13,7,9,3,11,15,6,2] [10] [] t227121 = true := by
  decide +kernel
def t227120 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227120_ok : checkTreeNode 11 72 16 [1,4,13,7,9,3,11,0,6,2] [15,10] [] t227120 = true := by
  decide +kernel
def t227119 : CertTree := (.conflictDup 3 5 7 10)
theorem t227119_ok : checkTreeNode 11 72 16 [1,4,7,9,14,3,10,15,6,2] [] [] t227119 = true := by
  decide +kernel
def t227118 : CertTree := (.dual 1 [] [])
theorem t227118_ok : checkTreeNode 11 72 16 [1,4,7,9,14,3,10,0,6,2] [15] [] t227118 = true := by
  decide +kernel
def t227117 : CertTree := (.conflictDup 0 4 7 9)
theorem t227117_ok : checkTreeNode 11 72 16 [1,4,7,9,10,3,14,15,6,2] [] [] t227117 = true := by
  decide +kernel
def t227116 : CertTree := (.dual 1 [] [])
theorem t227116_ok : checkTreeNode 11 72 16 [1,4,7,9,10,3,14,0,6,2] [15] [] t227116 = true := by
  decide +kernel
def t223210 : CertTree := (.advance 7 10 t227137)
theorem t223210_ok : checkTreeNode 11 72 15 [1,4,0,10,9,3,11,7,6,2] [] [] t223210 = true := by
  dsimp only [t223210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227137_ok]
  decide +kernel
def t223209 : CertTree := (.conflictDup 3 5 7 9)
theorem t223209_ok : checkTreeNode 11 72 15 [1,4,13,11,9,3,7,14,6,2] [] [] t223209 = true := by
  decide +kernel
def t223208 : CertTree := (.branch false t227135 [(7,t227136)])
theorem t223208_ok : checkTreeNode 11 72 15 [1,4,13,11,9,3,7,0,6,2] [14] [] t223208 = true := by
  dsimp only [t223208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227135_ok,t227136_ok]
  decide +kernel
def t223207 : CertTree := (.conflictDup 3 5 7 10)
theorem t223207_ok : checkTreeNode 11 72 15 [1,4,11,13,9,3,7,14,6,2] [] [] t223207 = true := by
  decide +kernel
def t223206 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t223206_ok : checkTreeNode 11 72 15 [1,4,11,13,9,3,7,0,6,2] [14] [] t223206 = true := by
  decide +kernel
def t223205 : CertTree := (.branch false t227133 [(7,t227134)])
theorem t223205_ok : checkTreeNode 11 72 15 [1,4,13,9,11,3,7,0,6,2] [12] [] t223205 = true := by
  dsimp only [t223205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227133_ok,t227134_ok]
  decide +kernel
def t223204 : CertTree := (.advance 4 6 t227132)
theorem t223204_ok : checkTreeNode 11 72 15 [1,4,9,0,12,3,7,11,6,2] [] [] t223204 = true := by
  dsimp only [t223204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227132_ok]
  decide +kernel
def t223203 : CertTree := (.advance 4 6 t227131)
theorem t223203_ok : checkTreeNode 11 72 15 [1,4,9,11,12,3,7,0,6,2] [] [] t223203 = true := by
  dsimp only [t223203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227131_ok]
  decide +kernel
def t223202 : CertTree := (.conflictDup 0 4 6 10)
theorem t223202_ok : checkTreeNode 11 72 15 [1,4,14,11,7,3,13,9,6,2] [12] [] t223202 = true := by
  decide +kernel
def t223201 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223201_ok : checkTreeNode 11 72 15 [1,4,0,11,7,3,13,9,6,2] [14,12] [] t223201 = true := by
  decide +kernel
def t223200 : CertTree := (.conflictDup 3 5 7 9)
theorem t223200_ok : checkTreeNode 11 72 15 [1,4,11,13,7,3,9,14,6,2] [] [] t223200 = true := by
  decide +kernel
def t223199 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t223199_ok : checkTreeNode 11 72 15 [1,4,11,13,7,3,9,0,6,2] [14] [] t223199 = true := by
  decide +kernel
def t223198 : CertTree := (.branch false t227129 [(2,t227130)])
theorem t223198_ok : checkTreeNode 11 72 15 [1,4,0,9,7,3,11,12,6,2] [13] [] t223198 = true := by
  dsimp only [t223198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227129_ok,t227130_ok]
  decide +kernel
def t223197 : CertTree := (.branch false t227127 [(7,t227128)])
theorem t223197_ok : checkTreeNode 11 72 15 [1,4,13,9,7,3,11,0,6,2] [12] [] t223197 = true := by
  dsimp only [t223197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227127_ok,t227128_ok]
  decide +kernel
def t223196 : CertTree := (.advance 5 7 t227126)
theorem t223196_ok : checkTreeNode 11 72 15 [1,4,9,0,7,3,12,11,6,2] [] [] t223196 = true := by
  dsimp only [t223196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227126_ok]
  decide +kernel
def t223195 : CertTree := (.advance 5 7 t227125)
theorem t223195_ok : checkTreeNode 11 72 15 [1,4,9,11,7,3,12,0,6,2] [] [] t223195 = true := by
  dsimp only [t223195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227125_ok]
  decide +kernel
def t223194 : CertTree := (.advance 7 9 t227124)
theorem t223194_ok : checkTreeNode 11 72 15 [1,4,0,7,11,3,10,9,6,2] [12] [] t223194 = true := by
  dsimp only [t223194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227124_ok]
  decide +kernel
def t223193 : CertTree := (.conflictDup 4 7 7 10)
theorem t223193_ok : checkTreeNode 11 72 15 [1,4,0,7,10,3,9,14,6,2] [11] [] t223193 = true := by
  decide +kernel
def t223192 : CertTree := (.branch false t227122 [(7,t227123)])
theorem t223192_ok : checkTreeNode 11 72 15 [1,4,14,7,10,3,9,0,6,2] [11] [] t223192 = true := by
  dsimp only [t223192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227122_ok,t227123_ok]
  decide +kernel
def t223191 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223191_ok : checkTreeNode 11 72 15 [1,4,0,7,10,3,9,0,6,2] [14,11] [] t223191 = true := by
  decide +kernel
def t223190 : CertTree := (.conflictDup 4 7 7 10)
theorem t223190_ok : checkTreeNode 11 72 15 [1,4,0,7,9,3,10,14,6,2] [11] [] t223190 = true := by
  decide +kernel
def t223189 : CertTree := (.conflictDup 0 3 3 6)
theorem t223189_ok : checkTreeNode 11 72 15 [1,4,14,7,9,3,10,0,6,2] [11] [] t223189 = true := by
  decide +kernel
def t223188 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223188_ok : checkTreeNode 11 72 15 [1,4,0,7,9,3,10,0,6,2] [14,11] [] t223188 = true := by
  decide +kernel
def t223187 : CertTree := (.branch false t227120 [(7,t227121)])
theorem t223187_ok : checkTreeNode 11 72 15 [1,4,13,7,9,3,11,0,6,2] [10] [] t223187 = true := by
  dsimp only [t223187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227120_ok,t227121_ok]
  decide +kernel
def t223186 : CertTree := (.conflictDup 1 4 7 9)
theorem t223186_ok : checkTreeNode 11 72 15 [1,4,7,9,0,3,10,14,6,2] [] [] t223186 = true := by
  decide +kernel
def t223185 : CertTree := (.branch false t227118 [(7,t227119)])
theorem t223185_ok : checkTreeNode 11 72 15 [1,4,7,9,14,3,10,0,6,2] [] [] t223185 = true := by
  dsimp only [t223185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227118_ok,t227119_ok]
  decide +kernel
def t223184 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t223184_ok : checkTreeNode 11 72 15 [1,4,7,9,0,3,10,0,6,2] [14] [] t223184 = true := by
  decide +kernel
def t223183 : CertTree := (.conflictDup 3 6 7 10)
theorem t223183_ok : checkTreeNode 11 72 15 [1,4,7,9,10,3,0,14,6,2] [] [] t223183 = true := by
  decide +kernel
def t223182 : CertTree := (.branch false t227116 [(7,t227117)])
theorem t223182_ok : checkTreeNode 11 72 15 [1,4,7,9,10,3,14,0,6,2] [] [] t223182 = true := by
  dsimp only [t223182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227116_ok,t227117_ok]
  decide +kernel
def t223181 : CertTree := (.dual 1 [] [])
theorem t223181_ok : checkTreeNode 11 72 15 [1,4,7,9,10,3,0,0,6,2] [14] [] t223181 = true := by
  decide +kernel
def t213908 : CertTree := (.advance 5 7 t223210)
theorem t213908_ok : checkTreeNode 11 72 14 [1,4,0,10,9,3,11,7,6,2] [] [] t213908 = true := by
  dsimp only [t213908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223210_ok]
  decide +kernel
def t213907 : CertTree := (.conflictDup 1 3 7 10)
theorem t213907_ok : checkTreeNode 11 72 14 [1,4,13,12,11,3,7,9,6,2] [] [] t213907 = true := by
  decide +kernel
def t213906 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213906_ok : checkTreeNode 11 72 14 [1,4,0,12,11,3,7,9,6,2] [13] [] t213906 = true := by
  decide +kernel
def t213905 : CertTree := (.conflictDup 4 7 7 9)
theorem t213905_ok : checkTreeNode 11 72 14 [1,4,0,11,9,3,7,13,6,2] [] [] t213905 = true := by
  decide +kernel
def t213904 : CertTree := (.branch false t223208 [(7,t223209)])
theorem t213904_ok : checkTreeNode 11 72 14 [1,4,13,11,9,3,7,0,6,2] [] [] t213904 = true := by
  dsimp only [t213904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223208_ok,t223209_ok]
  decide +kernel
def t213903 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213903_ok : checkTreeNode 11 72 14 [1,4,0,11,9,3,7,0,6,2] [13] [] t213903 = true := by
  decide +kernel
def t213902 : CertTree := (.conflictDup 4 7 7 9)
theorem t213902_ok : checkTreeNode 11 72 14 [1,4,11,0,9,3,7,13,6,2] [] [] t213902 = true := by
  decide +kernel
def t213901 : CertTree := (.branch false t223206 [(7,t223207)])
theorem t213901_ok : checkTreeNode 11 72 14 [1,4,11,13,9,3,7,0,6,2] [] [] t213901 = true := by
  dsimp only [t213901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223206_ok,t223207_ok]
  decide +kernel
def t213900 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t213900_ok : checkTreeNode 11 72 14 [1,4,11,0,9,3,7,0,6,2] [13] [] t213900 = true := by
  decide +kernel
def t213899 : CertTree := (.conflictDup 4 7 7 10)
theorem t213899_ok : checkTreeNode 11 72 14 [1,4,0,9,11,3,7,13,6,2] [12] [] t213899 = true := by
  decide +kernel
def t213898 : CertTree := (.advance 4 6 t223205)
theorem t213898_ok : checkTreeNode 11 72 14 [1,4,13,9,11,3,7,0,6,2] [12] [] t213898 = true := by
  dsimp only [t213898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223205_ok]
  decide +kernel
def t213897 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213897_ok : checkTreeNode 11 72 14 [1,4,0,9,11,3,7,0,6,2] [13,12] [] t213897 = true := by
  decide +kernel
def t213896 : CertTree := (.conflictDup 2 4 6 8)
theorem t213896_ok : checkTreeNode 11 72 14 [1,4,11,9,0,3,7,13,6,2] [12] [] t213896 = true := by
  decide +kernel
def t213895 : CertTree := (.conflictDup 0 3 4 6)
theorem t213895_ok : checkTreeNode 11 72 14 [1,4,11,9,13,3,7,0,6,2] [12] [] t213895 = true := by
  decide +kernel
def t213894 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213894_ok : checkTreeNode 11 72 14 [1,4,11,9,0,3,7,0,6,2] [13,12] [] t213894 = true := by
  decide +kernel
def t213893 : CertTree := (.conflictDup 3 5 7 10)
theorem t213893_ok : checkTreeNode 11 72 14 [1,4,0,9,12,3,7,13,6,2] [11] [] t213893 = true := by
  decide +kernel
def t213892 : CertTree := (.conflictDup 2 4 4 7)
theorem t213892_ok : checkTreeNode 11 72 14 [1,4,13,9,12,3,7,0,6,2] [11] [] t213892 = true := by
  decide +kernel
def t213891 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213891_ok : checkTreeNode 11 72 14 [1,4,0,9,12,3,7,0,6,2] [13,11] [] t213891 = true := by
  decide +kernel
def t213890 : CertTree := (.conflictDup 2 4 7 10)
theorem t213890_ok : checkTreeNode 11 72 14 [1,4,12,9,0,3,7,13,6,2] [11] [] t213890 = true := by
  decide +kernel
def t213889 : CertTree := (.conflictDup 1 3 4 6)
theorem t213889_ok : checkTreeNode 11 72 14 [1,4,12,9,13,3,7,0,6,2] [11] [] t213889 = true := by
  decide +kernel
def t213888 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213888_ok : checkTreeNode 11 72 14 [1,4,12,9,0,3,7,0,6,2] [13,11] [] t213888 = true := by
  decide +kernel
def t213887 : CertTree := (.advance 0 3 t223204)
theorem t213887_ok : checkTreeNode 11 72 14 [1,4,9,0,12,3,7,11,6,2] [] [] t213887 = true := by
  dsimp only [t213887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223204_ok]
  decide +kernel
def t213886 : CertTree := (.advance 0 3 t223203)
theorem t213886_ok : checkTreeNode 11 72 14 [1,4,9,11,12,3,7,0,6,2] [] [] t213886 = true := by
  dsimp only [t213886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223203_ok]
  decide +kernel
def t213885 : CertTree := (.conflictDup 1 3 7 10)
theorem t213885_ok : checkTreeNode 11 72 14 [1,4,13,12,7,3,11,9,6,2] [] [] t213885 = true := by
  decide +kernel
def t213884 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t213884_ok : checkTreeNode 11 72 14 [1,4,0,12,7,3,11,9,6,2] [13] [] t213884 = true := by
  decide +kernel
def t213883 : CertTree := (.branch false t223201 [(2,t223202)])
theorem t213883_ok : checkTreeNode 11 72 14 [1,4,0,11,7,3,13,9,6,2] [12] [] t213883 = true := by
  dsimp only [t213883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223201_ok,t223202_ok]
  decide +kernel
def t213882 : CertTree := (.conflictDup 1 3 7 10)
theorem t213882_ok : checkTreeNode 11 72 14 [1,4,13,11,7,3,0,9,6,2] [12] [] t213882 = true := by
  decide +kernel
def t213881 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t213881_ok : checkTreeNode 11 72 14 [1,4,0,11,7,3,0,9,6,2] [13,12] [] t213881 = true := by
  decide +kernel
def t213880 : CertTree := (.conflictDup 3 6 7 10)
theorem t213880_ok : checkTreeNode 11 72 14 [1,4,0,11,7,3,9,13,6,2] [] [] t213880 = true := by
  decide +kernel
def t213879 : CertTree := (.conflictDup 0 3 3 5)
theorem t213879_ok : checkTreeNode 11 72 14 [1,4,13,11,7,3,9,0,6,2] [] [] t213879 = true := by
  decide +kernel
def t213878 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t213878_ok : checkTreeNode 11 72 14 [1,4,0,11,7,3,9,0,6,2] [13] [] t213878 = true := by
  decide +kernel
def t213877 : CertTree := (.conflictDup 4 7 7 9)
theorem t213877_ok : checkTreeNode 11 72 14 [1,4,11,0,7,3,9,13,6,2] [] [] t213877 = true := by
  decide +kernel
def t213876 : CertTree := (.branch false t223199 [(7,t223200)])
theorem t213876_ok : checkTreeNode 11 72 14 [1,4,11,13,7,3,9,0,6,2] [] [] t213876 = true := by
  dsimp only [t213876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223199_ok,t223200_ok]
  decide +kernel
def t213875 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t213875_ok : checkTreeNode 11 72 14 [1,4,11,0,7,3,9,0,6,2] [13] [] t213875 = true := by
  decide +kernel
def t213874 : CertTree := (.conflictDup 0 3 7 9)
theorem t213874_ok : checkTreeNode 11 72 14 [1,4,13,9,7,3,11,12,6,2] [] [] t213874 = true := by
  decide +kernel
def t213873 : CertTree := (.advance 5 7 t223198)
theorem t213873_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,11,12,6,2] [13] [] t213873 = true := by
  dsimp only [t213873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223198_ok]
  decide +kernel
def t213872 : CertTree := (.conflictDup 4 7 7 10)
theorem t213872_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,11,13,6,2] [12] [] t213872 = true := by
  decide +kernel
def t213871 : CertTree := (.advance 5 7 t223197)
theorem t213871_ok : checkTreeNode 11 72 14 [1,4,13,9,7,3,11,0,6,2] [12] [] t213871 = true := by
  dsimp only [t213871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223197_ok]
  decide +kernel
def t213870 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213870_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,11,0,6,2] [13,12] [] t213870 = true := by
  decide +kernel
def t213869 : CertTree := (.conflictDup 3 5 5 7)
theorem t213869_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,13,12,6,2] [11] [] t213869 = true := by
  decide +kernel
def t213868 : CertTree := (.conflictDup 0 3 7 9)
theorem t213868_ok : checkTreeNode 11 72 14 [1,4,13,9,7,3,0,12,6,2] [11] [] t213868 = true := by
  decide +kernel
def t213867 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t213867_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,0,12,6,2] [13,11] [] t213867 = true := by
  decide +kernel
def t213866 : CertTree := (.conflictDup 3 6 7 9)
theorem t213866_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,12,13,6,2] [11] [] t213866 = true := by
  decide +kernel
def t213865 : CertTree := (.conflictDup 2 4 4 7)
theorem t213865_ok : checkTreeNode 11 72 14 [1,4,13,9,7,3,12,0,6,2] [11] [] t213865 = true := by
  decide +kernel
def t213864 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213864_ok : checkTreeNode 11 72 14 [1,4,0,9,7,3,12,0,6,2] [13,11] [] t213864 = true := by
  decide +kernel
def t213863 : CertTree := (.advance 0 3 t223196)
theorem t213863_ok : checkTreeNode 11 72 14 [1,4,9,0,7,3,12,11,6,2] [] [] t213863 = true := by
  dsimp only [t213863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223196_ok]
  decide +kernel
def t213862 : CertTree := (.advance 0 3 t223195)
theorem t213862_ok : checkTreeNode 11 72 14 [1,4,9,11,7,3,12,0,6,2] [] [] t213862 = true := by
  dsimp only [t213862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223195_ok]
  decide +kernel
def t213861 : CertTree := (.advance 4 6 t223194)
theorem t213861_ok : checkTreeNode 11 72 14 [1,4,0,7,11,3,10,9,6,2] [12] [] t213861 = true := by
  dsimp only [t213861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223194_ok]
  decide +kernel
def t213860 : CertTree := (.branch false t223191 [(2,t223192),(7,t223193)])
theorem t213860_ok : checkTreeNode 11 72 14 [1,4,0,7,10,3,9,0,6,2] [11] [] t213860 = true := by
  dsimp only [t213860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223191_ok,t223192_ok,t223193_ok]
  decide +kernel
def t213859 : CertTree := (.conflictDup 1 4 7 10)
theorem t213859_ok : checkTreeNode 11 72 14 [1,4,10,7,0,3,9,13,6,2] [11] [] t213859 = true := by
  decide +kernel
def t213858 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t213858_ok : checkTreeNode 11 72 14 [1,4,10,7,13,3,9,0,6,2] [11] [] t213858 = true := by
  decide +kernel
def t213857 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213857_ok : checkTreeNode 11 72 14 [1,4,10,7,0,3,9,0,6,2] [13,11] [] t213857 = true := by
  decide +kernel
def t213856 : CertTree := (.conflictDup 3 5 6 8)
theorem t213856_ok : checkTreeNode 11 72 14 [1,4,0,7,13,3,9,11,6,2] [10] [] t213856 = true := by
  decide +kernel
def t213855 : CertTree := (.conflictDup 1 3 7 9)
theorem t213855_ok : checkTreeNode 11 72 14 [1,4,13,7,0,3,9,11,6,2] [10] [] t213855 = true := by
  decide +kernel
def t213854 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t213854_ok : checkTreeNode 11 72 14 [1,4,0,7,0,3,9,11,6,2] [13,10] [] t213854 = true := by
  decide +kernel
def t213853 : CertTree := (.conflictDup 3 6 7 10)
theorem t213853_ok : checkTreeNode 11 72 14 [1,4,0,7,11,3,9,13,6,2] [10] [] t213853 = true := by
  decide +kernel
def t213852 : CertTree := (.conflictDup 0 3 3 5)
theorem t213852_ok : checkTreeNode 11 72 14 [1,4,13,7,11,3,9,0,6,2] [10] [] t213852 = true := by
  decide +kernel
def t213851 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213851_ok : checkTreeNode 11 72 14 [1,4,0,7,11,3,9,0,6,2] [13,10] [] t213851 = true := by
  decide +kernel
def t213850 : CertTree := (.conflictDup 1 4 6 8)
theorem t213850_ok : checkTreeNode 11 72 14 [1,4,11,7,0,3,9,13,6,2] [10] [] t213850 = true := by
  decide +kernel
def t213849 : CertTree := (.conflictDup 0 3 4 6)
theorem t213849_ok : checkTreeNode 11 72 14 [1,4,11,7,13,3,9,0,6,2] [10] [] t213849 = true := by
  decide +kernel
def t213848 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t213848_ok : checkTreeNode 11 72 14 [1,4,11,7,0,3,9,0,6,2] [13,10] [] t213848 = true := by
  decide +kernel
def t213847 : CertTree := (.branch false t223188 [(2,t223189),(7,t223190)])
theorem t213847_ok : checkTreeNode 11 72 14 [1,4,0,7,9,3,10,0,6,2] [11] [] t213847 = true := by
  dsimp only [t213847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223188_ok,t223189_ok,t223190_ok]
  decide +kernel
def t213846 : CertTree := (.conflictDup 3 6 7 9)
theorem t213846_ok : checkTreeNode 11 72 14 [1,4,0,7,9,3,11,13,6,2] [10] [] t213846 = true := by
  decide +kernel
def t213845 : CertTree := (.advance 5 7 t223187)
theorem t213845_ok : checkTreeNode 11 72 14 [1,4,13,7,9,3,11,0,6,2] [10] [] t213845 = true := by
  dsimp only [t213845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223187_ok]
  decide +kernel
def t213844 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213844_ok : checkTreeNode 11 72 14 [1,4,0,7,9,3,11,0,6,2] [13,10] [] t213844 = true := by
  decide +kernel
def t213843 : CertTree := (.conflictDup 0 3 7 10)
theorem t213843_ok : checkTreeNode 11 72 14 [1,4,13,7,12,3,11,10,6,2] [9] [] t213843 = true := by
  decide +kernel
def t213842 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213842_ok : checkTreeNode 11 72 14 [1,4,0,7,12,3,11,10,6,2] [13,9] [] t213842 = true := by
  decide +kernel
def t213841 : CertTree := (.branch false t223184 [(4,t223185),(7,t223186)])
theorem t213841_ok : checkTreeNode 11 72 14 [1,4,7,9,0,3,10,0,6,2] [] [] t213841 = true := by
  dsimp only [t213841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223184_ok,t223185_ok,t223186_ok]
  decide +kernel
def t213840 : CertTree := (.branch false t223181 [(6,t223182),(7,t223183)])
theorem t213840_ok : checkTreeNode 11 72 14 [1,4,7,9,10,3,0,0,6,2] [] [] t213840 = true := by
  dsimp only [t213840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223181_ok,t223182_ok,t223183_ok]
  decide +kernel
def t195315 : CertTree := (.advance 7 9 t213908)
theorem t195315_ok : checkTreeNode 11 72 13 [1,4,0,10,9,3,11,7,6,2] [] [] t195315 = true := by
  dsimp only [t195315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213908_ok]
  decide +kernel
def t195314 : CertTree := (.conflictDup 5 7 7 10)
theorem t195314_ok : checkTreeNode 11 72 13 [1,4,0,9,11,3,12,7,6,2] [10] [] t195314 = true := by
  decide +kernel
def t195313 : CertTree := (.dual 4 [(2,p 0x1e39cc)] [])
theorem t195313_ok : checkTreeNode 11 72 13 [1,4,12,9,11,3,0,7,6,2] [10] [] t195313 = true := by
  decide +kernel
def t195312 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195312_ok : checkTreeNode 11 72 13 [1,4,0,9,11,3,0,7,6,2] [12,10] [] t195312 = true := by
  decide +kernel
def t195311 : CertTree := (.branch false t213906 [(2,t213907)])
theorem t195311_ok : checkTreeNode 11 72 13 [1,4,0,12,11,3,7,9,6,2] [] [] t195311 = true := by
  dsimp only [t195311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213906_ok,t213907_ok]
  decide +kernel
def t195310 : CertTree := (.conflictDup 0 3 7 10)
theorem t195310_ok : checkTreeNode 11 72 13 [1,4,12,0,11,3,7,9,6,2] [] [] t195310 = true := by
  decide +kernel
def t195309 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t195309_ok : checkTreeNode 11 72 13 [1,4,0,0,11,3,7,9,6,2] [12] [] t195309 = true := by
  decide +kernel
def t195308 : CertTree := (.conflictDup 4 6 7 9)
theorem t195308_ok : checkTreeNode 11 72 13 [1,4,0,11,12,3,7,9,6,2] [] [] t195308 = true := by
  decide +kernel
def t195307 : CertTree := (.conflictDup 0 3 7 10)
theorem t195307_ok : checkTreeNode 11 72 13 [1,4,12,11,0,3,7,9,6,2] [] [] t195307 = true := by
  decide +kernel
def t195306 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t195306_ok : checkTreeNode 11 72 13 [1,4,0,11,0,3,7,9,6,2] [12] [] t195306 = true := by
  decide +kernel
def t195305 : CertTree := (.branch false t213903 [(2,t213904),(7,t213905)])
theorem t195305_ok : checkTreeNode 11 72 13 [1,4,0,11,9,3,7,0,6,2] [] [] t195305 = true := by
  dsimp only [t195305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213903_ok,t213904_ok,t213905_ok]
  decide +kernel
def t195304 : CertTree := (.branch false t213900 [(3,t213901),(7,t213902)])
theorem t195304_ok : checkTreeNode 11 72 13 [1,4,11,0,9,3,7,0,6,2] [] [] t195304 = true := by
  dsimp only [t195304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213900_ok,t213901_ok,t213902_ok]
  decide +kernel
def t195303 : CertTree := (.conflictDup 3 6 6 9)
theorem t195303_ok : checkTreeNode 11 72 13 [1,4,0,9,12,3,7,11,6,2] [] [] t195303 = true := by
  decide +kernel
def t195302 : CertTree := (.conflictDup 0 3 7 9)
theorem t195302_ok : checkTreeNode 11 72 13 [1,4,12,9,0,3,7,11,6,2] [] [] t195302 = true := by
  decide +kernel
def t195301 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t195301_ok : checkTreeNode 11 72 13 [1,4,0,9,0,3,7,11,6,2] [12] [] t195301 = true := by
  decide +kernel
def t195300 : CertTree := (.conflictDup 3 5 7 10)
theorem t195300_ok : checkTreeNode 11 72 13 [1,4,0,9,11,3,7,12,6,2] [] [] t195300 = true := by
  decide +kernel
def t195299 : CertTree := (.conflictDup 2 4 4 7)
theorem t195299_ok : checkTreeNode 11 72 13 [1,4,12,9,11,3,7,0,6,2] [] [] t195299 = true := by
  decide +kernel
def t195298 : CertTree := (.branch false t213897 [(2,t213898),(7,t213899)])
theorem t195298_ok : checkTreeNode 11 72 13 [1,4,0,9,11,3,7,0,6,2] [12] [] t195298 = true := by
  dsimp only [t195298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213897_ok,t213898_ok,t213899_ok]
  decide +kernel
def t195297 : CertTree := (.conflictDup 2 4 7 10)
theorem t195297_ok : checkTreeNode 11 72 13 [1,4,11,9,0,3,7,12,6,2] [] [] t195297 = true := by
  decide +kernel
def t195296 : CertTree := (.conflictDup 1 3 4 6)
theorem t195296_ok : checkTreeNode 11 72 13 [1,4,11,9,12,3,7,0,6,2] [] [] t195296 = true := by
  decide +kernel
def t195295 : CertTree := (.branch false t213894 [(4,t213895),(7,t213896)])
theorem t195295_ok : checkTreeNode 11 72 13 [1,4,11,9,0,3,7,0,6,2] [12] [] t195295 = true := by
  dsimp only [t195295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213894_ok,t213895_ok,t213896_ok]
  decide +kernel
def t195294 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t195294_ok : checkTreeNode 11 72 13 [1,4,0,9,0,3,7,12,6,2] [11] [] t195294 = true := by
  decide +kernel
def t195293 : CertTree := (.branch false t213891 [(2,t213892),(7,t213893)])
theorem t195293_ok : checkTreeNode 11 72 13 [1,4,0,9,12,3,7,0,6,2] [11] [] t195293 = true := by
  dsimp only [t195293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213891_ok,t213892_ok,t213893_ok]
  decide +kernel
def t195292 : CertTree := (.branch false t213888 [(4,t213889),(7,t213890)])
theorem t195292_ok : checkTreeNode 11 72 13 [1,4,12,9,0,3,7,0,6,2] [11] [] t195292 = true := by
  dsimp only [t195292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213888_ok,t213889_ok,t213890_ok]
  decide +kernel
def t195291 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195291_ok : checkTreeNode 11 72 13 [1,4,0,9,0,3,7,0,6,2] [12,11] [] t195291 = true := by
  decide +kernel
def t195290 : CertTree := (.advance 1 3 t213887)
theorem t195290_ok : checkTreeNode 11 72 13 [1,4,9,0,12,3,7,11,6,2] [] [] t195290 = true := by
  dsimp only [t195290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213887_ok]
  decide +kernel
def t195289 : CertTree := (.conflictDup 0 4 6 10)
theorem t195289_ok : checkTreeNode 11 72 13 [1,4,9,12,0,3,7,11,6,2] [] [] t195289 = true := by
  decide +kernel
def t195288 : CertTree := (.dual 5 [(1,p 0xf24420c2104),(1,p 0x6922106)] [])
theorem t195288_ok : checkTreeNode 11 72 13 [1,4,9,0,0,3,7,11,6,2] [12] [] t195288 = true := by
  decide +kernel
def t195287 : CertTree := (.conflictDup 2 4 7 10)
theorem t195287_ok : checkTreeNode 11 72 13 [1,4,9,11,0,3,7,12,6,2] [] [] t195287 = true := by
  decide +kernel
def t195286 : CertTree := (.advance 1 3 t213886)
theorem t195286_ok : checkTreeNode 11 72 13 [1,4,9,11,12,3,7,0,6,2] [] [] t195286 = true := by
  dsimp only [t195286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213886_ok]
  decide +kernel
def t195285 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t195285_ok : checkTreeNode 11 72 13 [1,4,9,11,0,3,7,0,6,2] [12] [] t195285 = true := by
  decide +kernel
def t195284 : CertTree := (.branch false t213884 [(2,t213885)])
theorem t195284_ok : checkTreeNode 11 72 13 [1,4,0,12,7,3,11,9,6,2] [] [] t195284 = true := by
  dsimp only [t195284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213884_ok,t213885_ok]
  decide +kernel
def t195283 : CertTree := (.conflictDup 0 3 7 10)
theorem t195283_ok : checkTreeNode 11 72 13 [1,4,12,0,7,3,11,9,6,2] [] [] t195283 = true := by
  decide +kernel
def t195282 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t195282_ok : checkTreeNode 11 72 13 [1,4,0,0,7,3,11,9,6,2] [12] [] t195282 = true := by
  decide +kernel
def t195281 : CertTree := (.conflictDup 5 7 7 9)
theorem t195281_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,12,9,6,2] [] [] t195281 = true := by
  decide +kernel
def t195280 : CertTree := (.conflictDup 0 3 7 10)
theorem t195280_ok : checkTreeNode 11 72 13 [1,4,12,11,7,3,0,9,6,2] [] [] t195280 = true := by
  decide +kernel
def t195279 : CertTree := (.branch false t213881 [(2,t213882),(6,t213883)])
theorem t195279_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,0,9,6,2] [12] [] t195279 = true := by
  dsimp only [t195279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213881_ok,t213882_ok,t213883_ok]
  decide +kernel
def t195278 : CertTree := (.branch false t213878 [(2,t213879),(7,t213880)])
theorem t195278_ok : checkTreeNode 11 72 13 [1,4,0,11,7,3,9,0,6,2] [] [] t195278 = true := by
  dsimp only [t195278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213878_ok,t213879_ok,t213880_ok]
  decide +kernel
def t195277 : CertTree := (.branch false t213875 [(3,t213876),(7,t213877)])
theorem t195277_ok : checkTreeNode 11 72 13 [1,4,11,0,7,3,9,0,6,2] [] [] t195277 = true := by
  dsimp only [t195277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213875_ok,t213876_ok,t213877_ok]
  decide +kernel
def t195276 : CertTree := (.branch false t213873 [(2,t213874)])
theorem t195276_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,11,12,6,2] [] [] t195276 = true := by
  dsimp only [t195276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213873_ok,t213874_ok]
  decide +kernel
def t195275 : CertTree := (.conflictDup 2 4 4 7)
theorem t195275_ok : checkTreeNode 11 72 13 [1,4,12,9,7,3,11,0,6,2] [] [] t195275 = true := by
  decide +kernel
def t195274 : CertTree := (.branch false t213870 [(2,t213871),(7,t213872)])
theorem t195274_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,11,0,6,2] [12] [] t195274 = true := by
  dsimp only [t195274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213870_ok,t213871_ok,t213872_ok]
  decide +kernel
def t195273 : CertTree := (.branch false t213867 [(2,t213868),(6,t213869)])
theorem t195273_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,0,12,6,2] [11] [] t195273 = true := by
  dsimp only [t195273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213867_ok,t213868_ok,t213869_ok]
  decide +kernel
def t195272 : CertTree := (.branch false t213864 [(2,t213865),(7,t213866)])
theorem t195272_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,12,0,6,2] [11] [] t195272 = true := by
  dsimp only [t195272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213864_ok,t213865_ok,t213866_ok]
  decide +kernel
def t195271 : CertTree := (.conflictDup 1 3 3 5)
theorem t195271_ok : checkTreeNode 11 72 13 [1,4,12,9,7,3,0,0,6,2] [11] [] t195271 = true := by
  decide +kernel
def t195270 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195270_ok : checkTreeNode 11 72 13 [1,4,0,9,7,3,0,0,6,2] [12,11] [] t195270 = true := by
  decide +kernel
def t195269 : CertTree := (.advance 1 3 t213863)
theorem t195269_ok : checkTreeNode 11 72 13 [1,4,9,0,7,3,12,11,6,2] [] [] t195269 = true := by
  dsimp only [t195269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213863_ok]
  decide +kernel
def t195268 : CertTree := (.conflictDup 3 5 7 10)
theorem t195268_ok : checkTreeNode 11 72 13 [1,4,9,12,7,3,0,11,6,2] [] [] t195268 = true := by
  decide +kernel
def t195267 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t195267_ok : checkTreeNode 11 72 13 [1,4,9,0,7,3,0,11,6,2] [12] [] t195267 = true := by
  decide +kernel
def t195266 : CertTree := (.conflictDup 2 4 7 10)
theorem t195266_ok : checkTreeNode 11 72 13 [1,4,9,11,7,3,0,12,6,2] [] [] t195266 = true := by
  decide +kernel
def t195265 : CertTree := (.advance 1 3 t213862)
theorem t195265_ok : checkTreeNode 11 72 13 [1,4,9,11,7,3,12,0,6,2] [] [] t195265 = true := by
  dsimp only [t195265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213862_ok]
  decide +kernel
def t195264 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t195264_ok : checkTreeNode 11 72 13 [1,4,9,11,7,3,0,0,6,2] [12] [] t195264 = true := by
  decide +kernel
def t195263 : CertTree := (.conflictDup 0 3 7 10)
theorem t195263_ok : checkTreeNode 11 72 13 [1,4,12,7,11,3,10,9,6,2] [] [] t195263 = true := by
  decide +kernel
def t195262 : CertTree := (.advance 5 7 t213861)
theorem t195262_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,10,9,6,2] [12] [] t195262 = true := by
  dsimp only [t195262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213861_ok]
  decide +kernel
def t195261 : CertTree := (.conflictDup 4 6 7 9)
theorem t195261_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,10,9,6,2] [11] [] t195261 = true := by
  decide +kernel
def t195260 : CertTree := (.conflictDup 0 3 7 10)
theorem t195260_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,10,9,6,2] [11] [] t195260 = true := by
  decide +kernel
def t195259 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195259_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,10,9,6,2] [12,11] [] t195259 = true := by
  decide +kernel
def t195258 : CertTree := (.conflictDup 4 6 7 9)
theorem t195258_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,11,9,6,2] [10] [] t195258 = true := by
  decide +kernel
def t195257 : CertTree := (.conflictDup 0 3 7 10)
theorem t195257_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,11,9,6,2] [10] [] t195257 = true := by
  decide +kernel
def t195256 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195256_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,11,9,6,2] [12,10] [] t195256 = true := by
  decide +kernel
def t195255 : CertTree := (.conflictDup 5 7 7 9)
theorem t195255_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,12,9,6,2] [10] [] t195255 = true := by
  decide +kernel
def t195254 : CertTree := (.conflictDup 0 3 7 10)
theorem t195254_ok : checkTreeNode 11 72 13 [1,4,12,7,11,3,0,9,6,2] [10] [] t195254 = true := by
  decide +kernel
def t195253 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195253_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,0,9,6,2] [12,10] [] t195253 = true := by
  decide +kernel
def t195252 : CertTree := (.advance 4 6 t213860)
theorem t195252_ok : checkTreeNode 11 72 13 [1,4,0,7,10,3,9,0,6,2] [11] [] t195252 = true := by
  dsimp only [t195252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213860_ok]
  decide +kernel
def t195251 : CertTree := (.branch false t213857 [(4,t213858),(7,t213859)])
theorem t195251_ok : checkTreeNode 11 72 13 [1,4,10,7,0,3,9,0,6,2] [11] [] t195251 = true := by
  dsimp only [t195251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213857_ok,t213858_ok,t213859_ok]
  decide +kernel
def t195250 : CertTree := (.branch false t213854 [(2,t213855),(4,t213856)])
theorem t195250_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,9,11,6,2] [10] [] t195250 = true := by
  dsimp only [t195250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213854_ok,t213855_ok,t213856_ok]
  decide +kernel
def t195249 : CertTree := (.branch false t213851 [(2,t213852),(7,t213853)])
theorem t195249_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,9,0,6,2] [10] [] t195249 = true := by
  dsimp only [t195249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213851_ok,t213852_ok,t213853_ok]
  decide +kernel
def t195248 : CertTree := (.branch false t213848 [(4,t213849),(7,t213850)])
theorem t195248_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,9,0,6,2] [10] [] t195248 = true := by
  dsimp only [t195248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213848_ok,t213849_ok,t213850_ok]
  decide +kernel
def t195247 : CertTree := (.advance 5 7 t213847)
theorem t195247_ok : checkTreeNode 11 72 13 [1,4,0,7,9,3,10,0,6,2] [11] [] t195247 = true := by
  dsimp only [t195247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213847_ok]
  decide +kernel
def t195246 : CertTree := (.branch false t213844 [(2,t213845),(7,t213846)])
theorem t195246_ok : checkTreeNode 11 72 13 [1,4,0,7,9,3,11,0,6,2] [10] [] t195246 = true := by
  dsimp only [t195246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213844_ok,t213845_ok,t213846_ok]
  decide +kernel
def t195245 : CertTree := (.branch false t213842 [(2,t213843)])
theorem t195245_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,11,10,6,2] [9] [] t195245 = true := by
  dsimp only [t195245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213842_ok,t213843_ok]
  decide +kernel
def t195244 : CertTree := (.conflictDup 1 3 7 9)
theorem t195244_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,11,10,6,2] [9] [] t195244 = true := by
  decide +kernel
def t195243 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195243_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,11,10,6,2] [12,9] [] t195243 = true := by
  decide +kernel
def t195242 : CertTree := (.conflictDup 3 5 7 10)
theorem t195242_ok : checkTreeNode 11 72 13 [1,4,0,7,12,3,10,11,6,2] [9] [] t195242 = true := by
  decide +kernel
def t195241 : CertTree := (.conflictDup 2 4 7 10)
theorem t195241_ok : checkTreeNode 11 72 13 [1,4,12,7,0,3,10,11,6,2] [9] [] t195241 = true := by
  decide +kernel
def t195240 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195240_ok : checkTreeNode 11 72 13 [1,4,0,7,0,3,10,11,6,2] [12,9] [] t195240 = true := by
  decide +kernel
def t195239 : CertTree := (.conflictDup 3 5 7 9)
theorem t195239_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,10,12,6,2] [9] [] t195239 = true := by
  decide +kernel
def t195238 : CertTree := (.conflictDup 0 4 4 7)
theorem t195238_ok : checkTreeNode 11 72 13 [1,4,12,7,11,3,10,0,6,2] [9] [] t195238 = true := by
  decide +kernel
def t195237 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195237_ok : checkTreeNode 11 72 13 [1,4,0,7,11,3,10,0,6,2] [12,9] [] t195237 = true := by
  decide +kernel
def t195236 : CertTree := (.conflictDup 2 4 7 9)
theorem t195236_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,10,12,6,2] [9] [] t195236 = true := by
  decide +kernel
def t195235 : CertTree := (.conflictDup 1 3 4 6)
theorem t195235_ok : checkTreeNode 11 72 13 [1,4,11,7,12,3,10,0,6,2] [9] [] t195235 = true := by
  decide +kernel
def t195234 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t195234_ok : checkTreeNode 11 72 13 [1,4,11,7,0,3,10,0,6,2] [12,9] [] t195234 = true := by
  decide +kernel
def t195233 : CertTree := (.conflictDup 3 6 7 10)
theorem t195233_ok : checkTreeNode 11 72 13 [1,4,0,7,10,3,11,12,6,2] [9] [] t195233 = true := by
  decide +kernel
def t195232 : CertTree := (.conflictDup 0 4 4 7)
theorem t195232_ok : checkTreeNode 11 72 13 [1,4,12,7,10,3,11,0,6,2] [9] [] t195232 = true := by
  decide +kernel
def t195231 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195231_ok : checkTreeNode 11 72 13 [1,4,0,7,10,3,11,0,6,2] [12,9] [] t195231 = true := by
  decide +kernel
def t195230 : CertTree := (.advance 5 7 t213841)
theorem t195230_ok : checkTreeNode 11 72 13 [1,4,7,9,0,3,10,0,6,2] [] [] t195230 = true := by
  dsimp only [t195230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213841_ok]
  decide +kernel
def t195229 : CertTree := (.advance 4 6 t213840)
theorem t195229_ok : checkTreeNode 11 72 13 [1,4,7,9,10,3,0,0,6,2] [] [] t195229 = true := by
  dsimp only [t195229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213840_ok]
  decide +kernel
def t166535 : CertTree := (.conflictDup 3 6 6 10)
theorem t166535_ok : checkTreeNode 11 72 12 [1,4,0,10,11,3,9,7,6,2] [] [] t166535 = true := by
  decide +kernel
def t166534 : CertTree := (.conflictDup 1 3 7 10)
theorem t166534_ok : checkTreeNode 11 72 12 [1,4,11,10,0,3,9,7,6,2] [] [] t166534 = true := by
  decide +kernel
def t166533 : CertTree := (.dual 3 [(1,p 0x314a1c318818c2)] [])
theorem t166533_ok : checkTreeNode 11 72 12 [1,4,0,10,0,3,9,7,6,2] [11] [] t166533 = true := by
  decide +kernel
def t166532 : CertTree := (.advance 4 6 t195315)
theorem t166532_ok : checkTreeNode 11 72 12 [1,4,0,10,9,3,11,7,6,2] [] [] t166532 = true := by
  dsimp only [t166532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195315_ok]
  decide +kernel
def t166531 : CertTree := (.conflictDup 1 3 7 10)
theorem t166531_ok : checkTreeNode 11 72 12 [1,4,11,10,9,3,0,7,6,2] [] [] t166531 = true := by
  decide +kernel
def t166530 : CertTree := (.dual 4 [(1,p 0x1e39cc1c318818c2),(1,p 0x3c739818c6)] [])
theorem t166530_ok : checkTreeNode 11 72 12 [1,4,0,10,9,3,0,7,6,2] [11] [] t166530 = true := by
  decide +kernel
def t166529 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t166529_ok : checkTreeNode 11 72 12 [1,4,0,9,0,3,11,7,6,2] [10] [] t166529 = true := by
  decide +kernel
def t166528 : CertTree := (.branch false t195312 [(2,t195313),(6,t195314)])
theorem t166528_ok : checkTreeNode 11 72 12 [1,4,0,9,11,3,0,7,6,2] [10] [] t166528 = true := by
  dsimp only [t166528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195312_ok,t195313_ok,t195314_ok]
  decide +kernel
def t166527 : CertTree := (.conflictDup 1 3 7 10)
theorem t166527_ok : checkTreeNode 11 72 12 [1,4,11,9,0,3,0,7,6,2] [10] [] t166527 = true := by
  decide +kernel
def t166526 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166526_ok : checkTreeNode 11 72 12 [1,4,0,9,0,3,0,7,6,2] [11,10] [] t166526 = true := by
  decide +kernel
def t166525 : CertTree := (.branch false t195309 [(2,t195310),(3,t195311)])
theorem t166525_ok : checkTreeNode 11 72 12 [1,4,0,0,11,3,7,9,6,2] [] [] t166525 = true := by
  dsimp only [t166525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195309_ok,t195310_ok,t195311_ok]
  decide +kernel
def t166524 : CertTree := (.branch false t195306 [(2,t195307),(4,t195308)])
theorem t166524_ok : checkTreeNode 11 72 12 [1,4,0,11,0,3,7,9,6,2] [] [] t166524 = true := by
  dsimp only [t166524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195306_ok,t195307_ok,t195308_ok]
  decide +kernel
def t166523 : CertTree := (.conflictDup 1 3 7 9)
theorem t166523_ok : checkTreeNode 11 72 12 [1,4,11,0,0,3,7,9,6,2] [] [] t166523 = true := by
  decide +kernel
def t166522 : CertTree := (.dual 10000 [(682,p 0x34d24418820c2),(454,p 0x34d24418818c2),(1591,p 0x1a58e18c4),(228,p 0x1a48e18c4),(227,p 0x162108)] [])
theorem t166522_ok : checkTreeNode 11 72 12 [1,4,0,0,0,3,7,9,6,2] [11] [] t166522 = true := by
  decide +kernel
def t166521 : CertTree := (.conflictDup 4 7 7 10)
theorem t166521_ok : checkTreeNode 11 72 12 [1,4,0,0,9,3,7,11,6,2] [] [] t166521 = true := by
  decide +kernel
def t166520 : CertTree := (.advance 4 6 t195305)
theorem t166520_ok : checkTreeNode 11 72 12 [1,4,0,11,9,3,7,0,6,2] [] [] t166520 = true := by
  dsimp only [t166520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195305_ok]
  decide +kernel
def t166519 : CertTree := (.advance 4 6 t195304)
theorem t166519_ok : checkTreeNode 11 72 12 [1,4,11,0,9,3,7,0,6,2] [] [] t166519 = true := by
  dsimp only [t166519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195304_ok]
  decide +kernel
def t166518 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t166518_ok : checkTreeNode 11 72 12 [1,4,0,0,9,3,7,0,6,2] [11] [] t166518 = true := by
  decide +kernel
def t166517 : CertTree := (.branch false t195301 [(2,t195302),(4,t195303)])
theorem t166517_ok : checkTreeNode 11 72 12 [1,4,0,9,0,3,7,11,6,2] [] [] t166517 = true := by
  dsimp only [t166517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195301_ok,t195302_ok,t195303_ok]
  decide +kernel
def t166516 : CertTree := (.branch false t195298 [(2,t195299),(7,t195300)])
theorem t166516_ok : checkTreeNode 11 72 12 [1,4,0,9,11,3,7,0,6,2] [] [] t166516 = true := by
  dsimp only [t166516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195298_ok,t195299_ok,t195300_ok]
  decide +kernel
def t166515 : CertTree := (.branch false t195295 [(4,t195296),(7,t195297)])
theorem t166515_ok : checkTreeNode 11 72 12 [1,4,11,9,0,3,7,0,6,2] [] [] t166515 = true := by
  dsimp only [t166515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195295_ok,t195296_ok,t195297_ok]
  decide +kernel
def t166514 : CertTree := (.branch false t195291 [(2,t195292),(4,t195293),(7,t195294)])
theorem t166514_ok : checkTreeNode 11 72 12 [1,4,0,9,0,3,7,0,6,2] [11] [] t166514 = true := by
  dsimp only [t166514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195291_ok,t195292_ok,t195293_ok,t195294_ok]
  decide +kernel
def t166513 : CertTree := (.branch false t195288 [(3,t195289),(4,t195290)])
theorem t166513_ok : checkTreeNode 11 72 12 [1,4,9,0,0,3,7,11,6,2] [] [] t166513 = true := by
  dsimp only [t166513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195288_ok,t195289_ok,t195290_ok]
  decide +kernel
def t166512 : CertTree := (.conflictDup 0 3 4 6)
theorem t166512_ok : checkTreeNode 11 72 12 [1,4,9,0,11,3,7,0,6,2] [] [] t166512 = true := by
  decide +kernel
def t166511 : CertTree := (.branch false t195285 [(4,t195286),(7,t195287)])
theorem t166511_ok : checkTreeNode 11 72 12 [1,4,9,11,0,3,7,0,6,2] [] [] t166511 = true := by
  dsimp only [t166511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195285_ok,t195286_ok,t195287_ok]
  decide +kernel
def t166510 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t166510_ok : checkTreeNode 11 72 12 [1,4,9,0,0,3,7,0,6,2] [11] [] t166510 = true := by
  decide +kernel
def t166509 : CertTree := (.branch false t195282 [(2,t195283),(3,t195284)])
theorem t166509_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,11,9,6,2] [] [] t166509 = true := by
  dsimp only [t166509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195282_ok,t195283_ok,t195284_ok]
  decide +kernel
def t166508 : CertTree := (.branch false t195279 [(2,t195280),(6,t195281)])
theorem t166508_ok : checkTreeNode 11 72 12 [1,4,0,11,7,3,0,9,6,2] [] [] t166508 = true := by
  dsimp only [t166508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195279_ok,t195280_ok,t195281_ok]
  decide +kernel
def t166507 : CertTree := (.conflictDup 1 3 7 9)
theorem t166507_ok : checkTreeNode 11 72 12 [1,4,11,0,7,3,0,9,6,2] [] [] t166507 = true := by
  decide +kernel
def t166506 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t166506_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,0,9,6,2] [11] [] t166506 = true := by
  decide +kernel
def t166505 : CertTree := (.conflictDup 4 7 7 10)
theorem t166505_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,9,11,6,2] [] [] t166505 = true := by
  decide +kernel
def t166504 : CertTree := (.advance 5 7 t195278)
theorem t166504_ok : checkTreeNode 11 72 12 [1,4,0,11,7,3,9,0,6,2] [] [] t166504 = true := by
  dsimp only [t166504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195278_ok]
  decide +kernel
def t166503 : CertTree := (.advance 5 7 t195277)
theorem t166503_ok : checkTreeNode 11 72 12 [1,4,11,0,7,3,9,0,6,2] [] [] t166503 = true := by
  dsimp only [t166503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195277_ok]
  decide +kernel
def t166502 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t166502_ok : checkTreeNode 11 72 12 [1,4,0,0,7,3,9,0,6,2] [11] [] t166502 = true := by
  decide +kernel
def t166501 : CertTree := (.conflictDup 3 6 7 10)
theorem t166501_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,0,11,6,2] [] [] t166501 = true := by
  decide +kernel
def t166500 : CertTree := (.branch false t195274 [(2,t195275),(7,t195276)])
theorem t166500_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,11,0,6,2] [] [] t166500 = true := by
  dsimp only [t166500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195274_ok,t195275_ok,t195276_ok]
  decide +kernel
def t166499 : CertTree := (.conflictDup 0 3 3 5)
theorem t166499_ok : checkTreeNode 11 72 12 [1,4,11,9,7,3,0,0,6,2] [] [] t166499 = true := by
  decide +kernel
def t166498 : CertTree := (.branch false t195270 [(2,t195271),(6,t195272),(7,t195273)])
theorem t166498_ok : checkTreeNode 11 72 12 [1,4,0,9,7,3,0,0,6,2] [11] [] t166498 = true := by
  dsimp only [t166498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195270_ok,t195271_ok,t195272_ok,t195273_ok]
  decide +kernel
def t166497 : CertTree := (.branch false t195267 [(3,t195268),(6,t195269)])
theorem t166497_ok : checkTreeNode 11 72 12 [1,4,9,0,7,3,0,11,6,2] [] [] t166497 = true := by
  dsimp only [t166497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195267_ok,t195268_ok,t195269_ok]
  decide +kernel
def t166496 : CertTree := (.conflictDup 0 3 5 7)
theorem t166496_ok : checkTreeNode 11 72 12 [1,4,9,0,7,3,11,0,6,2] [] [] t166496 = true := by
  decide +kernel
def t166495 : CertTree := (.branch false t195264 [(6,t195265),(7,t195266)])
theorem t166495_ok : checkTreeNode 11 72 12 [1,4,9,11,7,3,0,0,6,2] [] [] t166495 = true := by
  dsimp only [t166495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195264_ok,t195265_ok,t195266_ok]
  decide +kernel
def t166494 : CertTree := (.dual 2 [(1,p 0x113c73982908)] [])
theorem t166494_ok : checkTreeNode 11 72 12 [1,4,9,0,7,3,0,0,6,2] [11] [] t166494 = true := by
  decide +kernel
def t166493 : CertTree := (.branch false t195262 [(2,t195263)])
theorem t166493_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,10,9,6,2] [] [] t166493 = true := by
  dsimp only [t166493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195262_ok,t195263_ok]
  decide +kernel
def t166492 : CertTree := (.conflictDup 1 3 7 9)
theorem t166492_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,10,9,6,2] [] [] t166492 = true := by
  decide +kernel
def t166491 : CertTree := (.branch false t195259 [(2,t195260),(4,t195261)])
theorem t166491_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,10,9,6,2] [11] [] t166491 = true := by
  dsimp only [t166491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195259_ok,t195260_ok,t195261_ok]
  decide +kernel
def t166490 : CertTree := (.branch false t195256 [(2,t195257),(4,t195258)])
theorem t166490_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,11,9,6,2] [10] [] t166490 = true := by
  dsimp only [t166490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195256_ok,t195257_ok,t195258_ok]
  decide +kernel
def t166489 : CertTree := (.branch false t195253 [(2,t195254),(6,t195255)])
theorem t166489_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,0,9,6,2] [10] [] t166489 = true := by
  dsimp only [t166489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195253_ok,t195254_ok,t195255_ok]
  decide +kernel
def t166488 : CertTree := (.conflictDup 1 3 7 9)
theorem t166488_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,0,9,6,2] [10] [] t166488 = true := by
  decide +kernel
def t166487 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166487_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,0,9,6,2] [11,10] [] t166487 = true := by
  decide +kernel
def t166486 : CertTree := (.conflictDup 3 5 7 10)
theorem t166486_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,9,10,6,2] [] [] t166486 = true := by
  decide +kernel
def t166485 : CertTree := (.conflictDup 2 4 7 10)
theorem t166485_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,9,10,6,2] [] [] t166485 = true := by
  decide +kernel
def t166484 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t166484_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,9,10,6,2] [11] [] t166484 = true := by
  decide +kernel
def t166483 : CertTree := (.conflictDup 3 5 7 9)
theorem t166483_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,9,11,6,2] [] [] t166483 = true := by
  decide +kernel
def t166482 : CertTree := (.conflictDup 1 4 4 7)
theorem t166482_ok : checkTreeNode 11 72 12 [1,4,11,7,10,3,9,0,6,2] [] [] t166482 = true := by
  decide +kernel
def t166481 : CertTree := (.advance 5 7 t195252)
theorem t166481_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,9,0,6,2] [11] [] t166481 = true := by
  dsimp only [t166481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195252_ok]
  decide +kernel
def t166480 : CertTree := (.conflictDup 2 4 7 9)
theorem t166480_ok : checkTreeNode 11 72 12 [1,4,10,7,0,3,9,11,6,2] [] [] t166480 = true := by
  decide +kernel
def t166479 : CertTree := (.conflictDup 1 3 4 6)
theorem t166479_ok : checkTreeNode 11 72 12 [1,4,10,7,11,3,9,0,6,2] [] [] t166479 = true := by
  decide +kernel
def t166478 : CertTree := (.advance 5 7 t195251)
theorem t166478_ok : checkTreeNode 11 72 12 [1,4,10,7,0,3,9,0,6,2] [11] [] t166478 = true := by
  dsimp only [t166478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195251_ok]
  decide +kernel
def t166477 : CertTree := (.advance 5 7 t195250)
theorem t166477_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,9,11,6,2] [10] [] t166477 = true := by
  dsimp only [t166477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195250_ok]
  decide +kernel
def t166476 : CertTree := (.advance 5 7 t195249)
theorem t166476_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,9,0,6,2] [10] [] t166476 = true := by
  dsimp only [t166476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195249_ok]
  decide +kernel
def t166475 : CertTree := (.advance 5 7 t195248)
theorem t166475_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,9,0,6,2] [10] [] t166475 = true := by
  dsimp only [t166475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195248_ok]
  decide +kernel
def t166474 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166474_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,9,0,6,2] [11,10] [] t166474 = true := by
  decide +kernel
def t166473 : CertTree := (.conflictDup 3 6 7 10)
theorem t166473_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,10,11,6,2] [] [] t166473 = true := by
  decide +kernel
def t166472 : CertTree := (.conflictDup 1 4 4 7)
theorem t166472_ok : checkTreeNode 11 72 12 [1,4,11,7,9,3,10,0,6,2] [] [] t166472 = true := by
  decide +kernel
def t166471 : CertTree := (.advance 4 6 t195247)
theorem t166471_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,10,0,6,2] [11] [] t166471 = true := by
  dsimp only [t166471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195247_ok]
  decide +kernel
def t166470 : CertTree := (.conflictDup 3 6 7 10)
theorem t166470_ok : checkTreeNode 11 72 12 [1,4,10,7,9,3,0,11,6,2] [] [] t166470 = true := by
  decide +kernel
def t166469 : CertTree := (.conflictDup 1 3 5 7)
theorem t166469_ok : checkTreeNode 11 72 12 [1,4,10,7,9,3,11,0,6,2] [] [] t166469 = true := by
  decide +kernel
def t166468 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t166468_ok : checkTreeNode 11 72 12 [1,4,10,7,9,3,0,0,6,2] [11] [] t166468 = true := by
  decide +kernel
def t166467 : CertTree := (.conflictDup 3 6 7 10)
theorem t166467_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,0,11,6,2] [10] [] t166467 = true := by
  decide +kernel
def t166466 : CertTree := (.advance 4 6 t195246)
theorem t166466_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,11,0,6,2] [10] [] t166466 = true := by
  dsimp only [t166466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195246_ok]
  decide +kernel
def t166465 : CertTree := (.conflictDup 0 3 3 5)
theorem t166465_ok : checkTreeNode 11 72 12 [1,4,11,7,9,3,0,0,6,2] [10] [] t166465 = true := by
  decide +kernel
def t166464 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t166464_ok : checkTreeNode 11 72 12 [1,4,0,7,9,3,0,0,6,2] [11,10] [] t166464 = true := by
  decide +kernel
def t166463 : CertTree := (.branch false t195243 [(2,t195244),(4,t195245)])
theorem t166463_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,11,10,6,2] [9] [] t166463 = true := by
  dsimp only [t166463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195243_ok,t195244_ok,t195245_ok]
  decide +kernel
def t166462 : CertTree := (.conflictDup 3 5 7 10)
theorem t166462_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,0,10,6,2] [9] [] t166462 = true := by
  decide +kernel
def t166461 : CertTree := (.conflictDup 2 4 7 10)
theorem t166461_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,0,10,6,2] [9] [] t166461 = true := by
  decide +kernel
def t166460 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166460_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,0,10,6,2] [11,9] [] t166460 = true := by
  decide +kernel
def t166459 : CertTree := (.branch false t195240 [(2,t195241),(4,t195242)])
theorem t166459_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,10,11,6,2] [9] [] t166459 = true := by
  dsimp only [t166459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195240_ok,t195241_ok,t195242_ok]
  decide +kernel
def t166458 : CertTree := (.branch false t195237 [(2,t195238),(7,t195239)])
theorem t166458_ok : checkTreeNode 11 72 12 [1,4,0,7,11,3,10,0,6,2] [9] [] t166458 = true := by
  dsimp only [t166458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195237_ok,t195238_ok,t195239_ok]
  decide +kernel
def t166457 : CertTree := (.branch false t195234 [(4,t195235),(7,t195236)])
theorem t166457_ok : checkTreeNode 11 72 12 [1,4,11,7,0,3,10,0,6,2] [9] [] t166457 = true := by
  dsimp only [t166457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195234_ok,t195235_ok,t195236_ok]
  decide +kernel
def t166456 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166456_ok : checkTreeNode 11 72 12 [1,4,0,7,0,3,10,0,6,2] [11,9] [] t166456 = true := by
  decide +kernel
def t166455 : CertTree := (.conflictDup 3 5 7 9)
theorem t166455_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,0,11,6,2] [9] [] t166455 = true := by
  decide +kernel
def t166454 : CertTree := (.branch false t195231 [(2,t195232),(7,t195233)])
theorem t166454_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,11,0,6,2] [9] [] t166454 = true := by
  dsimp only [t166454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195231_ok,t195232_ok,t195233_ok]
  decide +kernel
def t166453 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x89e39cc)] [])
theorem t166453_ok : checkTreeNode 11 72 12 [1,4,11,7,10,3,0,0,6,2] [9] [] t166453 = true := by
  decide +kernel
def t166452 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t166452_ok : checkTreeNode 11 72 12 [1,4,0,7,10,3,0,0,6,2] [11,9] [] t166452 = true := by
  decide +kernel
def t166451 : CertTree := (.advance 0 3 t195230)
theorem t166451_ok : checkTreeNode 11 72 12 [1,4,7,9,0,3,10,0,6,2] [] [] t166451 = true := by
  dsimp only [t166451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195230_ok]
  decide +kernel
def t166450 : CertTree := (.advance 0 3 t195229)
theorem t166450_ok : checkTreeNode 11 72 12 [1,4,7,9,10,3,0,0,6,2] [] [] t166450 = true := by
  dsimp only [t166450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195229_ok]
  decide +kernel
def t129969 : CertTree := (.conflictDup 4 6 7 9)
theorem t129969_ok : checkTreeNode 11 72 11 [1,4,0,0,10,3,9,7,6,2] [] [] t129969 = true := by
  decide +kernel
def t129968 : CertTree := (.branch false t166533 [(2,t166534),(4,t166535)])
theorem t129968_ok : checkTreeNode 11 72 11 [1,4,0,10,0,3,9,7,6,2] [] [] t129968 = true := by
  dsimp only [t129968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166533_ok,t166534_ok,t166535_ok]
  decide +kernel
def t129967 : CertTree := (.conflictDup 0 3 7 10)
theorem t129967_ok : checkTreeNode 11 72 11 [1,4,10,0,0,3,9,7,6,2] [] [] t129967 = true := by
  decide +kernel
def t129966 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t129966_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,9,7,6,2] [10] [] t129966 = true := by
  decide +kernel
def t129965 : CertTree := (.conflictDup 5 7 7 9)
theorem t129965_ok : checkTreeNode 11 72 11 [1,4,0,0,9,3,10,7,6,2] [] [] t129965 = true := by
  decide +kernel
def t129964 : CertTree := (.branch false t166530 [(2,t166531),(6,t166532)])
theorem t129964_ok : checkTreeNode 11 72 11 [1,4,0,10,9,3,0,7,6,2] [] [] t129964 = true := by
  dsimp only [t129964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166530_ok,t166531_ok,t166532_ok]
  decide +kernel
def t129963 : CertTree := (.conflictDup 0 3 7 10)
theorem t129963_ok : checkTreeNode 11 72 11 [1,4,10,0,9,3,0,7,6,2] [] [] t129963 = true := by
  decide +kernel
def t129962 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t129962_ok : checkTreeNode 11 72 11 [1,4,0,0,9,3,0,7,6,2] [10] [] t129962 = true := by
  decide +kernel
def t129961 : CertTree := (.conflictDup 5 7 7 9)
theorem t129961_ok : checkTreeNode 11 72 11 [1,4,0,9,0,3,10,7,6,2] [] [] t129961 = true := by
  decide +kernel
def t129960 : CertTree := (.conflictDup 4 6 7 9)
theorem t129960_ok : checkTreeNode 11 72 11 [1,4,0,9,10,3,0,7,6,2] [] [] t129960 = true := by
  decide +kernel
def t129959 : CertTree := (.conflictDup 0 3 7 10)
theorem t129959_ok : checkTreeNode 11 72 11 [1,4,10,9,0,3,0,7,6,2] [] [] t129959 = true := by
  decide +kernel
def t129958 : CertTree := (.branch false t166526 [(2,t166527),(4,t166528),(6,t166529)])
theorem t129958_ok : checkTreeNode 11 72 11 [1,4,0,9,0,3,0,7,6,2] [10] [] t129958 = true := by
  dsimp only [t129958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166526_ok,t166527_ok,t166528_ok,t166529_ok]
  decide +kernel
def t129957 : CertTree := (.branch false t166522 [(2,t166523),(3,t166524),(4,t166525)])
theorem t129957_ok : checkTreeNode 11 72 11 [1,4,0,0,0,3,7,9,6,2] [] [] t129957 = true := by
  dsimp only [t129957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166522_ok,t166523_ok,t166524_ok,t166525_ok]
  decide +kernel
def t129956 : CertTree := (.branch false t166518 [(2,t166519),(3,t166520),(7,t166521)])
theorem t129956_ok : checkTreeNode 11 72 11 [1,4,0,0,9,3,7,0,6,2] [] [] t129956 = true := by
  dsimp only [t129956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166518_ok,t166519_ok,t166520_ok,t166521_ok]
  decide +kernel
def t129955 : CertTree := (.branch false t166514 [(2,t166515),(4,t166516),(7,t166517)])
theorem t129955_ok : checkTreeNode 11 72 11 [1,4,0,9,0,3,7,0,6,2] [] [] t129955 = true := by
  dsimp only [t129955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166514_ok,t166515_ok,t166516_ok,t166517_ok]
  decide +kernel
def t129954 : CertTree := (.branch false t166510 [(3,t166511),(4,t166512),(7,t166513)])
theorem t129954_ok : checkTreeNode 11 72 11 [1,4,9,0,0,3,7,0,6,2] [] [] t129954 = true := by
  dsimp only [t129954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166510_ok,t166511_ok,t166512_ok,t166513_ok]
  decide +kernel
def t129953 : CertTree := (.branch false t166506 [(2,t166507),(3,t166508),(6,t166509)])
theorem t129953_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,0,9,6,2] [] [] t129953 = true := by
  dsimp only [t129953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166506_ok,t166507_ok,t166508_ok,t166509_ok]
  decide +kernel
def t129952 : CertTree := (.branch false t166502 [(2,t166503),(3,t166504),(7,t166505)])
theorem t129952_ok : checkTreeNode 11 72 11 [1,4,0,0,7,3,9,0,6,2] [] [] t129952 = true := by
  dsimp only [t129952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166502_ok,t166503_ok,t166504_ok,t166505_ok]
  decide +kernel
def t129951 : CertTree := (.branch false t166498 [(2,t166499),(6,t166500),(7,t166501)])
theorem t129951_ok : checkTreeNode 11 72 11 [1,4,0,9,7,3,0,0,6,2] [] [] t129951 = true := by
  dsimp only [t129951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166498_ok,t166499_ok,t166500_ok,t166501_ok]
  decide +kernel
def t129950 : CertTree := (.branch false t166494 [(3,t166495),(6,t166496),(7,t166497)])
theorem t129950_ok : checkTreeNode 11 72 11 [1,4,9,0,7,3,0,0,6,2] [] [] t129950 = true := by
  dsimp only [t129950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166494_ok,t166495_ok,t166496_ok,t166497_ok]
  decide +kernel
def t129949 : CertTree := (.branch false t166491 [(2,t166492),(4,t166493)])
theorem t129949_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,10,9,6,2] [] [] t129949 = true := by
  dsimp only [t129949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166491_ok,t166492_ok,t166493_ok]
  decide +kernel
def t129948 : CertTree := (.conflictDup 3 5 7 10)
theorem t129948_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,0,9,6,2] [] [] t129948 = true := by
  decide +kernel
def t129947 : CertTree := (.conflictDup 2 4 7 10)
theorem t129947_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,0,9,6,2] [] [] t129947 = true := by
  decide +kernel
def t129946 : CertTree := (.branch false t166487 [(2,t166488),(4,t166489),(6,t166490)])
theorem t129946_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,0,9,6,2] [10] [] t129946 = true := by
  dsimp only [t129946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166487_ok,t166488_ok,t166489_ok,t166490_ok]
  decide +kernel
def t129945 : CertTree := (.branch false t166484 [(2,t166485),(4,t166486)])
theorem t129945_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,9,10,6,2] [] [] t129945 = true := by
  dsimp only [t129945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166484_ok,t166485_ok,t166486_ok]
  decide +kernel
def t129944 : CertTree := (.branch false t166481 [(2,t166482),(7,t166483)])
theorem t129944_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,9,0,6,2] [] [] t129944 = true := by
  dsimp only [t129944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166481_ok,t166482_ok,t166483_ok]
  decide +kernel
def t129943 : CertTree := (.branch false t166478 [(4,t166479),(7,t166480)])
theorem t129943_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,9,0,6,2] [] [] t129943 = true := by
  dsimp only [t129943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166478_ok,t166479_ok,t166480_ok]
  decide +kernel
def t129942 : CertTree := (.branch false t166474 [(2,t166475),(4,t166476),(7,t166477)])
theorem t129942_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,9,0,6,2] [10] [] t129942 = true := by
  dsimp only [t129942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166474_ok,t166475_ok,t166476_ok,t166477_ok]
  decide +kernel
def t129941 : CertTree := (.conflictDup 3 5 7 9)
theorem t129941_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,0,10,6,2] [] [] t129941 = true := by
  decide +kernel
def t129940 : CertTree := (.branch false t166471 [(2,t166472),(7,t166473)])
theorem t129940_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,10,0,6,2] [] [] t129940 = true := by
  dsimp only [t129940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166471_ok,t166472_ok,t166473_ok]
  decide +kernel
def t129939 : CertTree := (.branch false t166468 [(6,t166469),(7,t166470)])
theorem t129939_ok : checkTreeNode 11 72 11 [1,4,10,7,9,3,0,0,6,2] [] [] t129939 = true := by
  dsimp only [t129939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166468_ok,t166469_ok,t166470_ok]
  decide +kernel
def t129938 : CertTree := (.branch false t166464 [(2,t166465),(6,t166466),(7,t166467)])
theorem t129938_ok : checkTreeNode 11 72 11 [1,4,0,7,9,3,0,0,6,2] [10] [] t129938 = true := by
  dsimp only [t129938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166464_ok,t166465_ok,t166466_ok,t166467_ok]
  decide +kernel
def t129937 : CertTree := (.conflictDup 2 4 7 9)
theorem t129937_ok : checkTreeNode 11 72 11 [1,4,9,7,0,3,0,10,6,2] [] [] t129937 = true := by
  decide +kernel
def t129936 : CertTree := (.conflictDup 1 3 5 7)
theorem t129936_ok : checkTreeNode 11 72 11 [1,4,9,7,0,3,10,0,6,2] [] [] t129936 = true := by
  decide +kernel
def t129935 : CertTree := (.conflictDup 1 3 4 6)
theorem t129935_ok : checkTreeNode 11 72 11 [1,4,9,7,10,3,0,0,6,2] [] [] t129935 = true := by
  decide +kernel
def t129934 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t129934_ok : checkTreeNode 11 72 11 [1,4,9,7,0,3,0,0,6,2] [10] [] t129934 = true := by
  decide +kernel
def t129933 : CertTree := (.branch false t166460 [(2,t166461),(4,t166462),(6,t166463)])
theorem t129933_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,0,10,6,2] [9] [] t129933 = true := by
  dsimp only [t129933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166460_ok,t166461_ok,t166462_ok,t166463_ok]
  decide +kernel
def t129932 : CertTree := (.branch false t166456 [(2,t166457),(4,t166458),(7,t166459)])
theorem t129932_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,10,0,6,2] [9] [] t129932 = true := by
  dsimp only [t129932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166456_ok,t166457_ok,t166458_ok,t166459_ok]
  decide +kernel
def t129931 : CertTree := (.branch false t166452 [(2,t166453),(6,t166454),(7,t166455)])
theorem t129931_ok : checkTreeNode 11 72 11 [1,4,0,7,10,3,0,0,6,2] [9] [] t129931 = true := by
  dsimp only [t129931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166452_ok,t166453_ok,t166454_ok,t166455_ok]
  decide +kernel
def t129930 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t129930_ok : checkTreeNode 11 72 11 [1,4,10,7,0,3,0,0,6,2] [9] [] t129930 = true := by
  decide +kernel
def t129929 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t129929_ok : checkTreeNode 11 72 11 [1,4,0,7,0,3,0,0,6,2] [10,9] [] t129929 = true := by
  decide +kernel
def t129928 : CertTree := (.dual 1 [(1,p 0x162108)] [])
theorem t129928_ok : checkTreeNode 11 72 11 [1,4,7,0,0,3,10,9,6,2] [] [] t129928 = true := by
  decide +kernel
def t129927 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t129927_ok : checkTreeNode 11 72 11 [1,4,7,0,10,3,0,9,6,2] [] [] t129927 = true := by
  decide +kernel
def t129926 : CertTree := (.conflictDup 2 4 7 10)
theorem t129926_ok : checkTreeNode 11 72 11 [1,4,7,10,0,3,0,9,6,2] [] [] t129926 = true := by
  decide +kernel
def t129925 : CertTree := (.dual 8 [(1,p 0x111ce61a58a41842082102),(1,p 0x4473986922106),(2,p 0x739c294a)] [])
theorem t129925_ok : checkTreeNode 11 72 11 [1,4,7,0,0,3,0,9,6,2] [10] [] t129925 = true := by
  decide +kernel
def t129924 : CertTree := (.conflictDup 2 4 7 9)
theorem t129924_ok : checkTreeNode 11 72 11 [1,4,7,9,0,3,0,10,6,2] [] [] t129924 = true := by
  decide +kernel
def t129923 : CertTree := (.advance 1 3 t166451)
theorem t129923_ok : checkTreeNode 11 72 11 [1,4,7,9,0,3,10,0,6,2] [] [] t129923 = true := by
  dsimp only [t129923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166451_ok]
  decide +kernel
def t129922 : CertTree := (.advance 1 3 t166450)
theorem t129922_ok : checkTreeNode 11 72 11 [1,4,7,9,10,3,0,0,6,2] [] [] t129922 = true := by
  dsimp only [t129922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166450_ok]
  decide +kernel
def t129921 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t129921_ok : checkTreeNode 11 72 11 [1,4,7,9,0,3,0,0,6,2] [10] [] t129921 = true := by
  decide +kernel
def t90356 : CertTree := (.branch false t129966 [(2,t129967),(3,t129968),(4,t129969)])
theorem t90356_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,9,7,6,2] [] [] t90356 = true := by
  dsimp only [t90356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129966_ok,t129967_ok,t129968_ok,t129969_ok]
  decide +kernel
def t90355 : CertTree := (.branch false t129962 [(2,t129963),(3,t129964),(6,t129965)])
theorem t90355_ok : checkTreeNode 11 72 10 [1,4,0,0,9,3,0,7,6,2] [] [] t90355 = true := by
  dsimp only [t90355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129962_ok,t129963_ok,t129964_ok,t129965_ok]
  decide +kernel
def t90354 : CertTree := (.branch false t129958 [(2,t129959),(4,t129960),(6,t129961)])
theorem t90354_ok : checkTreeNode 11 72 10 [1,4,0,9,0,3,0,7,6,2] [] [] t90354 = true := by
  dsimp only [t90354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129958_ok,t129959_ok,t129960_ok,t129961_ok]
  decide +kernel
def t90353 : CertTree := (.conflictDup 1 3 7 9)
theorem t90353_ok : checkTreeNode 11 72 10 [1,4,9,0,0,3,0,7,6,2] [] [] t90353 = true := by
  decide +kernel
def t90352 : CertTree := (.dual 9 [(1,p 0x2241cc34b1c318818c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1e39cc3491c318818c2),(1,p 0x1ce7162108)] [])
theorem t90352_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,0,7,6,2] [9] [] t90352 = true := by
  decide +kernel
def t90351 : CertTree := (.advance 5 7 t129957)
theorem t90351_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,7,9,6,2] [] [] t90351 = true := by
  dsimp only [t90351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129957_ok]
  decide +kernel
def t90350 : CertTree := (.advance 5 7 t129956)
theorem t90350_ok : checkTreeNode 11 72 10 [1,4,0,0,9,3,7,0,6,2] [] [] t90350 = true := by
  dsimp only [t90350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129956_ok]
  decide +kernel
def t90349 : CertTree := (.advance 5 7 t129955)
theorem t90349_ok : checkTreeNode 11 72 10 [1,4,0,9,0,3,7,0,6,2] [] [] t90349 = true := by
  dsimp only [t90349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129955_ok]
  decide +kernel
def t90348 : CertTree := (.advance 5 7 t129954)
theorem t90348_ok : checkTreeNode 11 72 10 [1,4,9,0,0,3,7,0,6,2] [] [] t90348 = true := by
  dsimp only [t90348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129954_ok]
  decide +kernel
def t90347 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t90347_ok : checkTreeNode 11 72 10 [1,4,0,0,0,3,7,0,6,2] [9] [] t90347 = true := by
  decide +kernel
def t90346 : CertTree := (.advance 4 6 t129953)
theorem t90346_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,9,6,2] [] [] t90346 = true := by
  dsimp only [t90346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129953_ok]
  decide +kernel
def t90345 : CertTree := (.advance 4 6 t129952)
theorem t90345_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,9,0,6,2] [] [] t90345 = true := by
  dsimp only [t90345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129952_ok]
  decide +kernel
def t90344 : CertTree := (.advance 4 6 t129951)
theorem t90344_ok : checkTreeNode 11 72 10 [1,4,0,9,7,3,0,0,6,2] [] [] t90344 = true := by
  dsimp only [t90344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129951_ok]
  decide +kernel
def t90343 : CertTree := (.advance 4 6 t129950)
theorem t90343_ok : checkTreeNode 11 72 10 [1,4,9,0,7,3,0,0,6,2] [] [] t90343 = true := by
  dsimp only [t90343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129950_ok]
  decide +kernel
def t90342 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t90342_ok : checkTreeNode 11 72 10 [1,4,0,0,7,3,0,0,6,2] [9] [] t90342 = true := by
  decide +kernel
def t90341 : CertTree := (.branch false t129946 [(2,t129947),(4,t129948),(6,t129949)])
theorem t90341_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,9,6,2] [] [] t90341 = true := by
  dsimp only [t90341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129946_ok,t129947_ok,t129948_ok,t129949_ok]
  decide +kernel
def t90340 : CertTree := (.branch false t129942 [(2,t129943),(4,t129944),(7,t129945)])
theorem t90340_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,9,0,6,2] [] [] t90340 = true := by
  dsimp only [t90340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129942_ok,t129943_ok,t129944_ok,t129945_ok]
  decide +kernel
def t90339 : CertTree := (.branch false t129938 [(2,t129939),(6,t129940),(7,t129941)])
theorem t90339_ok : checkTreeNode 11 72 10 [1,4,0,7,9,3,0,0,6,2] [] [] t90339 = true := by
  dsimp only [t90339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129938_ok,t129939_ok,t129940_ok,t129941_ok]
  decide +kernel
def t90338 : CertTree := (.branch false t129934 [(4,t129935),(6,t129936),(7,t129937)])
theorem t90338_ok : checkTreeNode 11 72 10 [1,4,9,7,0,3,0,0,6,2] [] [] t90338 = true := by
  dsimp only [t90338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129934_ok,t129935_ok,t129936_ok,t129937_ok]
  decide +kernel
def t90337 : CertTree := (.branch false t129929 [(2,t129930),(4,t129931),(6,t129932),(7,t129933)])
theorem t90337_ok : checkTreeNode 11 72 10 [1,4,0,7,0,3,0,0,6,2] [9] [] t90337 = true := by
  dsimp only [t90337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129929_ok,t129930_ok,t129931_ok,t129932_ok,t129933_ok]
  decide +kernel
def t90336 : CertTree := (.branch false t129925 [(3,t129926),(4,t129927),(6,t129928)])
theorem t90336_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,0,9,6,2] [] [] t90336 = true := by
  dsimp only [t90336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129925_ok,t129926_ok,t129927_ok,t129928_ok]
  decide +kernel
def t90335 : CertTree := (.conflictDup 0 3 5 7)
theorem t90335_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,9,0,6,2] [] [] t90335 = true := by
  decide +kernel
def t90334 : CertTree := (.conflictDup 0 3 4 6)
theorem t90334_ok : checkTreeNode 11 72 10 [1,4,7,0,9,3,0,0,6,2] [] [] t90334 = true := by
  decide +kernel
def t90333 : CertTree := (.branch false t129921 [(4,t129922),(6,t129923),(7,t129924)])
theorem t90333_ok : checkTreeNode 11 72 10 [1,4,7,9,0,3,0,0,6,2] [] [] t90333 = true := by
  dsimp only [t90333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129921_ok,t129922_ok,t129923_ok,t129924_ok]
  decide +kernel
def t90332 : CertTree := (.dual 2 [(1,p 0x44739c5922106),(1,p 0x44739c294a)] [])
theorem t90332_ok : checkTreeNode 11 72 10 [1,4,7,0,0,3,0,0,6,2] [9] [] t90332 = true := by
  decide +kernel
def t54450 : CertTree := (.branch false t90352 [(2,t90353),(3,t90354),(4,t90355),(6,t90356)])
theorem t54450_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,0,7,6,2] [] [] t54450 = true := by
  dsimp only [t54450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90352_ok,t90353_ok,t90354_ok,t90355_ok,t90356_ok]
  decide +kernel
def t54449 : CertTree := (.branch false t90347 [(2,t90348),(3,t90349),(4,t90350),(7,t90351)])
theorem t54449_ok : checkTreeNode 11 72 9 [1,4,0,0,0,3,7,0,6,2] [] [] t54449 = true := by
  dsimp only [t54449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90347_ok,t90348_ok,t90349_ok,t90350_ok,t90351_ok]
  decide +kernel
def t54448 : CertTree := (.branch false t90342 [(2,t90343),(3,t90344),(6,t90345),(7,t90346)])
theorem t54448_ok : checkTreeNode 11 72 9 [1,4,0,0,7,3,0,0,6,2] [] [] t54448 = true := by
  dsimp only [t54448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90342_ok,t90343_ok,t90344_ok,t90345_ok,t90346_ok]
  decide +kernel
def t54447 : CertTree := (.branch false t90337 [(2,t90338),(4,t90339),(6,t90340),(7,t90341)])
theorem t54447_ok : checkTreeNode 11 72 9 [1,4,0,7,0,3,0,0,6,2] [] [] t54447 = true := by
  dsimp only [t54447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90337_ok,t90338_ok,t90339_ok,t90340_ok,t90341_ok]
  decide +kernel
def t54446 : CertTree := (.branch false t90332 [(3,t90333),(4,t90334),(6,t90335),(7,t90336)])
theorem t54446_ok : checkTreeNode 11 72 9 [1,4,7,0,0,3,0,0,6,2] [] [] t54446 = true := by
  dsimp only [t54446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90332_ok,t90333_ok,t90334_ok,t90335_ok,t90336_ok]
  decide +kernel
def t27972 : CertTree := (.advance 8 10 t54450)
theorem t27972_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,7,6,2] [] [] t27972 = true := by
  dsimp only [t27972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54450_ok]
  decide +kernel
def t27971 : CertTree := (.advance 8 10 t54449)
theorem t27971_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,7,0,6,2] [] [] t27971 = true := by
  dsimp only [t27971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54449_ok]
  decide +kernel
def t27970 : CertTree := (.advance 8 10 t54448)
theorem t27970_ok : checkTreeNode 11 72 8 [1,4,0,0,7,3,0,0,6,2] [] [] t27970 = true := by
  dsimp only [t27970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54448_ok]
  decide +kernel
def t27969 : CertTree := (.advance 8 10 t54447)
theorem t27969_ok : checkTreeNode 11 72 8 [1,4,0,7,0,3,0,0,6,2] [] [] t27969 = true := by
  dsimp only [t27969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54447_ok]
  decide +kernel
def t27968 : CertTree := (.advance 8 10 t54446)
theorem t27968_ok : checkTreeNode 11 72 8 [1,4,7,0,0,3,0,0,6,2] [] [] t27968 = true := by
  dsimp only [t27968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54446_ok]
  decide +kernel
def t27967 : CertTree := (.dual 4 [(1,p 0xa9e39cc3491c318818c2),(1,p 0x113c739869218c6),(2,p 0x2108)] [])
theorem t27967_ok : checkTreeNode 11 72 8 [1,4,0,0,0,3,0,0,6,2] [7] [] t27967 = true := by
  decide +kernel
def t11732 : CertTree := (.dual 10001 [(417,p 0x2aa9483913cf2c418820c2),(416,p 0x2aa9483913cd2c418820c2),(417,p 0x2aa9483913cd24418820c2),(417,p 0x2a890838f34b1c318818c2),(416,p 0x1521081e59218c6),(834,p 0x94a4294a)] [])
theorem t11732_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,3,0,0,2] [6] [] t11732 = true := by
  decide +kernel
def t11583 : CertTree := (.branch false t27967 [(2,t27968),(3,t27969),(4,t27970),(6,t27971),(7,t27972)])
theorem t11583_ok : checkTreeNode 11 72 7 [1,4,0,0,0,3,0,0,6,2] [] [] t11583 = true := by
  dsimp only [t11583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27967_ok,t27968_ok,t27969_ok,t27970_ok,t27971_ok,t27972_ok]
  decide +kernel
end Pure11L72
