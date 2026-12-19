import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229632 : CertTree := (.conflictDup 3 5 7 10)
theorem t229632_ok : checkTreeNode 11 72 17 [8,6,1,11,10,9,4,16,3,2] [] [] t229632 = true := by
  decide +kernel
def t229631 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229631_ok : checkTreeNode 11 72 17 [8,6,1,11,10,9,4,0,3,2] [16] [] t229631 = true := by
  decide +kernel
def t228068 : CertTree := (.branch false t229631 [(7,t229632)])
theorem t228068_ok : checkTreeNode 11 72 16 [8,6,1,11,10,9,4,0,3,2] [] [] t228068 = true := by
  dsimp only [t228068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229631_ok,t229632_ok]
  decide +kernel
def t225010 : CertTree := (.conflictDup 4 6 7 10)
theorem t225010_ok : checkTreeNode 11 72 15 [7,8,1,11,13,6,4,14,3,2] [] [] t225010 = true := by
  decide +kernel
def t225009 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225009_ok : checkTreeNode 11 72 15 [7,8,1,11,13,6,4,0,3,2] [14] [] t225009 = true := by
  decide +kernel
def t225008 : CertTree := (.advance 0 3 t228068)
theorem t225008_ok : checkTreeNode 11 72 15 [8,6,1,11,10,9,4,0,3,2] [] [] t225008 = true := by
  dsimp only [t225008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228068_ok]
  decide +kernel
def t225007 : CertTree := (.conflictDup 3 5 7 10)
theorem t225007_ok : checkTreeNode 11 72 15 [6,10,1,7,12,9,4,14,3,2] [] [] t225007 = true := by
  decide +kernel
def t225006 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225006_ok : checkTreeNode 11 72 15 [6,10,1,7,12,9,4,0,3,2] [14] [] t225006 = true := by
  decide +kernel
def t218202 : CertTree := (.conflictDup 0 3 7 9)
theorem t218202_ok : checkTreeNode 11 72 14 [7,8,1,11,0,6,4,13,3,2] [] [] t218202 = true := by
  decide +kernel
def t218201 : CertTree := (.branch false t225009 [(7,t225010)])
theorem t218201_ok : checkTreeNode 11 72 14 [7,8,1,11,13,6,4,0,3,2] [] [] t218201 = true := by
  dsimp only [t218201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225009_ok,t225010_ok]
  decide +kernel
def t218200 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218200_ok : checkTreeNode 11 72 14 [7,8,1,11,0,6,4,0,3,2] [13] [] t218200 = true := by
  decide +kernel
def t218199 : CertTree := (.advance 0 2 t225008)
theorem t218199_ok : checkTreeNode 11 72 14 [8,6,1,11,10,9,4,0,3,2] [] [] t218199 = true := by
  dsimp only [t218199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225008_ok]
  decide +kernel
def t218198 : CertTree := (.branch false t225006 [(7,t225007)])
theorem t218198_ok : checkTreeNode 11 72 14 [6,10,1,7,12,9,4,0,3,2] [] [] t218198 = true := by
  dsimp only [t218198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225006_ok,t225007_ok]
  decide +kernel
def t203901 : CertTree := (.conflictDup 4 6 7 10)
theorem t203901_ok : checkTreeNode 11 72 13 [7,8,1,0,11,6,4,12,3,2] [] [] t203901 = true := by
  decide +kernel
def t203900 : CertTree := (.conflictDup 1 4 4 7)
theorem t203900_ok : checkTreeNode 11 72 13 [7,8,1,12,11,6,4,0,3,2] [] [] t203900 = true := by
  decide +kernel
def t203899 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203899_ok : checkTreeNode 11 72 13 [7,8,1,0,11,6,4,0,3,2] [12] [] t203899 = true := by
  decide +kernel
def t203898 : CertTree := (.branch false t218200 [(4,t218201),(7,t218202)])
theorem t203898_ok : checkTreeNode 11 72 13 [7,8,1,11,0,6,4,0,3,2] [] [] t203898 = true := by
  dsimp only [t203898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218200_ok,t218201_ok,t218202_ok]
  decide +kernel
def t203897 : CertTree := (.advance 5 7 t218199)
theorem t203897_ok : checkTreeNode 11 72 13 [8,6,1,11,10,9,4,0,3,2] [] [] t203897 = true := by
  dsimp only [t203897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218199_ok]
  decide +kernel
def t203896 : CertTree := (.conflictDup 4 6 7 10)
theorem t203896_ok : checkTreeNode 11 72 13 [6,8,1,0,10,7,4,12,3,2] [] [] t203896 = true := by
  decide +kernel
def t203895 : CertTree := (.conflictDup 1 4 4 7)
theorem t203895_ok : checkTreeNode 11 72 13 [6,8,1,12,10,7,4,0,3,2] [] [] t203895 = true := by
  decide +kernel
def t203894 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203894_ok : checkTreeNode 11 72 13 [6,8,1,0,10,7,4,0,3,2] [12] [] t203894 = true := by
  decide +kernel
def t203893 : CertTree := (.conflictDup 3 5 7 10)
theorem t203893_ok : checkTreeNode 11 72 13 [6,8,1,10,7,0,4,12,3,2] [] [] t203893 = true := by
  decide +kernel
def t203892 : CertTree := (.conflictDup 1 4 4 6)
theorem t203892_ok : checkTreeNode 11 72 13 [6,8,1,10,7,12,4,0,3,2] [] [] t203892 = true := by
  decide +kernel
def t203891 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t203891_ok : checkTreeNode 11 72 13 [6,8,1,10,7,0,4,0,3,2] [12] [] t203891 = true := by
  decide +kernel
def t203890 : CertTree := (.conflictDup 0 3 7 10)
theorem t203890_ok : checkTreeNode 11 72 13 [6,10,1,7,0,9,4,12,3,2] [] [] t203890 = true := by
  decide +kernel
def t203889 : CertTree := (.advance 5 7 t218198)
theorem t203889_ok : checkTreeNode 11 72 13 [6,10,1,7,12,9,4,0,3,2] [] [] t203889 = true := by
  dsimp only [t203889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218198_ok]
  decide +kernel
def t203888 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t203888_ok : checkTreeNode 11 72 13 [6,10,1,7,0,9,4,0,3,2] [12] [] t203888 = true := by
  decide +kernel
def t178146 : CertTree := (.conflictDup 0 3 7 10)
theorem t178146_ok : checkTreeNode 11 72 12 [7,8,1,0,0,6,4,11,3,2] [] [] t178146 = true := by
  decide +kernel
def t178145 : CertTree := (.branch false t203899 [(3,t203900),(7,t203901)])
theorem t178145_ok : checkTreeNode 11 72 12 [7,8,1,0,11,6,4,0,3,2] [] [] t178145 = true := by
  dsimp only [t178145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203899_ok,t203900_ok,t203901_ok]
  decide +kernel
def t178144 : CertTree := (.advance 2 4 t203898)
theorem t178144_ok : checkTreeNode 11 72 12 [7,8,1,11,0,6,4,0,3,2] [] [] t178144 = true := by
  dsimp only [t178144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203898_ok]
  decide +kernel
def t178143 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t178143_ok : checkTreeNode 11 72 12 [7,8,1,0,0,6,4,0,3,2] [11] [] t178143 = true := by
  decide +kernel
def t178142 : CertTree := (.conflictDup 0 2 7 10)
theorem t178142_ok : checkTreeNode 11 72 12 [7,9,1,0,6,8,4,11,3,2] [] [] t178142 = true := by
  decide +kernel
def t178141 : CertTree := (.conflictDup 2 4 5 7)
theorem t178141_ok : checkTreeNode 11 72 12 [7,9,1,11,6,8,4,0,3,2] [] [] t178141 = true := by
  decide +kernel
def t178140 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178140_ok : checkTreeNode 11 72 12 [7,9,1,0,6,8,4,0,3,2] [11] [] t178140 = true := by
  decide +kernel
def t178139 : CertTree := (.conflictDup 0 3 7 10)
theorem t178139_ok : checkTreeNode 11 72 12 [9,6,1,0,10,8,4,11,3,2] [] [] t178139 = true := by
  decide +kernel
def t178138 : CertTree := (.conflictDup 2 4 5 7)
theorem t178138_ok : checkTreeNode 11 72 12 [9,6,1,11,10,8,4,0,3,2] [] [] t178138 = true := by
  decide +kernel
def t178137 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178137_ok : checkTreeNode 11 72 12 [9,6,1,0,10,8,4,0,3,2] [11] [] t178137 = true := by
  decide +kernel
def t178136 : CertTree := (.conflictDup 0 2 7 9)
theorem t178136_ok : checkTreeNode 11 72 12 [8,6,1,0,10,9,4,11,3,2] [] [] t178136 = true := by
  decide +kernel
def t178135 : CertTree := (.advance 2 4 t203897)
theorem t178135_ok : checkTreeNode 11 72 12 [8,6,1,11,10,9,4,0,3,2] [] [] t178135 = true := by
  dsimp only [t178135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203897_ok]
  decide +kernel
def t178134 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t178134_ok : checkTreeNode 11 72 12 [8,6,1,0,10,9,4,0,3,2] [11] [] t178134 = true := by
  decide +kernel
def t178133 : CertTree := (.branch false t203894 [(3,t203895),(7,t203896)])
theorem t178133_ok : checkTreeNode 11 72 12 [6,8,1,0,10,7,4,0,3,2] [] [] t178133 = true := by
  dsimp only [t178133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203894_ok,t203895_ok,t203896_ok]
  decide +kernel
def t178132 : CertTree := (.branch false t203891 [(5,t203892),(7,t203893)])
theorem t178132_ok : checkTreeNode 11 72 12 [6,8,1,10,7,0,4,0,3,2] [] [] t178132 = true := by
  dsimp only [t178132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203891_ok,t203892_ok,t203893_ok]
  decide +kernel
def t178131 : CertTree := (.branch false t203888 [(4,t203889),(7,t203890)])
theorem t178131_ok : checkTreeNode 11 72 12 [6,10,1,7,0,9,4,0,3,2] [] [] t178131 = true := by
  dsimp only [t178131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203888_ok,t203889_ok,t203890_ok]
  decide +kernel
def t144248 : CertTree := (.branch false t178143 [(3,t178144),(4,t178145),(7,t178146)])
theorem t144248_ok : checkTreeNode 11 72 11 [7,8,1,0,0,6,4,0,3,2] [] [] t144248 = true := by
  dsimp only [t144248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178143_ok,t178144_ok,t178145_ok,t178146_ok]
  decide +kernel
def t144247 : CertTree := (.branch false t178140 [(3,t178141),(7,t178142)])
theorem t144247_ok : checkTreeNode 11 72 11 [7,9,1,0,6,8,4,0,3,2] [] [] t144247 = true := by
  dsimp only [t144247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178140_ok,t178141_ok,t178142_ok]
  decide +kernel
def t144246 : CertTree := (.conflictDup 0 2 7 10)
theorem t144246_ok : checkTreeNode 11 72 11 [7,8,1,0,6,0,4,10,3,2] [] [] t144246 = true := by
  decide +kernel
def t144245 : CertTree := (.conflictDup 0 3 4 6)
theorem t144245_ok : checkTreeNode 11 72 11 [7,8,1,0,6,10,4,0,3,2] [] [] t144245 = true := by
  decide +kernel
def t144244 : CertTree := (.conflictDup 0 3 3 5)
theorem t144244_ok : checkTreeNode 11 72 11 [7,8,1,10,6,0,4,0,3,2] [] [] t144244 = true := by
  decide +kernel
def t144243 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144243_ok : checkTreeNode 11 72 11 [7,8,1,0,6,0,4,0,3,2] [10] [] t144243 = true := by
  decide +kernel
def t144242 : CertTree := (.conflictDup 0 2 7 10)
theorem t144242_ok : checkTreeNode 11 72 11 [9,6,1,0,0,8,4,10,3,2] [] [] t144242 = true := by
  decide +kernel
def t144241 : CertTree := (.branch false t178137 [(3,t178138),(7,t178139)])
theorem t144241_ok : checkTreeNode 11 72 11 [9,6,1,0,10,8,4,0,3,2] [] [] t144241 = true := by
  dsimp only [t144241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178137_ok,t178138_ok,t178139_ok]
  decide +kernel
def t144240 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c52902946),(1666,p 0x294a)] [])
theorem t144240_ok : checkTreeNode 11 72 11 [9,6,1,10,0,8,4,0,3,2] [] [] t144240 = true := by
  decide +kernel
def t144239 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144239_ok : checkTreeNode 11 72 11 [9,6,1,0,0,8,4,0,3,2] [10] [] t144239 = true := by
  decide +kernel
def t144238 : CertTree := (.conflictDup 0 3 7 10)
theorem t144238_ok : checkTreeNode 11 72 11 [8,6,1,0,0,9,4,10,3,2] [] [] t144238 = true := by
  decide +kernel
def t144237 : CertTree := (.branch false t178134 [(3,t178135),(7,t178136)])
theorem t144237_ok : checkTreeNode 11 72 11 [8,6,1,0,10,9,4,0,3,2] [] [] t144237 = true := by
  dsimp only [t144237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178134_ok,t178135_ok,t178136_ok]
  decide +kernel
def t144236 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c52902946),(1666,p 0x294a)] [])
theorem t144236_ok : checkTreeNode 11 72 11 [8,6,1,10,0,9,4,0,3,2] [] [] t144236 = true := by
  decide +kernel
def t144235 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144235_ok : checkTreeNode 11 72 11 [8,6,1,0,0,9,4,0,3,2] [10] [] t144235 = true := by
  decide +kernel
def t144234 : CertTree := (.conflictDup 0 3 7 10)
theorem t144234_ok : checkTreeNode 11 72 11 [8,6,1,0,9,0,4,10,3,2] [] [] t144234 = true := by
  decide +kernel
def t144233 : CertTree := (.conflictDup 0 2 5 7)
theorem t144233_ok : checkTreeNode 11 72 11 [8,6,1,0,9,10,4,0,3,2] [] [] t144233 = true := by
  decide +kernel
def t144232 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t144232_ok : checkTreeNode 11 72 11 [8,6,1,10,9,0,4,0,3,2] [] [] t144232 = true := by
  decide +kernel
def t144231 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144231_ok : checkTreeNode 11 72 11 [8,6,1,0,9,0,4,0,3,2] [10] [] t144231 = true := by
  decide +kernel
def t144230 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144230_ok : checkTreeNode 11 72 11 [6,0,1,8,0,7,4,10,3,2] [] [] t144230 = true := by
  decide +kernel
def t144229 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144229_ok : checkTreeNode 11 72 11 [6,0,1,8,10,7,4,0,3,2] [] [] t144229 = true := by
  decide +kernel
def t144228 : CertTree := (.conflictDup 1 3 5 7)
theorem t144228_ok : checkTreeNode 11 72 11 [6,10,1,8,0,7,4,0,3,2] [] [] t144228 = true := by
  decide +kernel
def t144227 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144227_ok : checkTreeNode 11 72 11 [6,0,1,8,0,7,4,0,3,2] [10] [] t144227 = true := by
  decide +kernel
def t144226 : CertTree := (.conflictDup 0 3 7 10)
theorem t144226_ok : checkTreeNode 11 72 11 [6,8,1,0,0,7,4,10,3,2] [] [] t144226 = true := by
  decide +kernel
def t144225 : CertTree := (.advance 5 7 t178133)
theorem t144225_ok : checkTreeNode 11 72 11 [6,8,1,0,10,7,4,0,3,2] [] [] t144225 = true := by
  dsimp only [t144225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178133_ok]
  decide +kernel
def t144224 : CertTree := (.conflictDup 2 4 5 7)
theorem t144224_ok : checkTreeNode 11 72 11 [6,8,1,10,0,7,4,0,3,2] [] [] t144224 = true := by
  decide +kernel
def t144223 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t144223_ok : checkTreeNode 11 72 11 [6,8,1,0,0,7,4,0,3,2] [10] [] t144223 = true := by
  decide +kernel
def t144222 : CertTree := (.conflictDup 0 3 7 10)
theorem t144222_ok : checkTreeNode 11 72 11 [6,8,1,0,7,0,4,10,3,2] [] [] t144222 = true := by
  decide +kernel
def t144221 : CertTree := (.conflictDup 0 2 5 7)
theorem t144221_ok : checkTreeNode 11 72 11 [6,8,1,0,7,10,4,0,3,2] [] [] t144221 = true := by
  decide +kernel
def t144220 : CertTree := (.advance 2 4 t178132)
theorem t144220_ok : checkTreeNode 11 72 11 [6,8,1,10,7,0,4,0,3,2] [] [] t144220 = true := by
  dsimp only [t144220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178132_ok]
  decide +kernel
def t144219 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144219_ok : checkTreeNode 11 72 11 [6,8,1,0,7,0,4,0,3,2] [10] [] t144219 = true := by
  decide +kernel
def t144218 : CertTree := (.conflictDup 5 7 7 9)
theorem t144218_ok : checkTreeNode 11 72 11 [6,0,1,7,0,9,4,10,3,2] [] [] t144218 = true := by
  decide +kernel
def t144217 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t144217_ok : checkTreeNode 11 72 11 [6,0,1,7,10,9,4,0,3,2] [] [] t144217 = true := by
  decide +kernel
def t144216 : CertTree := (.advance 1 3 t178131)
theorem t144216_ok : checkTreeNode 11 72 11 [6,10,1,7,0,9,4,0,3,2] [] [] t144216 = true := by
  dsimp only [t144216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178131_ok]
  decide +kernel
def t144215 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144215_ok : checkTreeNode 11 72 11 [6,0,1,7,0,9,4,0,3,2] [10] [] t144215 = true := by
  decide +kernel
def t144214 : CertTree := (.conflictDup 0 2 7 9)
theorem t144214_ok : checkTreeNode 11 72 11 [6,7,1,0,9,0,4,10,3,2] [] [] t144214 = true := by
  decide +kernel
def t144213 : CertTree := (.conflictDup 0 3 5 7)
theorem t144213_ok : checkTreeNode 11 72 11 [6,7,1,0,9,10,4,0,3,2] [] [] t144213 = true := by
  decide +kernel
def t144212 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t144212_ok : checkTreeNode 11 72 11 [6,7,1,10,9,0,4,0,3,2] [] [] t144212 = true := by
  decide +kernel
def t144211 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t144211_ok : checkTreeNode 11 72 11 [6,7,1,0,9,0,4,0,3,2] [10] [] t144211 = true := by
  decide +kernel
def t104848 : CertTree := (.conflictDup 4 6 7 10)
theorem t104848_ok : checkTreeNode 11 72 10 [7,0,1,0,8,6,4,9,3,2] [] [] t104848 = true := by
  decide +kernel
def t104847 : CertTree := (.conflictDup 2 4 5 7)
theorem t104847_ok : checkTreeNode 11 72 10 [7,0,1,9,8,6,4,0,3,2] [] [] t104847 = true := by
  decide +kernel
def t104846 : CertTree := (.conflictDup 1 3 5 7)
theorem t104846_ok : checkTreeNode 11 72 10 [7,9,1,0,8,6,4,0,3,2] [] [] t104846 = true := by
  decide +kernel
def t104845 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104845_ok : checkTreeNode 11 72 10 [7,0,1,0,8,6,4,0,3,2] [9] [] t104845 = true := by
  decide +kernel
def t104844 : CertTree := (.advance 5 7 t144248)
theorem t104844_ok : checkTreeNode 11 72 10 [7,8,1,0,0,6,4,0,3,2] [] [] t104844 = true := by
  dsimp only [t104844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144248_ok]
  decide +kernel
def t104843 : CertTree := (.conflictDup 4 6 7 10)
theorem t104843_ok : checkTreeNode 11 72 10 [7,0,1,0,6,8,4,9,3,2] [] [] t104843 = true := by
  decide +kernel
def t104842 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104842_ok : checkTreeNode 11 72 10 [7,0,1,9,6,8,4,0,3,2] [] [] t104842 = true := by
  decide +kernel
def t104841 : CertTree := (.advance 1 3 t144247)
theorem t104841_ok : checkTreeNode 11 72 10 [7,9,1,0,6,8,4,0,3,2] [] [] t104841 = true := by
  dsimp only [t104841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144247_ok]
  decide +kernel
def t104840 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104840_ok : checkTreeNode 11 72 10 [7,0,1,0,6,8,4,0,3,2] [9] [] t104840 = true := by
  decide +kernel
def t104839 : CertTree := (.branch false t144243 [(3,t144244),(5,t144245),(7,t144246)])
theorem t104839_ok : checkTreeNode 11 72 10 [7,8,1,0,6,0,4,0,3,2] [] [] t104839 = true := by
  dsimp only [t104839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144243_ok,t144244_ok,t144245_ok,t144246_ok]
  decide +kernel
def t104838 : CertTree := (.conflictDup 5 7 7 9)
theorem t104838_ok : checkTreeNode 11 72 10 [0,6,1,0,0,8,4,9,3,2] [] [] t104838 = true := by
  decide +kernel
def t104837 : CertTree := (.dual 5 [(1,p 0xa92838b1483084107)] [])
theorem t104837_ok : checkTreeNode 11 72 10 [0,6,1,0,9,8,4,0,3,2] [] [] t104837 = true := by
  decide +kernel
def t104836 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a30a510b),(2,p 0x15290710830f18a40a5189),(2,p 0xa42068a5207),(1,p 0xa5285),(9,p 0x3)] [])
theorem t104836_ok : checkTreeNode 11 72 10 [0,6,1,9,0,8,4,0,3,2] [] [] t104836 = true := by
  decide +kernel
def t104835 : CertTree := (.branch false t144239 [(3,t144240),(4,t144241),(7,t144242)])
theorem t104835_ok : checkTreeNode 11 72 10 [9,6,1,0,0,8,4,0,3,2] [] [] t104835 = true := by
  dsimp only [t104835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144239_ok,t144240_ok,t144241_ok,t144242_ok]
  decide +kernel
def t104834 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f18830a410b),(2,p 0x54a41c420c3cd1483084109),(2,p 0xa42068a4207),(1,p 0x5884205),(9,p 0x3)] [])
theorem t104834_ok : checkTreeNode 11 72 10 [0,6,1,0,0,8,4,0,3,2] [9] [] t104834 = true := by
  decide +kernel
def t104833 : CertTree := (.conflictDup 0 2 7 10)
theorem t104833_ok : checkTreeNode 11 72 10 [8,6,1,0,0,0,4,9,3,2] [] [] t104833 = true := by
  decide +kernel
def t104832 : CertTree := (.branch false t144235 [(3,t144236),(4,t144237),(7,t144238)])
theorem t104832_ok : checkTreeNode 11 72 10 [8,6,1,0,0,9,4,0,3,2] [] [] t104832 = true := by
  dsimp only [t104832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144235_ok,t144236_ok,t144237_ok,t144238_ok]
  decide +kernel
def t104831 : CertTree := (.branch false t144231 [(3,t144232),(5,t144233),(7,t144234)])
theorem t104831_ok : checkTreeNode 11 72 10 [8,6,1,0,9,0,4,0,3,2] [] [] t104831 = true := by
  dsimp only [t104831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144231_ok,t144232_ok,t144233_ok,t144234_ok]
  decide +kernel
def t104830 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t104830_ok : checkTreeNode 11 72 10 [8,6,1,9,0,0,4,0,3,2] [] [] t104830 = true := by
  decide +kernel
def t104829 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t104829_ok : checkTreeNode 11 72 10 [8,6,1,0,0,0,4,0,3,2] [9] [] t104829 = true := by
  decide +kernel
def t104828 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104828_ok : checkTreeNode 11 72 10 [6,0,1,0,8,7,4,9,3,2] [] [] t104828 = true := by
  decide +kernel
def t104827 : CertTree := (.dual 25 [(1,p 0x2a520e2106162082),(2,p 0x2a520e2106122082),(1,p 0x152107122082)] [])
theorem t104827_ok : checkTreeNode 11 72 10 [6,0,1,9,8,7,4,0,3,2] [] [] t104827 = true := by
  decide +kernel
def t104826 : CertTree := (.conflictDup 0 2 4 6)
theorem t104826_ok : checkTreeNode 11 72 10 [6,9,1,0,8,7,4,0,3,2] [] [] t104826 = true := by
  decide +kernel
def t104825 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104825_ok : checkTreeNode 11 72 10 [6,0,1,0,8,7,4,0,3,2] [9] [] t104825 = true := by
  decide +kernel
def t104824 : CertTree := (.branch false t144227 [(1,t144228),(4,t144229),(7,t144230)])
theorem t104824_ok : checkTreeNode 11 72 10 [6,0,1,8,0,7,4,0,3,2] [] [] t104824 = true := by
  dsimp only [t104824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144227_ok,t144228_ok,t144229_ok,t144230_ok]
  decide +kernel
def t104823 : CertTree := (.branch false t144223 [(3,t144224),(4,t144225),(7,t144226)])
theorem t104823_ok : checkTreeNode 11 72 10 [6,8,1,0,0,7,4,0,3,2] [] [] t104823 = true := by
  dsimp only [t104823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144223_ok,t144224_ok,t144225_ok,t144226_ok]
  decide +kernel
def t104822 : CertTree := (.conflictDup 5 7 7 9)
theorem t104822_ok : checkTreeNode 11 72 10 [6,0,1,0,7,8,4,9,3,2] [] [] t104822 = true := by
  decide +kernel
def t104821 : CertTree := (.dual 25 [(1,p 0x2a520e2106162082),(2,p 0x2a520e2106122082),(1,p 0x152107122082)] [])
theorem t104821_ok : checkTreeNode 11 72 10 [6,0,1,9,7,8,4,0,3,2] [] [] t104821 = true := by
  decide +kernel
def t104820 : CertTree := (.conflictDup 0 2 4 6)
theorem t104820_ok : checkTreeNode 11 72 10 [6,9,1,0,7,8,4,0,3,2] [] [] t104820 = true := by
  decide +kernel
def t104819 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104819_ok : checkTreeNode 11 72 10 [6,0,1,0,7,8,4,0,3,2] [9] [] t104819 = true := by
  decide +kernel
def t104818 : CertTree := (.branch false t144219 [(3,t144220),(5,t144221),(7,t144222)])
theorem t104818_ok : checkTreeNode 11 72 10 [6,8,1,0,7,0,4,0,3,2] [] [] t104818 = true := by
  dsimp only [t104818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144219_ok,t144220_ok,t144221_ok,t144222_ok]
  decide +kernel
def t104817 : CertTree := (.dual 9999 [(526,p 0xa9e314818a3122082),(527,p 0x89a294814a3121882),(1052,p 0x79a294814a30e1882)] [])
theorem t104817_ok : checkTreeNode 11 72 10 [6,0,1,7,0,0,4,9,3,2] [] [] t104817 = true := by
  decide +kernel
def t104816 : CertTree := (.branch false t144215 [(1,t144216),(4,t144217),(7,t144218)])
theorem t104816_ok : checkTreeNode 11 72 10 [6,0,1,7,0,9,4,0,3,2] [] [] t104816 = true := by
  dsimp only [t104816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144215_ok,t144216_ok,t144217_ok,t144218_ok]
  decide +kernel
def t104815 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t104815_ok : checkTreeNode 11 72 10 [6,0,1,7,9,0,4,0,3,2] [] [] t104815 = true := by
  decide +kernel
def t104814 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t104814_ok : checkTreeNode 11 72 10 [6,9,1,7,0,0,4,0,3,2] [] [] t104814 = true := by
  decide +kernel
def t104813 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104813_ok : checkTreeNode 11 72 10 [6,0,1,7,0,0,4,0,3,2] [9] [] t104813 = true := by
  decide +kernel
def t104812 : CertTree := (.conflictDup 0 3 7 10)
theorem t104812_ok : checkTreeNode 11 72 10 [6,7,1,0,0,0,4,9,3,2] [] [] t104812 = true := by
  decide +kernel
def t104811 : CertTree := (.conflictDup 0 2 5 7)
theorem t104811_ok : checkTreeNode 11 72 10 [6,7,1,0,0,9,4,0,3,2] [] [] t104811 = true := by
  decide +kernel
def t104810 : CertTree := (.branch false t144211 [(3,t144212),(5,t144213),(7,t144214)])
theorem t104810_ok : checkTreeNode 11 72 10 [6,7,1,0,9,0,4,0,3,2] [] [] t104810 = true := by
  dsimp only [t104810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144211_ok,t144212_ok,t144213_ok,t144214_ok]
  decide +kernel
def t104809 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t104809_ok : checkTreeNode 11 72 10 [6,7,1,9,0,0,4,0,3,2] [] [] t104809 = true := by
  decide +kernel
def t104808 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t104808_ok : checkTreeNode 11 72 10 [6,7,1,0,0,0,4,0,3,2] [9] [] t104808 = true := by
  decide +kernel
def t65915 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t65915_ok : checkTreeNode 11 72 9 [7,0,1,0,0,6,4,8,3,2] [] [] t65915 = true := by
  decide +kernel
def t65914 : CertTree := (.branch false t104845 [(1,t104846),(3,t104847),(7,t104848)])
theorem t65914_ok : checkTreeNode 11 72 9 [7,0,1,0,8,6,4,0,3,2] [] [] t65914 = true := by
  dsimp only [t65914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104845_ok,t104846_ok,t104847_ok,t104848_ok]
  decide +kernel
def t65913 : CertTree := (.dual 50 [(2,p 0x2a520e29061e39481ca31a2082),(4,p 0x2a520e25061e314818a3122082),(5,p 0x1884)] [])
theorem t65913_ok : checkTreeNode 11 72 9 [7,0,1,8,0,6,4,0,3,2] [] [] t65913 = true := by
  decide +kernel
def t65912 : CertTree := (.advance 1 3 t104844)
theorem t65912_ok : checkTreeNode 11 72 9 [7,8,1,0,0,6,4,0,3,2] [] [] t65912 = true := by
  dsimp only [t65912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104844_ok]
  decide +kernel
def t65911 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65911_ok : checkTreeNode 11 72 9 [7,0,1,0,0,6,4,0,3,2] [8] [] t65911 = true := by
  decide +kernel
def t65910 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65910_ok : checkTreeNode 11 72 9 [7,0,1,0,6,0,4,8,3,2] [] [] t65910 = true := by
  decide +kernel
def t65909 : CertTree := (.branch false t104840 [(1,t104841),(3,t104842),(7,t104843)])
theorem t65909_ok : checkTreeNode 11 72 9 [7,0,1,0,6,8,4,0,3,2] [] [] t65909 = true := by
  dsimp only [t65909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104840_ok,t104841_ok,t104842_ok,t104843_ok]
  decide +kernel
def t65908 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65908_ok : checkTreeNode 11 72 9 [7,0,1,8,6,0,4,0,3,2] [] [] t65908 = true := by
  decide +kernel
def t65907 : CertTree := (.advance 1 3 t104839)
theorem t65907_ok : checkTreeNode 11 72 9 [7,8,1,0,6,0,4,0,3,2] [] [] t65907 = true := by
  dsimp only [t65907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104839_ok]
  decide +kernel
def t65906 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65906_ok : checkTreeNode 11 72 9 [7,0,1,0,6,0,4,0,3,2] [8] [] t65906 = true := by
  decide +kernel
def t65905 : CertTree := (.dual 30 [(1,p 0x1544f18830a410b),(2,p 0x113cd1483084109),(2,p 0x1e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t65905_ok : checkTreeNode 11 72 9 [0,6,1,0,0,0,4,8,3,2] [] [] t65905 = true := by
  decide +kernel
def t65904 : CertTree := (.branch false t104834 [(0,t104835),(3,t104836),(4,t104837),(7,t104838)])
theorem t65904_ok : checkTreeNode 11 72 9 [0,6,1,0,0,8,4,0,3,2] [] [] t65904 = true := by
  dsimp only [t65904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104834_ok,t104835_ok,t104836_ok,t104837_ok,t104838_ok]
  decide +kernel
def t65903 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303)] [])
theorem t65903_ok : checkTreeNode 11 72 9 [0,6,1,0,8,0,4,0,3,2] [] [] t65903 = true := by
  decide +kernel
def t65902 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a30a510b),(2,p 0x2a520e44f18a40a5189),(2,p 0x29081e68a5207),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t65902_ok : checkTreeNode 11 72 9 [0,6,1,8,0,0,4,0,3,2] [] [] t65902 = true := by
  decide +kernel
def t65901 : CertTree := (.branch false t104829 [(3,t104830),(4,t104831),(5,t104832),(7,t104833)])
theorem t65901_ok : checkTreeNode 11 72 9 [8,6,1,0,0,0,4,0,3,2] [] [] t65901 = true := by
  dsimp only [t65901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104829_ok,t104830_ok,t104831_ok,t104832_ok,t104833_ok]
  decide +kernel
def t65900 : CertTree := (.dual 30 [(1,p 0xa94839544f18830a410b),(2,p 0xa9483913cd1483084109),(2,p 0x29081e68a4207),(1,p 0x1a5884205),(9,p 0x3)] [])
theorem t65900_ok : checkTreeNode 11 72 9 [0,6,1,0,0,0,4,0,3,2] [8] [] t65900 = true := by
  decide +kernel
def t65899 : CertTree := (.conflictDup 5 7 7 9)
theorem t65899_ok : checkTreeNode 11 72 9 [6,0,1,0,0,7,4,8,3,2] [] [] t65899 = true := by
  decide +kernel
def t65898 : CertTree := (.branch false t104825 [(1,t104826),(3,t104827),(7,t104828)])
theorem t65898_ok : checkTreeNode 11 72 9 [6,0,1,0,8,7,4,0,3,2] [] [] t65898 = true := by
  dsimp only [t65898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104825_ok,t104826_ok,t104827_ok,t104828_ok]
  decide +kernel
def t65897 : CertTree := (.advance 2 4 t104824)
theorem t65897_ok : checkTreeNode 11 72 9 [6,0,1,8,0,7,4,0,3,2] [] [] t65897 = true := by
  dsimp only [t65897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104824_ok]
  decide +kernel
def t65896 : CertTree := (.advance 1 3 t104823)
theorem t65896_ok : checkTreeNode 11 72 9 [6,8,1,0,0,7,4,0,3,2] [] [] t65896 = true := by
  dsimp only [t65896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104823_ok]
  decide +kernel
def t65895 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65895_ok : checkTreeNode 11 72 9 [6,0,1,0,0,7,4,0,3,2] [8] [] t65895 = true := by
  decide +kernel
def t65894 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65894_ok : checkTreeNode 11 72 9 [6,0,1,0,7,0,4,8,3,2] [] [] t65894 = true := by
  decide +kernel
def t65893 : CertTree := (.branch false t104819 [(1,t104820),(3,t104821),(7,t104822)])
theorem t65893_ok : checkTreeNode 11 72 9 [6,0,1,0,7,8,4,0,3,2] [] [] t65893 = true := by
  dsimp only [t65893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104819_ok,t104820_ok,t104821_ok,t104822_ok]
  decide +kernel
def t65892 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65892_ok : checkTreeNode 11 72 9 [6,0,1,8,7,0,4,0,3,2] [] [] t65892 = true := by
  decide +kernel
def t65891 : CertTree := (.advance 1 3 t104818)
theorem t65891_ok : checkTreeNode 11 72 9 [6,8,1,0,7,0,4,0,3,2] [] [] t65891 = true := by
  dsimp only [t65891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104818_ok]
  decide +kernel
def t65890 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65890_ok : checkTreeNode 11 72 9 [6,0,1,0,7,0,4,0,3,2] [8] [] t65890 = true := by
  decide +kernel
def t65889 : CertTree := (.branch false t104813 [(1,t104814),(4,t104815),(5,t104816),(7,t104817)])
theorem t65889_ok : checkTreeNode 11 72 9 [6,0,1,7,0,0,4,0,3,2] [] [] t65889 = true := by
  dsimp only [t65889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104813_ok,t104814_ok,t104815_ok,t104816_ok,t104817_ok]
  decide +kernel
def t65888 : CertTree := (.branch false t104808 [(3,t104809),(4,t104810),(5,t104811),(7,t104812)])
theorem t65888_ok : checkTreeNode 11 72 9 [6,7,1,0,0,0,4,0,3,2] [] [] t65888 = true := by
  dsimp only [t65888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104808_ok,t104809_ok,t104810_ok,t104811_ok,t104812_ok]
  decide +kernel
def t34859 : CertTree := (.conflictDup 5 7 7 9)
theorem t34859_ok : checkTreeNode 11 72 8 [0,0,1,0,0,6,4,7,3,2] [] [] t34859 = true := by
  decide +kernel
def t34858 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34858_ok : checkTreeNode 11 72 8 [0,0,1,0,7,6,4,0,3,2] [] [] t34858 = true := by
  decide +kernel
def t34857 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c729029462c9),(666,p 0x54a41c420c3c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34857_ok : checkTreeNode 11 72 8 [0,0,1,7,0,6,4,0,3,2] [] [] t34857 = true := by
  decide +kernel
def t34856 : CertTree := (.dual 10001 [(167,p 0x54a41c520c54f1c830c4109),(333,p 0x54a41c520c44f1c830c4109),(167,p 0x54a41c520c44d1883084109),(333,p 0x54a41c520c3cd1883084109),(6000,p 0x3)] [])
theorem t34856_ok : checkTreeNode 11 72 8 [0,7,1,0,0,6,4,0,3,2] [] [] t34856 = true := by
  decide +kernel
def t34855 : CertTree := (.branch false t65911 [(1,t65912),(3,t65913),(4,t65914),(7,t65915)])
theorem t34855_ok : checkTreeNode 11 72 8 [7,0,1,0,0,6,4,0,3,2] [] [] t34855 = true := by
  dsimp only [t34855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65911_ok,t65912_ok,t65913_ok,t65914_ok,t65915_ok]
  decide +kernel
def t34854 : CertTree := (.dual 30 [(1,p 0xa94838a41889e31062cb),(2,p 0xa94838841879a2906249),(2,p 0x29081a29081c7),(1,p 0x162108145),(9,p 0x3)] [])
theorem t34854_ok : checkTreeNode 11 72 8 [0,0,1,0,0,6,4,0,3,2] [7] [] t34854 = true := by
  decide +kernel
def t34853 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34853_ok : checkTreeNode 11 72 8 [0,0,1,0,6,0,4,7,3,2] [] [] t34853 = true := by
  decide +kernel
def t34852 : CertTree := (.dual 9999 [(667,p 0x54a41c520c29051e390634b),(166,p 0x54a41c520c29051a31062c7),(1500,p 0x1c3)] [])
theorem t34852_ok : checkTreeNode 11 72 8 [0,0,1,0,6,7,4,0,3,2] [] [] t34852 = true := by
  decide +kernel
def t34851 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t34851_ok : checkTreeNode 11 72 8 [0,0,1,7,6,0,4,0,3,2] [] [] t34851 = true := by
  decide +kernel
def t34850 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b14830a4107),(3333,p 0xc6303),(1667,p 0x3)] [])
theorem t34850_ok : checkTreeNode 11 72 8 [0,7,1,0,6,0,4,0,3,2] [] [] t34850 = true := by
  decide +kernel
def t34849 : CertTree := (.branch false t65906 [(1,t65907),(3,t65908),(5,t65909),(7,t65910)])
theorem t34849_ok : checkTreeNode 11 72 8 [7,0,1,0,6,0,4,0,3,2] [] [] t34849 = true := by
  dsimp only [t34849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65906_ok,t65907_ok,t65908_ok,t65909_ok,t65910_ok]
  decide +kernel
def t34848 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t34848_ok : checkTreeNode 11 72 8 [0,0,1,0,6,0,4,0,3,2] [7] [] t34848 = true := by
  decide +kernel
def t34847 : CertTree := (.branch false t65900 [(0,t65901),(3,t65902),(4,t65903),(5,t65904),(7,t65905)])
theorem t34847_ok : checkTreeNode 11 72 8 [0,6,1,0,0,0,4,0,3,2] [] [] t34847 = true := by
  dsimp only [t34847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65900_ok,t65901_ok,t65902_ok,t65903_ok,t65904_ok,t65905_ok]
  decide +kernel
def t34846 : CertTree := (.dual 9 [(1,p 0x133cb1483121882),(1,p 0xf34b14830e1882)] [])
theorem t34846_ok : checkTreeNode 11 72 8 [6,0,1,0,0,0,4,7,3,2] [] [] t34846 = true := by
  decide +kernel
def t34845 : CertTree := (.branch false t65895 [(1,t65896),(3,t65897),(4,t65898),(7,t65899)])
theorem t34845_ok : checkTreeNode 11 72 8 [6,0,1,0,0,7,4,0,3,2] [] [] t34845 = true := by
  dsimp only [t34845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65895_ok,t65896_ok,t65897_ok,t65898_ok,t65899_ok]
  decide +kernel
def t34844 : CertTree := (.branch false t65890 [(1,t65891),(3,t65892),(5,t65893),(7,t65894)])
theorem t34844_ok : checkTreeNode 11 72 8 [6,0,1,0,7,0,4,0,3,2] [] [] t34844 = true := by
  dsimp only [t34844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65890_ok,t65891_ok,t65892_ok,t65893_ok,t65894_ok]
  decide +kernel
def t34843 : CertTree := (.advance 2 4 t65889)
theorem t34843_ok : checkTreeNode 11 72 8 [6,0,1,7,0,0,4,0,3,2] [] [] t34843 = true := by
  dsimp only [t34843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65889_ok]
  decide +kernel
def t34842 : CertTree := (.advance 1 3 t65888)
theorem t34842_ok : checkTreeNode 11 72 8 [6,7,1,0,0,0,4,0,3,2] [] [] t34842 = true := by
  dsimp only [t34842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65888_ok]
  decide +kernel
def t34841 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t34841_ok : checkTreeNode 11 72 8 [6,0,1,0,0,0,4,0,3,2] [7] [] t34841 = true := by
  decide +kernel
def t15526 : CertTree := (.dual 30 [(1,p 0x2a89e31062cb),(2,p 0x2279a2906249),(2,p 0x79a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t15526_ok : checkTreeNode 11 72 7 [0,0,1,0,0,0,4,6,3,2] [] [] t15526 = true := by
  decide +kernel
def t15525 : CertTree := (.branch false t34854 [(0,t34855),(1,t34856),(3,t34857),(4,t34858),(7,t34859)])
theorem t15525_ok : checkTreeNode 11 72 7 [0,0,1,0,0,6,4,0,3,2] [] [] t15525 = true := by
  dsimp only [t15525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34854_ok,t34855_ok,t34856_ok,t34857_ok,t34858_ok,t34859_ok]
  decide +kernel
def t15524 : CertTree := (.branch false t34848 [(0,t34849),(1,t34850),(3,t34851),(5,t34852),(7,t34853)])
theorem t15524_ok : checkTreeNode 11 72 7 [0,0,1,0,6,0,4,0,3,2] [] [] t15524 = true := by
  dsimp only [t15524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34848_ok,t34849_ok,t34850_ok,t34851_ok,t34852_ok,t34853_ok]
  decide +kernel
def t15523 : CertTree := (.dual 9999 [(667,p 0xa9483933c729029462c9),(666,p 0xa9483913c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t15523_ok : checkTreeNode 11 72 7 [0,0,1,6,0,0,4,0,3,2] [] [] t15523 = true := by
  decide +kernel
def t15522 : CertTree := (.advance 1 3 t34847)
theorem t15522_ok : checkTreeNode 11 72 7 [0,6,1,0,0,0,4,0,3,2] [] [] t15522 = true := by
  dsimp only [t15522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34847_ok]
  decide +kernel
def t15521 : CertTree := (.branch false t34841 [(1,t34842),(3,t34843),(4,t34844),(5,t34845),(7,t34846)])
theorem t15521_ok : checkTreeNode 11 72 7 [6,0,1,0,0,0,4,0,3,2] [] [] t15521 = true := by
  dsimp only [t15521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34841_ok,t34842_ok,t34843_ok,t34844_ok,t34845_ok,t34846_ok]
  decide +kernel
def t15520 : CertTree := (.dual 30 [(1,p 0x1529072a89e31062cb),(2,p 0x1529072279a2906249),(2,p 0xa42079a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t15520_ok : checkTreeNode 11 72 7 [0,0,1,0,0,0,4,0,3,2] [6] [] t15520 = true := by
  decide +kernel
def t5306 : CertTree := (.branch false t15520 [(0,t15521),(1,t15522),(3,t15523),(4,t15524),(5,t15525),(7,t15526)])
theorem t5306_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,4,0,3,2] [] [] t5306 = true := by
  dsimp only [t5306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15520_ok,t15521_ok,t15522_ok,t15523_ok,t15524_ok,t15525_ok,t15526_ok]
  decide +kernel
def t1411 : CertTree := (.conflictDup 0 2 3 5)
theorem t1411_ok : checkTreeNode 11 72 5 [2,3,0,1,4,0,0,0,0,0] [] [] t1411 = true := by
  decide +kernel
def t1410 : CertTree := (.conflictDup 0 2 2 4)
theorem t1410_ok : checkTreeNode 11 72 5 [2,3,4,1,0,0,0,0,0,0] [] [] t1410 = true := by
  decide +kernel
def t1409 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394834518828c2),(2,p 0xaaaaaa89e31482c418820c2),(2,p 0xaaaa9e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t1409_ok : checkTreeNode 11 72 5 [2,3,0,1,0,0,0,0,0,0] [4] [] t1409 = true := by
  decide +kernel
def t1408 : CertTree := (.dual 10002 [(1429,p 0xaa26962906247),(1428,p 0x79a59221061c3),(2857,p 0x68a5283)] [])
theorem t1408_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,0,4,3,2] [] [] t1408 = true := by
  decide +kernel
def t1407 : CertTree := (.advance 8 10 t5306)
theorem t1407_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,4,0,3,2] [] [] t1407 = true := by
  dsimp only [t1407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5306_ok]
  decide +kernel
end Pure11L72
