import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226551 : CertTree := (.conflictDup 2 5 7 10)
theorem t226551_ok : checkTreeNode 11 72 16 [1,5,15,3,4,9,11,12,2,8] [] [] t226551 = true := by
  decide +kernel
def t226550 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226550_ok : checkTreeNode 11 72 16 [1,5,0,3,4,9,11,12,2,8] [15] [] t226550 = true := by
  decide +kernel
def t221956 : CertTree := (.branch false t226550 [(2,t226551)])
theorem t221956_ok : checkTreeNode 11 72 15 [1,5,0,3,4,9,11,12,2,8] [] [] t221956 = true := by
  dsimp only [t221956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226550_ok,t226551_ok]
  decide +kernel
def t211217 : CertTree := (.conflictDup 0 4 7 10)
theorem t211217_ok : checkTreeNode 11 72 14 [1,5,13,3,4,11,9,12,2,8] [] [] t211217 = true := by
  decide +kernel
def t211216 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211216_ok : checkTreeNode 11 72 14 [1,5,0,3,4,11,9,12,2,8] [13] [] t211216 = true := by
  decide +kernel
def t211215 : CertTree := (.advance 7 9 t221956)
theorem t211215_ok : checkTreeNode 11 72 14 [1,5,0,3,4,9,11,12,2,8] [] [] t211215 = true := by
  dsimp only [t211215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221956_ok]
  decide +kernel
def t211214 : CertTree := (.conflictDup 5 7 7 10)
theorem t211214_ok : checkTreeNode 11 72 14 [1,5,0,3,4,13,8,10,2,9] [] [] t211214 = true := by
  decide +kernel
def t211213 : CertTree := (.conflictDup 1 4 7 10)
theorem t211213_ok : checkTreeNode 11 72 14 [1,5,13,3,4,0,8,10,2,9] [] [] t211213 = true := by
  decide +kernel
def t211212 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t211212_ok : checkTreeNode 11 72 14 [1,5,0,3,4,0,8,10,2,9] [13] [] t211212 = true := by
  decide +kernel
def t190248 : CertTree := (.conflictDup 5 7 7 9)
theorem t190248_ok : checkTreeNode 11 72 13 [1,10,0,3,4,9,5,12,2,6] [] [] t190248 = true := by
  decide +kernel
def t190247 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t190247_ok : checkTreeNode 11 72 13 [1,10,12,3,4,9,5,0,2,6] [] [] t190247 = true := by
  decide +kernel
def t190246 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190246_ok : checkTreeNode 11 72 13 [1,10,0,3,4,9,5,0,2,6] [12] [] t190246 = true := by
  decide +kernel
def t190245 : CertTree := (.conflictDup 3 6 7 10)
theorem t190245_ok : checkTreeNode 11 72 13 [1,9,0,3,4,12,5,11,2,6] [] [] t190245 = true := by
  decide +kernel
def t190244 : CertTree := (.conflictDup 2 5 7 10)
theorem t190244_ok : checkTreeNode 11 72 13 [1,9,12,3,4,0,5,11,2,6] [] [] t190244 = true := by
  decide +kernel
def t190243 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190243_ok : checkTreeNode 11 72 13 [1,9,0,3,4,0,5,11,2,6] [12] [] t190243 = true := by
  decide +kernel
def t190242 : CertTree := (.conflictDup 4 7 7 10)
theorem t190242_ok : checkTreeNode 11 72 13 [1,9,0,3,4,11,5,12,2,6] [] [] t190242 = true := by
  decide +kernel
def t190241 : CertTree := (.conflictDup 2 4 4 6)
theorem t190241_ok : checkTreeNode 11 72 13 [1,9,12,3,4,11,5,0,2,6] [] [] t190241 = true := by
  decide +kernel
def t190240 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190240_ok : checkTreeNode 11 72 13 [1,9,0,3,4,11,5,0,2,6] [12] [] t190240 = true := by
  decide +kernel
def t190239 : CertTree := (.conflictDup 5 7 7 10)
theorem t190239_ok : checkTreeNode 11 72 13 [1,5,0,3,4,12,9,11,2,8] [] [] t190239 = true := by
  decide +kernel
def t190238 : CertTree := (.conflictDup 0 4 7 10)
theorem t190238_ok : checkTreeNode 11 72 13 [1,5,12,3,4,0,9,11,2,8] [] [] t190238 = true := by
  decide +kernel
def t190237 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190237_ok : checkTreeNode 11 72 13 [1,5,0,3,4,0,9,11,2,8] [12] [] t190237 = true := by
  decide +kernel
def t190236 : CertTree := (.branch false t211216 [(2,t211217)])
theorem t190236_ok : checkTreeNode 11 72 13 [1,5,0,3,4,11,9,12,2,8] [] [] t190236 = true := by
  dsimp only [t190236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211216_ok,t211217_ok]
  decide +kernel
def t190235 : CertTree := (.conflictDup 1 4 5 7)
theorem t190235_ok : checkTreeNode 11 72 13 [1,5,12,3,4,11,9,0,2,8] [] [] t190235 = true := by
  decide +kernel
def t190234 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190234_ok : checkTreeNode 11 72 13 [1,5,0,3,4,11,9,0,2,8] [12] [] t190234 = true := by
  decide +kernel
def t190233 : CertTree := (.advance 4 6 t211215)
theorem t190233_ok : checkTreeNode 11 72 13 [1,5,0,3,4,9,11,12,2,8] [] [] t190233 = true := by
  dsimp only [t190233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211215_ok]
  decide +kernel
def t190232 : CertTree := (.conflictDup 1 4 5 7)
theorem t190232_ok : checkTreeNode 11 72 13 [1,5,12,3,4,9,11,0,2,8] [] [] t190232 = true := by
  decide +kernel
def t190231 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190231_ok : checkTreeNode 11 72 13 [1,5,0,3,4,9,11,0,2,8] [12] [] t190231 = true := by
  decide +kernel
def t190230 : CertTree := (.branch false t211212 [(2,t211213),(5,t211214)])
theorem t190230_ok : checkTreeNode 11 72 13 [1,5,0,3,4,0,8,10,2,9] [] [] t190230 = true := by
  dsimp only [t190230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211212_ok,t211213_ok,t211214_ok]
  decide +kernel
def t190229 : CertTree := (.conflictDup 4 6 7 9)
theorem t190229_ok : checkTreeNode 11 72 13 [1,5,0,3,4,10,8,12,2,9] [] [] t190229 = true := by
  decide +kernel
def t190228 : CertTree := (.conflictDup 0 3 5 7)
theorem t190228_ok : checkTreeNode 11 72 13 [1,5,12,3,4,10,8,0,2,9] [] [] t190228 = true := by
  decide +kernel
def t190227 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190227_ok : checkTreeNode 11 72 13 [1,5,0,3,4,10,8,0,2,9] [12] [] t190227 = true := by
  decide +kernel
def t160474 : CertTree := (.branch false t190246 [(2,t190247),(7,t190248)])
theorem t160474_ok : checkTreeNode 11 72 12 [1,10,0,3,4,9,5,0,2,6] [] [] t160474 = true := by
  dsimp only [t160474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190246_ok,t190247_ok,t190248_ok]
  decide +kernel
def t160473 : CertTree := (.branch false t190243 [(2,t190244),(5,t190245)])
theorem t160473_ok : checkTreeNode 11 72 12 [1,9,0,3,4,0,5,11,2,6] [] [] t160473 = true := by
  dsimp only [t160473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190243_ok,t190244_ok,t190245_ok]
  decide +kernel
def t160472 : CertTree := (.branch false t190240 [(2,t190241),(7,t190242)])
theorem t160472_ok : checkTreeNode 11 72 12 [1,9,0,3,4,11,5,0,2,6] [] [] t160472 = true := by
  dsimp only [t160472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190240_ok,t190241_ok,t190242_ok]
  decide +kernel
def t160471 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160471_ok : checkTreeNode 11 72 12 [1,9,11,3,4,0,5,0,2,6] [] [] t160471 = true := by
  decide +kernel
def t160470 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t160470_ok : checkTreeNode 11 72 12 [1,9,0,3,4,0,5,0,2,6] [11] [] t160470 = true := by
  decide +kernel
def t160469 : CertTree := (.branch false t190237 [(2,t190238),(5,t190239)])
theorem t160469_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,9,11,2,8] [] [] t160469 = true := by
  dsimp only [t160469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190237_ok,t190238_ok,t190239_ok]
  decide +kernel
def t160468 : CertTree := (.branch false t190234 [(2,t190235),(7,t190236)])
theorem t160468_ok : checkTreeNode 11 72 12 [1,5,0,3,4,11,9,0,2,8] [] [] t160468 = true := by
  dsimp only [t160468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190234_ok,t190235_ok,t190236_ok]
  decide +kernel
def t160467 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t160467_ok : checkTreeNode 11 72 12 [1,5,11,3,4,0,9,0,2,8] [] [] t160467 = true := by
  decide +kernel
def t160466 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160466_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,9,0,2,8] [11] [] t160466 = true := by
  decide +kernel
def t160465 : CertTree := (.conflictDup 4 6 7 9)
theorem t160465_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,0,11,2,8] [] [] t160465 = true := by
  decide +kernel
def t160464 : CertTree := (.branch false t190231 [(2,t190232),(7,t190233)])
theorem t160464_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,11,0,2,8] [] [] t160464 = true := by
  dsimp only [t160464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190231_ok,t190232_ok,t190233_ok]
  decide +kernel
def t160463 : CertTree := (.conflictDup 1 3 3 6)
theorem t160463_ok : checkTreeNode 11 72 12 [1,5,11,3,4,9,0,0,2,8] [] [] t160463 = true := by
  decide +kernel
def t160462 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t160462_ok : checkTreeNode 11 72 12 [1,5,0,3,4,9,0,0,2,8] [11] [] t160462 = true := by
  decide +kernel
def t160461 : CertTree := (.advance 7 9 t190230)
theorem t160461_ok : checkTreeNode 11 72 12 [1,5,0,3,4,0,8,10,2,9] [] [] t160461 = true := by
  dsimp only [t160461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190230_ok]
  decide +kernel
def t160460 : CertTree := (.branch false t190227 [(2,t190228),(7,t190229)])
theorem t160460_ok : checkTreeNode 11 72 12 [1,5,0,3,4,10,8,0,2,9] [] [] t160460 = true := by
  dsimp only [t160460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190227_ok,t190228_ok,t190229_ok]
  decide +kernel
def t124172 : CertTree := (.conflictDup 3 6 7 10)
theorem t124172_ok : checkTreeNode 11 72 11 [1,0,0,3,4,10,5,9,2,6] [] [] t124172 = true := by
  decide +kernel
def t124171 : CertTree := (.conflictDup 2 5 7 10)
theorem t124171_ok : checkTreeNode 11 72 11 [1,0,10,3,4,0,5,9,2,6] [] [] t124171 = true := by
  decide +kernel
def t124170 : CertTree := (.conflictDup 0 2 7 9)
theorem t124170_ok : checkTreeNode 11 72 11 [1,10,0,3,4,0,5,9,2,6] [] [] t124170 = true := by
  decide +kernel
def t124169 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t124169_ok : checkTreeNode 11 72 11 [1,0,0,3,4,0,5,9,2,6] [10] [] t124169 = true := by
  decide +kernel
def t124168 : CertTree := (.conflictDup 4 7 7 10)
theorem t124168_ok : checkTreeNode 11 72 11 [1,0,0,3,4,9,5,10,2,6] [] [] t124168 = true := by
  decide +kernel
def t124167 : CertTree := (.conflictDup 2 4 4 6)
theorem t124167_ok : checkTreeNode 11 72 11 [1,0,10,3,4,9,5,0,2,6] [] [] t124167 = true := by
  decide +kernel
def t124166 : CertTree := (.advance 0 2 t160474)
theorem t124166_ok : checkTreeNode 11 72 11 [1,10,0,3,4,9,5,0,2,6] [] [] t124166 = true := by
  dsimp only [t124166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160474_ok]
  decide +kernel
def t124165 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t124165_ok : checkTreeNode 11 72 11 [1,0,0,3,4,9,5,0,2,6] [10] [] t124165 = true := by
  decide +kernel
def t124164 : CertTree := (.conflictDup 2 4 7 9)
theorem t124164_ok : checkTreeNode 11 72 11 [1,0,9,3,4,0,5,10,2,6] [] [] t124164 = true := by
  decide +kernel
def t124163 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t124163_ok : checkTreeNode 11 72 11 [1,0,9,3,4,10,5,0,2,6] [] [] t124163 = true := by
  decide +kernel
def t124162 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t124162_ok : checkTreeNode 11 72 11 [1,10,9,3,4,0,5,0,2,6] [] [] t124162 = true := by
  decide +kernel
def t124161 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t124161_ok : checkTreeNode 11 72 11 [1,0,9,3,4,0,5,0,2,6] [10] [] t124161 = true := by
  decide +kernel
def t124160 : CertTree := (.branch false t160470 [(2,t160471),(5,t160472),(7,t160473)])
theorem t124160_ok : checkTreeNode 11 72 11 [1,9,0,3,4,0,5,0,2,6] [] [] t124160 = true := by
  dsimp only [t124160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160470_ok,t160471_ok,t160472_ok,t160473_ok]
  decide +kernel
def t124159 : CertTree := (.branch false t160466 [(2,t160467),(5,t160468),(7,t160469)])
theorem t124159_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,9,0,2,8] [] [] t124159 = true := by
  dsimp only [t124159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160466_ok,t160467_ok,t160468_ok,t160469_ok]
  decide +kernel
def t124158 : CertTree := (.branch false t160462 [(2,t160463),(6,t160464),(7,t160465)])
theorem t124158_ok : checkTreeNode 11 72 11 [1,5,0,3,4,9,0,0,2,8] [] [] t124158 = true := by
  dsimp only [t124158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160462_ok,t160463_ok,t160464_ok,t160465_ok]
  decide +kernel
def t124157 : CertTree := (.advance 8 10 t160461)
theorem t124157_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,8,10,2,9] [] [] t124157 = true := by
  dsimp only [t124157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160461_ok]
  decide +kernel
def t124156 : CertTree := (.advance 8 10 t160460)
theorem t124156_ok : checkTreeNode 11 72 11 [1,5,0,3,4,10,8,0,2,9] [] [] t124156 = true := by
  dsimp only [t124156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160460_ok]
  decide +kernel
def t124155 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t124155_ok : checkTreeNode 11 72 11 [1,5,10,3,4,0,8,0,2,9] [] [] t124155 = true := by
  decide +kernel
def t124154 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124154_ok : checkTreeNode 11 72 11 [1,5,0,3,4,0,8,0,2,9] [10] [] t124154 = true := by
  decide +kernel
def t85332 : CertTree := (.branch false t124169 [(1,t124170),(2,t124171),(5,t124172)])
theorem t85332_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,5,9,2,6] [] [] t85332 = true := by
  dsimp only [t85332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124169_ok,t124170_ok,t124171_ok,t124172_ok]
  decide +kernel
def t85331 : CertTree := (.branch false t124165 [(1,t124166),(2,t124167),(7,t124168)])
theorem t85331_ok : checkTreeNode 11 72 10 [1,0,0,3,4,9,5,0,2,6] [] [] t85331 = true := by
  dsimp only [t85331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124165_ok,t124166_ok,t124167_ok,t124168_ok]
  decide +kernel
def t85330 : CertTree := (.branch false t124161 [(1,t124162),(5,t124163),(7,t124164)])
theorem t85330_ok : checkTreeNode 11 72 10 [1,0,9,3,4,0,5,0,2,6] [] [] t85330 = true := by
  dsimp only [t85330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124161_ok,t124162_ok,t124163_ok,t124164_ok]
  decide +kernel
def t85329 : CertTree := (.advance 0 2 t124160)
theorem t85329_ok : checkTreeNode 11 72 10 [1,9,0,3,4,0,5,0,2,6] [] [] t85329 = true := by
  dsimp only [t85329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124160_ok]
  decide +kernel
def t85328 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t85328_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,5,0,2,6] [9] [] t85328 = true := by
  decide +kernel
def t85327 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t85327_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,0,9,2,8] [] [] t85327 = true := by
  decide +kernel
def t85326 : CertTree := (.advance 8 10 t124159)
theorem t85326_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,9,0,2,8] [] [] t85326 = true := by
  dsimp only [t85326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124159_ok]
  decide +kernel
def t85325 : CertTree := (.advance 8 10 t124158)
theorem t85325_ok : checkTreeNode 11 72 10 [1,5,0,3,4,9,0,0,2,8] [] [] t85325 = true := by
  dsimp only [t85325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124158_ok]
  decide +kernel
def t85324 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t85324_ok : checkTreeNode 11 72 10 [1,5,9,3,4,0,0,0,2,8] [] [] t85324 = true := by
  decide +kernel
def t85323 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85323_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,0,0,2,8] [9] [] t85323 = true := by
  decide +kernel
def t85322 : CertTree := (.branch false t124154 [(2,t124155),(5,t124156),(7,t124157)])
theorem t85322_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,8,0,2,9] [] [] t85322 = true := by
  dsimp only [t85322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124154_ok,t124155_ok,t124156_ok,t124157_ok]
  decide +kernel
def t85321 : CertTree := (.dual 10003 [(526,p 0xa94a48a520528e4c9314418834518828c2),(527,p 0xa94a48a520528e44731439882c518828c2)] [])
theorem t85321_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,8,9,2,0] [] [] t85321 = true := by
  decide +kernel
def t85320 : CertTree := (.dual 10002 [(370,p 0xa94a4952907128308414420834618830c2),(618,p 0x2a529254a41c420c2c518828c2),(308,p 0x54a5244a10),(741,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t85320_ok : checkTreeNode 11 72 10 [1,5,0,3,4,9,8,0,2,0] [] [] t85320 = true := by
  decide +kernel
def t85319 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t85319_ok : checkTreeNode 11 72 10 [1,5,9,3,4,0,8,0,2,0] [] [] t85319 = true := by
  decide +kernel
def t85318 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t85318_ok : checkTreeNode 11 72 10 [1,5,0,3,4,0,8,0,2,0] [9] [] t85318 = true := by
  decide +kernel
def t51037 : CertTree := (.branch false t85328 [(1,t85329),(2,t85330),(5,t85331),(7,t85332)])
theorem t51037_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,5,0,2,6] [] [] t51037 = true := by
  dsimp only [t51037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85328_ok,t85329_ok,t85330_ok,t85331_ok,t85332_ok]
  decide +kernel
def t51036 : CertTree := (.branch false t85323 [(2,t85324),(5,t85325),(6,t85326),(7,t85327)])
theorem t51036_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,0,0,2,8] [] [] t51036 = true := by
  dsimp only [t51036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85323_ok,t85324_ok,t85325_ok,t85326_ok,t85327_ok]
  decide +kernel
def t51035 : CertTree := (.dual 10002 [(182,p 0x15294914a4154c9314418834518828c2),(909,p 0x15294914a4133c731431882c518828c2),(3273,p 0x1529491e318c)] [])
theorem t51035_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,0,8,2,0] [] [] t51035 = true := by
  decide +kernel
def t51034 : CertTree := (.branch false t85318 [(2,t85319),(5,t85320),(7,t85321),(9,t85322)])
theorem t51034_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,8,0,2,0] [] [] t51034 = true := by
  dsimp only [t51034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85318_ok,t85319_ok,t85320_ok,t85321_ok,t85322_ok]
  decide +kernel
def t51033 : CertTree := (.dual 13 [(1,p 0x1529492aa92730939441c834618830c2),(1,p 0x2a52924c739c18c6)] [])
theorem t51033_ok : checkTreeNode 11 72 9 [1,5,0,3,4,8,0,0,2,0] [] [] t51033 = true := by
  decide +kernel
def t51032 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t51032_ok : checkTreeNode 11 72 9 [1,5,8,3,4,0,0,0,2,0] [] [] t51032 = true := by
  decide +kernel
def t51031 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t51031_ok : checkTreeNode 11 72 9 [1,5,0,3,4,0,0,0,2,0] [8] [] t51031 = true := by
  decide +kernel
def t26162 : CertTree := (.advance 8 10 t51037)
theorem t26162_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,5,0,2,6] [] [] t26162 = true := by
  dsimp only [t26162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51037_ok]
  decide +kernel
def t26161 : CertTree := (.branch false t51031 [(2,t51032),(5,t51033),(6,t51034),(7,t51035),(9,t51036)])
theorem t26161_ok : checkTreeNode 11 72 8 [1,5,0,3,4,0,0,0,2,0] [] [] t26161 = true := by
  dsimp only [t26161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51031_ok,t51032_ok,t51033_ok,t51034_ok,t51035_ok,t51036_ok]
  decide +kernel
def t10670 : CertTree := (.advance 3 5 t26162)
theorem t10670_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,5,0,2,6] [] [] t10670 = true := by
  dsimp only [t10670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26162_ok]
  decide +kernel
def t10669 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c98e62873105962082),(666,p 0x15294914a40a51c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t10669_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,5,6,2,0] [] [] t10669 = true := by
  decide +kernel
def t10668 : CertTree := (.dual 9998 [(637,p 0xa94a495290714830a41479a3082),(196,p 0xa94a495290714830a41438e1882),(1128,p 0x54a52438a1082),(294,p 0x1529490a1082)] [])
theorem t10668_ok : checkTreeNode 11 72 7 [1,0,0,3,4,6,5,0,2,0] [] [] t10668 = true := by
  decide +kernel
def t10667 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10667_ok : checkTreeNode 11 72 7 [1,0,6,3,4,0,5,0,2,0] [] [] t10667 = true := by
  decide +kernel
def t10666 : CertTree := (.conflictDup 0 2 3 5)
theorem t10666_ok : checkTreeNode 11 72 7 [1,6,0,3,4,0,5,0,2,0] [] [] t10666 = true := by
  decide +kernel
def t10665 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t10665_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,5,0,2,0] [6] [] t10665 = true := by
  decide +kernel
def t10664 : CertTree := (.advance 3 5 t26161)
theorem t10664_ok : checkTreeNode 11 72 7 [1,5,0,3,4,0,0,0,2,0] [] [] t10664 = true := by
  dsimp only [t10664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26161_ok]
  decide +kernel
def t3368 : CertTree := (.conflictDup 3 5 8 10)
theorem t3368_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,0,2,5] [] [] t3368 = true := by
  decide +kernel
def t3367 : CertTree := (.conflictDup 3 5 7 9)
theorem t3367_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,5,2,0] [] [] t3367 = true := by
  decide +kernel
def t3366 : CertTree := (.branch false t10665 [(1,t10666),(2,t10667),(5,t10668),(7,t10669),(9,t10670)])
theorem t3366_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,5,0,2,0] [] [] t3366 = true := by
  dsimp only [t3366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10665_ok,t10666_ok,t10667_ok,t10668_ok,t10669_ok,t10670_ok]
  decide +kernel
def t3365 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t3365_ok : checkTreeNode 11 72 6 [1,0,0,3,4,5,0,0,2,0] [] [] t3365 = true := by
  decide +kernel
def t3364 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t3364_ok : checkTreeNode 11 72 6 [1,0,5,3,4,0,0,0,2,0] [] [] t3364 = true := by
  decide +kernel
def t3363 : CertTree := (.advance 0 2 t10664)
theorem t3363_ok : checkTreeNode 11 72 6 [1,5,0,3,4,0,0,0,2,0] [] [] t3363 = true := by
  dsimp only [t3363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10664_ok]
  decide +kernel
def t3362 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t3362_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,0,0,2,0] [5] [] t3362 = true := by
  decide +kernel
def t745 : CertTree := (.branch false t3362 [(1,t3363),(2,t3364),(5,t3365),(6,t3366),(7,t3367),(9,t3368)])
theorem t745_ok : checkTreeNode 11 72 5 [1,0,0,3,4,0,0,0,2,0] [] [] t745 = true := by
  dsimp only [t745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3362_ok,t3363_ok,t3364_ok,t3365_ok,t3366_ok,t3367_ok,t3368_ok]
  decide +kernel
end Pure11L72
