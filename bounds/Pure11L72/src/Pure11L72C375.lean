import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225802 : CertTree := (.conflictDup 2 5 7 10)
theorem t225802_ok : checkTreeNode 11 72 15 [6,7,10,8,1,11,4,14,3,2] [] [] t225802 = true := by
  decide +kernel
def t225801 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225801_ok : checkTreeNode 11 72 15 [6,7,10,8,1,11,4,0,3,2] [14] [] t225801 = true := by
  decide +kernel
def t220293 : CertTree := (.branch false t225801 [(7,t225802)])
theorem t220293_ok : checkTreeNode 11 72 14 [6,7,10,8,1,11,4,0,3,2] [] [] t220293 = true := by
  dsimp only [t220293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225801_ok,t225802_ok]
  decide +kernel
def t207594 : CertTree := (.conflictDup 4 7 7 9)
theorem t207594_ok : checkTreeNode 11 72 13 [6,7,0,8,1,10,4,12,3,2] [] [] t207594 = true := by
  decide +kernel
def t207593 : CertTree := (.conflictDup 1 3 3 6)
theorem t207593_ok : checkTreeNode 11 72 13 [6,7,12,8,1,10,4,0,3,2] [] [] t207593 = true := by
  decide +kernel
def t207592 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207592_ok : checkTreeNode 11 72 13 [6,7,0,8,1,10,4,0,3,2] [12] [] t207592 = true := by
  decide +kernel
def t207591 : CertTree := (.advance 0 2 t220293)
theorem t207591_ok : checkTreeNode 11 72 13 [6,7,10,8,1,11,4,0,3,2] [] [] t207591 = true := by
  dsimp only [t207591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220293_ok]
  decide +kernel
def t183217 : CertTree := (.conflictDup 2 4 7 10)
theorem t183217_ok : checkTreeNode 11 72 12 [6,8,7,9,1,0,4,11,3,2] [] [] t183217 = true := by
  decide +kernel
def t183216 : CertTree := (.conflictDup 1 3 5 7)
theorem t183216_ok : checkTreeNode 11 72 12 [6,8,7,9,1,11,4,0,3,2] [] [] t183216 = true := by
  decide +kernel
def t183215 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183215_ok : checkTreeNode 11 72 12 [6,8,7,9,1,0,4,0,3,2] [11] [] t183215 = true := by
  decide +kernel
def t183214 : CertTree := (.branch false t207592 [(2,t207593),(7,t207594)])
theorem t183214_ok : checkTreeNode 11 72 12 [6,7,0,8,1,10,4,0,3,2] [] [] t183214 = true := by
  dsimp only [t183214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207592_ok,t207593_ok,t207594_ok]
  decide +kernel
def t183213 : CertTree := (.conflictDup 2 4 6 9)
theorem t183213_ok : checkTreeNode 11 72 12 [6,7,10,8,1,0,4,11,3,2] [] [] t183213 = true := by
  decide +kernel
def t183212 : CertTree := (.advance 4 6 t207591)
theorem t183212_ok : checkTreeNode 11 72 12 [6,7,10,8,1,11,4,0,3,2] [] [] t183212 = true := by
  dsimp only [t183212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207591_ok]
  decide +kernel
def t183211 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183211_ok : checkTreeNode 11 72 12 [6,7,10,8,1,0,4,0,3,2] [11] [] t183211 = true := by
  decide +kernel
def t183210 : CertTree := (.conflictDup 2 5 6 9)
theorem t183210_ok : checkTreeNode 11 72 12 [6,7,8,9,1,0,4,11,3,2] [] [] t183210 = true := by
  decide +kernel
def t183209 : CertTree := (.conflictDup 1 3 5 7)
theorem t183209_ok : checkTreeNode 11 72 12 [6,7,8,9,1,11,4,0,3,2] [] [] t183209 = true := by
  decide +kernel
def t183208 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t183208_ok : checkTreeNode 11 72 12 [6,7,8,9,1,0,4,0,3,2] [11] [] t183208 = true := by
  decide +kernel
def t150310 : CertTree := (.conflictDup 0 2 7 9)
theorem t150310_ok : checkTreeNode 11 72 11 [7,6,0,8,1,0,4,10,3,2] [] [] t150310 = true := by
  decide +kernel
def t150309 : CertTree := (.dual 9997 [(714,p 0x15290714830a4144a083c618830c2),(715,p 0x18c6)] [])
theorem t150309_ok : checkTreeNode 11 72 11 [7,6,0,8,1,10,4,0,3,2] [] [] t150309 = true := by
  decide +kernel
def t150308 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t150308_ok : checkTreeNode 11 72 11 [7,6,10,8,1,0,4,0,3,2] [] [] t150308 = true := by
  decide +kernel
def t150307 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t150307_ok : checkTreeNode 11 72 11 [7,6,0,8,1,0,4,0,3,2] [10] [] t150307 = true := by
  decide +kernel
def t150306 : CertTree := (.conflictDup 0 2 7 10)
theorem t150306_ok : checkTreeNode 11 72 11 [6,9,0,7,1,0,4,10,3,2] [] [] t150306 = true := by
  decide +kernel
def t150305 : CertTree := (.conflictDup 0 2 4 7)
theorem t150305_ok : checkTreeNode 11 72 11 [6,9,0,7,1,10,4,0,3,2] [] [] t150305 = true := by
  decide +kernel
def t150304 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t150304_ok : checkTreeNode 11 72 11 [6,9,10,7,1,0,4,0,3,2] [] [] t150304 = true := by
  decide +kernel
def t150303 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t150303_ok : checkTreeNode 11 72 11 [6,9,0,7,1,0,4,0,3,2] [10] [] t150303 = true := by
  decide +kernel
def t150302 : CertTree := (.branch false t183215 [(5,t183216),(7,t183217)])
theorem t150302_ok : checkTreeNode 11 72 11 [6,8,7,9,1,0,4,0,3,2] [] [] t150302 = true := by
  dsimp only [t150302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183215_ok,t183216_ok,t183217_ok]
  decide +kernel
def t150301 : CertTree := (.conflictDup 0 2 7 9)
theorem t150301_ok : checkTreeNode 11 72 11 [6,7,0,8,1,0,4,10,3,2] [] [] t150301 = true := by
  decide +kernel
def t150300 : CertTree := (.advance 4 6 t183214)
theorem t150300_ok : checkTreeNode 11 72 11 [6,7,0,8,1,10,4,0,3,2] [] [] t150300 = true := by
  dsimp only [t150300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183214_ok]
  decide +kernel
def t150299 : CertTree := (.branch false t183211 [(5,t183212),(7,t183213)])
theorem t150299_ok : checkTreeNode 11 72 11 [6,7,10,8,1,0,4,0,3,2] [] [] t150299 = true := by
  dsimp only [t150299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183211_ok,t183212_ok,t183213_ok]
  decide +kernel
def t150298 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t150298_ok : checkTreeNode 11 72 11 [6,7,0,8,1,0,4,0,3,2] [10] [] t150298 = true := by
  decide +kernel
def t150297 : CertTree := (.branch false t183208 [(5,t183209),(7,t183210)])
theorem t150297_ok : checkTreeNode 11 72 11 [6,7,8,9,1,0,4,0,3,2] [] [] t150297 = true := by
  dsimp only [t150297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183208_ok,t183209_ok,t183210_ok]
  decide +kernel
def t111141 : CertTree := (.conflictDup 1 3 7 10)
theorem t111141_ok : checkTreeNode 11 72 10 [7,8,6,0,1,0,4,9,3,2] [] [] t111141 = true := by
  decide +kernel
def t111140 : CertTree := (.conflictDup 1 3 4 7)
theorem t111140_ok : checkTreeNode 11 72 10 [7,8,6,0,1,9,4,0,3,2] [] [] t111140 = true := by
  decide +kernel
def t111139 : CertTree := (.conflictDup 0 2 2 4)
theorem t111139_ok : checkTreeNode 11 72 10 [7,8,6,9,1,0,4,0,3,2] [] [] t111139 = true := by
  decide +kernel
def t111138 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111138_ok : checkTreeNode 11 72 10 [7,8,6,0,1,0,4,0,3,2] [9] [] t111138 = true := by
  decide +kernel
def t111137 : CertTree := (.conflictDup 0 2 7 10)
theorem t111137_ok : checkTreeNode 11 72 10 [8,6,7,0,1,0,4,9,3,2] [] [] t111137 = true := by
  decide +kernel
def t111136 : CertTree := (.conflictDup 1 3 5 7)
theorem t111136_ok : checkTreeNode 11 72 10 [8,6,7,0,1,9,4,0,3,2] [] [] t111136 = true := by
  decide +kernel
def t111135 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t111135_ok : checkTreeNode 11 72 10 [8,6,7,9,1,0,4,0,3,2] [] [] t111135 = true := by
  decide +kernel
def t111134 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111134_ok : checkTreeNode 11 72 10 [8,6,7,0,1,0,4,0,3,2] [9] [] t111134 = true := by
  decide +kernel
def t111133 : CertTree := (.branch false t150307 [(2,t150308),(5,t150309),(7,t150310)])
theorem t111133_ok : checkTreeNode 11 72 10 [7,6,0,8,1,0,4,0,3,2] [] [] t111133 = true := by
  dsimp only [t111133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150307_ok,t150308_ok,t150309_ok,t150310_ok]
  decide +kernel
def t111132 : CertTree := (.conflictDup 1 3 7 10)
theorem t111132_ok : checkTreeNode 11 72 10 [7,6,8,0,1,0,4,9,3,2] [] [] t111132 = true := by
  decide +kernel
def t111131 : CertTree := (.conflictDup 0 2 5 7)
theorem t111131_ok : checkTreeNode 11 72 10 [7,6,8,0,1,9,4,0,3,2] [] [] t111131 = true := by
  decide +kernel
def t111130 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t111130_ok : checkTreeNode 11 72 10 [7,6,8,9,1,0,4,0,3,2] [] [] t111130 = true := by
  decide +kernel
def t111129 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111129_ok : checkTreeNode 11 72 10 [7,6,8,0,1,0,4,0,3,2] [9] [] t111129 = true := by
  decide +kernel
def t111128 : CertTree := (.dual 4 [(1,p 0x3c731458e1082)] [])
theorem t111128_ok : checkTreeNode 11 72 10 [6,0,0,7,1,0,4,9,3,2] [] [] t111128 = true := by
  decide +kernel
def t111127 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t111127_ok : checkTreeNode 11 72 10 [6,0,0,7,1,9,4,0,3,2] [] [] t111127 = true := by
  decide +kernel
def t111126 : CertTree := (.dual 6 [(1,p 0x1529071e398a1cc4161882)] [])
theorem t111126_ok : checkTreeNode 11 72 10 [6,0,9,7,1,0,4,0,3,2] [] [] t111126 = true := by
  decide +kernel
def t111125 : CertTree := (.branch false t150303 [(2,t150304),(5,t150305),(7,t150306)])
theorem t111125_ok : checkTreeNode 11 72 10 [6,9,0,7,1,0,4,0,3,2] [] [] t111125 = true := by
  dsimp only [t111125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150303_ok,t150304_ok,t150305_ok,t150306_ok]
  decide +kernel
def t111124 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t111124_ok : checkTreeNode 11 72 10 [6,0,0,7,1,0,4,0,3,2] [9] [] t111124 = true := by
  decide +kernel
def t111123 : CertTree := (.conflictDup 0 2 7 10)
theorem t111123_ok : checkTreeNode 11 72 10 [6,8,7,0,1,0,4,9,3,2] [] [] t111123 = true := by
  decide +kernel
def t111122 : CertTree := (.conflictDup 0 2 4 7)
theorem t111122_ok : checkTreeNode 11 72 10 [6,8,7,0,1,9,4,0,3,2] [] [] t111122 = true := by
  decide +kernel
def t111121 : CertTree := (.advance 3 5 t150302)
theorem t111121_ok : checkTreeNode 11 72 10 [6,8,7,9,1,0,4,0,3,2] [] [] t111121 = true := by
  dsimp only [t111121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150302_ok]
  decide +kernel
def t111120 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111120_ok : checkTreeNode 11 72 10 [6,8,7,0,1,0,4,0,3,2] [9] [] t111120 = true := by
  decide +kernel
def t111119 : CertTree := (.branch false t150298 [(2,t150299),(5,t150300),(7,t150301)])
theorem t111119_ok : checkTreeNode 11 72 10 [6,7,0,8,1,0,4,0,3,2] [] [] t111119 = true := by
  dsimp only [t111119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150298_ok,t150299_ok,t150300_ok,t150301_ok]
  decide +kernel
def t111118 : CertTree := (.conflictDup 0 2 6 8)
theorem t111118_ok : checkTreeNode 11 72 10 [6,7,8,0,1,0,4,9,3,2] [] [] t111118 = true := by
  decide +kernel
def t111117 : CertTree := (.conflictDup 0 2 5 7)
theorem t111117_ok : checkTreeNode 11 72 10 [6,7,8,0,1,9,4,0,3,2] [] [] t111117 = true := by
  decide +kernel
def t111116 : CertTree := (.advance 3 5 t150297)
theorem t111116_ok : checkTreeNode 11 72 10 [6,7,8,9,1,0,4,0,3,2] [] [] t111116 = true := by
  dsimp only [t111116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150297_ok]
  decide +kernel
def t111115 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111115_ok : checkTreeNode 11 72 10 [6,7,8,0,1,0,4,0,3,2] [9] [] t111115 = true := by
  decide +kernel
def t71399 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71399_ok : checkTreeNode 11 72 9 [7,0,6,0,1,0,4,8,3,2] [] [] t71399 = true := by
  decide +kernel
def t71398 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t71398_ok : checkTreeNode 11 72 9 [7,0,6,0,1,8,4,0,3,2] [] [] t71398 = true := by
  decide +kernel
def t71397 : CertTree := (.dual 10002 [(833,p 0x2a520e3c7314398818c3161882),(834,p 0x1529071e398a18c4161882)] [])
theorem t71397_ok : checkTreeNode 11 72 9 [7,0,6,8,1,0,4,0,3,2] [] [] t71397 = true := by
  decide +kernel
def t71396 : CertTree := (.branch false t111138 [(3,t111139),(5,t111140),(7,t111141)])
theorem t71396_ok : checkTreeNode 11 72 9 [7,8,6,0,1,0,4,0,3,2] [] [] t71396 = true := by
  dsimp only [t71396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111138_ok,t111139_ok,t111140_ok,t111141_ok]
  decide +kernel
def t71395 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71395_ok : checkTreeNode 11 72 9 [7,0,6,0,1,0,4,0,3,2] [8] [] t71395 = true := by
  decide +kernel
def t71394 : CertTree := (.conflictDup 1 3 7 10)
theorem t71394_ok : checkTreeNode 11 72 9 [0,6,7,0,1,0,4,8,3,2] [] [] t71394 = true := by
  decide +kernel
def t71393 : CertTree := (.conflictDup 1 3 4 7)
theorem t71393_ok : checkTreeNode 11 72 9 [0,6,7,0,1,8,4,0,3,2] [] [] t71393 = true := by
  decide +kernel
def t71392 : CertTree := (.dual 4998 [(156,p 0x2a520e54a314498818c30c610b),(469,p 0xa94838f1cc50c6207)] [])
theorem t71392_ok : checkTreeNode 11 72 9 [0,6,7,8,1,0,4,0,3,2] [] [] t71392 = true := by
  decide +kernel
def t71391 : CertTree := (.branch false t111134 [(3,t111135),(5,t111136),(7,t111137)])
theorem t71391_ok : checkTreeNode 11 72 9 [8,6,7,0,1,0,4,0,3,2] [] [] t71391 = true := by
  dsimp only [t71391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111134_ok,t111135_ok,t111136_ok,t111137_ok]
  decide +kernel
def t71390 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71390_ok : checkTreeNode 11 72 9 [0,6,7,0,1,0,4,0,3,2] [8] [] t71390 = true := by
  decide +kernel
def t71389 : CertTree := (.conflictDup 0 2 7 10)
theorem t71389_ok : checkTreeNode 11 72 9 [7,6,0,0,1,0,4,8,3,2] [] [] t71389 = true := by
  decide +kernel
def t71388 : CertTree := (.conflictDup 0 2 4 7)
theorem t71388_ok : checkTreeNode 11 72 9 [7,6,0,0,1,8,4,0,3,2] [] [] t71388 = true := by
  decide +kernel
def t71387 : CertTree := (.advance 3 5 t111133)
theorem t71387_ok : checkTreeNode 11 72 9 [7,6,0,8,1,0,4,0,3,2] [] [] t71387 = true := by
  dsimp only [t71387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111133_ok]
  decide +kernel
def t71386 : CertTree := (.branch false t111129 [(3,t111130),(5,t111131),(7,t111132)])
theorem t71386_ok : checkTreeNode 11 72 9 [7,6,8,0,1,0,4,0,3,2] [] [] t71386 = true := by
  dsimp only [t71386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111129_ok,t111130_ok,t111131_ok,t111132_ok]
  decide +kernel
def t71385 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71385_ok : checkTreeNode 11 72 9 [7,6,0,0,1,0,4,0,3,2] [8] [] t71385 = true := by
  decide +kernel
def t71384 : CertTree := (.branch false t111124 [(1,t111125),(2,t111126),(5,t111127),(7,t111128)])
theorem t71384_ok : checkTreeNode 11 72 9 [6,0,0,7,1,0,4,0,3,2] [] [] t71384 = true := by
  dsimp only [t71384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111124_ok,t111125_ok,t111126_ok,t111127_ok,t111128_ok]
  decide +kernel
def t71383 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71383_ok : checkTreeNode 11 72 9 [6,0,7,0,1,0,4,8,3,2] [] [] t71383 = true := by
  decide +kernel
def t71382 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t71382_ok : checkTreeNode 11 72 9 [6,0,7,0,1,8,4,0,3,2] [] [] t71382 = true := by
  decide +kernel
def t71381 : CertTree := (.dual 10002 [(833,p 0x2a520e3c7314398818c3161882),(834,p 0x1529071e398a18c4161882)] [])
theorem t71381_ok : checkTreeNode 11 72 9 [6,0,7,8,1,0,4,0,3,2] [] [] t71381 = true := by
  decide +kernel
def t71380 : CertTree := (.branch false t111120 [(3,t111121),(5,t111122),(7,t111123)])
theorem t71380_ok : checkTreeNode 11 72 9 [6,8,7,0,1,0,4,0,3,2] [] [] t71380 = true := by
  dsimp only [t71380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111120_ok,t111121_ok,t111122_ok,t111123_ok]
  decide +kernel
def t71379 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71379_ok : checkTreeNode 11 72 9 [6,0,7,0,1,0,4,0,3,2] [8] [] t71379 = true := by
  decide +kernel
def t71378 : CertTree := (.conflictDup 0 2 7 10)
theorem t71378_ok : checkTreeNode 11 72 9 [6,7,0,0,1,0,4,8,3,2] [] [] t71378 = true := by
  decide +kernel
def t71377 : CertTree := (.conflictDup 0 2 4 7)
theorem t71377_ok : checkTreeNode 11 72 9 [6,7,0,0,1,8,4,0,3,2] [] [] t71377 = true := by
  decide +kernel
def t71376 : CertTree := (.advance 3 5 t111119)
theorem t71376_ok : checkTreeNode 11 72 9 [6,7,0,8,1,0,4,0,3,2] [] [] t71376 = true := by
  dsimp only [t71376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111119_ok]
  decide +kernel
def t71375 : CertTree := (.branch false t111115 [(3,t111116),(5,t111117),(7,t111118)])
theorem t71375_ok : checkTreeNode 11 72 9 [6,7,8,0,1,0,4,0,3,2] [] [] t71375 = true := by
  dsimp only [t71375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111115_ok,t111116_ok,t111117_ok,t111118_ok]
  decide +kernel
def t71374 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71374_ok : checkTreeNode 11 72 9 [6,7,0,0,1,0,4,0,3,2] [8] [] t71374 = true := by
  decide +kernel
def t39353 : CertTree := (.dual 4 [(1,p 0xf1cc51629061c7)] [])
theorem t39353_ok : checkTreeNode 11 72 8 [0,0,6,0,1,0,4,7,3,2] [] [] t39353 = true := by
  decide +kernel
def t39352 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t39352_ok : checkTreeNode 11 72 8 [0,0,6,0,1,7,4,0,3,2] [] [] t39352 = true := by
  decide +kernel
def t39351 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t39351_ok : checkTreeNode 11 72 8 [0,0,6,7,1,0,4,0,3,2] [] [] t39351 = true := by
  decide +kernel
def t39350 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t39350_ok : checkTreeNode 11 72 8 [0,7,6,0,1,0,4,0,3,2] [] [] t39350 = true := by
  decide +kernel
def t39349 : CertTree := (.branch false t71395 [(1,t71396),(3,t71397),(5,t71398),(7,t71399)])
theorem t39349_ok : checkTreeNode 11 72 8 [7,0,6,0,1,0,4,0,3,2] [] [] t39349 = true := by
  dsimp only [t39349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71395_ok,t71396_ok,t71397_ok,t71398_ok,t71399_ok]
  decide +kernel
def t39348 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t39348_ok : checkTreeNode 11 72 8 [0,0,6,0,1,0,4,0,3,2] [7] [] t39348 = true := by
  decide +kernel
def t39347 : CertTree := (.dual 2 [(1,p 0xd18c5163863105)] [])
theorem t39347_ok : checkTreeNode 11 72 8 [0,6,0,0,1,0,4,7,3,2] [] [] t39347 = true := by
  decide +kernel
def t39346 : CertTree := (.dual 16 [(1,p 0x54a41c520c29051e78e310b),(1,p 0x152107163863107),(8,p 0x3)] [])
theorem t39346_ok : checkTreeNode 11 72 8 [0,6,0,0,1,7,4,0,3,2] [] [] t39346 = true := by
  decide +kernel
def t39345 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t39345_ok : checkTreeNode 11 72 8 [0,6,0,7,1,0,4,0,3,2] [] [] t39345 = true := by
  decide +kernel
def t39344 : CertTree := (.branch false t71390 [(0,t71391),(3,t71392),(5,t71393),(7,t71394)])
theorem t39344_ok : checkTreeNode 11 72 8 [0,6,7,0,1,0,4,0,3,2] [] [] t39344 = true := by
  dsimp only [t39344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71390_ok,t71391_ok,t71392_ok,t71393_ok,t71394_ok]
  decide +kernel
def t39343 : CertTree := (.branch false t71385 [(2,t71386),(3,t71387),(5,t71388),(7,t71389)])
theorem t39343_ok : checkTreeNode 11 72 8 [7,6,0,0,1,0,4,0,3,2] [] [] t39343 = true := by
  dsimp only [t39343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71385_ok,t71386_ok,t71387_ok,t71388_ok,t71389_ok]
  decide +kernel
def t39342 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t39342_ok : checkTreeNode 11 72 8 [0,6,0,0,1,0,4,0,3,2] [7] [] t39342 = true := by
  decide +kernel
def t39341 : CertTree := (.dual 10000 [(1667,p 0xf1cc51658e1082),(1666,p 0xd18c51638e1082)] [])
theorem t39341_ok : checkTreeNode 11 72 8 [6,0,0,0,1,0,4,7,3,2] [] [] t39341 = true := by
  decide +kernel
def t39340 : CertTree := (.dual 10000 [(667,p 0x54a41c520c29051e6961882),(166,p 0x54a41c520c29051e58e1882),(1500,p 0x1638a1082),(2334,p 0xe1084)] [])
theorem t39340_ok : checkTreeNode 11 72 8 [6,0,0,0,1,7,4,0,3,2] [] [] t39340 = true := by
  decide +kernel
def t39339 : CertTree := (.advance 3 5 t71384)
theorem t39339_ok : checkTreeNode 11 72 8 [6,0,0,7,1,0,4,0,3,2] [] [] t39339 = true := by
  dsimp only [t39339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71384_ok]
  decide +kernel
def t39338 : CertTree := (.branch false t71379 [(1,t71380),(3,t71381),(5,t71382),(7,t71383)])
theorem t39338_ok : checkTreeNode 11 72 8 [6,0,7,0,1,0,4,0,3,2] [] [] t39338 = true := by
  dsimp only [t39338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71379_ok,t71380_ok,t71381_ok,t71382_ok,t71383_ok]
  decide +kernel
def t39337 : CertTree := (.branch false t71374 [(2,t71375),(3,t71376),(5,t71377),(7,t71378)])
theorem t39337_ok : checkTreeNode 11 72 8 [6,7,0,0,1,0,4,0,3,2] [] [] t39337 = true := by
  dsimp only [t39337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71374_ok,t71375_ok,t71376_ok,t71377_ok,t71378_ok]
  decide +kernel
def t39336 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t39336_ok : checkTreeNode 11 72 8 [6,0,0,0,1,0,4,0,3,2] [7] [] t39336 = true := by
  decide +kernel
def t18989 : CertTree := (.dual 16 [(1,p 0x26498a34d2cb),(2,p 0x1a318a2c71c5),(1,p 0x1a318a2c7145),(1,p 0x63183),(2,p 0x3)] [])
theorem t18989_ok : checkTreeNode 11 72 7 [0,0,0,0,1,0,4,6,3,2] [] [] t18989 = true := by
  decide +kernel
def t18988 : CertTree := (.dual 9999 [(833,p 0xa94838a418520a3cf2c7),(1250,p 0x247145),(1250,p 0x7143),(1250,p 0x143),(2500,p 0x3)] [])
theorem t18988_ok : checkTreeNode 11 72 7 [0,0,0,0,1,6,4,0,3,2] [] [] t18988 = true := by
  decide +kernel
def t18987 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t18987_ok : checkTreeNode 11 72 7 [0,0,0,6,1,0,4,0,3,2] [] [] t18987 = true := by
  decide +kernel
def t18986 : CertTree := (.branch false t39348 [(0,t39349),(1,t39350),(3,t39351),(5,t39352),(7,t39353)])
theorem t18986_ok : checkTreeNode 11 72 7 [0,0,6,0,1,0,4,0,3,2] [] [] t18986 = true := by
  dsimp only [t18986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39348_ok,t39349_ok,t39350_ok,t39351_ok,t39352_ok,t39353_ok]
  decide +kernel
def t18985 : CertTree := (.branch false t39342 [(0,t39343),(2,t39344),(3,t39345),(5,t39346),(7,t39347)])
theorem t18985_ok : checkTreeNode 11 72 7 [0,6,0,0,1,0,4,0,3,2] [] [] t18985 = true := by
  dsimp only [t18985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39342_ok,t39343_ok,t39344_ok,t39345_ok,t39346_ok,t39347_ok]
  decide +kernel
def t18984 : CertTree := (.branch false t39336 [(1,t39337),(2,t39338),(3,t39339),(5,t39340),(7,t39341)])
theorem t18984_ok : checkTreeNode 11 72 7 [6,0,0,0,1,0,4,0,3,2] [] [] t18984 = true := by
  dsimp only [t18984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39336_ok,t39337_ok,t39338_ok,t39339_ok,t39340_ok,t39341_ok]
  decide +kernel
def t18983 : CertTree := (.dual 30 [(1,p 0x1529072a418a3cd2cb),(2,p 0x15290722398a34b249),(2,p 0x29081e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18983_ok : checkTreeNode 11 72 7 [0,0,0,0,1,0,4,0,3,2] [6] [] t18983 = true := by
  decide +kernel
def t6918 : CertTree := (.branch false t18983 [(0,t18984),(1,t18985),(2,t18986),(3,t18987),(5,t18988),(7,t18989)])
theorem t6918_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,4,0,3,2] [] [] t6918 = true := by
  dsimp only [t6918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18983_ok,t18984_ok,t18985_ok,t18986_ok,t18987_ok,t18988_ok,t18989_ok]
  decide +kernel
def t1976 : CertTree := (.dual 8 [(1,p 0x2aaaa89e398a14a40a51852882942),(2,p 0x2a9a279a318a),(2,p 0x2a9a239ce)] [])
theorem t1976_ok : checkTreeNode 11 72 6 [1,2,5,4,0,0,0,0,0,0] [] [] t1976 = true := by
  decide +kernel
def t1975 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394834518828c2),(2,p 0xaaaaaa89e31482c418820c2),(2,p 0xaaaa9e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t1975_ok : checkTreeNode 11 72 6 [1,2,0,4,0,0,0,0,0,0] [5] [] t1975 = true := by
  decide +kernel
def t1974 : CertTree := (.dual 10002 [(385,p 0xaa2418a2cb1c7),(384,p 0xa9a318a2cb1c5),(1923,p 0x89a318a2c71c5),(1539,p 0x79a318a2c7143),(1154,p 0x63183)] [])
theorem t1974_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,4,3,2] [] [] t1974 = true := by
  decide +kernel
def t1973 : CertTree := (.advance 8 10 t6918)
theorem t1973_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,4,0,3,2] [] [] t1973 = true := by
  dsimp only [t1973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6918_ok]
  decide +kernel
end Pure11L72
