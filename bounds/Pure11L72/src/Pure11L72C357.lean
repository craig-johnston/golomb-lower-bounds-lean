import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206931 : CertTree := (.conflictDup 0 3 7 10)
theorem t206931_ok : checkTreeNode 11 72 13 [7,6,4,0,1,8,11,12,2,3] [] [] t206931 = true := by
  decide +kernel
def t206930 : CertTree := (.conflictDup 0 2 3 5)
theorem t206930_ok : checkTreeNode 11 72 13 [7,6,4,12,1,8,11,0,2,3] [] [] t206930 = true := by
  decide +kernel
def t206929 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206929_ok : checkTreeNode 11 72 13 [7,6,4,0,1,8,11,0,2,3] [12] [] t206929 = true := by
  decide +kernel
def t206928 : CertTree := (.conflictDup 0 3 7 10)
theorem t206928_ok : checkTreeNode 11 72 13 [6,7,4,0,1,8,10,12,2,3] [] [] t206928 = true := by
  decide +kernel
def t206927 : CertTree := (.conflictDup 0 2 3 5)
theorem t206927_ok : checkTreeNode 11 72 13 [6,7,4,12,1,8,10,0,2,3] [] [] t206927 = true := by
  decide +kernel
def t206926 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206926_ok : checkTreeNode 11 72 13 [6,7,4,0,1,8,10,0,2,3] [12] [] t206926 = true := by
  decide +kernel
def t182356 : CertTree := (.conflictDup 0 2 7 9)
theorem t182356_ok : checkTreeNode 11 72 12 [7,6,4,0,1,8,0,11,2,3] [] [] t182356 = true := by
  decide +kernel
def t182355 : CertTree := (.branch false t206929 [(3,t206930),(7,t206931)])
theorem t182355_ok : checkTreeNode 11 72 12 [7,6,4,0,1,8,11,0,2,3] [] [] t182355 = true := by
  dsimp only [t182355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206929_ok,t206930_ok,t206931_ok]
  decide +kernel
def t182354 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t182354_ok : checkTreeNode 11 72 12 [7,6,4,11,1,8,0,0,2,3] [] [] t182354 = true := by
  decide +kernel
def t182353 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t182353_ok : checkTreeNode 11 72 12 [7,6,4,0,1,8,0,0,2,3] [11] [] t182353 = true := by
  decide +kernel
def t182352 : CertTree := (.conflictDup 5 7 7 10)
theorem t182352_ok : checkTreeNode 11 72 12 [6,8,4,0,1,9,7,11,2,3] [] [] t182352 = true := by
  decide +kernel
def t182351 : CertTree := (.conflictDup 2 5 5 7)
theorem t182351_ok : checkTreeNode 11 72 12 [6,8,4,11,1,9,7,0,2,3] [] [] t182351 = true := by
  decide +kernel
def t182350 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182350_ok : checkTreeNode 11 72 12 [6,8,4,0,1,9,7,0,2,3] [11] [] t182350 = true := by
  decide +kernel
def t182349 : CertTree := (.conflictDup 1 3 7 9)
theorem t182349_ok : checkTreeNode 11 72 12 [6,9,4,0,1,7,10,11,2,3] [] [] t182349 = true := by
  decide +kernel
def t182348 : CertTree := (.conflictDup 0 3 3 6)
theorem t182348_ok : checkTreeNode 11 72 12 [6,9,4,11,1,7,10,0,2,3] [] [] t182348 = true := by
  decide +kernel
def t182347 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182347_ok : checkTreeNode 11 72 12 [6,9,4,0,1,7,10,0,2,3] [11] [] t182347 = true := by
  decide +kernel
def t182346 : CertTree := (.branch false t206926 [(3,t206927),(7,t206928)])
theorem t182346_ok : checkTreeNode 11 72 12 [6,7,4,0,1,8,10,0,2,3] [] [] t182346 = true := by
  dsimp only [t182346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206926_ok,t206927_ok,t206928_ok]
  decide +kernel
def t149252 : CertTree := (.dual 9 [(1,p 0x3c731431882c318818c2),(1,p 0xf1cc51618c4)] [])
theorem t149252_ok : checkTreeNode 11 72 11 [6,7,0,8,1,0,4,10,2,3] [] [] t149252 = true := by
  decide +kernel
def t149251 : CertTree := (.dual 9997 [(714,p 0x15290714830a4144a083c618830c2),(715,p 0x18c6)] [])
theorem t149251_ok : checkTreeNode 11 72 11 [6,7,0,8,1,10,4,0,2,3] [] [] t149251 = true := by
  decide +kernel
def t149250 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t149250_ok : checkTreeNode 11 72 11 [6,7,10,8,1,0,4,0,2,3] [] [] t149250 = true := by
  decide +kernel
def t149249 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t149249_ok : checkTreeNode 11 72 11 [6,7,0,8,1,0,4,0,2,3] [10] [] t149249 = true := by
  decide +kernel
def t149248 : CertTree := (.branch false t182353 [(3,t182354),(6,t182355),(7,t182356)])
theorem t149248_ok : checkTreeNode 11 72 11 [7,6,4,0,1,8,0,0,2,3] [] [] t149248 = true := by
  dsimp only [t149248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182353_ok,t182354_ok,t182355_ok,t182356_ok]
  decide +kernel
def t149247 : CertTree := (.branch false t182350 [(3,t182351),(7,t182352)])
theorem t149247_ok : checkTreeNode 11 72 11 [6,8,4,0,1,9,7,0,2,3] [] [] t149247 = true := by
  dsimp only [t149247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182350_ok,t182351_ok,t182352_ok]
  decide +kernel
def t149246 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t149246_ok : checkTreeNode 11 72 11 [6,0,4,0,1,7,10,9,2,3] [] [] t149246 = true := by
  decide +kernel
def t149245 : CertTree := (.conflictDup 2 4 7 10)
theorem t149245_ok : checkTreeNode 11 72 11 [6,0,4,10,1,7,0,9,2,3] [] [] t149245 = true := by
  decide +kernel
def t149244 : CertTree := (.conflictDup 1 3 7 10)
theorem t149244_ok : checkTreeNode 11 72 11 [6,10,4,0,1,7,0,9,2,3] [] [] t149244 = true := by
  decide +kernel
def t149243 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t149243_ok : checkTreeNode 11 72 11 [6,0,4,0,1,7,0,9,2,3] [10] [] t149243 = true := by
  decide +kernel
def t149242 : CertTree := (.conflictDup 0 2 7 10)
theorem t149242_ok : checkTreeNode 11 72 11 [6,9,4,0,1,7,0,10,2,3] [] [] t149242 = true := by
  decide +kernel
def t149241 : CertTree := (.branch false t182347 [(3,t182348),(7,t182349)])
theorem t149241_ok : checkTreeNode 11 72 11 [6,9,4,0,1,7,10,0,2,3] [] [] t149241 = true := by
  dsimp only [t149241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182347_ok,t182348_ok,t182349_ok]
  decide +kernel
def t149240 : CertTree := (.conflictDup 0 2 2 5)
theorem t149240_ok : checkTreeNode 11 72 11 [6,9,4,10,1,7,0,0,2,3] [] [] t149240 = true := by
  decide +kernel
def t149239 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149239_ok : checkTreeNode 11 72 11 [6,9,4,0,1,7,0,0,2,3] [10] [] t149239 = true := by
  decide +kernel
def t149238 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t149238_ok : checkTreeNode 11 72 11 [6,7,4,0,1,8,0,10,2,3] [] [] t149238 = true := by
  decide +kernel
def t149237 : CertTree := (.advance 1 3 t182346)
theorem t149237_ok : checkTreeNode 11 72 11 [6,7,4,0,1,8,10,0,2,3] [] [] t149237 = true := by
  dsimp only [t149237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182346_ok]
  decide +kernel
def t149236 : CertTree := (.conflictDup 1 3 3 5)
theorem t149236_ok : checkTreeNode 11 72 11 [6,7,4,10,1,8,0,0,2,3] [] [] t149236 = true := by
  decide +kernel
def t149235 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t149235_ok : checkTreeNode 11 72 11 [6,7,4,0,1,8,0,0,2,3] [10] [] t149235 = true := by
  decide +kernel
def t110095 : CertTree := (.conflictDup 1 3 7 10)
theorem t110095_ok : checkTreeNode 11 72 10 [7,6,8,0,1,0,4,9,2,3] [] [] t110095 = true := by
  decide +kernel
def t110094 : CertTree := (.conflictDup 0 2 5 7)
theorem t110094_ok : checkTreeNode 11 72 10 [7,6,8,0,1,9,4,0,2,3] [] [] t110094 = true := by
  decide +kernel
def t110093 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110093_ok : checkTreeNode 11 72 10 [7,6,8,9,1,0,4,0,2,3] [] [] t110093 = true := by
  decide +kernel
def t110092 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110092_ok : checkTreeNode 11 72 10 [7,6,8,0,1,0,4,0,2,3] [9] [] t110092 = true := by
  decide +kernel
def t110091 : CertTree := (.conflictDup 0 2 7 10)
theorem t110091_ok : checkTreeNode 11 72 10 [6,8,7,0,1,0,4,9,2,3] [] [] t110091 = true := by
  decide +kernel
def t110090 : CertTree := (.conflictDup 0 2 4 7)
theorem t110090_ok : checkTreeNode 11 72 10 [6,8,7,0,1,9,4,0,2,3] [] [] t110090 = true := by
  decide +kernel
def t110089 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110089_ok : checkTreeNode 11 72 10 [6,8,7,9,1,0,4,0,2,3] [] [] t110089 = true := by
  decide +kernel
def t110088 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110088_ok : checkTreeNode 11 72 10 [6,8,7,0,1,0,4,0,2,3] [9] [] t110088 = true := by
  decide +kernel
def t110087 : CertTree := (.branch false t149249 [(2,t149250),(5,t149251),(7,t149252)])
theorem t110087_ok : checkTreeNode 11 72 10 [6,7,0,8,1,0,4,0,2,3] [] [] t110087 = true := by
  dsimp only [t110087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149249_ok,t149250_ok,t149251_ok,t149252_ok]
  decide +kernel
def t110086 : CertTree := (.conflictDup 1 3 6 9)
theorem t110086_ok : checkTreeNode 11 72 10 [6,7,8,0,1,0,4,9,2,3] [] [] t110086 = true := by
  decide +kernel
def t110085 : CertTree := (.conflictDup 0 2 5 7)
theorem t110085_ok : checkTreeNode 11 72 10 [6,7,8,0,1,9,4,0,2,3] [] [] t110085 = true := by
  decide +kernel
def t110084 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110084_ok : checkTreeNode 11 72 10 [6,7,8,9,1,0,4,0,2,3] [] [] t110084 = true := by
  decide +kernel
def t110083 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110083_ok : checkTreeNode 11 72 10 [6,7,8,0,1,0,4,0,2,3] [9] [] t110083 = true := by
  decide +kernel
def t110082 : CertTree := (.conflictDup 0 2 6 8)
theorem t110082_ok : checkTreeNode 11 72 10 [7,8,4,0,1,0,6,9,2,3] [] [] t110082 = true := by
  decide +kernel
def t110081 : CertTree := (.conflictDup 0 2 5 7)
theorem t110081_ok : checkTreeNode 11 72 10 [7,8,4,0,1,9,6,0,2,3] [] [] t110081 = true := by
  decide +kernel
def t110080 : CertTree := (.dual 9997 [(161,p 0xa94839528c512620630c3184),(1129,p 0x2a520e3c73143988),(323,p 0x29081a318a)] [])
theorem t110080_ok : checkTreeNode 11 72 10 [7,8,4,9,1,0,6,0,2,3] [] [] t110080 = true := by
  decide +kernel
def t110079 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110079_ok : checkTreeNode 11 72 10 [7,8,4,0,1,0,6,0,2,3] [9] [] t110079 = true := by
  decide +kernel
def t110078 : CertTree := (.conflictDup 0 2 7 10)
theorem t110078_ok : checkTreeNode 11 72 10 [8,6,4,0,1,0,7,9,2,3] [] [] t110078 = true := by
  decide +kernel
def t110077 : CertTree := (.conflictDup 1 3 4 6)
theorem t110077_ok : checkTreeNode 11 72 10 [8,6,4,0,1,9,7,0,2,3] [] [] t110077 = true := by
  decide +kernel
def t110076 : CertTree := (.conflictDup 1 3 3 5)
theorem t110076_ok : checkTreeNode 11 72 10 [8,6,4,9,1,0,7,0,2,3] [] [] t110076 = true := by
  decide +kernel
def t110075 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110075_ok : checkTreeNode 11 72 10 [8,6,4,0,1,0,7,0,2,3] [9] [] t110075 = true := by
  decide +kernel
def t110074 : CertTree := (.conflictDup 0 3 6 8)
theorem t110074_ok : checkTreeNode 11 72 10 [7,6,4,0,1,0,8,9,2,3] [] [] t110074 = true := by
  decide +kernel
def t110073 : CertTree := (.conflictDup 0 3 5 7)
theorem t110073_ok : checkTreeNode 11 72 10 [7,6,4,0,1,9,8,0,2,3] [] [] t110073 = true := by
  decide +kernel
def t110072 : CertTree := (.conflictDup 1 3 3 5)
theorem t110072_ok : checkTreeNode 11 72 10 [7,6,4,9,1,0,8,0,2,3] [] [] t110072 = true := by
  decide +kernel
def t110071 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110071_ok : checkTreeNode 11 72 10 [7,6,4,0,1,0,8,0,2,3] [9] [] t110071 = true := by
  decide +kernel
def t110070 : CertTree := (.advance 1 3 t149248)
theorem t110070_ok : checkTreeNode 11 72 10 [7,6,4,0,1,8,0,0,2,3] [] [] t110070 = true := by
  dsimp only [t110070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149248_ok]
  decide +kernel
def t110069 : CertTree := (.conflictDup 0 2 7 10)
theorem t110069_ok : checkTreeNode 11 72 10 [6,8,4,0,1,0,7,9,2,3] [] [] t110069 = true := by
  decide +kernel
def t110068 : CertTree := (.advance 4 6 t149247)
theorem t110068_ok : checkTreeNode 11 72 10 [6,8,4,0,1,9,7,0,2,3] [] [] t110068 = true := by
  dsimp only [t110068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149247_ok]
  decide +kernel
def t110067 : CertTree := (.conflictDup 0 2 2 5)
theorem t110067_ok : checkTreeNode 11 72 10 [6,8,4,9,1,0,7,0,2,3] [] [] t110067 = true := by
  decide +kernel
def t110066 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110066_ok : checkTreeNode 11 72 10 [6,8,4,0,1,0,7,0,2,3] [9] [] t110066 = true := by
  decide +kernel
def t110065 : CertTree := (.branch false t149243 [(1,t149244),(3,t149245),(6,t149246)])
theorem t110065_ok : checkTreeNode 11 72 10 [6,0,4,0,1,7,0,9,2,3] [] [] t110065 = true := by
  dsimp only [t110065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149243_ok,t149244_ok,t149245_ok,t149246_ok]
  decide +kernel
def t110064 : CertTree := (.dual 9997 [(625,p 0x2a520e290614828f1c831a2882),(208,p 0x2a520e290614828f1883161882)] [])
theorem t110064_ok : checkTreeNode 11 72 10 [6,0,4,0,1,7,9,0,2,3] [] [] t110064 = true := by
  decide +kernel
def t110063 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t110063_ok : checkTreeNode 11 72 10 [6,0,4,9,1,7,0,0,2,3] [] [] t110063 = true := by
  decide +kernel
def t110062 : CertTree := (.branch false t149239 [(3,t149240),(6,t149241),(7,t149242)])
theorem t110062_ok : checkTreeNode 11 72 10 [6,9,4,0,1,7,0,0,2,3] [] [] t110062 = true := by
  dsimp only [t110062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149239_ok,t149240_ok,t149241_ok,t149242_ok]
  decide +kernel
def t110061 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t110061_ok : checkTreeNode 11 72 10 [6,0,4,0,1,7,0,0,2,3] [9] [] t110061 = true := by
  decide +kernel
def t110060 : CertTree := (.conflictDup 1 3 7 9)
theorem t110060_ok : checkTreeNode 11 72 10 [6,7,4,0,1,0,8,9,2,3] [] [] t110060 = true := by
  decide +kernel
def t110059 : CertTree := (.conflictDup 0 3 5 7)
theorem t110059_ok : checkTreeNode 11 72 10 [6,7,4,0,1,9,8,0,2,3] [] [] t110059 = true := by
  decide +kernel
def t110058 : CertTree := (.conflictDup 0 2 2 4)
theorem t110058_ok : checkTreeNode 11 72 10 [6,7,4,9,1,0,8,0,2,3] [] [] t110058 = true := by
  decide +kernel
def t110057 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110057_ok : checkTreeNode 11 72 10 [6,7,4,0,1,0,8,0,2,3] [9] [] t110057 = true := by
  decide +kernel
def t110056 : CertTree := (.branch false t149235 [(3,t149236),(6,t149237),(7,t149238)])
theorem t110056_ok : checkTreeNode 11 72 10 [6,7,4,0,1,8,0,0,2,3] [] [] t110056 = true := by
  dsimp only [t110056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149235_ok,t149236_ok,t149237_ok,t149238_ok]
  decide +kernel
def t70441 : CertTree := (.conflictDup 0 2 7 10)
theorem t70441_ok : checkTreeNode 11 72 9 [7,6,0,0,1,0,4,8,2,3] [] [] t70441 = true := by
  decide +kernel
def t70440 : CertTree := (.conflictDup 0 2 4 7)
theorem t70440_ok : checkTreeNode 11 72 9 [7,6,0,0,1,8,4,0,2,3] [] [] t70440 = true := by
  decide +kernel
def t70439 : CertTree := (.dual 10006 [(179,p 0x2a520e54a314498834518828c2),(1071,p 0x2a520e3c731439882c518818c2),(179,p 0x1529071e398a18c41618c4)] [])
theorem t70439_ok : checkTreeNode 11 72 9 [7,6,0,8,1,0,4,0,2,3] [] [] t70439 = true := by
  decide +kernel
def t70438 : CertTree := (.branch false t110092 [(3,t110093),(5,t110094),(7,t110095)])
theorem t70438_ok : checkTreeNode 11 72 9 [7,6,8,0,1,0,4,0,2,3] [] [] t70438 = true := by
  dsimp only [t70438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110092_ok,t110093_ok,t110094_ok,t110095_ok]
  decide +kernel
def t70437 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70437_ok : checkTreeNode 11 72 9 [7,6,0,0,1,0,4,0,2,3] [8] [] t70437 = true := by
  decide +kernel
def t70436 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70436_ok : checkTreeNode 11 72 9 [6,0,7,0,1,0,4,8,2,3] [] [] t70436 = true := by
  decide +kernel
def t70435 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70435_ok : checkTreeNode 11 72 9 [6,0,7,0,1,8,4,0,2,3] [] [] t70435 = true := by
  decide +kernel
def t70434 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70434_ok : checkTreeNode 11 72 9 [6,0,7,8,1,0,4,0,2,3] [] [] t70434 = true := by
  decide +kernel
def t70433 : CertTree := (.branch false t110088 [(3,t110089),(5,t110090),(7,t110091)])
theorem t70433_ok : checkTreeNode 11 72 9 [6,8,7,0,1,0,4,0,2,3] [] [] t70433 = true := by
  dsimp only [t70433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110088_ok,t110089_ok,t110090_ok,t110091_ok]
  decide +kernel
def t70432 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70432_ok : checkTreeNode 11 72 9 [6,0,7,0,1,0,4,0,2,3] [8] [] t70432 = true := by
  decide +kernel
def t70431 : CertTree := (.conflictDup 0 2 7 10)
theorem t70431_ok : checkTreeNode 11 72 9 [6,7,0,0,1,0,4,8,2,3] [] [] t70431 = true := by
  decide +kernel
def t70430 : CertTree := (.conflictDup 0 2 4 7)
theorem t70430_ok : checkTreeNode 11 72 9 [6,7,0,0,1,8,4,0,2,3] [] [] t70430 = true := by
  decide +kernel
def t70429 : CertTree := (.advance 3 5 t110087)
theorem t70429_ok : checkTreeNode 11 72 9 [6,7,0,8,1,0,4,0,2,3] [] [] t70429 = true := by
  dsimp only [t70429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110087_ok]
  decide +kernel
def t70428 : CertTree := (.branch false t110083 [(3,t110084),(5,t110085),(7,t110086)])
theorem t70428_ok : checkTreeNode 11 72 9 [6,7,8,0,1,0,4,0,2,3] [] [] t70428 = true := by
  dsimp only [t70428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110083_ok,t110084_ok,t110085_ok,t110086_ok]
  decide +kernel
def t70427 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70427_ok : checkTreeNode 11 72 9 [6,7,0,0,1,0,4,0,2,3] [8] [] t70427 = true := by
  decide +kernel
def t70426 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70426_ok : checkTreeNode 11 72 9 [7,0,4,0,1,0,6,8,2,3] [] [] t70426 = true := by
  decide +kernel
def t70425 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70425_ok : checkTreeNode 11 72 9 [7,0,4,0,1,8,6,0,2,3] [] [] t70425 = true := by
  decide +kernel
def t70424 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70424_ok : checkTreeNode 11 72 9 [7,0,4,8,1,0,6,0,2,3] [] [] t70424 = true := by
  decide +kernel
def t70423 : CertTree := (.branch false t110079 [(3,t110080),(5,t110081),(7,t110082)])
theorem t70423_ok : checkTreeNode 11 72 9 [7,8,4,0,1,0,6,0,2,3] [] [] t70423 = true := by
  dsimp only [t70423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110079_ok,t110080_ok,t110081_ok,t110082_ok]
  decide +kernel
def t70422 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70422_ok : checkTreeNode 11 72 9 [7,0,4,0,1,0,6,0,2,3] [8] [] t70422 = true := by
  decide +kernel
def t70421 : CertTree := (.conflictDup 1 3 7 9)
theorem t70421_ok : checkTreeNode 11 72 9 [0,6,4,0,1,0,7,8,2,3] [] [] t70421 = true := by
  decide +kernel
def t70420 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t70420_ok : checkTreeNode 11 72 9 [0,6,4,0,1,8,7,0,2,3] [] [] t70420 = true := by
  decide +kernel
def t70419 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t70419_ok : checkTreeNode 11 72 9 [0,6,4,8,1,0,7,0,2,3] [] [] t70419 = true := by
  decide +kernel
def t70418 : CertTree := (.branch false t110075 [(3,t110076),(5,t110077),(7,t110078)])
theorem t70418_ok : checkTreeNode 11 72 9 [8,6,4,0,1,0,7,0,2,3] [] [] t70418 = true := by
  dsimp only [t70418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110075_ok,t110076_ok,t110077_ok,t110078_ok]
  decide +kernel
def t70417 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t70417_ok : checkTreeNode 11 72 9 [0,6,4,0,1,0,7,0,2,3] [8] [] t70417 = true := by
  decide +kernel
def t70416 : CertTree := (.conflictDup 0 2 7 10)
theorem t70416_ok : checkTreeNode 11 72 9 [7,6,4,0,1,0,0,8,2,3] [] [] t70416 = true := by
  decide +kernel
def t70415 : CertTree := (.branch false t110071 [(3,t110072),(5,t110073),(7,t110074)])
theorem t70415_ok : checkTreeNode 11 72 9 [7,6,4,0,1,0,8,0,2,3] [] [] t70415 = true := by
  dsimp only [t70415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110071_ok,t110072_ok,t110073_ok,t110074_ok]
  decide +kernel
def t70414 : CertTree := (.advance 4 6 t110070)
theorem t70414_ok : checkTreeNode 11 72 9 [7,6,4,0,1,8,0,0,2,3] [] [] t70414 = true := by
  dsimp only [t70414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110070_ok]
  decide +kernel
def t70413 : CertTree := (.conflictDup 0 2 2 5)
theorem t70413_ok : checkTreeNode 11 72 9 [7,6,4,8,1,0,0,0,2,3] [] [] t70413 = true := by
  decide +kernel
def t70412 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70412_ok : checkTreeNode 11 72 9 [7,6,4,0,1,0,0,0,2,3] [8] [] t70412 = true := by
  decide +kernel
def t70411 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70411_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,8,7,2,3] [] [] t70411 = true := by
  decide +kernel
def t70410 : CertTree := (.conflictDup 4 6 7 9)
theorem t70410_ok : checkTreeNode 11 72 9 [6,0,4,0,1,8,0,7,2,3] [] [] t70410 = true := by
  decide +kernel
def t70409 : CertTree := (.conflictDup 2 4 7 10)
theorem t70409_ok : checkTreeNode 11 72 9 [6,0,4,8,1,0,0,7,2,3] [] [] t70409 = true := by
  decide +kernel
def t70408 : CertTree := (.conflictDup 1 3 7 10)
theorem t70408_ok : checkTreeNode 11 72 9 [6,8,4,0,1,0,0,7,2,3] [] [] t70408 = true := by
  decide +kernel
def t70407 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70407_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,0,7,2,3] [8] [] t70407 = true := by
  decide +kernel
def t70406 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70406_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,7,8,2,3] [] [] t70406 = true := by
  decide +kernel
def t70405 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70405_ok : checkTreeNode 11 72 9 [6,0,4,0,1,8,7,0,2,3] [] [] t70405 = true := by
  decide +kernel
def t70404 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70404_ok : checkTreeNode 11 72 9 [6,0,4,8,1,0,7,0,2,3] [] [] t70404 = true := by
  decide +kernel
def t70403 : CertTree := (.branch false t110066 [(3,t110067),(5,t110068),(7,t110069)])
theorem t70403_ok : checkTreeNode 11 72 9 [6,8,4,0,1,0,7,0,2,3] [] [] t70403 = true := by
  dsimp only [t70403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110066_ok,t110067_ok,t110068_ok,t110069_ok]
  decide +kernel
def t70402 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70402_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,7,0,2,3] [8] [] t70402 = true := by
  decide +kernel
def t70401 : CertTree := (.branch false t110061 [(1,t110062),(3,t110063),(6,t110064),(7,t110065)])
theorem t70401_ok : checkTreeNode 11 72 9 [6,0,4,0,1,7,0,0,2,3] [] [] t70401 = true := by
  dsimp only [t70401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110061_ok,t110062_ok,t110063_ok,t110064_ok,t110065_ok]
  decide +kernel
def t70400 : CertTree := (.conflictDup 0 2 7 10)
theorem t70400_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,0,8,2,3] [] [] t70400 = true := by
  decide +kernel
def t70399 : CertTree := (.branch false t110057 [(3,t110058),(5,t110059),(7,t110060)])
theorem t70399_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,8,0,2,3] [] [] t70399 = true := by
  dsimp only [t70399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110057_ok,t110058_ok,t110059_ok,t110060_ok]
  decide +kernel
def t70398 : CertTree := (.advance 4 6 t110056)
theorem t70398_ok : checkTreeNode 11 72 9 [6,7,4,0,1,8,0,0,2,3] [] [] t70398 = true := by
  dsimp only [t70398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110056_ok]
  decide +kernel
def t70397 : CertTree := (.conflictDup 0 2 2 5)
theorem t70397_ok : checkTreeNode 11 72 9 [6,7,4,8,1,0,0,0,2,3] [] [] t70397 = true := by
  decide +kernel
def t70396 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70396_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,0,0,2,3] [8] [] t70396 = true := by
  decide +kernel
def t38595 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t38595_ok : checkTreeNode 11 72 8 [0,6,0,0,1,0,4,7,2,3] [] [] t38595 = true := by
  decide +kernel
def t38594 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e68c310d),(555,p 0x29081a3863107),(556,p 0x2908163863107),(3333,p 0x3)] [])
theorem t38594_ok : checkTreeNode 11 72 8 [0,6,0,0,1,7,4,0,2,3] [] [] t38594 = true := by
  decide +kernel
def t38593 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t38593_ok : checkTreeNode 11 72 8 [0,6,0,7,1,0,4,0,2,3] [] [] t38593 = true := by
  decide +kernel
def t38592 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t38592_ok : checkTreeNode 11 72 8 [0,6,7,0,1,0,4,0,2,3] [] [] t38592 = true := by
  decide +kernel
def t38591 : CertTree := (.branch false t70437 [(2,t70438),(3,t70439),(5,t70440),(7,t70441)])
theorem t38591_ok : checkTreeNode 11 72 8 [7,6,0,0,1,0,4,0,2,3] [] [] t38591 = true := by
  dsimp only [t38591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70437_ok,t70438_ok,t70439_ok,t70440_ok,t70441_ok]
  decide +kernel
def t38590 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38590_ok : checkTreeNode 11 72 8 [0,6,0,0,1,0,4,0,2,3] [7] [] t38590 = true := by
  decide +kernel
def t38589 : CertTree := (.dual 10001 [(741,p 0xf1cc51658e1882),(1111,p 0xf1cc51658e1082),(741,p 0xf18c51638e1082),(370,p 0x18c61638a1082),(370,p 0x10840a1082)] [])
theorem t38589_ok : checkTreeNode 11 72 8 [6,0,0,0,1,0,4,7,2,3] [] [] t38589 = true := by
  decide +kernel
def t38588 : CertTree := (.dual 9999 [(625,p 0x54a41c520c29051e79a3082),(208,p 0x54a41c520c29051e58e1882),(834,p 0x38a1082)] [])
theorem t38588_ok : checkTreeNode 11 72 8 [6,0,0,0,1,7,4,0,2,3] [] [] t38588 = true := by
  decide +kernel
def t38587 : CertTree := (.dual 80 [(2,p 0x54a41ca9462883106962882),(8,p 0x54a41c78e62873105961882),(1,p 0x2a520e3c731458e1082),(13,p 0x1084)] [])
theorem t38587_ok : checkTreeNode 11 72 8 [6,0,0,7,1,0,4,0,2,3] [] [] t38587 = true := by
  decide +kernel
def t38586 : CertTree := (.branch false t70432 [(1,t70433),(3,t70434),(5,t70435),(7,t70436)])
theorem t38586_ok : checkTreeNode 11 72 8 [6,0,7,0,1,0,4,0,2,3] [] [] t38586 = true := by
  dsimp only [t38586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70432_ok,t70433_ok,t70434_ok,t70435_ok,t70436_ok]
  decide +kernel
def t38585 : CertTree := (.branch false t70427 [(2,t70428),(3,t70429),(5,t70430),(7,t70431)])
theorem t38585_ok : checkTreeNode 11 72 8 [6,7,0,0,1,0,4,0,2,3] [] [] t38585 = true := by
  dsimp only [t38585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70427_ok,t70428_ok,t70429_ok,t70430_ok,t70431_ok]
  decide +kernel
def t38584 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t38584_ok : checkTreeNode 11 72 8 [6,0,0,0,1,0,4,0,2,3] [7] [] t38584 = true := by
  decide +kernel
def t38583 : CertTree := (.dual 16 [(1,p 0x1324c51a31062cb),(2,p 0x34631429081c5),(1,p 0x3463142908145),(3,p 0x3)] [])
theorem t38583_ok : checkTreeNode 11 72 8 [0,0,4,0,1,0,6,7,2,3] [] [] t38583 = true := by
  decide +kernel
def t38582 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t38582_ok : checkTreeNode 11 72 8 [0,0,4,0,1,7,6,0,2,3] [] [] t38582 = true := by
  decide +kernel
def t38581 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t38581_ok : checkTreeNode 11 72 8 [0,0,4,7,1,0,6,0,2,3] [] [] t38581 = true := by
  decide +kernel
def t38580 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t38580_ok : checkTreeNode 11 72 8 [0,7,4,0,1,0,6,0,2,3] [] [] t38580 = true := by
  decide +kernel
def t38579 : CertTree := (.branch false t70422 [(1,t70423),(3,t70424),(5,t70425),(7,t70426)])
theorem t38579_ok : checkTreeNode 11 72 8 [7,0,4,0,1,0,6,0,2,3] [] [] t38579 = true := by
  dsimp only [t38579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70422_ok,t70423_ok,t70424_ok,t70425_ok,t70426_ok]
  decide +kernel
def t38578 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t38578_ok : checkTreeNode 11 72 8 [0,0,4,0,1,0,6,0,2,3] [7] [] t38578 = true := by
  decide +kernel
def t38577 : CertTree := (.dual 10 [(1,p 0x153c731458a4187),(1,p 0x1134631458a4187),(1,p 0x3cd18c50a4205),(1,p 0x1e68c6285)] [])
theorem t38577_ok : checkTreeNode 11 72 8 [0,6,4,0,1,0,0,7,2,3] [] [] t38577 = true := by
  decide +kernel
def t38576 : CertTree := (.branch false t70417 [(0,t70418),(3,t70419),(5,t70420),(7,t70421)])
theorem t38576_ok : checkTreeNode 11 72 8 [0,6,4,0,1,0,7,0,2,3] [] [] t38576 = true := by
  dsimp only [t38576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70417_ok,t70418_ok,t70419_ok,t70420_ok,t70421_ok]
  decide +kernel
def t38575 : CertTree := (.dual 10003 [(698,p 0x55528e614728f18830c410b),(116,p 0x5531ce60e728d18830a4107),(349,p 0x151ce70a4205),(5465,p 0x3)] [])
theorem t38575_ok : checkTreeNode 11 72 8 [0,6,4,0,1,7,0,0,2,3] [] [] t38575 = true := by
  decide +kernel
def t38574 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t38574_ok : checkTreeNode 11 72 8 [0,6,4,7,1,0,0,0,2,3] [] [] t38574 = true := by
  decide +kernel
def t38573 : CertTree := (.branch false t70412 [(3,t70413),(5,t70414),(6,t70415),(7,t70416)])
theorem t38573_ok : checkTreeNode 11 72 8 [7,6,4,0,1,0,0,0,2,3] [] [] t38573 = true := by
  dsimp only [t38573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70412_ok,t70413_ok,t70414_ok,t70415_ok,t70416_ok]
  decide +kernel
def t38572 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t38572_ok : checkTreeNode 11 72 8 [0,6,4,0,1,0,0,0,2,3] [7] [] t38572 = true := by
  decide +kernel
def t38571 : CertTree := (.branch false t70407 [(1,t70408),(3,t70409),(5,t70410),(6,t70411)])
theorem t38571_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,0,7,2,3] [] [] t38571 = true := by
  dsimp only [t38571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70407_ok,t70408_ok,t70409_ok,t70410_ok,t70411_ok]
  decide +kernel
def t38570 : CertTree := (.branch false t70402 [(1,t70403),(3,t70404),(5,t70405),(7,t70406)])
theorem t38570_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,7,0,2,3] [] [] t38570 = true := by
  dsimp only [t38570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70402_ok,t70403_ok,t70404_ok,t70405_ok,t70406_ok]
  decide +kernel
def t38569 : CertTree := (.advance 4 6 t70401)
theorem t38569_ok : checkTreeNode 11 72 8 [6,0,4,0,1,7,0,0,2,3] [] [] t38569 = true := by
  dsimp only [t38569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70401_ok]
  decide +kernel
def t38568 : CertTree := (.dual 10002 [(313,p 0x555548314398818c3162882),(937,p 0x5553c7314398818c3162882)] [])
theorem t38568_ok : checkTreeNode 11 72 8 [6,0,4,7,1,0,0,0,2,3] [] [] t38568 = true := by
  decide +kernel
def t38567 : CertTree := (.branch false t70396 [(3,t70397),(5,t70398),(6,t70399),(7,t70400)])
theorem t38567_ok : checkTreeNode 11 72 8 [6,7,4,0,1,0,0,0,2,3] [] [] t38567 = true := by
  dsimp only [t38567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70396_ok,t70397_ok,t70398_ok,t70399_ok,t70400_ok]
  decide +kernel
def t38566 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38566_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,0,0,2,3] [7] [] t38566 = true := by
  decide +kernel
def t18508 : CertTree := (.dual 30 [(1,p 0x2a418a3cd2cb),(2,p 0x22398a34b249),(2,p 0x1e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18508_ok : checkTreeNode 11 72 7 [0,0,0,0,1,0,4,6,2,3] [] [] t18508 = true := by
  decide +kernel
def t18507 : CertTree := (.dual 10005 [(556,p 0xa94838a418520a3cd34d),(555,p 0x52103471c7),(556,p 0x52102c71c7),(3333,p 0x3)] [])
theorem t18507_ok : checkTreeNode 11 72 7 [0,0,0,0,1,6,4,0,2,3] [] [] t18507 = true := by
  decide +kernel
def t18506 : CertTree := (.dual 9999 [(667,p 0xa9483931cc50e620b2c9),(666,p 0xa9483911cc50e620b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t18506_ok : checkTreeNode 11 72 7 [0,0,0,6,1,0,4,0,2,3] [] [] t18506 = true := by
  decide +kernel
def t18505 : CertTree := (.dual 10003 [(417,p 0xa94839528c51e390634b),(416,p 0xa94838f1cc51a29062c7),(417,p 0xa94838f1cc51629061c7),(2083,p 0x143)] [])
theorem t18505_ok : checkTreeNode 11 72 7 [0,0,6,0,1,0,4,0,2,3] [] [] t18505 = true := by
  decide +kernel
def t18504 : CertTree := (.branch false t38590 [(0,t38591),(2,t38592),(3,t38593),(5,t38594),(7,t38595)])
theorem t18504_ok : checkTreeNode 11 72 7 [0,6,0,0,1,0,4,0,2,3] [] [] t18504 = true := by
  dsimp only [t18504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38590_ok,t38591_ok,t38592_ok,t38593_ok,t38594_ok,t38595_ok]
  decide +kernel
def t18503 : CertTree := (.branch false t38584 [(1,t38585),(2,t38586),(3,t38587),(5,t38588),(7,t38589)])
theorem t18503_ok : checkTreeNode 11 72 7 [6,0,0,0,1,0,4,0,2,3] [] [] t18503 = true := by
  dsimp only [t18503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38584_ok,t38585_ok,t38586_ok,t38587_ok,t38588_ok,t38589_ok]
  decide +kernel
def t18502 : CertTree := (.dual 30 [(1,p 0x1529072a418a3cd2cb),(2,p 0x15290722398a34b249),(2,p 0x29081e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t18502_ok : checkTreeNode 11 72 7 [0,0,0,0,1,0,4,0,2,3] [6] [] t18502 = true := by
  decide +kernel
def t18501 : CertTree := (.dual 10002 [(1429,p 0x54f1cc51a29061c7),(1428,p 0xf34631429081c5)] [])
theorem t18501_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,0,6,2,3] [] [] t18501 = true := by
  decide +kernel
def t18500 : CertTree := (.branch false t38578 [(0,t38579),(1,t38580),(3,t38581),(5,t38582),(7,t38583)])
theorem t18500_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,6,0,2,3] [] [] t18500 = true := by
  dsimp only [t18500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38578_ok,t38579_ok,t38580_ok,t38581_ok,t38582_ok,t38583_ok]
  decide +kernel
def t18499 : CertTree := (.dual 9999 [(714,p 0xaaa51cc28e51e390634d),(1429,p 0x4210143),(4286,p 0x3)] [])
theorem t18499_ok : checkTreeNode 11 72 7 [0,0,4,0,1,6,0,0,2,3] [] [] t18499 = true := by
  decide +kernel
def t18498 : CertTree := (.dual 9999 [(833,p 0xaaa98e628631031862c9),(417,p 0xaa688c62863103186249),(208,p 0x2a89e318a249),(209,p 0x1e318c1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t18498_ok : checkTreeNode 11 72 7 [0,0,4,6,1,0,0,0,2,3] [] [] t18498 = true := by
  decide +kernel
def t18497 : CertTree := (.branch false t38572 [(0,t38573),(3,t38574),(5,t38575),(6,t38576),(7,t38577)])
theorem t18497_ok : checkTreeNode 11 72 7 [0,6,4,0,1,0,0,0,2,3] [] [] t18497 = true := by
  dsimp only [t18497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38572_ok,t38573_ok,t38574_ok,t38575_ok,t38576_ok,t38577_ok]
  decide +kernel
def t18496 : CertTree := (.branch false t38566 [(1,t38567),(3,t38568),(5,t38569),(6,t38570),(7,t38571)])
theorem t18496_ok : checkTreeNode 11 72 7 [6,0,4,0,1,0,0,0,2,3] [] [] t18496 = true := by
  dsimp only [t18496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38566_ok,t38567_ok,t38568_ok,t38569_ok,t38570_ok,t38571_ok]
  decide +kernel
def t18495 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t18495_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,0,0,2,3] [6] [] t18495 = true := by
  decide +kernel
def t6740 : CertTree := (.branch false t18502 [(0,t18503),(1,t18504),(2,t18505),(3,t18506),(5,t18507),(7,t18508)])
theorem t6740_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,4,0,2,3] [] [] t6740 = true := by
  dsimp only [t6740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18502_ok,t18503_ok,t18504_ok,t18505_ok,t18506_ok,t18507_ok,t18508_ok]
  decide +kernel
def t6739 : CertTree := (.branch false t18495 [(0,t18496),(1,t18497),(3,t18498),(5,t18499),(6,t18500),(7,t18501)])
theorem t6739_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,0,0,2,3] [] [] t6739 = true := by
  dsimp only [t6739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18495_ok,t18496_ok,t18497_ok,t18498_ok,t18499_ok,t18500_ok,t18501_ok]
  decide +kernel
def t1925 : CertTree := (.dual 30 [(1,p 0x55555520c51e6962882),(2,p 0x5555511cc51a5922082),(2,p 0x5553cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t1925_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,0,0,2] [4] [] t1925 = true := by
  decide +kernel
def t1924 : CertTree := (.dual 9999 [(294,p 0xaaa518a34d2c7),(882,p 0x99a318a2cb1c5),(1765,p 0x89a318a2c71c5),(294,p 0x79a318a2c7143),(294,p 0xd18c5063183)] [])
theorem t1924_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,4,2,3] [] [] t1924 = true := by
  decide +kernel
def t1923 : CertTree := (.advance 8 10 t6740)
theorem t1923_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,4,0,2,3] [] [] t1923 = true := by
  dsimp only [t1923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6740_ok]
  decide +kernel
def t1922 : CertTree := (.conflictDup 4 6 8 10)
theorem t1922_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,0,0,2,3] [] [] t1922 = true := by
  decide +kernel
def t1921 : CertTree := (.conflictDup 3 5 8 10)
theorem t1921_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,0,0,2,3] [] [] t1921 = true := by
  decide +kernel
def t1920 : CertTree := (.advance 8 10 t6739)
theorem t1920_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,0,0,2,3] [] [] t1920 = true := by
  dsimp only [t1920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6739_ok]
  decide +kernel
end Pure11L72
