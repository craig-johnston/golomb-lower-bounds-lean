import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216373 : CertTree := (.conflictDup 4 6 7 10)
theorem t216373_ok : checkTreeNode 11 72 14 [5,1,0,8,3,13,7,2,10,4] [] [] t216373 = true := by
  decide +kernel
def t216372 : CertTree := (.conflictDup 1 3 8 10)
theorem t216372_ok : checkTreeNode 11 72 14 [5,1,13,8,3,0,7,2,10,4] [] [] t216372 = true := by
  decide +kernel
def t216371 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216371_ok : checkTreeNode 11 72 14 [5,1,0,8,3,0,7,2,10,4] [13] [] t216371 = true := by
  decide +kernel
def t200190 : CertTree := (.conflictDup 5 7 7 10)
theorem t200190_ok : checkTreeNode 11 72 13 [6,1,9,0,3,5,12,2,11,4] [] [] t200190 = true := by
  decide +kernel
def t200189 : CertTree := (.conflictDup 3 5 8 10)
theorem t200189_ok : checkTreeNode 11 72 13 [6,1,9,12,3,5,0,2,11,4] [] [] t200189 = true := by
  decide +kernel
def t200188 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t200188_ok : checkTreeNode 11 72 13 [6,1,9,0,3,5,0,2,11,4] [12] [] t200188 = true := by
  decide +kernel
def t200187 : CertTree := (.branch false t216371 [(2,t216372),(5,t216373)])
theorem t200187_ok : checkTreeNode 11 72 13 [5,1,0,8,3,0,7,2,10,4] [] [] t200187 = true := by
  dsimp only [t200187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216371_ok,t216372_ok,t216373_ok]
  decide +kernel
def t200186 : CertTree := (.conflictDup 0 3 6 8)
theorem t200186_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,12,2,11,4] [] [] t200186 = true := by
  decide +kernel
def t200185 : CertTree := (.conflictDup 3 5 8 10)
theorem t200185_ok : checkTreeNode 11 72 13 [5,1,8,12,3,7,0,2,11,4] [] [] t200185 = true := by
  decide +kernel
def t200184 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t200184_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,0,2,11,4] [12] [] t200184 = true := by
  decide +kernel
def t200183 : CertTree := (.conflictDup 5 7 7 10)
theorem t200183_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,11,2,12,4] [] [] t200183 = true := by
  decide +kernel
def t200182 : CertTree := (.conflictDup 2 4 5 8)
theorem t200182_ok : checkTreeNode 11 72 13 [5,1,8,12,3,7,11,2,0,4] [] [] t200182 = true := by
  decide +kernel
def t200181 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t200181_ok : checkTreeNode 11 72 13 [5,1,8,0,3,7,11,2,0,4] [12] [] t200181 = true := by
  decide +kernel
def t173096 : CertTree := (.branch false t200188 [(3,t200189),(6,t200190)])
theorem t173096_ok : checkTreeNode 11 72 12 [6,1,9,0,3,5,0,2,11,4] [] [] t173096 = true := by
  dsimp only [t173096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200188_ok,t200189_ok,t200190_ok]
  decide +kernel
def t173095 : CertTree := (.conflictDup 0 3 5 7)
theorem t173095_ok : checkTreeNode 11 72 12 [6,1,9,0,3,5,11,2,0,4] [] [] t173095 = true := by
  decide +kernel
def t173094 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t173094_ok : checkTreeNode 11 72 12 [6,1,9,11,3,5,0,2,0,4] [] [] t173094 = true := by
  decide +kernel
def t173093 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173093_ok : checkTreeNode 11 72 12 [6,1,9,0,3,5,0,2,0,4] [11] [] t173093 = true := by
  decide +kernel
def t173092 : CertTree := (.advance 7 9 t200187)
theorem t173092_ok : checkTreeNode 11 72 12 [5,1,0,8,3,0,7,2,10,4] [] [] t173092 = true := by
  dsimp only [t173092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200187_ok]
  decide +kernel
def t173091 : CertTree := (.branch false t200184 [(3,t200185),(6,t200186)])
theorem t173091_ok : checkTreeNode 11 72 12 [5,1,8,0,3,7,0,2,11,4] [] [] t173091 = true := by
  dsimp only [t173091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200184_ok,t200185_ok,t200186_ok]
  decide +kernel
def t173090 : CertTree := (.branch false t200181 [(3,t200182),(8,t200183)])
theorem t173090_ok : checkTreeNode 11 72 12 [5,1,8,0,3,7,11,2,0,4] [] [] t173090 = true := by
  dsimp only [t173090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200181_ok,t200182_ok,t200183_ok]
  decide +kernel
def t173089 : CertTree := (.conflictDup 0 3 3 5)
theorem t173089_ok : checkTreeNode 11 72 12 [5,1,8,11,3,7,0,2,0,4] [] [] t173089 = true := by
  decide +kernel
def t173088 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173088_ok : checkTreeNode 11 72 12 [5,1,8,0,3,7,0,2,0,4] [11] [] t173088 = true := by
  decide +kernel
def t173087 : CertTree := (.conflictDup 0 3 7 9)
theorem t173087_ok : checkTreeNode 11 72 12 [4,1,8,0,3,7,0,2,11,6] [] [] t173087 = true := by
  decide +kernel
def t173086 : CertTree := (.conflictDup 0 3 6 8)
theorem t173086_ok : checkTreeNode 11 72 12 [4,1,8,0,3,7,11,2,0,6] [] [] t173086 = true := by
  decide +kernel
def t173085 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t173085_ok : checkTreeNode 11 72 12 [4,1,8,11,3,7,0,2,0,6] [] [] t173085 = true := by
  decide +kernel
def t173084 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173084_ok : checkTreeNode 11 72 12 [4,1,8,0,3,7,0,2,0,6] [11] [] t173084 = true := by
  decide +kernel
def t173083 : CertTree := (.conflictDup 5 7 7 10)
theorem t173083_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,11,2,8,7] [] [] t173083 = true := by
  decide +kernel
def t173082 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t173082_ok : checkTreeNode 11 72 12 [4,1,0,11,3,6,0,2,8,7] [] [] t173082 = true := by
  decide +kernel
def t173081 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t173081_ok : checkTreeNode 11 72 12 [4,1,11,0,3,6,0,2,8,7] [] [] t173081 = true := by
  decide +kernel
def t173080 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173080_ok : checkTreeNode 11 72 12 [4,1,0,0,3,6,0,2,8,7] [11] [] t173080 = true := by
  decide +kernel
def t138255 : CertTree := (.conflictDup 5 7 7 10)
theorem t138255_ok : checkTreeNode 11 72 11 [6,1,0,0,3,5,10,2,9,4] [] [] t138255 = true := by
  decide +kernel
def t138254 : CertTree := (.conflictDup 3 5 8 10)
theorem t138254_ok : checkTreeNode 11 72 11 [6,1,0,10,3,5,0,2,9,4] [] [] t138254 = true := by
  decide +kernel
def t138253 : CertTree := (.conflictDup 1 3 7 9)
theorem t138253_ok : checkTreeNode 11 72 11 [6,1,10,0,3,5,0,2,9,4] [] [] t138253 = true := by
  decide +kernel
def t138252 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138252_ok : checkTreeNode 11 72 11 [6,1,0,0,3,5,0,2,9,4] [10] [] t138252 = true := by
  decide +kernel
def t138251 : CertTree := (.branch false t173093 [(3,t173094),(6,t173095),(8,t173096)])
theorem t138251_ok : checkTreeNode 11 72 11 [6,1,9,0,3,5,0,2,0,4] [] [] t138251 = true := by
  dsimp only [t138251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173093_ok,t173094_ok,t173095_ok,t173096_ok]
  decide +kernel
def t138250 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t138250_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,10,2,9,4] [] [] t138250 = true := by
  decide +kernel
def t138249 : CertTree := (.conflictDup 4 6 8 10)
theorem t138249_ok : checkTreeNode 11 72 11 [6,1,0,5,3,10,0,2,9,4] [] [] t138249 = true := by
  decide +kernel
def t138248 : CertTree := (.conflictDup 2 4 7 10)
theorem t138248_ok : checkTreeNode 11 72 11 [6,1,10,5,3,0,0,2,9,4] [] [] t138248 = true := by
  decide +kernel
def t138247 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138247_ok : checkTreeNode 11 72 11 [6,1,0,5,3,0,0,2,9,4] [10] [] t138247 = true := by
  decide +kernel
def t138246 : CertTree := (.advance 3 5 t173092)
theorem t138246_ok : checkTreeNode 11 72 11 [5,1,0,8,3,0,7,2,10,4] [] [] t138246 = true := by
  dsimp only [t138246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173092_ok]
  decide +kernel
def t138245 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t138245_ok : checkTreeNode 11 72 11 [5,1,0,8,3,10,7,2,0,4] [] [] t138245 = true := by
  decide +kernel
def t138244 : CertTree := (.conflictDup 1 3 3 5)
theorem t138244_ok : checkTreeNode 11 72 11 [5,1,10,8,3,0,7,2,0,4] [] [] t138244 = true := by
  decide +kernel
def t138243 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138243_ok : checkTreeNode 11 72 11 [5,1,0,8,3,0,7,2,0,4] [10] [] t138243 = true := by
  decide +kernel
def t138242 : CertTree := (.branch false t173088 [(3,t173089),(6,t173090),(8,t173091)])
theorem t138242_ok : checkTreeNode 11 72 11 [5,1,8,0,3,7,0,2,0,4] [] [] t138242 = true := by
  dsimp only [t138242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173088_ok,t173089_ok,t173090_ok,t173091_ok]
  decide +kernel
def t138241 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t138241_ok : checkTreeNode 11 72 11 [5,1,7,0,3,0,9,2,10,4] [] [] t138241 = true := by
  decide +kernel
def t138240 : CertTree := (.conflictDup 0 3 4 6)
theorem t138240_ok : checkTreeNode 11 72 11 [5,1,7,0,3,10,9,2,0,4] [] [] t138240 = true := by
  decide +kernel
def t138239 : CertTree := (.conflictDup 0 3 3 5)
theorem t138239_ok : checkTreeNode 11 72 11 [5,1,7,10,3,0,9,2,0,4] [] [] t138239 = true := by
  decide +kernel
def t138238 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t138238_ok : checkTreeNode 11 72 11 [5,1,7,0,3,0,9,2,0,4] [10] [] t138238 = true := by
  decide +kernel
def t138237 : CertTree := (.conflictDup 4 6 7 9)
theorem t138237_ok : checkTreeNode 11 72 11 [5,1,7,0,3,9,0,2,10,4] [] [] t138237 = true := by
  decide +kernel
def t138236 : CertTree := (.conflictDup 4 6 6 8)
theorem t138236_ok : checkTreeNode 11 72 11 [5,1,7,0,3,9,10,2,0,4] [] [] t138236 = true := by
  decide +kernel
def t138235 : CertTree := (.conflictDup 0 3 3 5)
theorem t138235_ok : checkTreeNode 11 72 11 [5,1,7,10,3,9,0,2,0,4] [] [] t138235 = true := by
  decide +kernel
def t138234 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138234_ok : checkTreeNode 11 72 11 [5,1,7,0,3,9,0,2,0,4] [10] [] t138234 = true := by
  decide +kernel
def t138233 : CertTree := (.branch false t173084 [(3,t173085),(6,t173086),(8,t173087)])
theorem t138233_ok : checkTreeNode 11 72 11 [4,1,8,0,3,7,0,2,0,6] [] [] t138233 = true := by
  dsimp only [t138233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173084_ok,t173085_ok,t173086_ok,t173087_ok]
  decide +kernel
def t138232 : CertTree := (.branch false t173080 [(2,t173081),(3,t173082),(6,t173083)])
theorem t138232_ok : checkTreeNode 11 72 11 [4,1,0,0,3,6,0,2,8,7] [] [] t138232 = true := by
  dsimp only [t138232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173080_ok,t173081_ok,t173082_ok,t173083_ok]
  decide +kernel
def t99441 : CertTree := (.branch false t138252 [(2,t138253),(3,t138254),(6,t138255)])
theorem t99441_ok : checkTreeNode 11 72 10 [6,1,0,0,3,5,0,2,9,4] [] [] t99441 = true := by
  dsimp only [t99441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138252_ok,t138253_ok,t138254_ok,t138255_ok]
  decide +kernel
def t99440 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t99440_ok : checkTreeNode 11 72 10 [6,1,0,0,3,5,9,2,0,4] [] [] t99440 = true := by
  decide +kernel
def t99439 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t99439_ok : checkTreeNode 11 72 10 [6,1,0,9,3,5,0,2,0,4] [] [] t99439 = true := by
  decide +kernel
def t99438 : CertTree := (.advance 1 3 t138251)
theorem t99438_ok : checkTreeNode 11 72 10 [6,1,9,0,3,5,0,2,0,4] [] [] t99438 = true := by
  dsimp only [t99438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138251_ok]
  decide +kernel
def t99437 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t99437_ok : checkTreeNode 11 72 10 [6,1,0,0,3,5,0,2,0,4] [9] [] t99437 = true := by
  decide +kernel
def t99436 : CertTree := (.branch false t138247 [(2,t138248),(5,t138249),(6,t138250)])
theorem t99436_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,0,2,9,4] [] [] t99436 = true := by
  dsimp only [t99436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138247_ok,t138248_ok,t138249_ok,t138250_ok]
  decide +kernel
def t99435 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t99435_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,9,2,0,4] [] [] t99435 = true := by
  decide +kernel
def t99434 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t99434_ok : checkTreeNode 11 72 10 [6,1,0,5,3,9,0,2,0,4] [] [] t99434 = true := by
  decide +kernel
def t99433 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t99433_ok : checkTreeNode 11 72 10 [6,1,9,5,3,0,0,2,0,4] [] [] t99433 = true := by
  decide +kernel
def t99432 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t99432_ok : checkTreeNode 11 72 10 [6,1,0,5,3,0,0,2,0,4] [9] [] t99432 = true := by
  decide +kernel
def t99431 : CertTree := (.branch false t138243 [(2,t138244),(5,t138245),(8,t138246)])
theorem t99431_ok : checkTreeNode 11 72 10 [5,1,0,8,3,0,7,2,0,4] [] [] t99431 = true := by
  dsimp only [t99431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138243_ok,t138244_ok,t138245_ok,t138246_ok]
  decide +kernel
def t99430 : CertTree := (.conflictDup 3 5 7 9)
theorem t99430_ok : checkTreeNode 11 72 10 [5,1,0,8,3,7,0,2,9,4] [] [] t99430 = true := by
  decide +kernel
def t99429 : CertTree := (.conflictDup 3 5 6 8)
theorem t99429_ok : checkTreeNode 11 72 10 [5,1,0,8,3,7,9,2,0,4] [] [] t99429 = true := by
  decide +kernel
def t99428 : CertTree := (.conflictDup 1 3 4 6)
theorem t99428_ok : checkTreeNode 11 72 10 [5,1,9,8,3,7,0,2,0,4] [] [] t99428 = true := by
  decide +kernel
def t99427 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99427_ok : checkTreeNode 11 72 10 [5,1,0,8,3,7,0,2,0,4] [9] [] t99427 = true := by
  decide +kernel
def t99426 : CertTree := (.advance 4 6 t138242)
theorem t99426_ok : checkTreeNode 11 72 10 [5,1,8,0,3,7,0,2,0,4] [] [] t99426 = true := by
  dsimp only [t99426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138242_ok]
  decide +kernel
def t99425 : CertTree := (.conflictDup 4 6 7 9)
theorem t99425_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,0,2,9,4] [] [] t99425 = true := by
  decide +kernel
def t99424 : CertTree := (.conflictDup 4 6 6 8)
theorem t99424_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,9,2,0,4] [] [] t99424 = true := by
  decide +kernel
def t99423 : CertTree := (.conflictDup 1 3 3 5)
theorem t99423_ok : checkTreeNode 11 72 10 [5,1,9,7,3,8,0,2,0,4] [] [] t99423 = true := by
  decide +kernel
def t99422 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99422_ok : checkTreeNode 11 72 10 [5,1,0,7,3,8,0,2,0,4] [9] [] t99422 = true := by
  decide +kernel
def t99421 : CertTree := (.conflictDup 0 3 8 10)
theorem t99421_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,0,2,9,4] [] [] t99421 = true := by
  decide +kernel
def t99420 : CertTree := (.branch false t138238 [(3,t138239),(5,t138240),(8,t138241)])
theorem t99420_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,9,2,0,4] [] [] t99420 = true := by
  dsimp only [t99420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138238_ok,t138239_ok,t138240_ok,t138241_ok]
  decide +kernel
def t99419 : CertTree := (.branch false t138234 [(3,t138235),(6,t138236),(8,t138237)])
theorem t99419_ok : checkTreeNode 11 72 10 [5,1,7,0,3,9,0,2,0,4] [] [] t99419 = true := by
  dsimp only [t99419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138234_ok,t138235_ok,t138236_ok,t138237_ok]
  decide +kernel
def t99418 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t99418_ok : checkTreeNode 11 72 10 [5,1,7,9,3,0,0,2,0,4] [] [] t99418 = true := by
  decide +kernel
def t99417 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t99417_ok : checkTreeNode 11 72 10 [5,1,7,0,3,0,0,2,0,4] [9] [] t99417 = true := by
  decide +kernel
def t99416 : CertTree := (.advance 4 6 t138233)
theorem t99416_ok : checkTreeNode 11 72 10 [4,1,8,0,3,7,0,2,0,6] [] [] t99416 = true := by
  dsimp only [t99416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138233_ok]
  decide +kernel
def t99415 : CertTree := (.advance 7 9 t138232)
theorem t99415_ok : checkTreeNode 11 72 10 [4,1,0,0,3,6,0,2,8,7] [] [] t99415 = true := by
  dsimp only [t99415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138232_ok]
  decide +kernel
def t61268 : CertTree := (.branch false t99437 [(2,t99438),(3,t99439),(6,t99440),(8,t99441)])
theorem t61268_ok : checkTreeNode 11 72 9 [6,1,0,0,3,5,0,2,0,4] [] [] t61268 = true := by
  dsimp only [t61268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99437_ok,t99438_ok,t99439_ok,t99440_ok,t99441_ok]
  decide +kernel
def t61267 : CertTree := (.branch false t99432 [(2,t99433),(5,t99434),(6,t99435),(8,t99436)])
theorem t61267_ok : checkTreeNode 11 72 9 [6,1,0,5,3,0,0,2,0,4] [] [] t61267 = true := by
  dsimp only [t61267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99432_ok,t99433_ok,t99434_ok,t99435_ok,t99436_ok]
  decide +kernel
def t61266 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t61266_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,7,2,8,4] [] [] t61266 = true := by
  decide +kernel
def t61265 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t61265_ok : checkTreeNode 11 72 9 [5,1,0,0,3,8,7,2,0,4] [] [] t61265 = true := by
  decide +kernel
def t61264 : CertTree := (.advance 6 8 t99431)
theorem t61264_ok : checkTreeNode 11 72 9 [5,1,0,8,3,0,7,2,0,4] [] [] t61264 = true := by
  dsimp only [t61264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99431_ok]
  decide +kernel
def t61263 : CertTree := (.conflictDup 1 3 6 8)
theorem t61263_ok : checkTreeNode 11 72 9 [5,1,8,0,3,0,7,2,0,4] [] [] t61263 = true := by
  decide +kernel
def t61262 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t61262_ok : checkTreeNode 11 72 9 [5,1,0,0,3,0,7,2,0,4] [8] [] t61262 = true := by
  decide +kernel
def t61261 : CertTree := (.conflictDup 4 6 7 9)
theorem t61261_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,0,2,8,4] [] [] t61261 = true := by
  decide +kernel
def t61260 : CertTree := (.conflictDup 4 6 6 8)
theorem t61260_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,8,2,0,4] [] [] t61260 = true := by
  decide +kernel
def t61259 : CertTree := (.branch false t99427 [(2,t99428),(6,t99429),(8,t99430)])
theorem t61259_ok : checkTreeNode 11 72 9 [5,1,0,8,3,7,0,2,0,4] [] [] t61259 = true := by
  dsimp only [t61259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99427_ok,t99428_ok,t99429_ok,t99430_ok]
  decide +kernel
def t61258 : CertTree := (.advance 1 3 t99426)
theorem t61258_ok : checkTreeNode 11 72 9 [5,1,8,0,3,7,0,2,0,4] [] [] t61258 = true := by
  dsimp only [t61258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99426_ok]
  decide +kernel
def t61257 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61257_ok : checkTreeNode 11 72 9 [5,1,0,0,3,7,0,2,0,4] [8] [] t61257 = true := by
  decide +kernel
def t61256 : CertTree := (.conflictDup 3 5 7 9)
theorem t61256_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,0,2,8,4] [] [] t61256 = true := by
  decide +kernel
def t61255 : CertTree := (.conflictDup 3 5 6 8)
theorem t61255_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,8,2,0,4] [] [] t61255 = true := by
  decide +kernel
def t61254 : CertTree := (.branch false t99422 [(2,t99423),(6,t99424),(8,t99425)])
theorem t61254_ok : checkTreeNode 11 72 9 [5,1,0,7,3,8,0,2,0,4] [] [] t61254 = true := by
  dsimp only [t61254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99422_ok,t99423_ok,t99424_ok,t99425_ok]
  decide +kernel
def t61253 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61253_ok : checkTreeNode 11 72 9 [5,1,8,7,3,0,0,2,0,4] [] [] t61253 = true := by
  decide +kernel
def t61252 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61252_ok : checkTreeNode 11 72 9 [5,1,0,7,3,0,0,2,0,4] [8] [] t61252 = true := by
  decide +kernel
def t61251 : CertTree := (.branch false t99417 [(3,t99418),(5,t99419),(6,t99420),(8,t99421)])
theorem t61251_ok : checkTreeNode 11 72 9 [5,1,7,0,3,0,0,2,0,4] [] [] t61251 = true := by
  dsimp only [t61251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99417_ok,t99418_ok,t99419_ok,t99420_ok,t99421_ok]
  decide +kernel
def t61250 : CertTree := (.conflictDup 4 6 7 9)
theorem t61250_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,0,2,8,6] [] [] t61250 = true := by
  decide +kernel
def t61249 : CertTree := (.conflictDup 4 6 6 8)
theorem t61249_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,8,2,0,6] [] [] t61249 = true := by
  decide +kernel
def t61248 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(1667,p 0x264a50)] [])
theorem t61248_ok : checkTreeNode 11 72 9 [4,1,0,8,3,7,0,2,0,6] [] [] t61248 = true := by
  decide +kernel
def t61247 : CertTree := (.advance 1 3 t99416)
theorem t61247_ok : checkTreeNode 11 72 9 [4,1,8,0,3,7,0,2,0,6] [] [] t61247 = true := by
  dsimp only [t61247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99416_ok]
  decide +kernel
def t61246 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61246_ok : checkTreeNode 11 72 9 [4,1,0,0,3,7,0,2,0,6] [8] [] t61246 = true := by
  decide +kernel
def t61245 : CertTree := (.conflictDup 3 5 7 9)
theorem t61245_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,0,2,8,6] [] [] t61245 = true := by
  decide +kernel
def t61244 : CertTree := (.conflictDup 3 5 6 8)
theorem t61244_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,8,2,0,6] [] [] t61244 = true := by
  decide +kernel
def t61243 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(1667,p 0x264a50)] [])
theorem t61243_ok : checkTreeNode 11 72 9 [4,1,0,7,3,8,0,2,0,6] [] [] t61243 = true := by
  decide +kernel
def t61242 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61242_ok : checkTreeNode 11 72 9 [4,1,8,7,3,0,0,2,0,6] [] [] t61242 = true := by
  decide +kernel
def t61241 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61241_ok : checkTreeNode 11 72 9 [4,1,0,7,3,0,0,2,0,6] [8] [] t61241 = true := by
  decide +kernel
def t61240 : CertTree := (.advance 4 6 t99415)
theorem t61240_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,0,2,8,7] [] [] t61240 = true := by
  dsimp only [t61240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99415_ok]
  decide +kernel
def t61239 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t61239_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,8,2,0,7] [] [] t61239 = true := by
  decide +kernel
def t61238 : CertTree := (.dual 17 [(1,p 0x54a4a0a94730939441c834618830c2),(1,p 0x1529282241cc24418818c2)] [])
theorem t61238_ok : checkTreeNode 11 72 9 [4,1,0,8,3,6,0,2,0,7] [] [] t61238 = true := by
  decide +kernel
def t61237 : CertTree := (.conflictDup 1 3 4 6)
theorem t61237_ok : checkTreeNode 11 72 9 [4,1,8,0,3,6,0,2,0,7] [] [] t61237 = true := by
  decide +kernel
def t61236 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61236_ok : checkTreeNode 11 72 9 [4,1,0,0,3,6,0,2,0,7] [8] [] t61236 = true := by
  decide +kernel
def t31274 : CertTree := (.advance 4 6 t61268)
theorem t31274_ok : checkTreeNode 11 72 8 [6,1,0,0,3,5,0,2,0,4] [] [] t31274 = true := by
  dsimp only [t31274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61268_ok]
  decide +kernel
def t31273 : CertTree := (.advance 3 5 t61267)
theorem t31273_ok : checkTreeNode 11 72 8 [6,1,0,5,3,0,0,2,0,4] [] [] t31273 = true := by
  dsimp only [t31273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61267_ok]
  decide +kernel
def t31272 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t31272_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,0,2,7,4] [] [] t31272 = true := by
  decide +kernel
def t31271 : CertTree := (.branch false t61262 [(2,t61263),(3,t61264),(5,t61265),(8,t61266)])
theorem t31271_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,7,2,0,4] [] [] t31271 = true := by
  dsimp only [t31271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61262_ok,t61263_ok,t61264_ok,t61265_ok,t61266_ok]
  decide +kernel
def t31270 : CertTree := (.branch false t61257 [(2,t61258),(3,t61259),(6,t61260),(8,t61261)])
theorem t31270_ok : checkTreeNode 11 72 8 [5,1,0,0,3,7,0,2,0,4] [] [] t31270 = true := by
  dsimp only [t31270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61257_ok,t61258_ok,t61259_ok,t61260_ok,t61261_ok]
  decide +kernel
def t31269 : CertTree := (.branch false t61252 [(2,t61253),(5,t61254),(6,t61255),(8,t61256)])
theorem t31269_ok : checkTreeNode 11 72 8 [5,1,0,7,3,0,0,2,0,4] [] [] t31269 = true := by
  dsimp only [t31269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61252_ok,t61253_ok,t61254_ok,t61255_ok,t61256_ok]
  decide +kernel
def t31268 : CertTree := (.advance 1 3 t61251)
theorem t31268_ok : checkTreeNode 11 72 8 [5,1,7,0,3,0,0,2,0,4] [] [] t31268 = true := by
  dsimp only [t31268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61251_ok]
  decide +kernel
def t31267 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t31267_ok : checkTreeNode 11 72 8 [5,1,0,0,3,0,0,2,0,4] [7] [] t31267 = true := by
  decide +kernel
def t31266 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t31266_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,2,7,6] [] [] t31266 = true := by
  decide +kernel
def t31265 : CertTree := (.dual 5000 [(577,p 0xa94940a49c990628d2c518820c2),(192,p 0x54a4a04a4e34631458e18c4)] [])
theorem t31265_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,7,2,0,6] [] [] t31265 = true := by
  decide +kernel
def t31264 : CertTree := (.branch false t61246 [(2,t61247),(3,t61248),(6,t61249),(8,t61250)])
theorem t31264_ok : checkTreeNode 11 72 8 [4,1,0,0,3,7,0,2,0,6] [] [] t31264 = true := by
  dsimp only [t31264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61246_ok,t61247_ok,t61248_ok,t61249_ok,t61250_ok]
  decide +kernel
def t31263 : CertTree := (.branch false t61241 [(2,t61242),(5,t61243),(6,t61244),(8,t61245)])
theorem t31263_ok : checkTreeNode 11 72 8 [4,1,0,7,3,0,0,2,0,6] [] [] t31263 = true := by
  dsimp only [t31263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61241_ok,t61242_ok,t61243_ok,t61244_ok,t61245_ok]
  decide +kernel
def t31262 : CertTree := (.dual 20 [(2,p 0xa94941544831468a41852082902),(1,p 0xa9494113463142908),(1,p 0x4c94a089a318a),(2,p 0x94a4318c)] [])
theorem t31262_ok : checkTreeNode 11 72 8 [4,1,7,0,3,0,0,2,0,6] [] [] t31262 = true := by
  decide +kernel
def t31261 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t31261_ok : checkTreeNode 11 72 8 [4,1,0,0,3,0,0,2,0,6] [7] [] t31261 = true := by
  decide +kernel
def t31260 : CertTree := (.branch false t61236 [(2,t61237),(3,t61238),(6,t61239),(8,t61240)])
theorem t31260_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,2,0,7] [] [] t31260 = true := by
  dsimp only [t31260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61236_ok,t61237_ok,t61238_ok,t61239_ok,t61240_ok]
  decide +kernel
def t31259 : CertTree := (.conflictDup 4 6 7 9)
theorem t31259_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,2,7,0] [] [] t31259 = true := by
  decide +kernel
def t31258 : CertTree := (.conflictDup 4 6 6 8)
theorem t31258_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,7,2,0,0] [] [] t31258 = true := by
  decide +kernel
def t31257 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31257_ok : checkTreeNode 11 72 8 [4,1,0,7,3,6,0,2,0,0] [] [] t31257 = true := by
  decide +kernel
def t31256 : CertTree := (.dual 16 [(1,p 0x1554a4a0a92730939468c41862083102),(4,p 0x2a992940739c2108),(8,p 0x5294)] [])
theorem t31256_ok : checkTreeNode 11 72 8 [4,1,7,0,3,6,0,2,0,0] [] [] t31256 = true := by
  decide +kernel
def t31255 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t31255_ok : checkTreeNode 11 72 8 [4,1,0,0,3,6,0,2,0,0] [7] [] t31255 = true := by
  decide +kernel
def t13112 : CertTree := (.conflictDup 4 6 7 9)
theorem t13112_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,0,2,6,4] [] [] t13112 = true := by
  decide +kernel
def t13111 : CertTree := (.conflictDup 4 6 6 8)
theorem t13111_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,6,2,0,4] [] [] t13111 = true := by
  decide +kernel
def t13110 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t13110_ok : checkTreeNode 11 72 7 [0,1,0,6,3,5,0,2,0,4] [] [] t13110 = true := by
  decide +kernel
def t13109 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c830c410d),(715,p 0xa929407),(3571,p 0x3)] [])
theorem t13109_ok : checkTreeNode 11 72 7 [0,1,6,0,3,5,0,2,0,4] [] [] t13109 = true := by
  decide +kernel
def t13108 : CertTree := (.advance 0 2 t31274)
theorem t13108_ok : checkTreeNode 11 72 7 [6,1,0,0,3,5,0,2,0,4] [] [] t13108 = true := by
  dsimp only [t13108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31274_ok]
  decide +kernel
def t13107 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13107_ok : checkTreeNode 11 72 7 [0,1,0,0,3,5,0,2,0,4] [6] [] t13107 = true := by
  decide +kernel
def t13106 : CertTree := (.conflictDup 3 5 7 9)
theorem t13106_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,0,2,6,4] [] [] t13106 = true := by
  decide +kernel
def t13105 : CertTree := (.conflictDup 3 5 6 8)
theorem t13105_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,6,2,0,4] [] [] t13105 = true := by
  decide +kernel
def t13104 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t13104_ok : checkTreeNode 11 72 7 [0,1,0,5,3,6,0,2,0,4] [] [] t13104 = true := by
  decide +kernel
def t13103 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13103_ok : checkTreeNode 11 72 7 [0,1,6,5,3,0,0,2,0,4] [] [] t13103 = true := by
  decide +kernel
def t13102 : CertTree := (.advance 0 2 t31273)
theorem t13102_ok : checkTreeNode 11 72 7 [6,1,0,5,3,0,0,2,0,4] [] [] t13102 = true := by
  dsimp only [t13102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31273_ok]
  decide +kernel
def t13101 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13101_ok : checkTreeNode 11 72 7 [0,1,0,5,3,0,0,2,0,4] [6] [] t13101 = true := by
  decide +kernel
def t13100 : CertTree := (.branch false t31267 [(2,t31268),(3,t31269),(5,t31270),(6,t31271),(8,t31272)])
theorem t13100_ok : checkTreeNode 11 72 7 [5,1,0,0,3,0,0,2,0,4] [] [] t13100 = true := by
  dsimp only [t13100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31267_ok,t31268_ok,t31269_ok,t31270_ok,t31271_ok,t31272_ok]
  decide +kernel
def t13099 : CertTree := (.branch false t31261 [(2,t31262),(3,t31263),(5,t31264),(6,t31265),(8,t31266)])
theorem t13099_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,2,0,6] [] [] t13099 = true := by
  dsimp only [t13099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31261_ok,t31262_ok,t31263_ok,t31264_ok,t31265_ok,t31266_ok]
  decide +kernel
def t13098 : CertTree := (.dual 10001 [(189,p 0x2a529229482a992629134618828c2),(188,p 0x2a529229482a992628f2c518828c2),(566,p 0x2a529229482268c628b1c318818c2),(2265,p 0x15294914a41134631458e18c4)] [])
theorem t13098_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,2,6,0] [] [] t13098 = true := by
  decide +kernel
def t13097 : CertTree := (.dual 10002 [(714,p 0x2aa94940a49c990628f2c518828c2),(715,p 0x2aa94940a49c88e628b24418818c2),(714,p 0x2a4a52)] [])
theorem t13097_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,6,2,0,0] [] [] t13097 = true := by
  decide +kernel
def t13096 : CertTree := (.branch false t31255 [(2,t31256),(3,t31257),(6,t31258),(8,t31259),(9,t31260)])
theorem t13096_ok : checkTreeNode 11 72 7 [4,1,0,0,3,6,0,2,0,0] [] [] t13096 = true := by
  dsimp only [t13096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31255_ok,t31256_ok,t31257_ok,t31258_ok,t31259_ok,t31260_ok]
  decide +kernel
def t13095 : CertTree := (.dual 10000 [(333,p 0x2aa9494154c9314418834618830c2),(167,p 0x2aa9494154c931441882c518828c2),(500,p 0x2aa94941544831431882c518828c2),(1500,p 0xaa64a50)] [])
theorem t13095_ok : checkTreeNode 11 72 7 [4,1,0,6,3,0,0,2,0,0] [] [] t13095 = true := by
  decide +kernel
def t13094 : CertTree := (.dual 10003 [(870,p 0x2aa94941344731468a41852082902),(1304,p 0x2a99294113463142108),(869,p 0xaa64a503c63182108),(1305,p 0x1525291e318c),(3913,p 0x5294)] [])
theorem t13094_ok : checkTreeNode 11 72 7 [4,1,6,0,3,0,0,2,0,0] [] [] t13094 = true := by
  decide +kernel
def t13093 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t13093_ok : checkTreeNode 11 72 7 [4,1,0,0,3,0,0,2,0,0] [6] [] t13093 = true := by
  decide +kernel
def t4213 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t4213_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,2,5,4] [] [] t4213 = true := by
  decide +kernel
def t4212 : CertTree := (.dual 10000 [(667,p 0x15292814939320c51e58a3109),(666,p 0x15292814939120c51658a3107),(1334,p 0x129485),(1333,p 0x5)] [])
theorem t4212_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,5,2,0,4] [] [] t4212 = true := by
  decide +kernel
def t4211 : CertTree := (.branch false t13107 [(0,t13108),(2,t13109),(3,t13110),(6,t13111),(8,t13112)])
theorem t4211_ok : checkTreeNode 11 72 6 [0,1,0,0,3,5,0,2,0,4] [] [] t4211 = true := by
  dsimp only [t4211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13107_ok,t13108_ok,t13109_ok,t13110_ok,t13111_ok,t13112_ok]
  decide +kernel
def t4210 : CertTree := (.branch false t13101 [(0,t13102),(2,t13103),(5,t13104),(6,t13105),(8,t13106)])
theorem t4210_ok : checkTreeNode 11 72 6 [0,1,0,5,3,0,0,2,0,4] [] [] t4210 = true := by
  dsimp only [t4210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13101_ok,t13102_ok,t13103_ok,t13104_ok,t13105_ok,t13106_ok]
  decide +kernel
def t4209 : CertTree := (.dual 10001 [(667,p 0x1529282a890628d18830c410b),(333,p 0x1529282a890628b14830a4107),(111,p 0x1529282268c628b14830a4107),(889,p 0x1529282268c6287),(2667,p 0x3)] [])
theorem t4209_ok : checkTreeNode 11 72 6 [0,1,5,0,3,0,0,2,0,4] [] [] t4209 = true := by
  decide +kernel
def t4208 : CertTree := (.advance 0 2 t13100)
theorem t4208_ok : checkTreeNode 11 72 6 [5,1,0,0,3,0,0,2,0,4] [] [] t4208 = true := by
  dsimp only [t4208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13100_ok]
  decide +kernel
def t4207 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t4207_ok : checkTreeNode 11 72 6 [0,1,0,0,3,0,0,2,0,4] [5] [] t4207 = true := by
  decide +kernel
def t4206 : CertTree := (.branch false t13093 [(2,t13094),(3,t13095),(5,t13096),(6,t13097),(8,t13098),(9,t13099)])
theorem t4206_ok : checkTreeNode 11 72 6 [4,1,0,0,3,0,0,2,0,0] [] [] t4206 = true := by
  dsimp only [t4206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13093_ok,t13094_ok,t13095_ok,t13096_ok,t13097_ok,t13098_ok,t13099_ok]
  decide +kernel
def t1028 : CertTree := (.branch false t4207 [(0,t4208),(2,t4209),(3,t4210),(5,t4211),(6,t4212),(8,t4213)])
theorem t1028_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,2,0,4] [] [] t1028 = true := by
  dsimp only [t1028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4207_ok,t4208_ok,t4209_ok,t4210_ok,t4211_ok,t4212_ok,t4213_ok]
  decide +kernel
def t1027 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t1027_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,2,4,0] [] [] t1027 = true := by
  decide +kernel
def t1026 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a5883109),(1000,p 0x55529281493911cc51a5883109),(334,p 0x55529281493911cc5163863105),(3333,p 0x14a503)] [])
theorem t1026_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,4,2,0,0] [] [] t1026 = true := by
  decide +kernel
def t1025 : CertTree := (.dual 9999 [(714,p 0x55529282a51cc28e52268c310d),(715,p 0x154c94a03863105),(1428,p 0xa929485),(1429,p 0x14a503)] [])
theorem t1025_ok : checkTreeNode 11 72 5 [0,1,0,0,3,4,0,2,0,0] [] [] t1025 = true := by
  decide +kernel
def t1024 : CertTree := (.dual 10003 [(667,p 0x55529282a990628831068c310b),(666,p 0x55529282268c62863104883105),(1334,p 0x55325280e7385),(2666,p 0x14a503)] [])
theorem t1024_ok : checkTreeNode 11 72 5 [0,1,0,4,3,0,0,2,0,0] [] [] t1024 = true := by
  decide +kernel
def t1023 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d14830a410b),(666,p 0x55529282678e628b14830a4107),(1334,p 0x1529291e68c6287),(666,p 0x14a503)] [])
theorem t1023_ok : checkTreeNode 11 72 5 [0,1,4,0,3,0,0,2,0,0] [] [] t1023 = true := by
  decide +kernel
def t1022 : CertTree := (.advance 0 2 t4206)
theorem t1022_ok : checkTreeNode 11 72 5 [4,1,0,0,3,0,0,2,0,0] [] [] t1022 = true := by
  dsimp only [t1022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4206_ok]
  decide +kernel
def t1021 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e68a310b),(2,p 0xaaa52505511cc51a5883109),(2,p 0xaaa52503cf18c5163863107),(1,p 0xa94948f18c6084205),(9,p 0x14a503)] [])
theorem t1021_ok : checkTreeNode 11 72 5 [0,1,0,0,3,0,0,2,0,0] [4] [] t1021 = true := by
  decide +kernel
def t171 : CertTree := (.branch false t1021 [(0,t1022),(2,t1023),(3,t1024),(5,t1025),(6,t1026),(8,t1027),(9,t1028)])
theorem t171_ok : checkTreeNode 11 72 4 [0,1,0,0,3,0,0,2,0,0] [] [] t171 = true := by
  dsimp only [t171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1021_ok,t1022_ok,t1023_ok,t1024_ok,t1025_ok,t1026_ok,t1027_ok,t1028_ok]
  decide +kernel
end Pure11L72
