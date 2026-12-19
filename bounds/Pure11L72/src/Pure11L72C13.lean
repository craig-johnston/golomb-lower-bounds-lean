import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229478 : CertTree := (.conflictDup 0 5 6 10)
theorem t229478_ok : checkTreeNode 11 72 17 [5,1,8,12,7,3,16,2,11,4] [] [] t229478 = true := by
  decide +kernel
def t229477 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229477_ok : checkTreeNode 11 72 17 [5,1,8,12,7,3,0,2,11,4] [16] [] t229477 = true := by
  decide +kernel
def t227664 : CertTree := (.branch false t229477 [(6,t229478)])
theorem t227664_ok : checkTreeNode 11 72 16 [5,1,8,12,7,3,0,2,11,4] [] [] t227664 = true := by
  dsimp only [t227664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229477_ok,t229478_ok]
  decide +kernel
def t224259 : CertTree := (.advance 8 10 t227664)
theorem t224259_ok : checkTreeNode 11 72 15 [5,1,8,12,7,3,0,2,11,4] [] [] t224259 = true := by
  dsimp only [t224259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227664_ok]
  decide +kernel
def t224258 : CertTree := (.conflictDup 5 7 7 10)
theorem t224258_ok : checkTreeNode 11 72 15 [4,1,11,13,6,3,14,2,8,7] [] [] t224258 = true := by
  decide +kernel
def t224257 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t224257_ok : checkTreeNode 11 72 15 [4,1,11,13,6,3,0,2,8,7] [14] [] t224257 = true := by
  decide +kernel
def t216377 : CertTree := (.advance 0 3 t224259)
theorem t216377_ok : checkTreeNode 11 72 14 [5,1,8,12,7,3,0,2,11,4] [] [] t216377 = true := by
  dsimp only [t216377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224259_ok]
  decide +kernel
def t216376 : CertTree := (.conflictDup 6 8 8 10)
theorem t216376_ok : checkTreeNode 11 72 14 [4,1,11,0,6,3,13,2,8,7] [] [] t216376 = true := by
  decide +kernel
def t216375 : CertTree := (.branch false t224257 [(6,t224258)])
theorem t216375_ok : checkTreeNode 11 72 14 [4,1,11,13,6,3,0,2,8,7] [] [] t216375 = true := by
  dsimp only [t216375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224257_ok,t224258_ok]
  decide +kernel
def t216374 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t216374_ok : checkTreeNode 11 72 14 [4,1,11,0,6,3,0,2,8,7] [13] [] t216374 = true := by
  decide +kernel
def t200200 : CertTree := (.conflictDup 5 7 8 10)
theorem t200200_ok : checkTreeNode 11 72 13 [6,1,9,0,5,3,12,2,11,4] [] [] t200200 = true := by
  decide +kernel
def t200199 : CertTree := (.conflictDup 3 5 7 10)
theorem t200199_ok : checkTreeNode 11 72 13 [6,1,9,12,5,3,0,2,11,4] [] [] t200199 = true := by
  decide +kernel
def t200198 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t200198_ok : checkTreeNode 11 72 13 [6,1,9,0,5,3,0,2,11,4] [12] [] t200198 = true := by
  decide +kernel
def t200197 : CertTree := (.conflictDup 5 7 8 10)
theorem t200197_ok : checkTreeNode 11 72 13 [5,1,8,0,7,3,12,2,11,4] [] [] t200197 = true := by
  decide +kernel
def t200196 : CertTree := (.advance 7 9 t216377)
theorem t200196_ok : checkTreeNode 11 72 13 [5,1,8,12,7,3,0,2,11,4] [] [] t200196 = true := by
  dsimp only [t200196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216377_ok]
  decide +kernel
def t200195 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t200195_ok : checkTreeNode 11 72 13 [5,1,8,0,7,3,0,2,11,4] [12] [] t200195 = true := by
  decide +kernel
def t200194 : CertTree := (.conflictDup 5 7 7 10)
theorem t200194_ok : checkTreeNode 11 72 13 [4,1,0,10,8,3,12,2,7,6] [] [] t200194 = true := by
  decide +kernel
def t200193 : CertTree := (.conflictDup 1 3 8 10)
theorem t200193_ok : checkTreeNode 11 72 13 [4,1,12,10,8,3,0,2,7,6] [] [] t200193 = true := by
  decide +kernel
def t200192 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200192_ok : checkTreeNode 11 72 13 [4,1,0,10,8,3,0,2,7,6] [12] [] t200192 = true := by
  decide +kernel
def t200191 : CertTree := (.branch false t216374 [(3,t216375),(6,t216376)])
theorem t200191_ok : checkTreeNode 11 72 13 [4,1,11,0,6,3,0,2,8,7] [] [] t200191 = true := by
  dsimp only [t200191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216374_ok,t216375_ok,t216376_ok]
  decide +kernel
def t173116 : CertTree := (.branch false t200198 [(3,t200199),(6,t200200)])
theorem t173116_ok : checkTreeNode 11 72 12 [6,1,9,0,5,3,0,2,11,4] [] [] t173116 = true := by
  dsimp only [t173116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200198_ok,t200199_ok,t200200_ok]
  decide +kernel
def t173115 : CertTree := (.conflictDup 0 3 5 8)
theorem t173115_ok : checkTreeNode 11 72 12 [6,1,9,0,5,3,11,2,0,4] [] [] t173115 = true := by
  decide +kernel
def t173114 : CertTree := (.conflictDup 0 3 3 5)
theorem t173114_ok : checkTreeNode 11 72 12 [6,1,9,11,5,3,0,2,0,4] [] [] t173114 = true := by
  decide +kernel
def t173113 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173113_ok : checkTreeNode 11 72 12 [6,1,9,0,5,3,0,2,0,4] [11] [] t173113 = true := by
  decide +kernel
def t173112 : CertTree := (.branch false t200195 [(3,t200196),(6,t200197)])
theorem t173112_ok : checkTreeNode 11 72 12 [5,1,8,0,7,3,0,2,11,4] [] [] t173112 = true := by
  dsimp only [t173112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200195_ok,t200196_ok,t200197_ok]
  decide +kernel
def t173111 : CertTree := (.conflictDup 0 3 5 7)
theorem t173111_ok : checkTreeNode 11 72 12 [5,1,8,0,7,3,11,2,0,4] [] [] t173111 = true := by
  decide +kernel
def t173110 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t173110_ok : checkTreeNode 11 72 12 [5,1,8,11,7,3,0,2,0,4] [] [] t173110 = true := by
  decide +kernel
def t173109 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173109_ok : checkTreeNode 11 72 12 [5,1,8,0,7,3,0,2,0,4] [11] [] t173109 = true := by
  decide +kernel
def t173108 : CertTree := (.branch false t200192 [(2,t200193),(6,t200194)])
theorem t173108_ok : checkTreeNode 11 72 12 [4,1,0,10,8,3,0,2,7,6] [] [] t173108 = true := by
  dsimp only [t173108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200192_ok,t200193_ok,t200194_ok]
  decide +kernel
def t173107 : CertTree := (.conflictDup 0 3 7 9)
theorem t173107_ok : checkTreeNode 11 72 12 [4,1,8,0,7,3,0,2,11,6] [] [] t173107 = true := by
  decide +kernel
def t173106 : CertTree := (.conflictDup 0 3 6 8)
theorem t173106_ok : checkTreeNode 11 72 12 [4,1,8,0,7,3,11,2,0,6] [] [] t173106 = true := by
  decide +kernel
def t173105 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t173105_ok : checkTreeNode 11 72 12 [4,1,8,11,7,3,0,2,0,6] [] [] t173105 = true := by
  decide +kernel
def t173104 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t173104_ok : checkTreeNode 11 72 12 [4,1,8,0,7,3,0,2,0,6] [11] [] t173104 = true := by
  decide +kernel
def t173103 : CertTree := (.conflictDup 6 8 8 10)
theorem t173103_ok : checkTreeNode 11 72 12 [4,1,0,10,9,3,11,2,6,7] [] [] t173103 = true := by
  decide +kernel
def t173102 : CertTree := (.conflictDup 1 3 4 6)
theorem t173102_ok : checkTreeNode 11 72 12 [4,1,11,10,9,3,0,2,6,7] [] [] t173102 = true := by
  decide +kernel
def t173101 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173101_ok : checkTreeNode 11 72 12 [4,1,0,10,9,3,0,2,6,7] [11] [] t173101 = true := by
  decide +kernel
def t173100 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t173100_ok : checkTreeNode 11 72 12 [4,1,0,0,6,3,11,2,8,7] [] [] t173100 = true := by
  decide +kernel
def t173099 : CertTree := (.conflictDup 3 5 7 10)
theorem t173099_ok : checkTreeNode 11 72 12 [4,1,0,11,6,3,0,2,8,7] [] [] t173099 = true := by
  decide +kernel
def t173098 : CertTree := (.advance 1 3 t200191)
theorem t173098_ok : checkTreeNode 11 72 12 [4,1,11,0,6,3,0,2,8,7] [] [] t173098 = true := by
  dsimp only [t173098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200191_ok]
  decide +kernel
def t173097 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173097_ok : checkTreeNode 11 72 12 [4,1,0,0,6,3,0,2,8,7] [11] [] t173097 = true := by
  decide +kernel
def t138287 : CertTree := (.conflictDup 5 7 8 10)
theorem t138287_ok : checkTreeNode 11 72 11 [6,1,0,0,5,3,10,2,9,4] [] [] t138287 = true := by
  decide +kernel
def t138286 : CertTree := (.conflictDup 3 5 7 10)
theorem t138286_ok : checkTreeNode 11 72 11 [6,1,0,10,5,3,0,2,9,4] [] [] t138286 = true := by
  decide +kernel
def t138285 : CertTree := (.conflictDup 1 3 7 9)
theorem t138285_ok : checkTreeNode 11 72 11 [6,1,10,0,5,3,0,2,9,4] [] [] t138285 = true := by
  decide +kernel
def t138284 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138284_ok : checkTreeNode 11 72 11 [6,1,0,0,5,3,0,2,9,4] [10] [] t138284 = true := by
  decide +kernel
def t138283 : CertTree := (.branch false t173113 [(3,t173114),(6,t173115),(8,t173116)])
theorem t138283_ok : checkTreeNode 11 72 11 [6,1,9,0,5,3,0,2,0,4] [] [] t138283 = true := by
  dsimp only [t138283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173113_ok,t173114_ok,t173115_ok,t173116_ok]
  decide +kernel
def t138282 : CertTree := (.conflictDup 5 7 7 10)
theorem t138282_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,10,2,7,4] [] [] t138282 = true := by
  decide +kernel
def t138281 : CertTree := (.conflictDup 4 6 7 10)
theorem t138281_ok : checkTreeNode 11 72 11 [5,1,0,8,10,3,0,2,7,4] [] [] t138281 = true := by
  decide +kernel
def t138280 : CertTree := (.conflictDup 1 3 8 10)
theorem t138280_ok : checkTreeNode 11 72 11 [5,1,10,8,0,3,0,2,7,4] [] [] t138280 = true := by
  decide +kernel
def t138279 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138279_ok : checkTreeNode 11 72 11 [5,1,0,8,0,3,0,2,7,4] [10] [] t138279 = true := by
  decide +kernel
def t138278 : CertTree := (.branch false t173109 [(3,t173110),(6,t173111),(8,t173112)])
theorem t138278_ok : checkTreeNode 11 72 11 [5,1,8,0,7,3,0,2,0,4] [] [] t138278 = true := by
  dsimp only [t138278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173109_ok,t173110_ok,t173111_ok,t173112_ok]
  decide +kernel
def t138277 : CertTree := (.conflictDup 4 6 7 9)
theorem t138277_ok : checkTreeNode 11 72 11 [5,1,7,0,9,3,0,2,10,4] [] [] t138277 = true := by
  decide +kernel
def t138276 : CertTree := (.conflictDup 4 6 6 8)
theorem t138276_ok : checkTreeNode 11 72 11 [5,1,7,0,9,3,10,2,0,4] [] [] t138276 = true := by
  decide +kernel
def t138275 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t138275_ok : checkTreeNode 11 72 11 [5,1,7,10,9,3,0,2,0,4] [] [] t138275 = true := by
  decide +kernel
def t138274 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t138274_ok : checkTreeNode 11 72 11 [5,1,7,0,9,3,0,2,0,4] [10] [] t138274 = true := by
  decide +kernel
def t138273 : CertTree := (.conflictDup 5 7 8 10)
theorem t138273_ok : checkTreeNode 11 72 11 [4,1,0,0,8,3,10,2,7,6] [] [] t138273 = true := by
  decide +kernel
def t138272 : CertTree := (.advance 4 6 t173108)
theorem t138272_ok : checkTreeNode 11 72 11 [4,1,0,10,8,3,0,2,7,6] [] [] t138272 = true := by
  dsimp only [t138272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173108_ok]
  decide +kernel
def t138271 : CertTree := (.conflictDup 0 3 7 10)
theorem t138271_ok : checkTreeNode 11 72 11 [4,1,10,0,8,3,0,2,7,6] [] [] t138271 = true := by
  decide +kernel
def t138270 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138270_ok : checkTreeNode 11 72 11 [4,1,0,0,8,3,0,2,7,6] [10] [] t138270 = true := by
  decide +kernel
def t138269 : CertTree := (.conflictDup 5 7 8 10)
theorem t138269_ok : checkTreeNode 11 72 11 [4,1,0,8,0,3,10,2,7,6] [] [] t138269 = true := by
  decide +kernel
def t138268 : CertTree := (.conflictDup 4 6 8 10)
theorem t138268_ok : checkTreeNode 11 72 11 [4,1,0,8,10,3,0,2,7,6] [] [] t138268 = true := by
  decide +kernel
def t138267 : CertTree := (.conflictDup 0 3 7 10)
theorem t138267_ok : checkTreeNode 11 72 11 [4,1,10,8,0,3,0,2,7,6] [] [] t138267 = true := by
  decide +kernel
def t138266 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138266_ok : checkTreeNode 11 72 11 [4,1,0,8,0,3,0,2,7,6] [10] [] t138266 = true := by
  decide +kernel
def t138265 : CertTree := (.branch false t173104 [(3,t173105),(6,t173106),(8,t173107)])
theorem t138265_ok : checkTreeNode 11 72 11 [4,1,8,0,7,3,0,2,0,6] [] [] t138265 = true := by
  dsimp only [t138265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173104_ok,t173105_ok,t173106_ok,t173107_ok]
  decide +kernel
def t138264 : CertTree := (.conflictDup 5 7 8 10)
theorem t138264_ok : checkTreeNode 11 72 11 [4,1,0,0,9,3,10,2,6,7] [] [] t138264 = true := by
  decide +kernel
def t138263 : CertTree := (.branch false t173101 [(2,t173102),(6,t173103)])
theorem t138263_ok : checkTreeNode 11 72 11 [4,1,0,10,9,3,0,2,6,7] [] [] t138263 = true := by
  dsimp only [t138263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173101_ok,t173102_ok,t173103_ok]
  decide +kernel
def t138262 : CertTree := (.conflictDup 0 3 7 10)
theorem t138262_ok : checkTreeNode 11 72 11 [4,1,10,0,9,3,0,2,6,7] [] [] t138262 = true := by
  decide +kernel
def t138261 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t138261_ok : checkTreeNode 11 72 11 [4,1,0,0,9,3,0,2,6,7] [10] [] t138261 = true := by
  decide +kernel
def t138260 : CertTree := (.conflictDup 5 7 8 10)
theorem t138260_ok : checkTreeNode 11 72 11 [4,1,0,9,0,3,10,2,6,7] [] [] t138260 = true := by
  decide +kernel
def t138259 : CertTree := (.conflictDup 4 6 8 10)
theorem t138259_ok : checkTreeNode 11 72 11 [4,1,0,9,10,3,0,2,6,7] [] [] t138259 = true := by
  decide +kernel
def t138258 : CertTree := (.conflictDup 0 3 7 10)
theorem t138258_ok : checkTreeNode 11 72 11 [4,1,10,9,0,3,0,2,6,7] [] [] t138258 = true := by
  decide +kernel
def t138257 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138257_ok : checkTreeNode 11 72 11 [4,1,0,9,0,3,0,2,6,7] [10] [] t138257 = true := by
  decide +kernel
def t138256 : CertTree := (.branch false t173097 [(2,t173098),(3,t173099),(6,t173100)])
theorem t138256_ok : checkTreeNode 11 72 11 [4,1,0,0,6,3,0,2,8,7] [] [] t138256 = true := by
  dsimp only [t138256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173097_ok,t173098_ok,t173099_ok,t173100_ok]
  decide +kernel
def t99494 : CertTree := (.branch false t138284 [(2,t138285),(3,t138286),(6,t138287)])
theorem t99494_ok : checkTreeNode 11 72 10 [6,1,0,0,5,3,0,2,9,4] [] [] t99494 = true := by
  dsimp only [t99494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138284_ok,t138285_ok,t138286_ok,t138287_ok]
  decide +kernel
def t99493 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t99493_ok : checkTreeNode 11 72 10 [6,1,0,0,5,3,9,2,0,4] [] [] t99493 = true := by
  decide +kernel
def t99492 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t99492_ok : checkTreeNode 11 72 10 [6,1,0,9,5,3,0,2,0,4] [] [] t99492 = true := by
  decide +kernel
def t99491 : CertTree := (.advance 1 3 t138283)
theorem t99491_ok : checkTreeNode 11 72 10 [6,1,9,0,5,3,0,2,0,4] [] [] t99491 = true := by
  dsimp only [t99491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138283_ok]
  decide +kernel
def t99490 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t99490_ok : checkTreeNode 11 72 10 [6,1,0,0,5,3,0,2,0,4] [9] [] t99490 = true := by
  decide +kernel
def t99489 : CertTree := (.conflictDup 5 7 8 10)
theorem t99489_ok : checkTreeNode 11 72 10 [6,1,0,5,0,3,9,2,8,4] [] [] t99489 = true := by
  decide +kernel
def t99488 : CertTree := (.conflictDup 4 6 8 10)
theorem t99488_ok : checkTreeNode 11 72 10 [6,1,0,5,9,3,0,2,8,4] [] [] t99488 = true := by
  decide +kernel
def t99487 : CertTree := (.conflictDup 2 4 7 10)
theorem t99487_ok : checkTreeNode 11 72 10 [6,1,9,5,0,3,0,2,8,4] [] [] t99487 = true := by
  decide +kernel
def t99486 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99486_ok : checkTreeNode 11 72 10 [6,1,0,5,0,3,0,2,8,4] [9] [] t99486 = true := by
  decide +kernel
def t99485 : CertTree := (.conflictDup 3 5 8 10)
theorem t99485_ok : checkTreeNode 11 72 10 [6,1,0,5,8,3,0,2,9,4] [] [] t99485 = true := by
  decide +kernel
def t99484 : CertTree := (.conflictDup 4 6 6 8)
theorem t99484_ok : checkTreeNode 11 72 10 [6,1,0,5,8,3,9,2,0,4] [] [] t99484 = true := by
  decide +kernel
def t99483 : CertTree := (.conflictDup 0 3 3 6)
theorem t99483_ok : checkTreeNode 11 72 10 [6,1,9,5,8,3,0,2,0,4] [] [] t99483 = true := by
  decide +kernel
def t99482 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99482_ok : checkTreeNode 11 72 10 [6,1,0,5,8,3,0,2,0,4] [9] [] t99482 = true := by
  decide +kernel
def t99481 : CertTree := (.branch false t138279 [(2,t138280),(4,t138281),(6,t138282)])
theorem t99481_ok : checkTreeNode 11 72 10 [5,1,0,8,0,3,0,2,7,4] [] [] t99481 = true := by
  dsimp only [t99481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138279_ok,t138280_ok,t138281_ok,t138282_ok]
  decide +kernel
def t99480 : CertTree := (.conflictDup 3 5 7 10)
theorem t99480_ok : checkTreeNode 11 72 10 [5,1,0,8,7,3,0,2,9,4] [] [] t99480 = true := by
  decide +kernel
def t99479 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t99479_ok : checkTreeNode 11 72 10 [5,1,0,8,7,3,9,2,0,4] [] [] t99479 = true := by
  decide +kernel
def t99478 : CertTree := (.conflictDup 1 3 4 6)
theorem t99478_ok : checkTreeNode 11 72 10 [5,1,9,8,7,3,0,2,0,4] [] [] t99478 = true := by
  decide +kernel
def t99477 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99477_ok : checkTreeNode 11 72 10 [5,1,0,8,7,3,0,2,0,4] [9] [] t99477 = true := by
  decide +kernel
def t99476 : CertTree := (.advance 4 6 t138278)
theorem t99476_ok : checkTreeNode 11 72 10 [5,1,8,0,7,3,0,2,0,4] [] [] t99476 = true := by
  dsimp only [t99476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138278_ok]
  decide +kernel
def t99475 : CertTree := (.conflictDup 5 7 8 10)
theorem t99475_ok : checkTreeNode 11 72 10 [5,1,0,7,0,3,9,2,8,4] [] [] t99475 = true := by
  decide +kernel
def t99474 : CertTree := (.conflictDup 4 6 8 10)
theorem t99474_ok : checkTreeNode 11 72 10 [5,1,0,7,9,3,0,2,8,4] [] [] t99474 = true := by
  decide +kernel
def t99473 : CertTree := (.conflictDup 1 3 7 9)
theorem t99473_ok : checkTreeNode 11 72 10 [5,1,9,7,0,3,0,2,8,4] [] [] t99473 = true := by
  decide +kernel
def t99472 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99472_ok : checkTreeNode 11 72 10 [5,1,0,7,0,3,0,2,8,4] [9] [] t99472 = true := by
  decide +kernel
def t99471 : CertTree := (.conflictDup 3 5 7 10)
theorem t99471_ok : checkTreeNode 11 72 10 [5,1,0,7,8,3,0,2,9,4] [] [] t99471 = true := by
  decide +kernel
def t99470 : CertTree := (.conflictDup 4 6 6 8)
theorem t99470_ok : checkTreeNode 11 72 10 [5,1,0,7,8,3,9,2,0,4] [] [] t99470 = true := by
  decide +kernel
def t99469 : CertTree := (.conflictDup 0 3 3 5)
theorem t99469_ok : checkTreeNode 11 72 10 [5,1,9,7,8,3,0,2,0,4] [] [] t99469 = true := by
  decide +kernel
def t99468 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99468_ok : checkTreeNode 11 72 10 [5,1,0,7,8,3,0,2,0,4] [9] [] t99468 = true := by
  decide +kernel
def t99467 : CertTree := (.conflictDup 0 3 8 10)
theorem t99467_ok : checkTreeNode 11 72 10 [5,1,7,0,0,3,0,2,9,4] [] [] t99467 = true := by
  decide +kernel
def t99466 : CertTree := (.dual 4 [(1,p 0xa92940d24420c2104),(1,p 0x25291a2108)] [])
theorem t99466_ok : checkTreeNode 11 72 10 [5,1,7,0,0,3,9,2,0,4] [] [] t99466 = true := by
  decide +kernel
def t99465 : CertTree := (.branch false t138274 [(3,t138275),(6,t138276),(8,t138277)])
theorem t99465_ok : checkTreeNode 11 72 10 [5,1,7,0,9,3,0,2,0,4] [] [] t99465 = true := by
  dsimp only [t99465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138274_ok,t138275_ok,t138276_ok,t138277_ok]
  decide +kernel
def t99464 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] [])
theorem t99464_ok : checkTreeNode 11 72 10 [5,1,7,9,0,3,0,2,0,4] [] [] t99464 = true := by
  decide +kernel
def t99463 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t99463_ok : checkTreeNode 11 72 10 [5,1,7,0,0,3,0,2,0,4] [9] [] t99463 = true := by
  decide +kernel
def t99462 : CertTree := (.branch false t138270 [(2,t138271),(3,t138272),(6,t138273)])
theorem t99462_ok : checkTreeNode 11 72 10 [4,1,0,0,8,3,0,2,7,6] [] [] t99462 = true := by
  dsimp only [t99462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138270_ok,t138271_ok,t138272_ok,t138273_ok]
  decide +kernel
def t99461 : CertTree := (.branch false t138266 [(2,t138267),(4,t138268),(6,t138269)])
theorem t99461_ok : checkTreeNode 11 72 10 [4,1,0,8,0,3,0,2,7,6] [] [] t99461 = true := by
  dsimp only [t99461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138266_ok,t138267_ok,t138268_ok,t138269_ok]
  decide +kernel
def t99460 : CertTree := (.conflictDup 3 5 8 10)
theorem t99460_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,0,2,9,6] [] [] t99460 = true := by
  decide +kernel
def t99459 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t99459_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,9,2,0,6] [] [] t99459 = true := by
  decide +kernel
def t99458 : CertTree := (.conflictDup 1 3 4 6)
theorem t99458_ok : checkTreeNode 11 72 10 [4,1,9,8,7,3,0,2,0,6] [] [] t99458 = true := by
  decide +kernel
def t99457 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99457_ok : checkTreeNode 11 72 10 [4,1,0,8,7,3,0,2,0,6] [9] [] t99457 = true := by
  decide +kernel
def t99456 : CertTree := (.advance 4 6 t138265)
theorem t99456_ok : checkTreeNode 11 72 10 [4,1,8,0,7,3,0,2,0,6] [] [] t99456 = true := by
  dsimp only [t99456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138265_ok]
  decide +kernel
def t99455 : CertTree := (.conflictDup 5 8 8 10)
theorem t99455_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,9,2,8,6] [] [] t99455 = true := by
  decide +kernel
def t99454 : CertTree := (.conflictDup 3 5 7 10)
theorem t99454_ok : checkTreeNode 11 72 10 [4,1,0,7,9,3,0,2,8,6] [] [] t99454 = true := by
  decide +kernel
def t99453 : CertTree := (.conflictDup 0 3 8 10)
theorem t99453_ok : checkTreeNode 11 72 10 [4,1,9,7,0,3,0,2,8,6] [] [] t99453 = true := by
  decide +kernel
def t99452 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99452_ok : checkTreeNode 11 72 10 [4,1,0,7,0,3,0,2,8,6] [9] [] t99452 = true := by
  decide +kernel
def t99451 : CertTree := (.conflictDup 3 5 8 10)
theorem t99451_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,0,2,9,6] [] [] t99451 = true := by
  decide +kernel
def t99450 : CertTree := (.conflictDup 4 6 6 8)
theorem t99450_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,9,2,0,6] [] [] t99450 = true := by
  decide +kernel
def t99449 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99449_ok : checkTreeNode 11 72 10 [4,1,9,7,8,3,0,2,0,6] [] [] t99449 = true := by
  decide +kernel
def t99448 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99448_ok : checkTreeNode 11 72 10 [4,1,0,7,8,3,0,2,0,6] [9] [] t99448 = true := by
  decide +kernel
def t99447 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t99447_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,9,2,6,7] [] [] t99447 = true := by
  decide +kernel
def t99446 : CertTree := (.branch false t138261 [(2,t138262),(3,t138263),(6,t138264)])
theorem t99446_ok : checkTreeNode 11 72 10 [4,1,0,0,9,3,0,2,6,7] [] [] t99446 = true := by
  dsimp only [t99446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138261_ok,t138262_ok,t138263_ok,t138264_ok]
  decide +kernel
def t99445 : CertTree := (.branch false t138257 [(2,t138258),(4,t138259),(6,t138260)])
theorem t99445_ok : checkTreeNode 11 72 10 [4,1,0,9,0,3,0,2,6,7] [] [] t99445 = true := by
  dsimp only [t99445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138257_ok,t138258_ok,t138259_ok,t138260_ok]
  decide +kernel
def t99444 : CertTree := (.dual 4 [(1,p 0x890730d24420c2104),(1,p 0x1a2108)] [])
theorem t99444_ok : checkTreeNode 11 72 10 [4,1,9,0,0,3,0,2,6,7] [] [] t99444 = true := by
  decide +kernel
def t99443 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t99443_ok : checkTreeNode 11 72 10 [4,1,0,0,0,3,0,2,6,7] [9] [] t99443 = true := by
  decide +kernel
def t99442 : CertTree := (.advance 7 9 t138256)
theorem t99442_ok : checkTreeNode 11 72 10 [4,1,0,0,6,3,0,2,8,7] [] [] t99442 = true := by
  dsimp only [t99442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138256_ok]
  decide +kernel
def t61311 : CertTree := (.branch false t99490 [(2,t99491),(3,t99492),(6,t99493),(8,t99494)])
theorem t61311_ok : checkTreeNode 11 72 9 [6,1,0,0,5,3,0,2,0,4] [] [] t61311 = true := by
  dsimp only [t61311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99490_ok,t99491_ok,t99492_ok,t99493_ok,t99494_ok]
  decide +kernel
def t61310 : CertTree := (.branch false t99486 [(2,t99487),(4,t99488),(6,t99489)])
theorem t61310_ok : checkTreeNode 11 72 9 [6,1,0,5,0,3,0,2,8,4] [] [] t61310 = true := by
  dsimp only [t61310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99486_ok,t99487_ok,t99488_ok,t99489_ok]
  decide +kernel
def t61309 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61309_ok : checkTreeNode 11 72 9 [6,1,0,5,0,3,8,2,0,4] [] [] t61309 = true := by
  decide +kernel
def t61308 : CertTree := (.branch false t99482 [(2,t99483),(6,t99484),(8,t99485)])
theorem t61308_ok : checkTreeNode 11 72 9 [6,1,0,5,8,3,0,2,0,4] [] [] t61308 = true := by
  dsimp only [t61308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99482_ok,t99483_ok,t99484_ok,t99485_ok]
  decide +kernel
def t61307 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61307_ok : checkTreeNode 11 72 9 [6,1,8,5,0,3,0,2,0,4] [] [] t61307 = true := by
  decide +kernel
def t61306 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61306_ok : checkTreeNode 11 72 9 [6,1,0,5,0,3,0,2,0,4] [8] [] t61306 = true := by
  decide +kernel
def t61305 : CertTree := (.conflictDup 5 7 8 10)
theorem t61305_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,8,2,7,4] [] [] t61305 = true := by
  decide +kernel
def t61304 : CertTree := (.conflictDup 4 6 8 10)
theorem t61304_ok : checkTreeNode 11 72 9 [5,1,0,0,8,3,0,2,7,4] [] [] t61304 = true := by
  decide +kernel
def t61303 : CertTree := (.advance 7 9 t99481)
theorem t61303_ok : checkTreeNode 11 72 9 [5,1,0,8,0,3,0,2,7,4] [] [] t61303 = true := by
  dsimp only [t61303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99481_ok]
  decide +kernel
def t61302 : CertTree := (.conflictDup 1 3 7 9)
theorem t61302_ok : checkTreeNode 11 72 9 [5,1,8,0,0,3,0,2,7,4] [] [] t61302 = true := by
  decide +kernel
def t61301 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61301_ok : checkTreeNode 11 72 9 [5,1,0,0,0,3,0,2,7,4] [8] [] t61301 = true := by
  decide +kernel
def t61300 : CertTree := (.conflictDup 4 6 7 9)
theorem t61300_ok : checkTreeNode 11 72 9 [5,1,0,0,7,3,0,2,8,4] [] [] t61300 = true := by
  decide +kernel
def t61299 : CertTree := (.conflictDup 4 6 6 8)
theorem t61299_ok : checkTreeNode 11 72 9 [5,1,0,0,7,3,8,2,0,4] [] [] t61299 = true := by
  decide +kernel
def t61298 : CertTree := (.branch false t99477 [(2,t99478),(6,t99479),(8,t99480)])
theorem t61298_ok : checkTreeNode 11 72 9 [5,1,0,8,7,3,0,2,0,4] [] [] t61298 = true := by
  dsimp only [t61298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99477_ok,t99478_ok,t99479_ok,t99480_ok]
  decide +kernel
def t61297 : CertTree := (.advance 1 3 t99476)
theorem t61297_ok : checkTreeNode 11 72 9 [5,1,8,0,7,3,0,2,0,4] [] [] t61297 = true := by
  dsimp only [t61297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99476_ok]
  decide +kernel
def t61296 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61296_ok : checkTreeNode 11 72 9 [5,1,0,0,7,3,0,2,0,4] [8] [] t61296 = true := by
  decide +kernel
def t61295 : CertTree := (.branch false t99472 [(2,t99473),(4,t99474),(6,t99475)])
theorem t61295_ok : checkTreeNode 11 72 9 [5,1,0,7,0,3,0,2,8,4] [] [] t61295 = true := by
  dsimp only [t61295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99472_ok,t99473_ok,t99474_ok,t99475_ok]
  decide +kernel
def t61294 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61294_ok : checkTreeNode 11 72 9 [5,1,0,7,0,3,8,2,0,4] [] [] t61294 = true := by
  decide +kernel
def t61293 : CertTree := (.branch false t99468 [(2,t99469),(6,t99470),(8,t99471)])
theorem t61293_ok : checkTreeNode 11 72 9 [5,1,0,7,8,3,0,2,0,4] [] [] t61293 = true := by
  dsimp only [t61293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99468_ok,t99469_ok,t99470_ok,t99471_ok]
  decide +kernel
def t61292 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61292_ok : checkTreeNode 11 72 9 [5,1,8,7,0,3,0,2,0,4] [] [] t61292 = true := by
  decide +kernel
def t61291 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61291_ok : checkTreeNode 11 72 9 [5,1,0,7,0,3,0,2,0,4] [8] [] t61291 = true := by
  decide +kernel
def t61290 : CertTree := (.branch false t99463 [(3,t99464),(4,t99465),(6,t99466),(8,t99467)])
theorem t61290_ok : checkTreeNode 11 72 9 [5,1,7,0,0,3,0,2,0,4] [] [] t61290 = true := by
  dsimp only [t61290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99463_ok,t99464_ok,t99465_ok,t99466_ok,t99467_ok]
  decide +kernel
def t61289 : CertTree := (.conflictDup 5 8 8 10)
theorem t61289_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,8,2,7,6] [] [] t61289 = true := by
  decide +kernel
def t61288 : CertTree := (.advance 7 9 t99462)
theorem t61288_ok : checkTreeNode 11 72 9 [4,1,0,0,8,3,0,2,7,6] [] [] t61288 = true := by
  dsimp only [t61288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99462_ok]
  decide +kernel
def t61287 : CertTree := (.advance 7 9 t99461)
theorem t61287_ok : checkTreeNode 11 72 9 [4,1,0,8,0,3,0,2,7,6] [] [] t61287 = true := by
  dsimp only [t61287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99461_ok]
  decide +kernel
def t61286 : CertTree := (.conflictDup 0 3 8 10)
theorem t61286_ok : checkTreeNode 11 72 9 [4,1,8,0,0,3,0,2,7,6] [] [] t61286 = true := by
  decide +kernel
def t61285 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t61285_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,0,2,7,6] [8] [] t61285 = true := by
  decide +kernel
def t61284 : CertTree := (.conflictDup 4 6 7 9)
theorem t61284_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,0,2,8,6] [] [] t61284 = true := by
  decide +kernel
def t61283 : CertTree := (.conflictDup 4 6 6 8)
theorem t61283_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,8,2,0,6] [] [] t61283 = true := by
  decide +kernel
def t61282 : CertTree := (.branch false t99457 [(2,t99458),(6,t99459),(8,t99460)])
theorem t61282_ok : checkTreeNode 11 72 9 [4,1,0,8,7,3,0,2,0,6] [] [] t61282 = true := by
  dsimp only [t61282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99457_ok,t99458_ok,t99459_ok,t99460_ok]
  decide +kernel
def t61281 : CertTree := (.advance 1 3 t99456)
theorem t61281_ok : checkTreeNode 11 72 9 [4,1,8,0,7,3,0,2,0,6] [] [] t61281 = true := by
  dsimp only [t61281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99456_ok]
  decide +kernel
def t61280 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61280_ok : checkTreeNode 11 72 9 [4,1,0,0,7,3,0,2,0,6] [8] [] t61280 = true := by
  decide +kernel
def t61279 : CertTree := (.branch false t99452 [(2,t99453),(4,t99454),(6,t99455)])
theorem t61279_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,0,2,8,6] [] [] t61279 = true := by
  dsimp only [t61279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99452_ok,t99453_ok,t99454_ok,t99455_ok]
  decide +kernel
def t61278 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61278_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,8,2,0,6] [] [] t61278 = true := by
  decide +kernel
def t61277 : CertTree := (.branch false t99448 [(2,t99449),(6,t99450),(8,t99451)])
theorem t61277_ok : checkTreeNode 11 72 9 [4,1,0,7,8,3,0,2,0,6] [] [] t61277 = true := by
  dsimp only [t61277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99448_ok,t99449_ok,t99450_ok,t99451_ok]
  decide +kernel
def t61276 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61276_ok : checkTreeNode 11 72 9 [4,1,8,7,0,3,0,2,0,6] [] [] t61276 = true := by
  decide +kernel
def t61275 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61275_ok : checkTreeNode 11 72 9 [4,1,0,7,0,3,0,2,0,6] [8] [] t61275 = true := by
  decide +kernel
def t61274 : CertTree := (.branch false t99443 [(2,t99444),(3,t99445),(4,t99446),(6,t99447)])
theorem t61274_ok : checkTreeNode 11 72 9 [4,1,0,0,0,3,0,2,6,7] [] [] t61274 = true := by
  dsimp only [t61274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99443_ok,t99444_ok,t99445_ok,t99446_ok,t99447_ok]
  decide +kernel
def t61273 : CertTree := (.advance 4 6 t99442)
theorem t61273_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,0,2,8,7] [] [] t61273 = true := by
  dsimp only [t61273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99442_ok]
  decide +kernel
def t61272 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t61272_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,8,2,0,7] [] [] t61272 = true := by
  decide +kernel
def t61271 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(1667,p 0x264a50)] [])
theorem t61271_ok : checkTreeNode 11 72 9 [4,1,0,8,6,3,0,2,0,7] [] [] t61271 = true := by
  decide +kernel
def t61270 : CertTree := (.conflictDup 1 3 4 6)
theorem t61270_ok : checkTreeNode 11 72 9 [4,1,8,0,6,3,0,2,0,7] [] [] t61270 = true := by
  decide +kernel
def t61269 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t61269_ok : checkTreeNode 11 72 9 [4,1,0,0,6,3,0,2,0,7] [8] [] t61269 = true := by
  decide +kernel
def t31300 : CertTree := (.advance 4 6 t61311)
theorem t31300_ok : checkTreeNode 11 72 8 [6,1,0,0,5,3,0,2,0,4] [] [] t31300 = true := by
  dsimp only [t31300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61311_ok]
  decide +kernel
def t31299 : CertTree := (.branch false t61306 [(2,t61307),(4,t61308),(6,t61309),(8,t61310)])
theorem t31299_ok : checkTreeNode 11 72 8 [6,1,0,5,0,3,0,2,0,4] [] [] t31299 = true := by
  dsimp only [t31299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61306_ok,t61307_ok,t61308_ok,t61309_ok,t61310_ok]
  decide +kernel
def t31298 : CertTree := (.branch false t61301 [(2,t61302),(3,t61303),(4,t61304),(6,t61305)])
theorem t31298_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,0,2,7,4] [] [] t31298 = true := by
  dsimp only [t31298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61301_ok,t61302_ok,t61303_ok,t61304_ok,t61305_ok]
  decide +kernel
def t31297 : CertTree := (.dual 10002 [(833,p 0xa94940a49c4a4c44d24418820c2),(834,p 0x54a4a04a4e44d24418820c2)] [])
theorem t31297_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,7,2,0,4] [] [] t31297 = true := by
  decide +kernel
def t31296 : CertTree := (.branch false t61296 [(2,t61297),(3,t61298),(6,t61299),(8,t61300)])
theorem t31296_ok : checkTreeNode 11 72 8 [5,1,0,0,7,3,0,2,0,4] [] [] t31296 = true := by
  dsimp only [t31296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61296_ok,t61297_ok,t61298_ok,t61299_ok,t61300_ok]
  decide +kernel
def t31295 : CertTree := (.branch false t61291 [(2,t61292),(4,t61293),(6,t61294),(8,t61295)])
theorem t31295_ok : checkTreeNode 11 72 8 [5,1,0,7,0,3,0,2,0,4] [] [] t31295 = true := by
  dsimp only [t31295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61291_ok,t61292_ok,t61293_ok,t61294_ok,t61295_ok]
  decide +kernel
def t31294 : CertTree := (.advance 1 3 t61290)
theorem t31294_ok : checkTreeNode 11 72 8 [5,1,7,0,0,3,0,2,0,4] [] [] t31294 = true := by
  dsimp only [t31294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61290_ok]
  decide +kernel
def t31293 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t31293_ok : checkTreeNode 11 72 8 [5,1,0,0,0,3,0,2,0,4] [7] [] t31293 = true := by
  decide +kernel
def t31292 : CertTree := (.branch false t61285 [(2,t61286),(3,t61287),(4,t61288),(6,t61289)])
theorem t31292_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,2,7,6] [] [] t31292 = true := by
  dsimp only [t31292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61285_ok,t61286_ok,t61287_ok,t61288_ok,t61289_ok]
  decide +kernel
def t31291 : CertTree := (.dual 10002 [(833,p 0xa94940a49c4a4c44d24418820c2),(834,p 0x54a4a04a4e44d24418820c2)] [])
theorem t31291_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,7,2,0,6] [] [] t31291 = true := by
  decide +kernel
def t31290 : CertTree := (.branch false t61280 [(2,t61281),(3,t61282),(6,t61283),(8,t61284)])
theorem t31290_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,0,2,0,6] [] [] t31290 = true := by
  dsimp only [t31290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61280_ok,t61281_ok,t61282_ok,t61283_ok,t61284_ok]
  decide +kernel
def t31289 : CertTree := (.branch false t61275 [(2,t61276),(4,t61277),(6,t61278),(8,t61279)])
theorem t31289_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,0,2,0,6] [] [] t31289 = true := by
  dsimp only [t31289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61275_ok,t61276_ok,t61277_ok,t61278_ok,t61279_ok]
  decide +kernel
def t31288 : CertTree := (.dual 4 [(1,p 0x54a4a0890730d2c420c2104),(1,p 0x294a)] [])
theorem t31288_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,0,2,0,6] [] [] t31288 = true := by
  decide +kernel
def t31287 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t31287_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,2,0,6] [7] [] t31287 = true := by
  decide +kernel
def t31286 : CertTree := (.advance 7 9 t61274)
theorem t31286_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,2,6,7] [] [] t31286 = true := by
  dsimp only [t31286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61274_ok]
  decide +kernel
def t31285 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31285_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,7,2,6,0] [] [] t31285 = true := by
  decide +kernel
def t31284 : CertTree := (.dual 10002 [(702,p 0x15294914a41528e612728f34618830c2),(175,p 0x15294914a41120e60e728d1c318818c2),(351,p 0x54a52478e73091c318818c2),(5263,p 0x5294)] [])
theorem t31284_ok : checkTreeNode 11 72 8 [4,1,0,0,7,3,0,2,6,0] [] [] t31284 = true := by
  decide +kernel
def t31283 : CertTree := (.dual 10002 [(714,p 0x15294914a41524e62231482c518820c2),(715,p 0x15294914a41320e61a314824418820c2),(1428,p 0xa528294a),(3572,p 0x5294)] [])
theorem t31283_ok : checkTreeNode 11 72 8 [4,1,0,7,0,3,0,2,6,0] [] [] t31283 = true := by
  decide +kernel
def t31282 : CertTree := (.conflictDup 1 3 7 9)
theorem t31282_ok : checkTreeNode 11 72 8 [4,1,7,0,0,3,0,2,6,0] [] [] t31282 = true := by
  decide +kernel
def t31281 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t31281_ok : checkTreeNode 11 72 8 [4,1,0,0,0,3,0,2,6,0] [7] [] t31281 = true := by
  decide +kernel
def t31280 : CertTree := (.branch false t61269 [(2,t61270),(3,t61271),(6,t61272),(8,t61273)])
theorem t31280_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,2,0,7] [] [] t31280 = true := by
  dsimp only [t31280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61269_ok,t61270_ok,t61271_ok,t61272_ok,t61273_ok]
  decide +kernel
def t31279 : CertTree := (.conflictDup 4 6 7 9)
theorem t31279_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,2,7,0] [] [] t31279 = true := by
  decide +kernel
def t31278 : CertTree := (.conflictDup 4 6 6 8)
theorem t31278_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,7,2,0,0] [] [] t31278 = true := by
  decide +kernel
def t31277 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t31277_ok : checkTreeNode 11 72 8 [4,1,0,7,6,3,0,2,0,0] [] [] t31277 = true := by
  decide +kernel
def t31276 : CertTree := (.dual 16 [(1,p 0x1554a4a0a92730939468c41862083102),(4,p 0x2a992940739c2108),(8,p 0x5294)] [])
theorem t31276_ok : checkTreeNode 11 72 8 [4,1,7,0,6,3,0,2,0,0] [] [] t31276 = true := by
  decide +kernel
def t31275 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t31275_ok : checkTreeNode 11 72 8 [4,1,0,0,6,3,0,2,0,0] [7] [] t31275 = true := by
  decide +kernel
def t13132 : CertTree := (.conflictDup 4 6 7 9)
theorem t13132_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,0,2,6,4] [] [] t13132 = true := by
  decide +kernel
def t13131 : CertTree := (.conflictDup 4 6 6 8)
theorem t13131_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,6,2,0,4] [] [] t13131 = true := by
  decide +kernel
def t13130 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t13130_ok : checkTreeNode 11 72 7 [0,1,0,6,5,3,0,2,0,4] [] [] t13130 = true := by
  decide +kernel
def t13129 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c830c410d),(715,p 0xa929407),(3571,p 0x3)] [])
theorem t13129_ok : checkTreeNode 11 72 7 [0,1,6,0,5,3,0,2,0,4] [] [] t13129 = true := by
  decide +kernel
def t13128 : CertTree := (.advance 0 2 t31300)
theorem t13128_ok : checkTreeNode 11 72 7 [6,1,0,0,5,3,0,2,0,4] [] [] t13128 = true := by
  dsimp only [t13128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31300_ok]
  decide +kernel
def t13127 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e68a310b),(2,p 0x1529282a41cc1ce51a5883109),(2,p 0xa94940f1ce6163863107),(1,p 0x52521ce7084205),(9,p 0x3)] [])
theorem t13127_ok : checkTreeNode 11 72 7 [0,1,0,0,5,3,0,2,0,4] [6] [] t13127 = true := by
  decide +kernel
def t13126 : CertTree := (.dual 10 [(1,p 0x2649cc3462904883107),(1,p 0x2241cc3462904883107),(1,p 0xc5285),(1,p 0x5)] [])
theorem t13126_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,0,2,6,4] [] [] t13126 = true := by
  decide +kernel
def t13125 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44729068a310b),(2,p 0x54a4a0524e3c62905883109),(2,p 0x2a52503452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13125_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,6,2,0,4] [] [] t13125 = true := by
  decide +kernel
def t13124 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t13124_ok : checkTreeNode 11 72 7 [0,1,0,5,6,3,0,2,0,4] [] [] t13124 = true := by
  decide +kernel
def t13123 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13123_ok : checkTreeNode 11 72 7 [0,1,6,5,0,3,0,2,0,4] [] [] t13123 = true := by
  decide +kernel
def t13122 : CertTree := (.advance 0 2 t31299)
theorem t13122_ok : checkTreeNode 11 72 7 [6,1,0,5,0,3,0,2,0,4] [] [] t13122 = true := by
  dsimp only [t13122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31299_ok]
  decide +kernel
def t13121 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13121_ok : checkTreeNode 11 72 7 [0,1,0,5,0,3,0,2,0,4] [6] [] t13121 = true := by
  decide +kernel
def t13120 : CertTree := (.branch false t31293 [(2,t31294),(3,t31295),(4,t31296),(6,t31297),(8,t31298)])
theorem t13120_ok : checkTreeNode 11 72 7 [5,1,0,0,0,3,0,2,0,4] [] [] t13120 = true := by
  dsimp only [t13120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31293_ok,t31294_ok,t31295_ok,t31296_ok,t31297_ok,t31298_ok]
  decide +kernel
def t13119 : CertTree := (.branch false t31287 [(2,t31288),(3,t31289),(4,t31290),(6,t31291),(8,t31292)])
theorem t13119_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,2,0,6] [] [] t13119 = true := by
  dsimp only [t13119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31287_ok,t31288_ok,t31289_ok,t31290_ok,t31291_ok,t31292_ok]
  decide +kernel
def t13118 : CertTree := (.branch false t31281 [(2,t31282),(3,t31283),(4,t31284),(6,t31285),(9,t31286)])
theorem t13118_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,2,6,0] [] [] t13118 = true := by
  dsimp only [t13118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31281_ok,t31282_ok,t31283_ok,t31284_ok,t31285_ok,t31286_ok]
  decide +kernel
def t13117 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f34518828c2),(2,p 0x1554a4a0524e3cd2c418820c2),(2,p 0xaaa525034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t13117_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,6,2,0,0] [] [] t13117 = true := by
  decide +kernel
def t13116 : CertTree := (.branch false t31275 [(2,t31276),(3,t31277),(6,t31278),(8,t31279),(9,t31280)])
theorem t13116_ok : checkTreeNode 11 72 7 [4,1,0,0,6,3,0,2,0,0] [] [] t13116 = true := by
  dsimp only [t13116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31275_ok,t31276_ok,t31277_ok,t31278_ok,t31279_ok,t31280_ok]
  decide +kernel
def t13115 : CertTree := (.dual 10004 [(455,p 0x2aa94941528e626414834618830c2),(151,p 0x2aa94941324e61e314824418820c2),(606,p 0x2aa94941320e61a314824418820c2),(1970,p 0x2a4a52)] [])
theorem t13115_ok : checkTreeNode 11 72 7 [4,1,0,6,0,3,0,2,0,0] [] [] t13115 = true := by
  decide +kernel
def t13114 : CertTree := (.dual 9999 [(294,p 0x2aa94941528e62268c41862083102),(588,p 0x2aa94941320e61e68841842082102),(294,p 0x2aa94941120e61a68841842082102),(1177,p 0x2aa92940f1ce61a2108),(3529,p 0x5294)] [])
theorem t13114_ok : checkTreeNode 11 72 7 [4,1,6,0,0,3,0,2,0,0] [] [] t13114 = true := by
  decide +kernel
def t13113 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f34518828c2),(2,p 0x55529282a41cc3cd2c418820c2),(2,p 0x55529281e39cc34b1c318818c2),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t13113_ok : checkTreeNode 11 72 7 [4,1,0,0,0,3,0,2,0,0] [6] [] t13113 = true := by
  decide +kernel
def t4221 : CertTree := (.dual 10002 [(1429,p 0x4c939869a4883107),(1428,p 0x739c6923863105),(714,p 0x6884205),(715,p 0x84205)] [])
theorem t4221_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,2,5,4] [] [] t4221 = true := by
  decide +kernel
def t4220 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e68a310b),(2,p 0xa94940a49c79a5883109),(2,p 0x54a4a06963863107),(1,p 0xa4a45884205),(9,p 0x3)] [])
theorem t4220_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,5,2,0,4] [] [] t4220 = true := by
  decide +kernel
def t4219 : CertTree := (.branch false t13127 [(0,t13128),(2,t13129),(3,t13130),(6,t13131),(8,t13132)])
theorem t4219_ok : checkTreeNode 11 72 6 [0,1,0,0,5,3,0,2,0,4] [] [] t4219 = true := by
  dsimp only [t4219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13127_ok,t13128_ok,t13129_ok,t13130_ok,t13131_ok,t13132_ok]
  decide +kernel
def t4218 : CertTree := (.branch false t13121 [(0,t13122),(2,t13123),(4,t13124),(6,t13125),(8,t13126)])
theorem t4218_ok : checkTreeNode 11 72 6 [0,1,0,5,0,3,0,2,0,4] [] [] t4218 = true := by
  dsimp only [t4218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13121_ok,t13122_ok,t13123_ok,t13124_ok,t13125_ok,t13126_ok]
  decide +kernel
def t4217 : CertTree := (.dual 50 [(1,p 0x1529282a51cc44d18830c4109),(10,p 0x1529282241cc34b1083084107),(2,p 0x25290c5285),(6,p 0xa5285)] [])
theorem t4217_ok : checkTreeNode 11 72 6 [0,1,5,0,0,3,0,2,0,4] [] [] t4217 = true := by
  decide +kernel
def t4216 : CertTree := (.advance 0 2 t13120)
theorem t4216_ok : checkTreeNode 11 72 6 [5,1,0,0,0,3,0,2,0,4] [] [] t4216 = true := by
  dsimp only [t4216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13120_ok]
  decide +kernel
def t4215 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e68a310b),(2,p 0x2a525054839879a5883109),(2,p 0x2a52503c73986963863107),(1,p 0x14948739c5884205),(9,p 0x3)] [])
theorem t4215_ok : checkTreeNode 11 72 6 [0,1,0,0,0,3,0,2,0,4] [5] [] t4215 = true := by
  decide +kernel
def t4214 : CertTree := (.branch false t13113 [(2,t13114),(3,t13115),(4,t13116),(6,t13117),(8,t13118),(9,t13119)])
theorem t4214_ok : checkTreeNode 11 72 6 [4,1,0,0,0,3,0,2,0,0] [] [] t4214 = true := by
  dsimp only [t4214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13113_ok,t13114_ok,t13115_ok,t13116_ok,t13117_ok,t13118_ok,t13119_ok]
  decide +kernel
def t1036 : CertTree := (.branch false t4215 [(0,t4216),(2,t4217),(3,t4218),(4,t4219),(6,t4220),(8,t4221)])
theorem t1036_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,2,0,4] [] [] t1036 = true := by
  dsimp only [t1036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4215_ok,t4216_ok,t4217_ok,t4218_ok,t4219_ok,t4220_ok,t4221_ok]
  decide +kernel
def t1035 : CertTree := (.dual 10002 [(1667,p 0x54a52452904c939869a4883107),(833,p 0xa94a48a5206923863105),(833,p 0x54a5246884205),(834,p 0x14a505)] [])
theorem t1035_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,2,4,0] [] [] t1035 = true := by
  decide +kernel
def t1034 : CertTree := (.dual 30 [(1,p 0x555292814938a49889e68a310b),(2,p 0x2aa94940a49c79a5883109),(2,p 0x1554a4a06963863107),(1,p 0x54a4a45884205),(9,p 0x14a503)] [])
theorem t1034_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,4,2,0,0] [] [] t1034 = true := by
  decide +kernel
def t1033 : CertTree := (.dual 9999 [(714,p 0x55529282a51cc28e52268c310d),(715,p 0x154c94a03863105),(1428,p 0xa929485),(1429,p 0x14a503)] [])
theorem t1033_ok : checkTreeNode 11 72 5 [0,1,0,0,4,3,0,2,0,0] [] [] t1033 = true := by
  decide +kernel
def t1032 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1032_ok : checkTreeNode 11 72 5 [0,1,0,4,0,3,0,2,0,0] [] [] t1032 = true := by
  decide +kernel
def t1031 : CertTree := (.dual 16 [(1,p 0x55529282649cc3cd18830c4109),(1,p 0x55529282241cc3c91083084107),(1,p 0x55529281e39cc3491083084107),(1,p 0xa94948f1ce60c5287),(3,p 0x14a503),(2,p 0x5294)] [])
theorem t1031_ok : checkTreeNode 11 72 5 [0,1,4,0,0,3,0,2,0,0] [] [] t1031 = true := by
  decide +kernel
def t1030 : CertTree := (.advance 0 2 t4214)
theorem t1030_ok : checkTreeNode 11 72 5 [4,1,0,0,0,3,0,2,0,0] [] [] t1030 = true := by
  dsimp only [t1030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4214_ok]
  decide +kernel
def t1029 : CertTree := (.dual 30 [(1,p 0xaaa525054a39889e68a310b),(2,p 0xaaa525054839879a5883109),(2,p 0xaaa52503c73986963863107),(1,p 0xa94948739c5884205),(9,p 0x14a503)] [])
theorem t1029_ok : checkTreeNode 11 72 5 [0,1,0,0,0,3,0,2,0,0] [4] [] t1029 = true := by
  decide +kernel
def t195 : CertTree := (.dual 8 [(1,p 0xaaaaa279a58a41842082102),(1,p 0x2aaa289e6922106),(2,p 0x2a9a279a294a),(1,p 0x5294)] [])
theorem t195_ok : checkTreeNode 11 72 4 [2,3,1,0,0,0,0,0,0,0] [] [] t195 = true := by
  decide +kernel
def t194 : CertTree := (.dual 30 [(1,p 0x1555555544f1883162882),(2,p 0x155555513cd1483122082),(2,p 0x55554f3cd14840e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t194_ok : checkTreeNode 11 72 4 [2,0,1,0,0,0,0,0,0,0] [3] [] t194 = true := by
  decide +kernel
def t185 : CertTree := (.dual 30 [(1,p 0xaaaaaa89e68a310b),(2,p 0xaaaaa279a5883109),(2,p 0xaaa79e6963863107),(1,p 0xa4a479a5884205),(9,p 0x3)] [])
theorem t185_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,0,0,2] [3] [] t185 = true := by
  decide +kernel
def t183 : CertTree := (.dual 10001 [(455,p 0xa94a48a520aa669a4883109),(227,p 0xa94a48a5209a269a4883109),(454,p 0xa94a48a5209a269a4883107),(1591,p 0xa94a48a52089a6963863105),(228,p 0xa94a48a52079a6923863105),(227,p 0x2a529229481a5884205)] [])
theorem t183_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,3,2,0] [] [] t183 = true := by
  decide +kernel
def t178 : CertTree := (.dual 10000 [(294,p 0xa94a49554f3cb14830a4109),(1471,p 0xa94a49544f3cb1083084107),(588,p 0xa94a4953cf3491083084107),(294,p 0x1529492679a5884207),(882,p 0x1529491e68a5285)] [])
theorem t178_ok : checkTreeNode 11 72 4 [0,1,3,0,0,0,0,0,2,0] [] [] t178 = true := by
  decide +kernel
def t176 : CertTree := (.dual 30 [(1,p 0x1529492aaaa89e68a310b),(2,p 0x1529492aaa279a5883109),(2,p 0x1529492a79e6963863107),(1,p 0x54a52479a5884205),(9,p 0x14a503)] [])
theorem t176_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,0,2,0] [3] [] t176 = true := by
  decide +kernel
def t174 : CertTree := (.dual 10001 [(455,p 0xa94a48a520aa669a4883109),(227,p 0xa94a48a5209a269a4883109),(454,p 0xa94a48a5209a269a4883107),(1591,p 0xa94a48a52089a6963863105),(228,p 0xa94a48a52079a6923863105),(227,p 0x2a529229481a5884205)] [])
theorem t174_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,0,2,3,0] [] [] t174 = true := by
  decide +kernel
def t173 : CertTree := (.dual 10000 [(256,p 0xaaa525029272699e58a3109),(1026,p 0xaaa525029272279a5883109),(256,p 0xaaa52502927227963863107),(257,p 0x1525290a5285),(3590,p 0x14a503)] [])
theorem t173_ok : checkTreeNode 11 72 4 [0,1,0,0,0,0,3,2,0,0] [] [] t173 = true := by
  decide +kernel
def t172 : CertTree := (.branch false t1029 [(0,t1030),(2,t1031),(3,t1032),(4,t1033),(6,t1034),(8,t1035),(9,t1036)])
theorem t172_ok : checkTreeNode 11 72 4 [0,1,0,0,0,3,0,2,0,0] [] [] t172 = true := by
  dsimp only [t172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1029_ok,t1030_ok,t1031_ok,t1032_ok,t1033_ok,t1034_ok,t1035_ok,t1036_ok]
  decide +kernel
end Pure11L72
