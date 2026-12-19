import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185273 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t185273_ok : checkTreeNode 12 85 13 [3,4,0,1,0,10,9,12,5,6,2] [] [] t185273 = true := by
  decide +kernel
def t185272 : CertTree := (.conflictDup 3 5 8 11)
theorem t185272_ok : checkTreeNode 12 85 13 [3,4,0,1,12,10,9,0,5,6,2] [] [] t185272 = true := by
  decide +kernel
def t185271 : CertTree := (.conflictDup 2 4 8 11)
theorem t185271_ok : checkTreeNode 12 85 13 [3,4,12,1,0,10,9,0,5,6,2] [] [] t185271 = true := by
  decide +kernel
def t185270 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185270_ok : checkTreeNode 12 85 13 [3,4,0,1,0,10,9,0,5,6,2] [12] [] t185270 = true := by
  decide +kernel
def t185269 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t185269_ok : checkTreeNode 12 85 13 [3,4,0,1,0,9,10,12,5,6,2] [] [] t185269 = true := by
  decide +kernel
def t185268 : CertTree := (.conflictDup 3 5 8 11)
theorem t185268_ok : checkTreeNode 12 85 13 [3,4,0,1,12,9,10,0,5,6,2] [] [] t185268 = true := by
  decide +kernel
def t185267 : CertTree := (.conflictDup 2 4 8 11)
theorem t185267_ok : checkTreeNode 12 85 13 [3,4,12,1,0,9,10,0,5,6,2] [] [] t185267 = true := by
  decide +kernel
def t185266 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185266_ok : checkTreeNode 12 85 13 [3,4,0,1,0,9,10,0,5,6,2] [12] [] t185266 = true := by
  decide +kernel
def t185265 : CertTree := (.conflictDup 3 6 8 11)
theorem t185265_ok : checkTreeNode 12 85 13 [3,4,0,1,10,9,0,5,12,6,2] [] [] t185265 = true := by
  decide +kernel
def t185264 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185264_ok : checkTreeNode 12 85 13 [3,4,0,1,10,9,12,5,0,6,2] [] [] t185264 = true := by
  decide +kernel
def t185263 : CertTree := (.conflictDup 0 3 4 6)
theorem t185263_ok : checkTreeNode 12 85 13 [3,4,12,1,10,9,0,5,0,6,2] [] [] t185263 = true := by
  decide +kernel
def t185262 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185262_ok : checkTreeNode 12 85 13 [3,4,0,1,10,9,0,5,0,6,2] [12] [] t185262 = true := by
  decide +kernel
def t185261 : CertTree := (.conflictDup 4 6 8 11)
theorem t185261_ok : checkTreeNode 12 85 13 [3,4,0,1,9,11,0,5,12,6,2] [] [] t185261 = true := by
  decide +kernel
def t185260 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185260_ok : checkTreeNode 12 85 13 [3,4,0,1,9,11,12,5,0,6,2] [] [] t185260 = true := by
  decide +kernel
def t185259 : CertTree := (.conflictDup 0 4 4 6)
theorem t185259_ok : checkTreeNode 12 85 13 [3,4,12,1,9,11,0,5,0,6,2] [] [] t185259 = true := by
  decide +kernel
def t185258 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185258_ok : checkTreeNode 12 85 13 [3,4,0,1,9,11,0,5,0,6,2] [12] [] t185258 = true := by
  decide +kernel
def t156406 : CertTree := (.branch false t185270 [(2,t185271),(4,t185272),(7,t185273)])
theorem t156406_ok : checkTreeNode 12 85 12 [3,4,0,1,0,10,9,0,5,6,2] [] [] t156406 = true := by
  dsimp only [t156406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185270_ok,t185271_ok,t185272_ok,t185273_ok]
  decide +kernel
def t156405 : CertTree := (.branch false t185266 [(2,t185267),(4,t185268),(7,t185269)])
theorem t156405_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,10,0,5,6,2] [] [] t156405 = true := by
  dsimp only [t156405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185266_ok,t185267_ok,t185268_ok,t185269_ok]
  decide +kernel
def t156404 : CertTree := (.conflictDup 5 7 8 11)
theorem t156404_ok : checkTreeNode 12 85 12 [3,4,0,1,0,10,9,5,11,6,2] [] [] t156404 = true := by
  decide +kernel
def t156403 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t156403_ok : checkTreeNode 12 85 12 [3,4,0,1,11,10,9,5,0,6,2] [] [] t156403 = true := by
  decide +kernel
def t156402 : CertTree := (.conflictDup 0 4 5 7)
theorem t156402_ok : checkTreeNode 12 85 12 [3,4,11,1,0,10,9,5,0,6,2] [] [] t156402 = true := by
  decide +kernel
def t156401 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156401_ok : checkTreeNode 12 85 12 [3,4,0,1,0,10,9,5,0,6,2] [11] [] t156401 = true := by
  decide +kernel
def t156400 : CertTree := (.conflictDup 6 8 8 10)
theorem t156400_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,11,5,10,6,2] [] [] t156400 = true := by
  decide +kernel
def t156399 : CertTree := (.conflictDup 3 6 7 10)
theorem t156399_ok : checkTreeNode 12 85 12 [3,4,0,1,11,9,0,5,10,6,2] [] [] t156399 = true := by
  decide +kernel
def t156398 : CertTree := (.conflictDup 0 3 8 11)
theorem t156398_ok : checkTreeNode 12 85 12 [3,4,11,1,0,9,0,5,10,6,2] [] [] t156398 = true := by
  decide +kernel
def t156397 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156397_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,0,5,10,6,2] [11] [] t156397 = true := by
  decide +kernel
def t156396 : CertTree := (.conflictDup 5 7 8 11)
theorem t156396_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,10,5,11,6,2] [] [] t156396 = true := by
  decide +kernel
def t156395 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t156395_ok : checkTreeNode 12 85 12 [3,4,0,1,11,9,10,5,0,6,2] [] [] t156395 = true := by
  decide +kernel
def t156394 : CertTree := (.conflictDup 1 3 6 8)
theorem t156394_ok : checkTreeNode 12 85 12 [3,4,11,1,0,9,10,5,0,6,2] [] [] t156394 = true := by
  decide +kernel
def t156393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156393_ok : checkTreeNode 12 85 12 [3,4,0,1,0,9,10,5,0,6,2] [11] [] t156393 = true := by
  decide +kernel
def t156392 : CertTree := (.branch false t185262 [(2,t185263),(6,t185264),(8,t185265)])
theorem t156392_ok : checkTreeNode 12 85 12 [3,4,0,1,10,9,0,5,0,6,2] [] [] t156392 = true := by
  dsimp only [t156392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185262_ok,t185263_ok,t185264_ok,t185265_ok]
  decide +kernel
def t156391 : CertTree := (.dual 8 [(1,p 0x1344631431882c518820c2),(3,p 0x1e318c)] [])
theorem t156391_ok : checkTreeNode 12 85 12 [3,4,0,1,9,0,0,5,11,6,2] [] [] t156391 = true := by
  decide +kernel
def t156390 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t156390_ok : checkTreeNode 12 85 12 [3,4,0,1,9,0,11,5,0,6,2] [] [] t156390 = true := by
  decide +kernel
def t156389 : CertTree := (.branch false t185258 [(2,t185259),(6,t185260),(8,t185261)])
theorem t156389_ok : checkTreeNode 12 85 12 [3,4,0,1,9,11,0,5,0,6,2] [] [] t156389 = true := by
  dsimp only [t156389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185258_ok,t185259_ok,t185260_ok,t185261_ok]
  decide +kernel
def t156388 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t156388_ok : checkTreeNode 12 85 12 [3,4,11,1,9,0,0,5,0,6,2] [] [] t156388 = true := by
  decide +kernel
def t156387 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t156387_ok : checkTreeNode 12 85 12 [3,4,0,1,9,0,0,5,0,6,2] [11] [] t156387 = true := by
  decide +kernel
def t156386 : CertTree := (.conflictDup 5 7 8 10)
theorem t156386_ok : checkTreeNode 12 85 12 [3,4,0,1,0,6,11,5,9,8,2] [] [] t156386 = true := by
  decide +kernel
def t156385 : CertTree := (.conflictDup 4 6 8 10)
theorem t156385_ok : checkTreeNode 12 85 12 [3,4,0,1,11,6,0,5,9,8,2] [] [] t156385 = true := by
  decide +kernel
def t156384 : CertTree := (.conflictDup 0 4 8 11)
theorem t156384_ok : checkTreeNode 12 85 12 [3,4,11,1,0,6,0,5,9,8,2] [] [] t156384 = true := by
  decide +kernel
def t156383 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156383_ok : checkTreeNode 12 85 12 [3,4,0,1,0,6,0,5,9,8,2] [11] [] t156383 = true := by
  decide +kernel
def t156382 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156382_ok : checkTreeNode 12 85 12 [3,4,0,1,0,6,9,5,11,8,2] [] [] t156382 = true := by
  decide +kernel
def t156381 : CertTree := (.dual 9996 [(667,p 0x172d281693894984a4a34618830c2),(166,p 0x5cb4a04a4e34618830c2)] [])
theorem t156381_ok : checkTreeNode 12 85 12 [3,4,0,1,11,6,9,5,0,8,2] [] [] t156381 = true := by
  decide +kernel
def t156380 : CertTree := (.conflictDup 1 3 5 7)
theorem t156380_ok : checkTreeNode 12 85 12 [3,4,11,1,0,6,9,5,0,8,2] [] [] t156380 = true := by
  decide +kernel
def t156379 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156379_ok : checkTreeNode 12 85 12 [3,4,0,1,0,6,9,5,0,8,2] [11] [] t156379 = true := by
  decide +kernel
def t116450 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t116450_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,9,10,5,6,2] [] [] t116450 = true := by
  decide +kernel
def t116449 : CertTree := (.advance 8 10 t156406)
theorem t116449_ok : checkTreeNode 12 85 11 [3,4,0,1,0,10,9,0,5,6,2] [] [] t116449 = true := by
  dsimp only [t116449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156406_ok]
  decide +kernel
def t116448 : CertTree := (.conflictDup 3 5 8 10)
theorem t116448_ok : checkTreeNode 12 85 11 [3,4,0,1,10,0,9,0,5,6,2] [] [] t116448 = true := by
  decide +kernel
def t116447 : CertTree := (.conflictDup 2 4 8 10)
theorem t116447_ok : checkTreeNode 12 85 11 [3,4,10,1,0,0,9,0,5,6,2] [] [] t116447 = true := by
  decide +kernel
def t116446 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116446_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,9,0,5,6,2] [10] [] t116446 = true := by
  decide +kernel
def t116445 : CertTree := (.dual 20 [(2,p 0x1520e61e39482c418820c2),(1,p 0x111ce61a314824418820c2),(1,p 0x1ce7162948)] [])
theorem t116445_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,0,10,5,6,2] [] [] t116445 = true := by
  decide +kernel
def t116444 : CertTree := (.advance 8 10 t156405)
theorem t116444_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,10,0,5,6,2] [] [] t116444 = true := by
  dsimp only [t116444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156405_ok]
  decide +kernel
def t116443 : CertTree := (.conflictDup 3 5 8 10)
theorem t116443_ok : checkTreeNode 12 85 11 [3,4,0,1,10,9,0,0,5,6,2] [] [] t116443 = true := by
  decide +kernel
def t116442 : CertTree := (.conflictDup 2 4 8 10)
theorem t116442_ok : checkTreeNode 12 85 11 [3,4,10,1,0,9,0,0,5,6,2] [] [] t116442 = true := by
  decide +kernel
def t116441 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116441_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,0,0,5,6,2] [10] [] t116441 = true := by
  decide +kernel
def t116440 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t116440_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,9,5,10,6,2] [] [] t116440 = true := by
  decide +kernel
def t116439 : CertTree := (.branch false t156401 [(2,t156402),(4,t156403),(8,t156404)])
theorem t116439_ok : checkTreeNode 12 85 11 [3,4,0,1,0,10,9,5,0,6,2] [] [] t116439 = true := by
  dsimp only [t116439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156401_ok,t156402_ok,t156403_ok,t156404_ok]
  decide +kernel
def t116438 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116438_ok : checkTreeNode 12 85 11 [3,4,0,1,10,0,9,5,0,6,2] [] [] t116438 = true := by
  decide +kernel
def t116437 : CertTree := (.conflictDup 1 3 6 8)
theorem t116437_ok : checkTreeNode 12 85 11 [3,4,10,1,0,0,9,5,0,6,2] [] [] t116437 = true := by
  decide +kernel
def t116436 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116436_ok : checkTreeNode 12 85 11 [3,4,0,1,0,0,9,5,0,6,2] [10] [] t116436 = true := by
  decide +kernel
def t116435 : CertTree := (.branch false t156397 [(2,t156398),(4,t156399),(6,t156400)])
theorem t116435_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,0,5,10,6,2] [] [] t116435 = true := by
  dsimp only [t116435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156397_ok,t156398_ok,t156399_ok,t156400_ok]
  decide +kernel
def t116434 : CertTree := (.branch false t156393 [(2,t156394),(4,t156395),(8,t156396)])
theorem t116434_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,10,5,0,6,2] [] [] t116434 = true := by
  dsimp only [t116434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156393_ok,t156394_ok,t156395_ok,t156396_ok]
  decide +kernel
def t116433 : CertTree := (.advance 3 5 t156392)
theorem t116433_ok : checkTreeNode 12 85 11 [3,4,0,1,10,9,0,5,0,6,2] [] [] t116433 = true := by
  dsimp only [t116433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156392_ok]
  decide +kernel
def t116432 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116432_ok : checkTreeNode 12 85 11 [3,4,10,1,0,9,0,5,0,6,2] [] [] t116432 = true := by
  decide +kernel
def t116431 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116431_ok : checkTreeNode 12 85 11 [3,4,0,1,0,9,0,5,0,6,2] [10] [] t116431 = true := by
  decide +kernel
def t116430 : CertTree := (.branch false t156387 [(2,t156388),(5,t156389),(6,t156390),(8,t156391)])
theorem t116430_ok : checkTreeNode 12 85 11 [3,4,0,1,9,0,0,5,0,6,2] [] [] t116430 = true := by
  dsimp only [t116430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156387_ok,t156388_ok,t156389_ok,t156390_ok,t156391_ok]
  decide +kernel
def t116429 : CertTree := (.branch false t156383 [(2,t156384),(4,t156385),(6,t156386)])
theorem t116429_ok : checkTreeNode 12 85 11 [3,4,0,1,0,6,0,5,9,8,2] [] [] t116429 = true := by
  dsimp only [t116429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156383_ok,t156384_ok,t156385_ok,t156386_ok]
  decide +kernel
def t116428 : CertTree := (.branch false t156379 [(2,t156380),(4,t156381),(8,t156382)])
theorem t116428_ok : checkTreeNode 12 85 11 [3,4,0,1,0,6,9,5,0,8,2] [] [] t116428 = true := by
  dsimp only [t116428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156379_ok,t156380_ok,t156381_ok,t156382_ok]
  decide +kernel
def t77328 : CertTree := (.dual 10003 [(1429,p 0x2689e31482c418820c2),(1428,p 0x79a294a)] [])
theorem t77328_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,0,9,5,6,2] [] [] t77328 = true := by
  decide +kernel
def t77327 : CertTree := (.branch false t116446 [(2,t116447),(4,t116448),(5,t116449),(7,t116450)])
theorem t77327_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,9,0,5,6,2] [] [] t77327 = true := by
  dsimp only [t77327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116446_ok,t116447_ok,t116448_ok,t116449_ok,t116450_ok]
  decide +kernel
def t77326 : CertTree := (.branch false t116441 [(2,t116442),(4,t116443),(6,t116444),(7,t116445)])
theorem t77326_ok : checkTreeNode 12 85 10 [3,4,0,1,0,9,0,0,5,6,2] [] [] t77326 = true := by
  dsimp only [t77326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116441_ok,t116442_ok,t116443_ok,t116444_ok,t116445_ok]
  decide +kernel
def t77325 : CertTree := (.dual 10000 [(3333,p 0x44f18c61218c4),(6667,p 0x89e318c)] [])
theorem t77325_ok : checkTreeNode 12 85 10 [3,4,0,1,9,0,0,0,5,6,2] [] [] t77325 = true := by
  decide +kernel
def t77324 : CertTree := (.conflictDup 1 3 8 11)
theorem t77324_ok : checkTreeNode 12 85 10 [3,4,9,1,0,0,0,0,5,6,2] [] [] t77324 = true := by
  decide +kernel
def t77323 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t77323_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,0,0,5,6,2] [9] [] t77323 = true := by
  decide +kernel
def t77322 : CertTree := (.conflictDup 6 8 8 11)
theorem t77322_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,6,9,5,8,2] [] [] t77322 = true := by
  decide +kernel
def t77321 : CertTree := (.conflictDup 5 7 8 11)
theorem t77321_ok : checkTreeNode 12 85 10 [3,4,0,1,0,9,6,0,5,8,2] [] [] t77321 = true := by
  decide +kernel
def t77320 : CertTree := (.conflictDup 3 5 9 11)
theorem t77320_ok : checkTreeNode 12 85 10 [3,4,0,1,9,0,6,0,5,8,2] [] [] t77320 = true := by
  decide +kernel
def t77319 : CertTree := (.conflictDup 2 4 9 11)
theorem t77319_ok : checkTreeNode 12 85 10 [3,4,9,1,0,0,6,0,5,8,2] [] [] t77319 = true := by
  decide +kernel
def t77318 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77318_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,6,0,5,8,2] [9] [] t77318 = true := by
  decide +kernel
def t77317 : CertTree := (.conflictDup 5 7 8 10)
theorem t77317_ok : checkTreeNode 12 85 10 [3,4,0,1,0,8,6,0,5,9,2] [] [] t77317 = true := by
  decide +kernel
def t77316 : CertTree := (.conflictDup 5 7 7 9)
theorem t77316_ok : checkTreeNode 12 85 10 [3,4,0,1,0,8,6,9,5,0,2] [] [] t77316 = true := by
  decide +kernel
def t77315 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t77315_ok : checkTreeNode 12 85 10 [3,4,0,1,9,8,6,0,5,0,2] [] [] t77315 = true := by
  decide +kernel
def t77314 : CertTree := (.conflictDup 1 4 5 7)
theorem t77314_ok : checkTreeNode 12 85 10 [3,4,9,1,0,8,6,0,5,0,2] [] [] t77314 = true := by
  decide +kernel
def t77313 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77313_ok : checkTreeNode 12 85 10 [3,4,0,1,0,8,6,0,5,0,2] [9] [] t77313 = true := by
  decide +kernel
def t77312 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t77312_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,0,9,5,8,2] [] [] t77312 = true := by
  decide +kernel
def t77311 : CertTree := (.conflictDup 5 7 8 11)
theorem t77311_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,9,0,5,8,2] [] [] t77311 = true := by
  decide +kernel
def t77310 : CertTree := (.conflictDup 3 5 9 11)
theorem t77310_ok : checkTreeNode 12 85 10 [3,4,0,1,9,6,0,0,5,8,2] [] [] t77310 = true := by
  decide +kernel
def t77309 : CertTree := (.conflictDup 2 4 9 11)
theorem t77309_ok : checkTreeNode 12 85 10 [3,4,9,1,0,6,0,0,5,8,2] [] [] t77309 = true := by
  decide +kernel
def t77308 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77308_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,0,0,5,8,2] [9] [] t77308 = true := by
  decide +kernel
def t77307 : CertTree := (.conflictDup 5 7 8 10)
theorem t77307_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,8,0,5,9,2] [] [] t77307 = true := by
  decide +kernel
def t77306 : CertTree := (.conflictDup 5 7 7 9)
theorem t77306_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,8,9,5,0,2] [] [] t77306 = true := by
  decide +kernel
def t77305 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0716830941442083c718830c2),(527,p 0x172d49264a0e24418818c2)] [])
theorem t77305_ok : checkTreeNode 12 85 10 [3,4,0,1,9,6,8,0,5,0,2] [] [] t77305 = true := by
  decide +kernel
def t77304 : CertTree := (.conflictDup 1 4 5 7)
theorem t77304_ok : checkTreeNode 12 85 10 [3,4,9,1,0,6,8,0,5,0,2] [] [] t77304 = true := by
  decide +kernel
def t77303 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t77303_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,8,0,5,0,2] [9] [] t77303 = true := by
  decide +kernel
def t77302 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t77302_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,0,5,9,6,2] [] [] t77302 = true := by
  decide +kernel
def t77301 : CertTree := (.branch false t116436 [(2,t116437),(4,t116438),(5,t116439),(8,t116440)])
theorem t77301_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,9,5,0,6,2] [] [] t77301 = true := by
  dsimp only [t77301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116436_ok,t116437_ok,t116438_ok,t116439_ok,t116440_ok]
  decide +kernel
def t77300 : CertTree := (.branch false t116431 [(2,t116432),(4,t116433),(6,t116434),(8,t116435)])
theorem t77300_ok : checkTreeNode 12 85 10 [3,4,0,1,0,9,0,5,0,6,2] [] [] t77300 = true := by
  dsimp only [t77300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116431_ok,t116432_ok,t116433_ok,t116434_ok,t116435_ok]
  decide +kernel
def t77299 : CertTree := (.advance 3 5 t116430)
theorem t77299_ok : checkTreeNode 12 85 10 [3,4,0,1,9,0,0,5,0,6,2] [] [] t77299 = true := by
  dsimp only [t77299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116430_ok]
  decide +kernel
def t77298 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t77298_ok : checkTreeNode 12 85 10 [3,4,9,1,0,0,0,5,0,6,2] [] [] t77298 = true := by
  decide +kernel
def t77297 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t77297_ok : checkTreeNode 12 85 10 [3,4,0,1,0,0,0,5,0,6,2] [9] [] t77297 = true := by
  decide +kernel
def t77296 : CertTree := (.advance 9 11 t116429)
theorem t77296_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,0,5,9,8,2] [] [] t77296 = true := by
  dsimp only [t77296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116429_ok]
  decide +kernel
def t77295 : CertTree := (.advance 9 11 t116428)
theorem t77295_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,9,5,0,8,2] [] [] t77295 = true := by
  dsimp only [t77295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116428_ok]
  decide +kernel
def t77294 : CertTree := (.conflictDup 3 5 9 11)
theorem t77294_ok : checkTreeNode 12 85 10 [3,4,0,1,9,6,0,5,0,8,2] [] [] t77294 = true := by
  decide +kernel
def t77293 : CertTree := (.conflictDup 2 4 9 11)
theorem t77293_ok : checkTreeNode 12 85 10 [3,4,9,1,0,6,0,5,0,8,2] [] [] t77293 = true := by
  decide +kernel
def t77292 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77292_ok : checkTreeNode 12 85 10 [3,4,0,1,0,6,0,5,0,8,2] [9] [] t77292 = true := by
  decide +kernel
def t41850 : CertTree := (.branch false t77323 [(2,t77324),(4,t77325),(5,t77326),(6,t77327),(7,t77328)])
theorem t41850_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,0,0,5,6,2] [] [] t41850 = true := by
  dsimp only [t41850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77323_ok,t77324_ok,t77325_ok,t77326_ok,t77327_ok,t77328_ok]
  decide +kernel
def t41849 : CertTree := (.branch false t77318 [(2,t77319),(4,t77320),(5,t77321),(7,t77322)])
theorem t41849_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,6,0,5,8,2] [] [] t41849 = true := by
  dsimp only [t41849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77318_ok,t77319_ok,t77320_ok,t77321_ok,t77322_ok]
  decide +kernel
def t41848 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t41848_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,6,8,5,0,2] [] [] t41848 = true := by
  decide +kernel
def t41847 : CertTree := (.branch false t77313 [(2,t77314),(4,t77315),(7,t77316),(9,t77317)])
theorem t41847_ok : checkTreeNode 12 85 9 [3,4,0,1,0,8,6,0,5,0,2] [] [] t41847 = true := by
  dsimp only [t41847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77313_ok,t77314_ok,t77315_ok,t77316_ok,t77317_ok]
  decide +kernel
def t41846 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t41846_ok : checkTreeNode 12 85 9 [3,4,0,1,8,0,6,0,5,0,2] [] [] t41846 = true := by
  decide +kernel
def t41845 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t41845_ok : checkTreeNode 12 85 9 [3,4,8,1,0,0,6,0,5,0,2] [] [] t41845 = true := by
  decide +kernel
def t41844 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t41844_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,6,0,5,0,2] [8] [] t41844 = true := by
  decide +kernel
def t41843 : CertTree := (.branch false t77308 [(2,t77309),(4,t77310),(6,t77311),(7,t77312)])
theorem t41843_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,0,0,5,8,2] [] [] t41843 = true := by
  dsimp only [t41843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77308_ok,t77309_ok,t77310_ok,t77311_ok,t77312_ok]
  decide +kernel
def t41842 : CertTree := (.dual 40 [(1,p 0x172d4916a41324e61e39482c418820c2),(3,p 0x172d4916a41320e61e39482c418820c2),(2,p 0x172d4916a41320e61a314824418820c2),(1,p 0x2e5a921ce71a3148)] [])
theorem t41842_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,0,8,5,0,2] [] [] t41842 = true := by
  decide +kernel
def t41841 : CertTree := (.branch false t77303 [(2,t77304),(4,t77305),(7,t77306),(9,t77307)])
theorem t41841_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,8,0,5,0,2] [] [] t41841 = true := by
  dsimp only [t41841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77303_ok,t77304_ok,t77305_ok,t77306_ok,t77307_ok]
  decide +kernel
def t41840 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t41840_ok : checkTreeNode 12 85 9 [3,4,0,1,8,6,0,0,5,0,2] [] [] t41840 = true := by
  decide +kernel
def t41839 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41839_ok : checkTreeNode 12 85 9 [3,4,8,1,0,6,0,0,5,0,2] [] [] t41839 = true := by
  decide +kernel
def t41838 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41838_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,0,0,5,0,2] [8] [] t41838 = true := by
  decide +kernel
def t41837 : CertTree := (.branch false t77297 [(2,t77298),(4,t77299),(5,t77300),(6,t77301),(8,t77302)])
theorem t41837_ok : checkTreeNode 12 85 9 [3,4,0,1,0,0,0,5,0,6,2] [] [] t41837 = true := by
  dsimp only [t41837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77297_ok,t77298_ok,t77299_ok,t77300_ok,t77301_ok,t77302_ok]
  decide +kernel
def t41836 : CertTree := (.branch false t77292 [(2,t77293),(4,t77294),(6,t77295),(8,t77296)])
theorem t41836_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,0,5,0,8,2] [] [] t41836 = true := by
  dsimp only [t41836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77292_ok,t77293_ok,t77294_ok,t77295_ok,t77296_ok]
  decide +kernel
def t41835 : CertTree := (.dual 17 [(1,p 0x172d4916a41724e622414834618828c2),(1,p 0x172d4916a41320e61a314824418820c2)] [])
theorem t41835_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,0,5,8,0,2] [] [] t41835 = true := by
  decide +kernel
def t41834 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41834_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,8,5,0,0,2] [] [] t41834 = true := by
  decide +kernel
def t41833 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t41833_ok : checkTreeNode 12 85 9 [3,4,0,1,8,6,0,5,0,0,2] [] [] t41833 = true := by
  decide +kernel
def t41832 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t41832_ok : checkTreeNode 12 85 9 [3,4,8,1,0,6,0,5,0,0,2] [] [] t41832 = true := by
  decide +kernel
def t41831 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t41831_ok : checkTreeNode 12 85 9 [3,4,0,1,0,6,0,5,0,0,2] [8] [] t41831 = true := by
  decide +kernel
def t20721 : CertTree := (.advance 9 11 t41850)
theorem t20721_ok : checkTreeNode 12 85 8 [3,4,0,1,0,0,0,0,5,6,2] [] [] t20721 = true := by
  dsimp only [t20721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41850_ok]
  decide +kernel
def t20720 : CertTree := (.branch false t41844 [(2,t41845),(4,t41846),(5,t41847),(7,t41848),(9,t41849)])
theorem t20720_ok : checkTreeNode 12 85 8 [3,4,0,1,0,0,6,0,5,0,2] [] [] t20720 = true := by
  dsimp only [t20720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41844_ok,t41845_ok,t41846_ok,t41847_ok,t41848_ok,t41849_ok]
  decide +kernel
def t20719 : CertTree := (.branch false t41838 [(2,t41839),(4,t41840),(6,t41841),(7,t41842),(9,t41843)])
theorem t20719_ok : checkTreeNode 12 85 8 [3,4,0,1,0,6,0,0,5,0,2] [] [] t20719 = true := by
  dsimp only [t20719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41838_ok,t41839_ok,t41840_ok,t41841_ok,t41842_ok,t41843_ok]
  decide +kernel
def t20718 : CertTree := (.advance 9 11 t41837)
theorem t20718_ok : checkTreeNode 12 85 8 [3,4,0,1,0,0,0,5,0,6,2] [] [] t20718 = true := by
  dsimp only [t20718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41837_ok]
  decide +kernel
def t20717 : CertTree := (.branch false t41831 [(2,t41832),(4,t41833),(6,t41834),(8,t41835),(9,t41836)])
theorem t20717_ok : checkTreeNode 12 85 8 [3,4,0,1,0,6,0,5,0,0,2] [] [] t20717 = true := by
  dsimp only [t20717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41831_ok,t41832_ok,t41833_ok,t41834_ok,t41835_ok,t41836_ok]
  decide +kernel
def t9696 : CertTree := (.advance 0 2 t20721)
theorem t9696_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,0,0,5,6,2] [] [] t9696 = true := by
  dsimp only [t9696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20721_ok]
  decide +kernel
def t9695 : CertTree := (.dual 9998 [(83,p 0x2e5a922d482eba6494834618830c2),(84,p 0x2e5a922d482e9a2394834518828c2),(1166,p 0x2e5a922d482689e31482c418820c2),(750,p 0xb52879a294a)] [])
theorem t9695_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,0,6,5,0,2] [] [] t9695 = true := by
  decide +kernel
def t9694 : CertTree := (.advance 0 2 t20720)
theorem t9694_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,6,0,5,0,2] [] [] t9694 = true := by
  dsimp only [t9694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20720_ok]
  decide +kernel
def t9693 : CertTree := (.advance 0 2 t20719)
theorem t9693_ok : checkTreeNode 12 85 7 [3,4,0,1,0,6,0,0,5,0,2] [] [] t9693 = true := by
  dsimp only [t9693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20719_ok]
  decide +kernel
def t9692 : CertTree := (.conflictDup 0 2 3 5)
theorem t9692_ok : checkTreeNode 12 85 7 [3,4,0,1,6,0,0,0,5,0,2] [] [] t9692 = true := by
  decide +kernel
def t9691 : CertTree := (.conflictDup 0 2 2 4)
theorem t9691_ok : checkTreeNode 12 85 7 [3,4,6,1,0,0,0,0,5,0,2] [] [] t9691 = true := by
  decide +kernel
def t9690 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9690_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,0,0,5,0,2] [6] [] t9690 = true := by
  decide +kernel
def t9689 : CertTree := (.advance 0 2 t20718)
theorem t9689_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,0,5,0,6,2] [] [] t9689 = true := by
  dsimp only [t9689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20718_ok]
  decide +kernel
def t9688 : CertTree := (.dual 9998 [(83,p 0x2e5a922d482eba6494834618830c2),(84,p 0x2e5a922d482e9a2394834518828c2),(1166,p 0x2e5a922d482689e31482c418820c2),(750,p 0xb52879a294a)] [])
theorem t9688_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,0,5,6,0,2] [] [] t9688 = true := by
  decide +kernel
def t9687 : CertTree := (.dual 9999 [(833,p 0x2eb96940b49c9a241482c518828c2),(417,p 0x175c94a0896294824418820c2),(417,p 0xb528318c),(833,p 0x5294)] [])
theorem t9687_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,6,5,0,0,2] [] [] t9687 = true := by
  decide +kernel
def t9686 : CertTree := (.advance 0 2 t20717)
theorem t9686_ok : checkTreeNode 12 85 7 [3,4,0,1,0,6,0,5,0,0,2] [] [] t9686 = true := by
  dsimp only [t9686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20717_ok]
  decide +kernel
def t9685 : CertTree := (.conflictDup 0 2 3 5)
theorem t9685_ok : checkTreeNode 12 85 7 [3,4,0,1,6,0,0,5,0,0,2] [] [] t9685 = true := by
  decide +kernel
def t9684 : CertTree := (.conflictDup 0 2 2 4)
theorem t9684_ok : checkTreeNode 12 85 7 [3,4,6,1,0,0,0,5,0,0,2] [] [] t9684 = true := by
  decide +kernel
def t9683 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t9683_ok : checkTreeNode 12 85 7 [3,4,0,1,0,0,0,5,0,0,2] [6] [] t9683 = true := by
  decide +kernel
def t3905 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t3905_ok : checkTreeNode 12 85 6 [3,0,0,1,0,0,0,0,0,4,2] [5] [] t3905 = true := by
  decide +kernel
def t3872 : CertTree := (.conflictDup 0 2 9 11)
theorem t3872_ok : checkTreeNode 12 85 6 [3,4,0,1,0,0,0,0,0,5,2] [] [] t3872 = true := by
  decide +kernel
def t3871 : CertTree := (.branch false t9690 [(2,t9691),(4,t9692),(5,t9693),(6,t9694),(7,t9695),(9,t9696)])
theorem t3871_ok : checkTreeNode 12 85 6 [3,4,0,1,0,0,0,0,5,0,2] [] [] t3871 = true := by
  dsimp only [t3871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9690_ok,t9691_ok,t9692_ok,t9693_ok,t9694_ok,t9695_ok,t9696_ok]
  decide +kernel
def t3870 : CertTree := (.branch false t9683 [(2,t9684),(4,t9685),(5,t9686),(6,t9687),(8,t9688),(9,t9689)])
theorem t3870_ok : checkTreeNode 12 85 6 [3,4,0,1,0,0,0,5,0,0,2] [] [] t3870 = true := by
  dsimp only [t3870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9683_ok,t9684_ok,t9685_ok,t9686_ok,t9687_ok,t9688_ok,t9689_ok]
  decide +kernel
end Pure12L85
