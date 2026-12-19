import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210044 : CertTree := (.conflictDup 0 3 7 9)
theorem t210044_ok : checkTreeNode 12 85 16 [3,1,15,7,10,12,9,14,5,6,2] [] [] t210044 = true := by
  decide +kernel
def t210043 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210043_ok : checkTreeNode 12 85 16 [3,1,0,7,10,12,9,14,5,6,2] [15] [] t210043 = true := by
  decide +kernel
def t207454 : CertTree := (.conflictDup 3 5 6 8)
theorem t207454_ok : checkTreeNode 12 85 15 [3,1,0,9,12,10,7,14,5,6,2] [] [] t207454 = true := by
  decide +kernel
def t207453 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t207453_ok : checkTreeNode 12 85 15 [3,1,14,9,12,10,7,0,5,6,2] [] [] t207453 = true := by
  decide +kernel
def t207452 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207452_ok : checkTreeNode 12 85 15 [3,1,0,9,12,10,7,0,5,6,2] [14] [] t207452 = true := by
  decide +kernel
def t207451 : CertTree := (.conflictDup 4 6 7 9)
theorem t207451_ok : checkTreeNode 12 85 15 [3,1,0,9,12,7,10,14,5,6,2] [] [] t207451 = true := by
  decide +kernel
def t207450 : CertTree := (.dual 2 [(1,p 0x4a10)] [])
theorem t207450_ok : checkTreeNode 12 85 15 [3,1,14,9,12,7,10,0,5,6,2] [] [] t207450 = true := by
  decide +kernel
def t207449 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207449_ok : checkTreeNode 12 85 15 [3,1,0,9,12,7,10,0,5,6,2] [14] [] t207449 = true := by
  decide +kernel
def t207448 : CertTree := (.conflictDup 4 6 7 9)
theorem t207448_ok : checkTreeNode 12 85 15 [3,1,0,10,7,12,9,14,5,6,2] [] [] t207448 = true := by
  decide +kernel
def t207447 : CertTree := (.conflictDup 0 4 4 7)
theorem t207447_ok : checkTreeNode 12 85 15 [3,1,14,10,7,12,9,0,5,6,2] [] [] t207447 = true := by
  decide +kernel
def t207446 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207446_ok : checkTreeNode 12 85 15 [3,1,0,10,7,12,9,0,5,6,2] [14] [] t207446 = true := by
  decide +kernel
def t207445 : CertTree := (.branch false t210043 [(2,t210044)])
theorem t207445_ok : checkTreeNode 12 85 15 [3,1,0,7,10,12,9,14,5,6,2] [] [] t207445 = true := by
  dsimp only [t207445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210043_ok,t210044_ok]
  decide +kernel
def t207444 : CertTree := (.conflictDup 2 4 5 7)
theorem t207444_ok : checkTreeNode 12 85 15 [3,1,14,7,10,12,9,0,5,6,2] [] [] t207444 = true := by
  decide +kernel
def t207443 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207443_ok : checkTreeNode 12 85 15 [3,1,0,7,10,12,9,0,5,6,2] [14] [] t207443 = true := by
  decide +kernel
def t207442 : CertTree := (.conflictDup 4 6 7 9)
theorem t207442_ok : checkTreeNode 12 85 15 [3,1,0,7,10,9,12,14,5,6,2] [] [] t207442 = true := by
  decide +kernel
def t207441 : CertTree := (.conflictDup 2 4 5 7)
theorem t207441_ok : checkTreeNode 12 85 15 [3,1,14,7,10,9,12,0,5,6,2] [] [] t207441 = true := by
  decide +kernel
def t207440 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207440_ok : checkTreeNode 12 85 15 [3,1,0,7,10,9,12,0,5,6,2] [14] [] t207440 = true := by
  decide +kernel
def t200284 : CertTree := (.branch false t207452 [(2,t207453),(7,t207454)])
theorem t200284_ok : checkTreeNode 12 85 14 [3,1,0,9,12,10,7,0,5,6,2] [] [] t200284 = true := by
  dsimp only [t200284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207452_ok,t207453_ok,t207454_ok]
  decide +kernel
def t200283 : CertTree := (.branch false t207449 [(2,t207450),(7,t207451)])
theorem t200283_ok : checkTreeNode 12 85 14 [3,1,0,9,12,7,10,0,5,6,2] [] [] t200283 = true := by
  dsimp only [t200283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207449_ok,t207450_ok,t207451_ok]
  decide +kernel
def t200282 : CertTree := (.branch false t207446 [(2,t207447),(7,t207448)])
theorem t200282_ok : checkTreeNode 12 85 14 [3,1,0,10,7,12,9,0,5,6,2] [] [] t200282 = true := by
  dsimp only [t200282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207446_ok,t207447_ok,t207448_ok]
  decide +kernel
def t200281 : CertTree := (.branch false t207443 [(2,t207444),(7,t207445)])
theorem t200281_ok : checkTreeNode 12 85 14 [3,1,0,7,10,12,9,0,5,6,2] [] [] t200281 = true := by
  dsimp only [t200281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207443_ok,t207444_ok,t207445_ok]
  decide +kernel
def t200280 : CertTree := (.branch false t207440 [(2,t207441),(7,t207442)])
theorem t200280_ok : checkTreeNode 12 85 14 [3,1,0,7,10,9,12,0,5,6,2] [] [] t200280 = true := by
  dsimp only [t200280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207440_ok,t207441_ok,t207442_ok]
  decide +kernel
def t183397 : CertTree := (.conflictDup 3 5 6 8)
theorem t183397_ok : checkTreeNode 12 85 13 [3,1,0,10,9,0,7,12,5,6,2] [] [] t183397 = true := by
  decide +kernel
def t183396 : CertTree := (.conflictDup 3 5 5 7)
theorem t183396_ok : checkTreeNode 12 85 13 [3,1,0,10,9,12,7,0,5,6,2] [] [] t183396 = true := by
  decide +kernel
def t183395 : CertTree := (.conflictDup 1 3 8 11)
theorem t183395_ok : checkTreeNode 12 85 13 [3,1,12,10,9,0,7,0,5,6,2] [] [] t183395 = true := by
  decide +kernel
def t183394 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t183394_ok : checkTreeNode 12 85 13 [3,1,0,10,9,0,7,0,5,6,2] [12] [] t183394 = true := by
  decide +kernel
def t183393 : CertTree := (.conflictDup 5 7 7 9)
theorem t183393_ok : checkTreeNode 12 85 13 [3,1,0,9,0,10,7,12,5,6,2] [] [] t183393 = true := by
  decide +kernel
def t183392 : CertTree := (.advance 8 11 t200284)
theorem t183392_ok : checkTreeNode 12 85 13 [3,1,0,9,12,10,7,0,5,6,2] [] [] t183392 = true := by
  dsimp only [t183392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200284_ok]
  decide +kernel
def t183391 : CertTree := (.conflictDup 1 3 8 11)
theorem t183391_ok : checkTreeNode 12 85 13 [3,1,12,9,0,10,7,0,5,6,2] [] [] t183391 = true := by
  decide +kernel
def t183390 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t183390_ok : checkTreeNode 12 85 13 [3,1,0,9,0,10,7,0,5,6,2] [12] [] t183390 = true := by
  decide +kernel
def t183389 : CertTree := (.conflictDup 3 5 6 8)
theorem t183389_ok : checkTreeNode 12 85 13 [3,1,0,9,10,0,7,12,5,6,2] [] [] t183389 = true := by
  decide +kernel
def t183388 : CertTree := (.conflictDup 3 5 5 7)
theorem t183388_ok : checkTreeNode 12 85 13 [3,1,0,9,10,12,7,0,5,6,2] [] [] t183388 = true := by
  decide +kernel
def t183387 : CertTree := (.conflictDup 1 3 8 11)
theorem t183387_ok : checkTreeNode 12 85 13 [3,1,12,9,10,0,7,0,5,6,2] [] [] t183387 = true := by
  decide +kernel
def t183386 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t183386_ok : checkTreeNode 12 85 13 [3,1,0,9,10,0,7,0,5,6,2] [12] [] t183386 = true := by
  decide +kernel
def t183385 : CertTree := (.conflictDup 5 7 7 9)
theorem t183385_ok : checkTreeNode 12 85 13 [3,1,0,9,0,7,10,12,5,6,2] [] [] t183385 = true := by
  decide +kernel
def t183384 : CertTree := (.advance 8 11 t200283)
theorem t183384_ok : checkTreeNode 12 85 13 [3,1,0,9,12,7,10,0,5,6,2] [] [] t183384 = true := by
  dsimp only [t183384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200283_ok]
  decide +kernel
def t183383 : CertTree := (.conflictDup 1 3 8 11)
theorem t183383_ok : checkTreeNode 12 85 13 [3,1,12,9,0,7,10,0,5,6,2] [] [] t183383 = true := by
  decide +kernel
def t183382 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t183382_ok : checkTreeNode 12 85 13 [3,1,0,9,0,7,10,0,5,6,2] [12] [] t183382 = true := by
  decide +kernel
def t183381 : CertTree := (.conflictDup 3 5 7 9)
theorem t183381_ok : checkTreeNode 12 85 13 [3,1,0,10,7,0,9,12,5,6,2] [] [] t183381 = true := by
  decide +kernel
def t183380 : CertTree := (.advance 8 11 t200282)
theorem t183380_ok : checkTreeNode 12 85 13 [3,1,0,10,7,12,9,0,5,6,2] [] [] t183380 = true := by
  dsimp only [t183380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200282_ok]
  decide +kernel
def t183379 : CertTree := (.conflictDup 1 3 8 11)
theorem t183379_ok : checkTreeNode 12 85 13 [3,1,12,10,7,0,9,0,5,6,2] [] [] t183379 = true := by
  decide +kernel
def t183378 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t183378_ok : checkTreeNode 12 85 13 [3,1,0,10,7,0,9,0,5,6,2] [12] [] t183378 = true := by
  decide +kernel
def t183377 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t183377_ok : checkTreeNode 12 85 13 [3,1,0,7,0,10,9,12,5,6,2] [] [] t183377 = true := by
  decide +kernel
def t183376 : CertTree := (.conflictDup 3 5 5 7)
theorem t183376_ok : checkTreeNode 12 85 13 [3,1,0,7,12,10,9,0,5,6,2] [] [] t183376 = true := by
  decide +kernel
def t183375 : CertTree := (.conflictDup 1 3 8 11)
theorem t183375_ok : checkTreeNode 12 85 13 [3,1,12,7,0,10,9,0,5,6,2] [] [] t183375 = true := by
  decide +kernel
def t183374 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t183374_ok : checkTreeNode 12 85 13 [3,1,0,7,0,10,9,0,5,6,2] [12] [] t183374 = true := by
  decide +kernel
def t183373 : CertTree := (.conflictDup 3 5 7 9)
theorem t183373_ok : checkTreeNode 12 85 13 [3,1,0,7,10,0,9,12,5,6,2] [] [] t183373 = true := by
  decide +kernel
def t183372 : CertTree := (.advance 8 11 t200281)
theorem t183372_ok : checkTreeNode 12 85 13 [3,1,0,7,10,12,9,0,5,6,2] [] [] t183372 = true := by
  dsimp only [t183372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200281_ok]
  decide +kernel
def t183371 : CertTree := (.conflictDup 1 3 8 11)
theorem t183371_ok : checkTreeNode 12 85 13 [3,1,12,7,10,0,9,0,5,6,2] [] [] t183371 = true := by
  decide +kernel
def t183370 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t183370_ok : checkTreeNode 12 85 13 [3,1,0,7,10,0,9,0,5,6,2] [12] [] t183370 = true := by
  decide +kernel
def t183369 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t183369_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,10,12,5,6,2] [] [] t183369 = true := by
  decide +kernel
def t183368 : CertTree := (.conflictDup 3 5 5 7)
theorem t183368_ok : checkTreeNode 12 85 13 [3,1,0,7,12,9,10,0,5,6,2] [] [] t183368 = true := by
  decide +kernel
def t183367 : CertTree := (.conflictDup 1 3 8 11)
theorem t183367_ok : checkTreeNode 12 85 13 [3,1,12,7,0,9,10,0,5,6,2] [] [] t183367 = true := by
  decide +kernel
def t183366 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t183366_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,10,0,5,6,2] [12] [] t183366 = true := by
  decide +kernel
def t183365 : CertTree := (.conflictDup 3 5 7 9)
theorem t183365_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,0,12,5,6,2] [] [] t183365 = true := by
  decide +kernel
def t183364 : CertTree := (.advance 8 11 t200280)
theorem t183364_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,12,0,5,6,2] [] [] t183364 = true := by
  dsimp only [t183364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200280_ok]
  decide +kernel
def t183363 : CertTree := (.conflictDup 1 3 8 11)
theorem t183363_ok : checkTreeNode 12 85 13 [3,1,12,7,10,9,0,0,5,6,2] [] [] t183363 = true := by
  decide +kernel
def t183362 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t183362_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,0,0,5,6,2] [12] [] t183362 = true := by
  decide +kernel
def t153451 : CertTree := (.branch false t183394 [(2,t183395),(5,t183396),(7,t183397)])
theorem t153451_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,7,0,5,6,2] [] [] t153451 = true := by
  dsimp only [t153451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183394_ok,t183395_ok,t183396_ok,t183397_ok]
  decide +kernel
def t153450 : CertTree := (.branch false t183390 [(2,t183391),(4,t183392),(7,t183393)])
theorem t153450_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,7,0,5,6,2] [] [] t153450 = true := by
  dsimp only [t153450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183390_ok,t183391_ok,t183392_ok,t183393_ok]
  decide +kernel
def t153449 : CertTree := (.branch false t183386 [(2,t183387),(5,t183388),(7,t183389)])
theorem t153449_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,7,0,5,6,2] [] [] t153449 = true := by
  dsimp only [t153449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183386_ok,t183387_ok,t183388_ok,t183389_ok]
  decide +kernel
def t153448 : CertTree := (.branch false t183382 [(2,t183383),(4,t183384),(7,t183385)])
theorem t153448_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,10,0,5,6,2] [] [] t153448 = true := by
  dsimp only [t153448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183382_ok,t183383_ok,t183384_ok,t183385_ok]
  decide +kernel
def t153447 : CertTree := (.branch false t183378 [(2,t183379),(5,t183380),(7,t183381)])
theorem t153447_ok : checkTreeNode 12 85 12 [3,1,0,10,7,0,9,0,5,6,2] [] [] t153447 = true := by
  dsimp only [t153447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183378_ok,t183379_ok,t183380_ok,t183381_ok]
  decide +kernel
def t153446 : CertTree := (.branch false t183374 [(2,t183375),(4,t183376),(7,t183377)])
theorem t153446_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,9,0,5,6,2] [] [] t153446 = true := by
  dsimp only [t153446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183374_ok,t183375_ok,t183376_ok,t183377_ok]
  decide +kernel
def t153445 : CertTree := (.branch false t183370 [(2,t183371),(5,t183372),(7,t183373)])
theorem t153445_ok : checkTreeNode 12 85 12 [3,1,0,7,10,0,9,0,5,6,2] [] [] t153445 = true := by
  dsimp only [t153445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183370_ok,t183371_ok,t183372_ok,t183373_ok]
  decide +kernel
def t153444 : CertTree := (.branch false t183366 [(2,t183367),(4,t183368),(7,t183369)])
theorem t153444_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,10,0,5,6,2] [] [] t153444 = true := by
  dsimp only [t153444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183366_ok,t183367_ok,t183368_ok,t183369_ok]
  decide +kernel
def t153443 : CertTree := (.branch false t183362 [(2,t183363),(6,t183364),(7,t183365)])
theorem t153443_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,0,0,5,6,2] [] [] t153443 = true := by
  dsimp only [t153443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183362_ok,t183363_ok,t183364_ok,t183365_ok]
  decide +kernel
def t113929 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t113929_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,7,10,5,6,2] [] [] t113929 = true := by
  decide +kernel
def t113928 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t113928_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,7,0,5,6,2] [] [] t113928 = true := by
  decide +kernel
def t113927 : CertTree := (.advance 8 10 t153451)
theorem t113927_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,7,0,5,6,2] [] [] t113927 = true := by
  dsimp only [t113927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153451_ok]
  decide +kernel
def t113926 : CertTree := (.conflictDup 1 3 8 10)
theorem t113926_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,7,0,5,6,2] [] [] t113926 = true := by
  decide +kernel
def t113925 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113925_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,7,0,5,6,2] [10] [] t113925 = true := by
  decide +kernel
def t113924 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t113924_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,7,10,5,6,2] [] [] t113924 = true := by
  decide +kernel
def t113923 : CertTree := (.advance 8 10 t153450)
theorem t113923_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,7,0,5,6,2] [] [] t113923 = true := by
  dsimp only [t113923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153450_ok]
  decide +kernel
def t113922 : CertTree := (.advance 8 10 t153449)
theorem t113922_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,7,0,5,6,2] [] [] t113922 = true := by
  dsimp only [t113922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153449_ok]
  decide +kernel
def t113921 : CertTree := (.conflictDup 1 3 8 10)
theorem t113921_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,7,0,5,6,2] [] [] t113921 = true := by
  decide +kernel
def t113920 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113920_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,7,0,5,6,2] [10] [] t113920 = true := by
  decide +kernel
def t113919 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t113919_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,0,10,5,6,2] [] [] t113919 = true := by
  decide +kernel
def t113918 : CertTree := (.advance 8 10 t153448)
theorem t113918_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,10,0,5,6,2] [] [] t113918 = true := by
  dsimp only [t113918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153448_ok]
  decide +kernel
def t113917 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t113917_ok : checkTreeNode 12 85 11 [3,1,0,9,10,7,0,0,5,6,2] [] [] t113917 = true := by
  decide +kernel
def t113916 : CertTree := (.conflictDup 1 3 8 10)
theorem t113916_ok : checkTreeNode 12 85 11 [3,1,10,9,0,7,0,0,5,6,2] [] [] t113916 = true := by
  decide +kernel
def t113915 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t113915_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,0,0,5,6,2] [10] [] t113915 = true := by
  decide +kernel
def t113914 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t113914_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,9,10,5,6,2] [] [] t113914 = true := by
  decide +kernel
def t113913 : CertTree := (.dual 10000 [(3333,p 0x12840b1c318818c2),(3334,p 0x84202108)] [])
theorem t113913_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,9,0,5,6,2] [] [] t113913 = true := by
  decide +kernel
def t113912 : CertTree := (.advance 8 10 t153447)
theorem t113912_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,9,0,5,6,2] [] [] t113912 = true := by
  dsimp only [t113912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153447_ok]
  decide +kernel
def t113911 : CertTree := (.conflictDup 1 3 8 10)
theorem t113911_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,9,0,5,6,2] [] [] t113911 = true := by
  decide +kernel
def t113910 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113910_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,9,0,5,6,2] [10] [] t113910 = true := by
  decide +kernel
def t113909 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t113909_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,9,10,5,6,2] [] [] t113909 = true := by
  decide +kernel
def t113908 : CertTree := (.advance 8 10 t153446)
theorem t113908_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,9,0,5,6,2] [] [] t113908 = true := by
  dsimp only [t113908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153446_ok]
  decide +kernel
def t113907 : CertTree := (.advance 8 10 t153445)
theorem t113907_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,9,0,5,6,2] [] [] t113907 = true := by
  dsimp only [t113907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153445_ok]
  decide +kernel
def t113906 : CertTree := (.conflictDup 1 3 8 10)
theorem t113906_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,9,0,5,6,2] [] [] t113906 = true := by
  decide +kernel
def t113905 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113905_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,9,0,5,6,2] [10] [] t113905 = true := by
  decide +kernel
def t113904 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t113904_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,0,10,5,6,2] [] [] t113904 = true := by
  decide +kernel
def t113903 : CertTree := (.advance 8 10 t153444)
theorem t113903_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,10,0,5,6,2] [] [] t113903 = true := by
  dsimp only [t113903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153444_ok]
  decide +kernel
def t113902 : CertTree := (.advance 8 10 t153443)
theorem t113902_ok : checkTreeNode 12 85 11 [3,1,0,7,10,9,0,0,5,6,2] [] [] t113902 = true := by
  dsimp only [t113902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153443_ok]
  decide +kernel
def t113901 : CertTree := (.conflictDup 1 3 8 10)
theorem t113901_ok : checkTreeNode 12 85 11 [3,1,10,7,0,9,0,0,5,6,2] [] [] t113901 = true := by
  decide +kernel
def t113900 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t113900_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,0,0,5,6,2] [10] [] t113900 = true := by
  decide +kernel
def t75043 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t75043_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,7,9,5,6,2] [] [] t75043 = true := by
  decide +kernel
def t75042 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t75042_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,7,0,5,6,2] [] [] t75042 = true := by
  decide +kernel
def t75041 : CertTree := (.branch false t113925 [(2,t113926),(3,t113927),(5,t113928),(7,t113929)])
theorem t75041_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,7,0,5,6,2] [] [] t75041 = true := by
  dsimp only [t75041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113925_ok,t113926_ok,t113927_ok,t113928_ok,t113929_ok]
  decide +kernel
def t75040 : CertTree := (.branch false t113920 [(2,t113921),(4,t113922),(5,t113923),(7,t113924)])
theorem t75040_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,7,0,5,6,2] [] [] t75040 = true := by
  dsimp only [t75040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113920_ok,t113921_ok,t113922_ok,t113923_ok,t113924_ok]
  decide +kernel
def t75039 : CertTree := (.conflictDup 0 3 8 11)
theorem t75039_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,7,0,5,6,2] [] [] t75039 = true := by
  decide +kernel
def t75038 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t75038_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,7,0,5,6,2] [9] [] t75038 = true := by
  decide +kernel
def t75037 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t75037_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,0,9,5,6,2] [] [] t75037 = true := by
  decide +kernel
def t75036 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t75036_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,9,0,5,6,2] [] [] t75036 = true := by
  decide +kernel
def t75035 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t75035_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,0,0,5,6,2] [] [] t75035 = true := by
  decide +kernel
def t75034 : CertTree := (.branch false t113915 [(2,t113916),(4,t113917),(6,t113918),(7,t113919)])
theorem t75034_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,0,0,5,6,2] [] [] t75034 = true := by
  dsimp only [t75034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113915_ok,t113916_ok,t113917_ok,t113918_ok,t113919_ok]
  decide +kernel
def t75033 : CertTree := (.conflictDup 0 3 8 11)
theorem t75033_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,0,0,5,6,2] [] [] t75033 = true := by
  decide +kernel
def t75032 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t75032_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,0,0,5,6,2] [9] [] t75032 = true := by
  decide +kernel
def t75031 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t75031_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,0,9,5,6,2] [] [] t75031 = true := by
  decide +kernel
def t75030 : CertTree := (.branch false t113910 [(2,t113911),(3,t113912),(5,t113913),(7,t113914)])
theorem t75030_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,9,0,5,6,2] [] [] t75030 = true := by
  dsimp only [t75030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113910_ok,t113911_ok,t113912_ok,t113913_ok,t113914_ok]
  decide +kernel
def t75029 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t75029_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,0,0,5,6,2] [] [] t75029 = true := by
  decide +kernel
def t75028 : CertTree := (.dual 2 [(1,p 0x44f18c60e18c4),(1,p 0x89e318c)] [])
theorem t75028_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,0,0,5,6,2] [] [] t75028 = true := by
  decide +kernel
def t75027 : CertTree := (.conflictDup 0 3 8 11)
theorem t75027_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,0,0,5,6,2] [] [] t75027 = true := by
  decide +kernel
def t75026 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t75026_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,0,0,5,6,2] [9] [] t75026 = true := by
  decide +kernel
def t75025 : CertTree := (.dual 3 [(1,p 0x2279a29481c318818c2)] [])
theorem t75025_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,0,9,5,6,2] [] [] t75025 = true := by
  decide +kernel
def t75024 : CertTree := (.branch false t113905 [(2,t113906),(4,t113907),(5,t113908),(7,t113909)])
theorem t75024_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,9,0,5,6,2] [] [] t75024 = true := by
  dsimp only [t75024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113905_ok,t113906_ok,t113907_ok,t113908_ok,t113909_ok]
  decide +kernel
def t75023 : CertTree := (.branch false t113900 [(2,t113901),(4,t113902),(6,t113903),(7,t113904)])
theorem t75023_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,0,0,5,6,2] [] [] t75023 = true := by
  dsimp only [t75023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113900_ok,t113901_ok,t113902_ok,t113903_ok,t113904_ok]
  decide +kernel
def t75022 : CertTree := (.dual 2 [(1,p 0x44f18c60e18c4),(1,p 0x89e318c)] [])
theorem t75022_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,0,0,5,6,2] [] [] t75022 = true := by
  decide +kernel
def t75021 : CertTree := (.conflictDup 0 3 8 11)
theorem t75021_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,0,0,5,6,2] [] [] t75021 = true := by
  decide +kernel
def t75020 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t75020_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,0,0,5,6,2] [9] [] t75020 = true := by
  decide +kernel
def t40376 : CertTree := (.branch false t75038 [(2,t75039),(3,t75040),(4,t75041),(5,t75042),(7,t75043)])
theorem t40376_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,7,0,5,6,2] [] [] t40376 = true := by
  dsimp only [t40376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75038_ok,t75039_ok,t75040_ok,t75041_ok,t75042_ok,t75043_ok]
  decide +kernel
def t40375 : CertTree := (.branch false t75032 [(2,t75033),(3,t75034),(4,t75035),(6,t75036),(7,t75037)])
theorem t40375_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,0,0,5,6,2] [] [] t40375 = true := by
  dsimp only [t40375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75032_ok,t75033_ok,t75034_ok,t75035_ok,t75036_ok,t75037_ok]
  decide +kernel
def t40374 : CertTree := (.branch false t75026 [(2,t75027),(3,t75028),(5,t75029),(6,t75030),(7,t75031)])
theorem t40374_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,0,0,5,6,2] [] [] t40374 = true := by
  dsimp only [t40374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75026_ok,t75027_ok,t75028_ok,t75029_ok,t75030_ok,t75031_ok]
  decide +kernel
def t40373 : CertTree := (.branch false t75020 [(2,t75021),(4,t75022),(5,t75023),(6,t75024),(7,t75025)])
theorem t40373_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,0,0,5,6,2] [] [] t40373 = true := by
  dsimp only [t40373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75020_ok,t75021_ok,t75022_ok,t75023_ok,t75024_ok,t75025_ok]
  decide +kernel
def t19860 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19860_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,7,5,6,2] [] [] t19860 = true := by
  decide +kernel
def t19859 : CertTree := (.advance 9 11 t40376)
theorem t19859_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,7,0,5,6,2] [] [] t19859 = true := by
  dsimp only [t19859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40376_ok]
  decide +kernel
def t19858 : CertTree := (.advance 9 11 t40375)
theorem t19858_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,0,0,5,6,2] [] [] t19858 = true := by
  dsimp only [t19858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40375_ok]
  decide +kernel
def t19857 : CertTree := (.advance 9 11 t40374)
theorem t19857_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,0,0,5,6,2] [] [] t19857 = true := by
  dsimp only [t19857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40374_ok]
  decide +kernel
def t19856 : CertTree := (.advance 9 11 t40373)
theorem t19856_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,0,0,5,6,2] [] [] t19856 = true := by
  dsimp only [t19856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40373_ok]
  decide +kernel
def t19855 : CertTree := (.conflictDup 1 3 9 11)
theorem t19855_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,0,0,5,6,2] [] [] t19855 = true := by
  decide +kernel
def t19854 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t19854_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,0,0,5,6,2] [7] [] t19854 = true := by
  decide +kernel
def t9107 : CertTree := (.dual 10000 [(179,p 0x5d75d74c8314418834618828c2),(892,p 0x5d75d344731439882c518828c2),(1608,p 0xba689e318c)] [])
theorem t9107_ok : checkTreeNode 12 85 7 [4,1,0,3,6,0,0,0,0,0,2] [] [] t9107 = true := by
  decide +kernel
def t9106 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t9106_ok : checkTreeNode 12 85 7 [4,1,6,3,0,0,0,0,0,0,2] [] [] t9106 = true := by
  decide +kernel
def t9105 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9105_ok : checkTreeNode 12 85 7 [4,1,0,3,0,0,0,0,0,0,2] [6] [] t9105 = true := by
  decide +kernel
def t9104 : CertTree := (.dual 1 [(1,p 0x2279a59218c6)] [])
theorem t9104_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,0,6,5,2] [] [] t9104 = true := by
  decide +kernel
def t9098 : CertTree := (.conflictDup 1 3 9 11)
theorem t9098_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,0,0,0,5,2] [] [] t9098 = true := by
  decide +kernel
def t9097 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t9097_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,0,0,5,2] [6] [] t9097 = true := by
  decide +kernel
def t9096 : CertTree := (.branch false t19854 [(2,t19855),(3,t19856),(4,t19857),(5,t19858),(6,t19859),(7,t19860)])
theorem t9096_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,0,0,5,6,2] [] [] t9096 = true := by
  dsimp only [t9096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19854_ok,t19855_ok,t19856_ok,t19857_ok,t19858_ok,t19859_ok,t19860_ok]
  decide +kernel
end Pure12L85
