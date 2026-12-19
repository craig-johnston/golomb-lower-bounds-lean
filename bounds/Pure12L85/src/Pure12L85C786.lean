import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208920 : CertTree := (.conflictDup 2 4 8 11)
theorem t208920_ok : checkTreeNode 12 85 16 [1,3,15,5,8,6,10,12,11,7,2] [] [] t208920 = true := by
  decide +kernel
def t208919 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208919_ok : checkTreeNode 12 85 16 [1,3,0,5,8,6,10,12,11,7,2] [15] [] t208919 = true := by
  decide +kernel
def t204039 : CertTree := (.branch false t208919 [(2,t208920)])
theorem t204039_ok : checkTreeNode 12 85 15 [1,3,0,5,8,6,10,12,11,7,2] [] [] t204039 = true := by
  dsimp only [t204039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208919_ok,t208920_ok]
  decide +kernel
def t192274 : CertTree := (.conflictDup 5 7 8 10)
theorem t192274_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,6,9,11,8,2] [] [] t192274 = true := by
  decide +kernel
def t192273 : CertTree := (.conflictDup 1 4 8 11)
theorem t192273_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,6,9,11,8,2] [] [] t192273 = true := by
  decide +kernel
def t192272 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192272_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,6,9,11,8,2] [13] [] t192272 = true := by
  decide +kernel
def t192271 : CertTree := (.conflictDup 3 6 8 11)
theorem t192271_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,6,9,13,8,2] [] [] t192271 = true := by
  decide +kernel
def t192270 : CertTree := (.conflictDup 0 3 5 7)
theorem t192270_ok : checkTreeNode 12 85 14 [1,3,13,5,7,11,6,9,0,8,2] [] [] t192270 = true := by
  decide +kernel
def t192269 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192269_ok : checkTreeNode 12 85 14 [1,3,0,5,7,11,6,9,0,8,2] [13] [] t192269 = true := by
  decide +kernel
def t192268 : CertTree := (.conflictDup 3 6 8 10)
theorem t192268_ok : checkTreeNode 12 85 14 [1,3,0,5,7,9,6,11,13,8,2] [] [] t192268 = true := by
  decide +kernel
def t192267 : CertTree := (.conflictDup 0 3 6 8)
theorem t192267_ok : checkTreeNode 12 85 14 [1,3,13,5,7,9,6,11,0,8,2] [] [] t192267 = true := by
  decide +kernel
def t192266 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192266_ok : checkTreeNode 12 85 14 [1,3,0,5,7,9,6,11,0,8,2] [13] [] t192266 = true := by
  decide +kernel
def t192265 : CertTree := (.conflictDup 5 7 8 11)
theorem t192265_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,6,10,8,9,2] [] [] t192265 = true := by
  decide +kernel
def t192264 : CertTree := (.conflictDup 0 3 8 10)
theorem t192264_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,6,10,8,9,2] [] [] t192264 = true := by
  decide +kernel
def t192263 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192263_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,6,10,8,9,2] [13] [] t192263 = true := by
  decide +kernel
def t192262 : CertTree := (.conflictDup 5 7 8 10)
theorem t192262_ok : checkTreeNode 12 85 14 [1,3,0,5,7,13,6,8,10,9,2] [] [] t192262 = true := by
  decide +kernel
def t192261 : CertTree := (.conflictDup 1 4 8 11)
theorem t192261_ok : checkTreeNode 12 85 14 [1,3,13,5,7,0,6,8,10,9,2] [] [] t192261 = true := by
  decide +kernel
def t192260 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192260_ok : checkTreeNode 12 85 14 [1,3,0,5,7,0,6,8,10,9,2] [13] [] t192260 = true := by
  decide +kernel
def t192259 : CertTree := (.conflictDup 5 8 8 11)
theorem t192259_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,6,8,13,9,2] [] [] t192259 = true := by
  decide +kernel
def t192258 : CertTree := (.conflictDup 1 3 5 7)
theorem t192258_ok : checkTreeNode 12 85 14 [1,3,13,5,7,10,6,8,0,9,2] [] [] t192258 = true := by
  decide +kernel
def t192257 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192257_ok : checkTreeNode 12 85 14 [1,3,0,5,7,10,6,8,0,9,2] [13] [] t192257 = true := by
  decide +kernel
def t192256 : CertTree := (.conflictDup 5 8 8 11)
theorem t192256_ok : checkTreeNode 12 85 14 [1,3,0,5,7,8,6,10,13,9,2] [] [] t192256 = true := by
  decide +kernel
def t192255 : CertTree := (.conflictDup 1 3 6 8)
theorem t192255_ok : checkTreeNode 12 85 14 [1,3,13,5,7,8,6,10,0,9,2] [] [] t192255 = true := by
  decide +kernel
def t192254 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192254_ok : checkTreeNode 12 85 14 [1,3,0,5,7,8,6,10,0,9,2] [13] [] t192254 = true := by
  decide +kernel
def t192253 : CertTree := (.advance 4 6 t204039)
theorem t192253_ok : checkTreeNode 12 85 14 [1,3,0,5,8,6,10,12,11,7,2] [] [] t192253 = true := by
  dsimp only [t192253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204039_ok]
  decide +kernel
def t168493 : CertTree := (.branch false t192272 [(2,t192273),(5,t192274)])
theorem t168493_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,6,9,11,8,2] [] [] t168493 = true := by
  dsimp only [t168493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192272_ok,t192273_ok,t192274_ok]
  decide +kernel
def t168492 : CertTree := (.branch false t192269 [(2,t192270),(8,t192271)])
theorem t168492_ok : checkTreeNode 12 85 13 [1,3,0,5,7,11,6,9,0,8,2] [] [] t168492 = true := by
  dsimp only [t168492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192269_ok,t192270_ok,t192271_ok]
  decide +kernel
def t168491 : CertTree := (.branch false t192266 [(2,t192267),(8,t192268)])
theorem t168491_ok : checkTreeNode 12 85 13 [1,3,0,5,7,9,6,11,0,8,2] [] [] t168491 = true := by
  dsimp only [t168491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192266_ok,t192267_ok,t192268_ok]
  decide +kernel
def t168490 : CertTree := (.branch false t192263 [(2,t192264),(5,t192265)])
theorem t168490_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,6,10,8,9,2] [] [] t168490 = true := by
  dsimp only [t168490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192263_ok,t192264_ok,t192265_ok]
  decide +kernel
def t168489 : CertTree := (.branch false t192260 [(2,t192261),(5,t192262)])
theorem t168489_ok : checkTreeNode 12 85 13 [1,3,0,5,7,0,6,8,10,9,2] [] [] t168489 = true := by
  dsimp only [t168489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192260_ok,t192261_ok,t192262_ok]
  decide +kernel
def t168488 : CertTree := (.branch false t192257 [(2,t192258),(8,t192259)])
theorem t168488_ok : checkTreeNode 12 85 13 [1,3,0,5,7,10,6,8,0,9,2] [] [] t168488 = true := by
  dsimp only [t168488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192257_ok,t192258_ok,t192259_ok]
  decide +kernel
def t168487 : CertTree := (.branch false t192254 [(2,t192255),(8,t192256)])
theorem t168487_ok : checkTreeNode 12 85 13 [1,3,0,5,7,8,6,10,0,9,2] [] [] t168487 = true := by
  dsimp only [t168487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192254_ok,t192255_ok,t192256_ok]
  decide +kernel
def t168486 : CertTree := (.conflictDup 3 5 8 11)
theorem t168486_ok : checkTreeNode 12 85 13 [1,3,0,5,12,6,10,11,8,7,2] [] [] t168486 = true := by
  decide +kernel
def t168485 : CertTree := (.conflictDup 2 4 8 11)
theorem t168485_ok : checkTreeNode 12 85 13 [1,3,12,5,0,6,10,11,8,7,2] [] [] t168485 = true := by
  decide +kernel
def t168484 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168484_ok : checkTreeNode 12 85 13 [1,3,0,5,0,6,10,11,8,7,2] [12] [] t168484 = true := by
  decide +kernel
def t168483 : CertTree := (.conflictDup 6 8 8 11)
theorem t168483_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,12,8,11,7,2] [] [] t168483 = true := by
  decide +kernel
def t168482 : CertTree := (.conflictDup 1 4 8 11)
theorem t168482_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,0,8,11,7,2] [] [] t168482 = true := by
  decide +kernel
def t168481 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168481_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,0,8,11,7,2] [12] [] t168481 = true := by
  decide +kernel
def t168480 : CertTree := (.conflictDup 3 6 8 11)
theorem t168480_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,11,8,12,7,2] [] [] t168480 = true := by
  decide +kernel
def t168479 : CertTree := (.conflictDup 2 4 5 7)
theorem t168479_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,11,8,0,7,2] [] [] t168479 = true := by
  decide +kernel
def t168478 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168478_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,11,8,0,7,2] [12] [] t168478 = true := by
  decide +kernel
def t168477 : CertTree := (.conflictDup 3 6 7 9)
theorem t168477_ok : checkTreeNode 12 85 13 [1,3,0,5,11,6,8,10,12,7,2] [] [] t168477 = true := by
  decide +kernel
def t168476 : CertTree := (.conflictDup 2 4 4 6)
theorem t168476_ok : checkTreeNode 12 85 13 [1,3,12,5,11,6,8,10,0,7,2] [] [] t168476 = true := by
  decide +kernel
def t168475 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168475_ok : checkTreeNode 12 85 13 [1,3,0,5,11,6,8,10,0,7,2] [12] [] t168475 = true := by
  decide +kernel
def t168474 : CertTree := (.conflictDup 6 8 8 11)
theorem t168474_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,12,11,7,2] [] [] t168474 = true := by
  decide +kernel
def t168473 : CertTree := (.conflictDup 1 4 8 11)
theorem t168473_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,8,0,11,7,2] [] [] t168473 = true := by
  decide +kernel
def t168472 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168472_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,0,11,7,2] [12] [] t168472 = true := by
  decide +kernel
def t168471 : CertTree := (.conflictDup 3 6 8 11)
theorem t168471_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,11,12,7,2] [] [] t168471 = true := by
  decide +kernel
def t168470 : CertTree := (.conflictDup 0 3 4 6)
theorem t168470_ok : checkTreeNode 12 85 13 [1,3,12,5,10,6,8,11,0,7,2] [] [] t168470 = true := by
  decide +kernel
def t168469 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168469_ok : checkTreeNode 12 85 13 [1,3,0,5,10,6,8,11,0,7,2] [12] [] t168469 = true := by
  decide +kernel
def t168468 : CertTree := (.conflictDup 5 7 8 10)
theorem t168468_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,12,10,11,7,2] [] [] t168468 = true := by
  decide +kernel
def t168467 : CertTree := (.conflictDup 1 4 8 11)
theorem t168467_ok : checkTreeNode 12 85 13 [1,3,12,5,8,6,0,10,11,7,2] [] [] t168467 = true := by
  decide +kernel
def t168466 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168466_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,0,10,11,7,2] [12] [] t168466 = true := by
  decide +kernel
def t168465 : CertTree := (.conflictDup 6 8 8 11)
theorem t168465_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,11,10,12,7,2] [] [] t168465 = true := by
  decide +kernel
def t168464 : CertTree := (.conflictDup 0 4 6 8)
theorem t168464_ok : checkTreeNode 12 85 13 [1,3,12,5,8,6,11,10,0,7,2] [] [] t168464 = true := by
  decide +kernel
def t168463 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168463_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,11,10,0,7,2] [12] [] t168463 = true := by
  decide +kernel
def t168462 : CertTree := (.advance 3 5 t192253)
theorem t168462_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,10,12,11,7,2] [] [] t168462 = true := by
  dsimp only [t168462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192253_ok]
  decide +kernel
def t168461 : CertTree := (.conflictDup 1 4 8 11)
theorem t168461_ok : checkTreeNode 12 85 13 [1,3,12,5,8,6,10,0,11,7,2] [] [] t168461 = true := by
  decide +kernel
def t168460 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168460_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,10,0,11,7,2] [12] [] t168460 = true := by
  decide +kernel
def t168459 : CertTree := (.conflictDup 6 8 8 11)
theorem t168459_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,10,11,12,7,2] [] [] t168459 = true := by
  decide +kernel
def t168458 : CertTree := (.conflictDup 0 4 6 8)
theorem t168458_ok : checkTreeNode 12 85 13 [1,3,12,5,8,6,10,11,0,7,2] [] [] t168458 = true := by
  decide +kernel
def t168457 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168457_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,10,11,0,7,2] [12] [] t168457 = true := by
  decide +kernel
def t168456 : CertTree := (.conflictDup 5 7 8 11)
theorem t168456_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,12,10,7,9,2] [] [] t168456 = true := by
  decide +kernel
def t168455 : CertTree := (.conflictDup 0 3 8 10)
theorem t168455_ok : checkTreeNode 12 85 13 [1,3,12,5,8,6,0,10,7,9,2] [] [] t168455 = true := by
  decide +kernel
def t168454 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168454_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,0,10,7,9,2] [12] [] t168454 = true := by
  decide +kernel
def t168453 : CertTree := (.conflictDup 4 6 7 9)
theorem t168453_ok : checkTreeNode 12 85 13 [1,3,0,5,12,6,9,7,11,8,2] [] [] t168453 = true := by
  decide +kernel
def t168452 : CertTree := (.conflictDup 0 4 8 11)
theorem t168452_ok : checkTreeNode 12 85 13 [1,3,12,5,0,6,9,7,11,8,2] [] [] t168452 = true := by
  decide +kernel
def t168451 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168451_ok : checkTreeNode 12 85 13 [1,3,0,5,0,6,9,7,11,8,2] [12] [] t168451 = true := by
  decide +kernel
def t168450 : CertTree := (.conflictDup 6 8 8 10)
theorem t168450_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,12,7,11,8,2] [] [] t168450 = true := by
  decide +kernel
def t168449 : CertTree := (.conflictDup 0 4 8 11)
theorem t168449_ok : checkTreeNode 12 85 13 [1,3,12,5,9,6,0,7,11,8,2] [] [] t168449 = true := by
  decide +kernel
def t168448 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t168448_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,0,7,11,8,2] [12] [] t168448 = true := by
  decide +kernel
def t168447 : CertTree := (.conflictDup 3 6 8 10)
theorem t168447_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,11,7,12,8,2] [] [] t168447 = true := by
  decide +kernel
def t168446 : CertTree := (.conflictDup 2 4 5 7)
theorem t168446_ok : checkTreeNode 12 85 13 [1,3,12,5,9,6,11,7,0,8,2] [] [] t168446 = true := by
  decide +kernel
def t168445 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168445_ok : checkTreeNode 12 85 13 [1,3,0,5,9,6,11,7,0,8,2] [12] [] t168445 = true := by
  decide +kernel
def t168444 : CertTree := (.conflictDup 5 8 8 11)
theorem t168444_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,10,7,12,9,2] [] [] t168444 = true := by
  decide +kernel
def t168443 : CertTree := (.conflictDup 2 4 6 8)
theorem t168443_ok : checkTreeNode 12 85 13 [1,3,12,5,8,6,10,7,0,9,2] [] [] t168443 = true := by
  decide +kernel
def t168442 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168442_ok : checkTreeNode 12 85 13 [1,3,0,5,8,6,10,7,0,9,2] [12] [] t168442 = true := by
  decide +kernel
def t132997 : CertTree := (.conflictDup 6 8 8 10)
theorem t132997_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,6,11,9,8,2] [] [] t132997 = true := by
  decide +kernel
def t132996 : CertTree := (.conflictDup 5 7 8 10)
theorem t132996_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,6,0,9,8,2] [] [] t132996 = true := by
  decide +kernel
def t132995 : CertTree := (.conflictDup 1 4 8 11)
theorem t132995_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,6,0,9,8,2] [] [] t132995 = true := by
  decide +kernel
def t132994 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t132994_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,6,0,9,8,2] [11] [] t132994 = true := by
  decide +kernel
def t132993 : CertTree := (.advance 3 5 t168493)
theorem t132993_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,6,9,11,8,2] [] [] t132993 = true := by
  dsimp only [t132993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168493_ok]
  decide +kernel
def t132992 : CertTree := (.advance 3 5 t168492)
theorem t132992_ok : checkTreeNode 12 85 12 [1,3,0,5,7,11,6,9,0,8,2] [] [] t132992 = true := by
  dsimp only [t132992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168492_ok]
  decide +kernel
def t132991 : CertTree := (.conflictDup 0 3 6 8)
theorem t132991_ok : checkTreeNode 12 85 12 [1,3,11,5,7,0,6,9,0,8,2] [] [] t132991 = true := by
  decide +kernel
def t132990 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132990_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,6,9,0,8,2] [11] [] t132990 = true := by
  decide +kernel
def t132989 : CertTree := (.conflictDup 3 6 8 11)
theorem t132989_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,6,0,11,8,2] [] [] t132989 = true := by
  decide +kernel
def t132988 : CertTree := (.advance 3 5 t168491)
theorem t132988_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,6,11,0,8,2] [] [] t132988 = true := by
  dsimp only [t132988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168491_ok]
  decide +kernel
def t132987 : CertTree := (.conflictDup 0 3 5 7)
theorem t132987_ok : checkTreeNode 12 85 12 [1,3,11,5,7,9,6,0,0,8,2] [] [] t132987 = true := by
  decide +kernel
def t132986 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132986_ok : checkTreeNode 12 85 12 [1,3,0,5,7,9,6,0,0,8,2] [11] [] t132986 = true := by
  decide +kernel
def t132985 : CertTree := (.advance 3 5 t168490)
theorem t132985_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,6,10,8,9,2] [] [] t132985 = true := by
  dsimp only [t132985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168490_ok]
  decide +kernel
def t132984 : CertTree := (.advance 3 5 t168489)
theorem t132984_ok : checkTreeNode 12 85 12 [1,3,0,5,7,0,6,8,10,9,2] [] [] t132984 = true := by
  dsimp only [t132984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168489_ok]
  decide +kernel
def t132983 : CertTree := (.advance 3 5 t168488)
theorem t132983_ok : checkTreeNode 12 85 12 [1,3,0,5,7,10,6,8,0,9,2] [] [] t132983 = true := by
  dsimp only [t132983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168488_ok]
  decide +kernel
def t132982 : CertTree := (.advance 3 5 t168487)
theorem t132982_ok : checkTreeNode 12 85 12 [1,3,0,5,7,8,6,10,0,9,2] [] [] t132982 = true := by
  dsimp only [t132982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168487_ok]
  decide +kernel
def t132981 : CertTree := (.conflictDup 5 7 8 11)
theorem t132981_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,11,10,8,7,2] [] [] t132981 = true := by
  decide +kernel
def t132980 : CertTree := (.conflictDup 4 6 8 11)
theorem t132980_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,0,10,8,7,2] [] [] t132980 = true := by
  decide +kernel
def t132979 : CertTree := (.conflictDup 0 3 8 10)
theorem t132979_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,0,10,8,7,2] [] [] t132979 = true := by
  decide +kernel
def t132978 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132978_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,0,10,8,7,2] [11] [] t132978 = true := by
  decide +kernel
def t132977 : CertTree := (.branch false t168484 [(2,t168485),(4,t168486)])
theorem t132977_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,10,11,8,7,2] [] [] t132977 = true := by
  dsimp only [t132977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168484_ok,t168485_ok,t168486_ok]
  decide +kernel
def t132976 : CertTree := (.conflictDup 4 6 8 11)
theorem t132976_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,10,0,8,7,2] [] [] t132976 = true := by
  decide +kernel
def t132975 : CertTree := (.conflictDup 0 3 8 10)
theorem t132975_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,10,0,8,7,2] [] [] t132975 = true := by
  decide +kernel
def t132974 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t132974_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,10,0,8,7,2] [11] [] t132974 = true := by
  decide +kernel
def t132973 : CertTree := (.conflictDup 6 8 8 11)
theorem t132973_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,11,8,10,7,2] [] [] t132973 = true := by
  decide +kernel
def t132972 : CertTree := (.conflictDup 4 6 8 10)
theorem t132972_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,0,8,10,7,2] [] [] t132972 = true := by
  decide +kernel
def t132971 : CertTree := (.conflictDup 1 4 8 11)
theorem t132971_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,0,8,10,7,2] [] [] t132971 = true := by
  decide +kernel
def t132970 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132970_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,0,8,10,7,2] [11] [] t132970 = true := by
  decide +kernel
def t132969 : CertTree := (.conflictDup 6 8 8 10)
theorem t132969_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,10,8,11,7,2] [] [] t132969 = true := by
  decide +kernel
def t132968 : CertTree := (.conflictDup 3 5 5 7)
theorem t132968_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,10,8,0,7,2] [] [] t132968 = true := by
  decide +kernel
def t132967 : CertTree := (.conflictDup 2 4 5 7)
theorem t132967_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,10,8,0,7,2] [] [] t132967 = true := by
  decide +kernel
def t132966 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132966_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,10,8,0,7,2] [11] [] t132966 = true := by
  decide +kernel
def t132965 : CertTree := (.branch false t168481 [(2,t168482),(6,t168483)])
theorem t132965_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,0,8,11,7,2] [] [] t132965 = true := by
  dsimp only [t132965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168481_ok,t168482_ok,t168483_ok]
  decide +kernel
def t132964 : CertTree := (.branch false t168478 [(2,t168479),(8,t168480)])
theorem t132964_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,11,8,0,7,2] [] [] t132964 = true := by
  dsimp only [t132964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168478_ok,t168479_ok,t168480_ok]
  decide +kernel
def t132963 : CertTree := (.conflictDup 2 4 4 6)
theorem t132963_ok : checkTreeNode 12 85 12 [1,3,11,5,10,6,0,8,0,7,2] [] [] t132963 = true := by
  decide +kernel
def t132962 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132962_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,0,8,0,7,2] [11] [] t132962 = true := by
  decide +kernel
def t132961 : CertTree := (.conflictDup 6 8 8 11)
theorem t132961_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,11,10,7,2] [] [] t132961 = true := by
  decide +kernel
def t132960 : CertTree := (.conflictDup 4 6 8 10)
theorem t132960_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,8,0,10,7,2] [] [] t132960 = true := by
  decide +kernel
def t132959 : CertTree := (.conflictDup 1 4 8 11)
theorem t132959_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,8,0,10,7,2] [] [] t132959 = true := by
  decide +kernel
def t132958 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t132958_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,0,10,7,2] [11] [] t132958 = true := by
  decide +kernel
def t132957 : CertTree := (.conflictDup 6 8 8 10)
theorem t132957_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,10,11,7,2] [] [] t132957 = true := by
  decide +kernel
def t132956 : CertTree := (.branch false t168475 [(2,t168476),(8,t168477)])
theorem t132956_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,8,10,0,7,2] [] [] t132956 = true := by
  dsimp only [t132956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168475_ok,t168476_ok,t168477_ok]
  decide +kernel
def t132955 : CertTree := (.conflictDup 1 3 5 7)
theorem t132955_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,8,10,0,7,2] [] [] t132955 = true := by
  decide +kernel
def t132954 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132954_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,8,10,0,7,2] [11] [] t132954 = true := by
  decide +kernel
def t132953 : CertTree := (.branch false t168472 [(2,t168473),(7,t168474)])
theorem t132953_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,8,0,11,7,2] [] [] t132953 = true := by
  dsimp only [t132953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168472_ok,t168473_ok,t168474_ok]
  decide +kernel
def t132952 : CertTree := (.branch false t168469 [(2,t168470),(8,t168471)])
theorem t132952_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,8,11,0,7,2] [] [] t132952 = true := by
  dsimp only [t132952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168469_ok,t168470_ok,t168471_ok]
  decide +kernel
def t132951 : CertTree := (.conflictDup 1 3 5 7)
theorem t132951_ok : checkTreeNode 12 85 12 [1,3,11,5,10,6,8,0,0,7,2] [] [] t132951 = true := by
  decide +kernel
def t132950 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132950_ok : checkTreeNode 12 85 12 [1,3,0,5,10,6,8,0,0,7,2] [11] [] t132950 = true := by
  decide +kernel
def t132949 : CertTree := (.branch false t168466 [(2,t168467),(6,t168468)])
theorem t132949_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,0,10,11,7,2] [] [] t132949 = true := by
  dsimp only [t132949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168466_ok,t168467_ok,t168468_ok]
  decide +kernel
def t132948 : CertTree := (.branch false t168463 [(2,t168464),(8,t168465)])
theorem t132948_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,11,10,0,7,2] [] [] t132948 = true := by
  dsimp only [t132948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168463_ok,t168464_ok,t168465_ok]
  decide +kernel
def t132947 : CertTree := (.conflictDup 1 3 4 6)
theorem t132947_ok : checkTreeNode 12 85 12 [1,3,11,5,8,6,0,10,0,7,2] [] [] t132947 = true := by
  decide +kernel
def t132946 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132946_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,0,10,0,7,2] [11] [] t132946 = true := by
  decide +kernel
def t132945 : CertTree := (.branch false t168460 [(2,t168461),(7,t168462)])
theorem t132945_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,0,11,7,2] [] [] t132945 = true := by
  dsimp only [t132945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168460_ok,t168461_ok,t168462_ok]
  decide +kernel
def t132944 : CertTree := (.branch false t168457 [(2,t168458),(8,t168459)])
theorem t132944_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,11,0,7,2] [] [] t132944 = true := by
  dsimp only [t132944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168457_ok,t168458_ok,t168459_ok]
  decide +kernel
def t132943 : CertTree := (.conflictDup 2 4 5 7)
theorem t132943_ok : checkTreeNode 12 85 12 [1,3,11,5,8,6,10,0,0,7,2] [] [] t132943 = true := by
  decide +kernel
def t132942 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132942_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,0,0,7,2] [11] [] t132942 = true := by
  decide +kernel
def t132941 : CertTree := (.conflictDup 5 7 8 11)
theorem t132941_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,11,9,7,8,2] [] [] t132941 = true := by
  decide +kernel
def t132940 : CertTree := (.conflictDup 4 6 8 11)
theorem t132940_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,0,9,7,8,2] [] [] t132940 = true := by
  decide +kernel
def t132939 : CertTree := (.conflictDup 0 3 8 10)
theorem t132939_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,0,9,7,8,2] [] [] t132939 = true := by
  decide +kernel
def t132938 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132938_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,0,9,7,8,2] [11] [] t132938 = true := by
  decide +kernel
def t132937 : CertTree := (.branch false t168454 [(2,t168455),(6,t168456)])
theorem t132937_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,0,10,7,9,2] [] [] t132937 = true := by
  dsimp only [t132937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168454_ok,t168455_ok,t168456_ok]
  decide +kernel
def t132936 : CertTree := (.conflictDup 5 7 8 10)
theorem t132936_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,11,7,9,8,2] [] [] t132936 = true := by
  decide +kernel
def t132935 : CertTree := (.conflictDup 4 6 8 10)
theorem t132935_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,0,7,9,8,2] [] [] t132935 = true := by
  decide +kernel
def t132934 : CertTree := (.conflictDup 1 4 8 11)
theorem t132934_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,0,7,9,8,2] [] [] t132934 = true := by
  decide +kernel
def t132933 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t132933_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,0,7,9,8,2] [11] [] t132933 = true := by
  decide +kernel
def t132932 : CertTree := (.branch false t168451 [(2,t168452),(4,t168453)])
theorem t132932_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,9,7,11,8,2] [] [] t132932 = true := by
  dsimp only [t132932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168451_ok,t168452_ok,t168453_ok]
  decide +kernel
def t132931 : CertTree := (.conflictDup 3 5 6 8)
theorem t132931_ok : checkTreeNode 12 85 12 [1,3,0,5,11,6,9,7,0,8,2] [] [] t132931 = true := by
  decide +kernel
def t132930 : CertTree := (.conflictDup 2 4 6 8)
theorem t132930_ok : checkTreeNode 12 85 12 [1,3,11,5,0,6,9,7,0,8,2] [] [] t132930 = true := by
  decide +kernel
def t132929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132929_ok : checkTreeNode 12 85 12 [1,3,0,5,0,6,9,7,0,8,2] [11] [] t132929 = true := by
  decide +kernel
def t132928 : CertTree := (.branch false t168448 [(2,t168449),(6,t168450)])
theorem t132928_ok : checkTreeNode 12 85 12 [1,3,0,5,9,6,0,7,11,8,2] [] [] t132928 = true := by
  dsimp only [t132928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168448_ok,t168449_ok,t168450_ok]
  decide +kernel
def t132927 : CertTree := (.branch false t168445 [(2,t168446),(8,t168447)])
theorem t132927_ok : checkTreeNode 12 85 12 [1,3,0,5,9,6,11,7,0,8,2] [] [] t132927 = true := by
  dsimp only [t132927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168445_ok,t168446_ok,t168447_ok]
  decide +kernel
def t132926 : CertTree := (.conflictDup 0 3 4 6)
theorem t132926_ok : checkTreeNode 12 85 12 [1,3,11,5,9,6,0,7,0,8,2] [] [] t132926 = true := by
  decide +kernel
def t132925 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132925_ok : checkTreeNode 12 85 12 [1,3,0,5,9,6,0,7,0,8,2] [11] [] t132925 = true := by
  decide +kernel
def t132924 : CertTree := (.branch false t168442 [(2,t168443),(8,t168444)])
theorem t132924_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,10,7,0,9,2] [] [] t132924 = true := by
  dsimp only [t132924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168442_ok,t168443_ok,t168444_ok]
  decide +kernel
def t132923 : CertTree := (.conflictDup 4 7 8 11)
theorem t132923_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,9,7,11,10,2] [] [] t132923 = true := by
  decide +kernel
def t132922 : CertTree := (.conflictDup 2 4 6 8)
theorem t132922_ok : checkTreeNode 12 85 12 [1,3,11,5,8,6,9,7,0,10,2] [] [] t132922 = true := by
  decide +kernel
def t132921 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t132921_ok : checkTreeNode 12 85 12 [1,3,0,5,8,6,9,7,0,10,2] [11] [] t132921 = true := by
  decide +kernel
def t94543 : CertTree := (.branch false t132994 [(2,t132995),(5,t132996),(7,t132997)])
theorem t94543_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,0,9,8,2] [] [] t94543 = true := by
  dsimp only [t94543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132994_ok,t132995_ok,t132996_ok,t132997_ok]
  decide +kernel
def t94542 : CertTree := (.branch false t132990 [(2,t132991),(5,t132992),(8,t132993)])
theorem t94542_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,9,0,8,2] [] [] t94542 = true := by
  dsimp only [t94542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132990_ok,t132991_ok,t132992_ok,t132993_ok]
  decide +kernel
def t94541 : CertTree := (.branch false t132986 [(2,t132987),(7,t132988),(8,t132989)])
theorem t94541_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,6,0,0,8,2] [] [] t94541 = true := by
  dsimp only [t94541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132986_ok,t132987_ok,t132988_ok,t132989_ok]
  decide +kernel
def t94540 : CertTree := (.advance 9 11 t132985)
theorem t94540_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,10,8,9,2] [] [] t94540 = true := by
  dsimp only [t94540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132985_ok]
  decide +kernel
def t94539 : CertTree := (.conflictDup 4 6 8 10)
theorem t94539_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,6,0,8,9,2] [] [] t94539 = true := by
  decide +kernel
def t94538 : CertTree := (.conflictDup 0 4 8 11)
theorem t94538_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,6,0,8,9,2] [] [] t94538 = true := by
  decide +kernel
def t94537 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t94537_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,0,8,9,2] [10] [] t94537 = true := by
  decide +kernel
def t94536 : CertTree := (.conflictDup 3 5 9 11)
theorem t94536_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,9,8,10,2] [] [] t94536 = true := by
  decide +kernel
def t94535 : CertTree := (.conflictDup 4 6 7 9)
theorem t94535_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,6,9,8,0,2] [] [] t94535 = true := by
  decide +kernel
def t94534 : CertTree := (.conflictDup 2 4 6 8)
theorem t94534_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,6,9,8,0,2] [] [] t94534 = true := by
  decide +kernel
def t94533 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94533_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,9,8,0,2] [10] [] t94533 = true := by
  decide +kernel
def t94532 : CertTree := (.conflictDup 3 5 9 11)
theorem t94532_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,6,0,8,10,2] [] [] t94532 = true := by
  decide +kernel
def t94531 : CertTree := (.conflictDup 4 6 6 8)
theorem t94531_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,6,10,8,0,2] [] [] t94531 = true := by
  decide +kernel
def t94530 : CertTree := (.conflictDup 2 4 5 7)
theorem t94530_ok : checkTreeNode 12 85 11 [1,3,10,5,7,9,6,0,8,0,2] [] [] t94530 = true := by
  decide +kernel
def t94529 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94529_ok : checkTreeNode 12 85 11 [1,3,0,5,7,9,6,0,8,0,2] [10] [] t94529 = true := by
  decide +kernel
def t94528 : CertTree := (.advance 9 11 t132984)
theorem t94528_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,8,10,9,2] [] [] t94528 = true := by
  dsimp only [t94528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132984_ok]
  decide +kernel
def t94527 : CertTree := (.advance 9 11 t132983)
theorem t94527_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,6,8,0,9,2] [] [] t94527 = true := by
  dsimp only [t94527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132983_ok]
  decide +kernel
def t94526 : CertTree := (.conflictDup 0 3 6 8)
theorem t94526_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,6,8,0,9,2] [] [] t94526 = true := by
  decide +kernel
def t94525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t94525_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,8,0,9,2] [10] [] t94525 = true := by
  decide +kernel
def t94524 : CertTree := (.conflictDup 3 5 9 11)
theorem t94524_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,8,9,10,2] [] [] t94524 = true := by
  decide +kernel
def t94523 : CertTree := (.conflictDup 4 6 7 9)
theorem t94523_ok : checkTreeNode 12 85 11 [1,3,0,5,7,10,6,8,9,0,2] [] [] t94523 = true := by
  decide +kernel
def t94522 : CertTree := (.conflictDup 0 3 6 8)
theorem t94522_ok : checkTreeNode 12 85 11 [1,3,10,5,7,0,6,8,9,0,2] [] [] t94522 = true := by
  decide +kernel
def t94521 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94521_ok : checkTreeNode 12 85 11 [1,3,0,5,7,0,6,8,9,0,2] [10] [] t94521 = true := by
  decide +kernel
def t94520 : CertTree := (.conflictDup 4 7 8 11)
theorem t94520_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,6,0,10,9,2] [] [] t94520 = true := by
  decide +kernel
def t94519 : CertTree := (.advance 9 11 t132982)
theorem t94519_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,6,10,0,9,2] [] [] t94519 = true := by
  dsimp only [t94519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132982_ok]
  decide +kernel
def t94518 : CertTree := (.conflictDup 0 3 5 7)
theorem t94518_ok : checkTreeNode 12 85 11 [1,3,10,5,7,8,6,0,0,9,2] [] [] t94518 = true := by
  decide +kernel
def t94517 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t94517_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,6,0,0,9,2] [10] [] t94517 = true := by
  decide +kernel
def t94516 : CertTree := (.conflictDup 3 5 9 11)
theorem t94516_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,6,0,9,10,2] [] [] t94516 = true := by
  decide +kernel
def t94515 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t94515_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,6,10,9,0,2] [] [] t94515 = true := by
  decide +kernel
def t94514 : CertTree := (.conflictDup 0 3 5 7)
theorem t94514_ok : checkTreeNode 12 85 11 [1,3,10,5,7,8,6,0,9,0,2] [] [] t94514 = true := by
  decide +kernel
def t94513 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94513_ok : checkTreeNode 12 85 11 [1,3,0,5,7,8,6,0,9,0,2] [10] [] t94513 = true := by
  decide +kernel
def t94512 : CertTree := (.branch false t132978 [(2,t132979),(4,t132980),(6,t132981)])
theorem t94512_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,10,8,7,2] [] [] t94512 = true := by
  dsimp only [t94512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132978_ok,t132979_ok,t132980_ok,t132981_ok]
  decide +kernel
def t94511 : CertTree := (.branch false t132974 [(2,t132975),(4,t132976),(7,t132977)])
theorem t94511_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,10,0,8,7,2] [] [] t94511 = true := by
  dsimp only [t94511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132974_ok,t132975_ok,t132976_ok,t132977_ok]
  decide +kernel
def t94510 : CertTree := (.conflictDup 3 5 8 10)
theorem t94510_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,0,0,8,7,2] [] [] t94510 = true := by
  decide +kernel
def t94509 : CertTree := (.conflictDup 2 4 8 10)
theorem t94509_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,0,0,8,7,2] [] [] t94509 = true := by
  decide +kernel
def t94508 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t94508_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,0,8,7,2] [10] [] t94508 = true := by
  decide +kernel
def t94507 : CertTree := (.branch false t132970 [(2,t132971),(4,t132972),(6,t132973)])
theorem t94507_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,8,10,7,2] [] [] t94507 = true := by
  dsimp only [t94507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132970_ok,t132971_ok,t132972_ok,t132973_ok]
  decide +kernel
def t94506 : CertTree := (.branch false t132966 [(2,t132967),(4,t132968),(8,t132969)])
theorem t94506_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,10,8,0,7,2] [] [] t94506 = true := by
  dsimp only [t94506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132966_ok,t132967_ok,t132968_ok,t132969_ok]
  decide +kernel
def t94505 : CertTree := (.branch false t132962 [(2,t132963),(6,t132964),(8,t132965)])
theorem t94505_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,0,8,0,7,2] [] [] t94505 = true := by
  dsimp only [t94505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132962_ok,t132963_ok,t132964_ok,t132965_ok]
  decide +kernel
def t94504 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t94504_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,0,8,0,7,2] [] [] t94504 = true := by
  decide +kernel
def t94503 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94503_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,8,0,7,2] [10] [] t94503 = true := by
  decide +kernel
def t94502 : CertTree := (.branch false t132958 [(2,t132959),(4,t132960),(7,t132961)])
theorem t94502_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,0,10,7,2] [] [] t94502 = true := by
  dsimp only [t94502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132958_ok,t132959_ok,t132960_ok,t132961_ok]
  decide +kernel
def t94501 : CertTree := (.branch false t132954 [(2,t132955),(4,t132956),(8,t132957)])
theorem t94501_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,10,0,7,2] [] [] t94501 = true := by
  dsimp only [t94501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132954_ok,t132955_ok,t132956_ok,t132957_ok]
  decide +kernel
def t94500 : CertTree := (.branch false t132950 [(2,t132951),(7,t132952),(8,t132953)])
theorem t94500_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,8,0,0,7,2] [] [] t94500 = true := by
  dsimp only [t94500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132950_ok,t132951_ok,t132952_ok,t132953_ok]
  decide +kernel
def t94499 : CertTree := (.conflictDup 0 3 5 7)
theorem t94499_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,8,0,0,7,2] [] [] t94499 = true := by
  decide +kernel
def t94498 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94498_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,0,0,7,2] [10] [] t94498 = true := by
  decide +kernel
def t94497 : CertTree := (.conflictDup 3 6 8 11)
theorem t94497_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,0,10,7,2] [] [] t94497 = true := by
  decide +kernel
def t94496 : CertTree := (.branch false t132946 [(2,t132947),(6,t132948),(8,t132949)])
theorem t94496_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,10,0,7,2] [] [] t94496 = true := by
  dsimp only [t94496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132946_ok,t132947_ok,t132948_ok,t132949_ok]
  decide +kernel
def t94495 : CertTree := (.branch false t132942 [(2,t132943),(7,t132944),(8,t132945)])
theorem t94495_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,10,0,0,7,2] [] [] t94495 = true := by
  dsimp only [t94495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132942_ok,t132943_ok,t132944_ok,t132945_ok]
  decide +kernel
def t94494 : CertTree := (.conflictDup 0 3 4 6)
theorem t94494_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,0,0,0,7,2] [] [] t94494 = true := by
  decide +kernel
def t94493 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t94493_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,0,0,7,2] [10] [] t94493 = true := by
  decide +kernel
def t94492 : CertTree := (.branch false t132938 [(2,t132939),(4,t132940),(6,t132941)])
theorem t94492_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,9,7,8,2] [] [] t94492 = true := by
  dsimp only [t94492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132938_ok,t132939_ok,t132940_ok,t132941_ok]
  decide +kernel
def t94491 : CertTree := (.conflictDup 6 8 8 11)
theorem t94491_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,10,8,7,9,2] [] [] t94491 = true := by
  decide +kernel
def t94490 : CertTree := (.conflictDup 4 6 8 10)
theorem t94490_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,0,8,7,9,2] [] [] t94490 = true := by
  decide +kernel
def t94489 : CertTree := (.conflictDup 1 4 8 11)
theorem t94489_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,0,8,7,9,2] [] [] t94489 = true := by
  decide +kernel
def t94488 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94488_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,8,7,9,2] [10] [] t94488 = true := by
  decide +kernel
def t94487 : CertTree := (.conflictDup 6 8 8 11)
theorem t94487_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,10,7,9,2] [] [] t94487 = true := by
  decide +kernel
def t94486 : CertTree := (.conflictDup 4 6 8 10)
theorem t94486_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,8,0,7,9,2] [] [] t94486 = true := by
  decide +kernel
def t94485 : CertTree := (.conflictDup 1 4 8 11)
theorem t94485_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,8,0,7,9,2] [] [] t94485 = true := by
  decide +kernel
def t94484 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t94484_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,0,7,9,2] [10] [] t94484 = true := by
  decide +kernel
def t94483 : CertTree := (.conflictDup 6 8 8 10)
theorem t94483_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,9,7,10,2] [] [] t94483 = true := by
  decide +kernel
def t94482 : CertTree := (.conflictDup 4 6 7 9)
theorem t94482_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,8,9,7,0,2] [] [] t94482 = true := by
  decide +kernel
def t94481 : CertTree := (.conflictDup 0 3 5 7)
theorem t94481_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,8,9,7,0,2] [] [] t94481 = true := by
  decide +kernel
def t94480 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94480_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,9,7,0,2] [10] [] t94480 = true := by
  decide +kernel
def t94479 : CertTree := (.advance 9 11 t132937)
theorem t94479_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,10,7,9,2] [] [] t94479 = true := by
  dsimp only [t94479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132937_ok]
  decide +kernel
def t94478 : CertTree := (.conflictDup 5 7 8 10)
theorem t94478_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,10,0,7,9,2] [] [] t94478 = true := by
  decide +kernel
def t94477 : CertTree := (.conflictDup 1 4 8 11)
theorem t94477_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,0,0,7,9,2] [] [] t94477 = true := by
  decide +kernel
def t94476 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t94476_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,0,7,9,2] [10] [] t94476 = true := by
  decide +kernel
def t94475 : CertTree := (.conflictDup 3 6 8 11)
theorem t94475_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,9,7,10,2] [] [] t94475 = true := by
  decide +kernel
def t94474 : CertTree := (.conflictDup 5 7 7 9)
theorem t94474_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,10,9,7,0,2] [] [] t94474 = true := by
  decide +kernel
def t94473 : CertTree := (.conflictDup 0 3 4 6)
theorem t94473_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,0,9,7,0,2] [] [] t94473 = true := by
  decide +kernel
def t94472 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94472_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,9,7,0,2] [10] [] t94472 = true := by
  decide +kernel
def t94471 : CertTree := (.conflictDup 3 6 8 11)
theorem t94471_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,9,0,7,10,2] [] [] t94471 = true := by
  decide +kernel
def t94470 : CertTree := (.conflictDup 3 6 6 8)
theorem t94470_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,9,10,7,0,2] [] [] t94470 = true := by
  decide +kernel
def t94469 : CertTree := (.conflictDup 2 4 5 7)
theorem t94469_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,9,0,7,0,2] [] [] t94469 = true := by
  decide +kernel
def t94468 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94468_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,9,0,7,0,2] [10] [] t94468 = true := by
  decide +kernel
def t94467 : CertTree := (.branch false t132933 [(2,t132934),(4,t132935),(6,t132936)])
theorem t94467_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,7,9,8,2] [] [] t94467 = true := by
  dsimp only [t94467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132933_ok,t132934_ok,t132935_ok,t132936_ok]
  decide +kernel
def t94466 : CertTree := (.branch false t132929 [(2,t132930),(4,t132931),(8,t132932)])
theorem t94466_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,9,7,0,8,2] [] [] t94466 = true := by
  dsimp only [t94466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132929_ok,t132930_ok,t132931_ok,t132932_ok]
  decide +kernel
def t94465 : CertTree := (.branch false t132925 [(2,t132926),(6,t132927),(8,t132928)])
theorem t94465_ok : checkTreeNode 12 85 11 [1,3,0,5,9,6,0,7,0,8,2] [] [] t94465 = true := by
  dsimp only [t94465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132925_ok,t132926_ok,t132927_ok,t132928_ok]
  decide +kernel
def t94464 : CertTree := (.conflictDup 6 8 8 10)
theorem t94464_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,10,7,8,9,2] [] [] t94464 = true := by
  decide +kernel
def t94463 : CertTree := (.conflictDup 3 5 7 9)
theorem t94463_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,0,7,8,9,2] [] [] t94463 = true := by
  decide +kernel
def t94462 : CertTree := (.conflictDup 0 4 8 11)
theorem t94462_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,0,7,8,9,2] [] [] t94462 = true := by
  decide +kernel
def t94461 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94461_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,0,7,8,9,2] [10] [] t94461 = true := by
  decide +kernel
def t94460 : CertTree := (.conflictDup 5 8 8 11)
theorem t94460_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,7,10,9,2] [] [] t94460 = true := by
  decide +kernel
def t94459 : CertTree := (.conflictDup 3 5 6 8)
theorem t94459_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,8,7,0,9,2] [] [] t94459 = true := by
  decide +kernel
def t94458 : CertTree := (.conflictDup 2 4 6 8)
theorem t94458_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,8,7,0,9,2] [] [] t94458 = true := by
  decide +kernel
def t94457 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t94457_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,7,0,9,2] [10] [] t94457 = true := by
  decide +kernel
def t94456 : CertTree := (.conflictDup 5 8 8 11)
theorem t94456_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,7,9,10,2] [] [] t94456 = true := by
  decide +kernel
def t94455 : CertTree := (.conflictDup 4 6 7 9)
theorem t94455_ok : checkTreeNode 12 85 11 [1,3,0,5,10,6,8,7,9,0,2] [] [] t94455 = true := by
  decide +kernel
def t94454 : CertTree := (.conflictDup 2 4 6 8)
theorem t94454_ok : checkTreeNode 12 85 11 [1,3,10,5,0,6,8,7,9,0,2] [] [] t94454 = true := by
  decide +kernel
def t94453 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t94453_ok : checkTreeNode 12 85 11 [1,3,0,5,0,6,8,7,9,0,2] [10] [] t94453 = true := by
  decide +kernel
def t94452 : CertTree := (.conflictDup 3 6 8 10)
theorem t94452_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,7,10,9,2] [] [] t94452 = true := by
  decide +kernel
def t94451 : CertTree := (.advance 9 11 t132924)
theorem t94451_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,10,7,0,9,2] [] [] t94451 = true := by
  dsimp only [t94451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132924_ok]
  decide +kernel
def t94450 : CertTree := (.conflictDup 0 3 4 6)
theorem t94450_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,0,7,0,9,2] [] [] t94450 = true := by
  decide +kernel
def t94449 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t94449_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,7,0,9,2] [10] [] t94449 = true := by
  decide +kernel
def t94448 : CertTree := (.conflictDup 3 6 8 10)
theorem t94448_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,7,9,10,2] [] [] t94448 = true := by
  decide +kernel
def t94447 : CertTree := (.conflictDup 5 7 7 9)
theorem t94447_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,10,7,9,0,2] [] [] t94447 = true := by
  decide +kernel
def t94446 : CertTree := (.conflictDup 0 3 4 6)
theorem t94446_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,0,7,9,0,2] [] [] t94446 = true := by
  decide +kernel
def t94445 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94445_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,0,7,9,0,2] [10] [] t94445 = true := by
  decide +kernel
def t94444 : CertTree := (.branch false t132921 [(2,t132922),(8,t132923)])
theorem t94444_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,9,7,0,10,2] [] [] t94444 = true := by
  dsimp only [t94444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132921_ok,t132922_ok,t132923_ok]
  decide +kernel
def t94443 : CertTree := (.dual 12 [(1,p 0x172d4916a40b51c5a8c34618830c2)] [])
theorem t94443_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,9,7,10,0,2] [] [] t94443 = true := by
  decide +kernel
def t94442 : CertTree := (.conflictDup 2 4 5 7)
theorem t94442_ok : checkTreeNode 12 85 11 [1,3,10,5,8,6,9,7,0,0,2] [] [] t94442 = true := by
  decide +kernel
def t94441 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t94441_ok : checkTreeNode 12 85 11 [1,3,0,5,8,6,9,7,0,0,2] [10] [] t94441 = true := by
  decide +kernel
def t57627 : CertTree := (.advance 9 11 t94543)
theorem t57627_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,0,9,8,2] [] [] t57627 = true := by
  dsimp only [t57627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94543_ok]
  decide +kernel
def t57626 : CertTree := (.advance 9 11 t94542)
theorem t57626_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,9,0,8,2] [] [] t57626 = true := by
  dsimp only [t57626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94542_ok]
  decide +kernel
def t57625 : CertTree := (.advance 9 11 t94541)
theorem t57625_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,6,0,0,8,2] [] [] t57625 = true := by
  dsimp only [t57625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94541_ok]
  decide +kernel
def t57624 : CertTree := (.conflictDup 1 3 3 5)
theorem t57624_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,6,0,0,8,2] [] [] t57624 = true := by
  decide +kernel
def t57623 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t57623_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,0,0,8,2] [9] [] t57623 = true := by
  decide +kernel
def t57622 : CertTree := (.branch false t94537 [(2,t94538),(5,t94539),(7,t94540)])
theorem t57622_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,0,8,9,2] [] [] t57622 = true := by
  dsimp only [t57622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94537_ok,t94538_ok,t94539_ok,t94540_ok]
  decide +kernel
def t57621 : CertTree := (.branch false t94533 [(2,t94534),(5,t94535),(9,t94536)])
theorem t57621_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,9,8,0,2] [] [] t57621 = true := by
  dsimp only [t57621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94533_ok,t94534_ok,t94535_ok,t94536_ok]
  decide +kernel
def t57620 : CertTree := (.branch false t94529 [(2,t94530),(7,t94531),(9,t94532)])
theorem t57620_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,6,0,8,0,2] [] [] t57620 = true := by
  dsimp only [t57620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94529_ok,t94530_ok,t94531_ok,t94532_ok]
  decide +kernel
def t57619 : CertTree := (.conflictDup 1 3 3 5)
theorem t57619_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,6,0,8,0,2] [] [] t57619 = true := by
  decide +kernel
def t57618 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57618_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,0,8,0,2] [9] [] t57618 = true := by
  decide +kernel
def t57617 : CertTree := (.branch false t94525 [(2,t94526),(5,t94527),(8,t94528)])
theorem t57617_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,8,0,9,2] [] [] t57617 = true := by
  dsimp only [t57617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94525_ok,t94526_ok,t94527_ok,t94528_ok]
  decide +kernel
def t57616 : CertTree := (.branch false t94521 [(2,t94522),(5,t94523),(9,t94524)])
theorem t57616_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,8,9,0,2] [] [] t57616 = true := by
  dsimp only [t57616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94521_ok,t94522_ok,t94523_ok,t94524_ok]
  decide +kernel
def t57615 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t57615_ok : checkTreeNode 12 85 10 [1,3,0,5,7,9,6,8,0,0,2] [] [] t57615 = true := by
  decide +kernel
def t57614 : CertTree := (.conflictDup 2 4 6 8)
theorem t57614_ok : checkTreeNode 12 85 10 [1,3,9,5,7,0,6,8,0,0,2] [] [] t57614 = true := by
  decide +kernel
def t57613 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t57613_ok : checkTreeNode 12 85 10 [1,3,0,5,7,0,6,8,0,0,2] [9] [] t57613 = true := by
  decide +kernel
def t57612 : CertTree := (.branch false t94517 [(2,t94518),(7,t94519),(8,t94520)])
theorem t57612_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,6,0,0,9,2] [] [] t57612 = true := by
  dsimp only [t57612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94517_ok,t94518_ok,t94519_ok,t94520_ok]
  decide +kernel
def t57611 : CertTree := (.branch false t94513 [(2,t94514),(7,t94515),(9,t94516)])
theorem t57611_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,6,0,9,0,2] [] [] t57611 = true := by
  dsimp only [t57611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94513_ok,t94514_ok,t94515_ok,t94516_ok]
  decide +kernel
def t57610 : CertTree := (.conflictDup 4 6 6 8)
theorem t57610_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,6,9,0,0,2] [] [] t57610 = true := by
  decide +kernel
def t57609 : CertTree := (.conflictDup 2 4 5 7)
theorem t57609_ok : checkTreeNode 12 85 10 [1,3,9,5,7,8,6,0,0,0,2] [] [] t57609 = true := by
  decide +kernel
def t57608 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57608_ok : checkTreeNode 12 85 10 [1,3,0,5,7,8,6,0,0,0,2] [9] [] t57608 = true := by
  decide +kernel
def t57607 : CertTree := (.branch false t94508 [(2,t94509),(4,t94510),(6,t94511),(7,t94512)])
theorem t57607_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,0,8,7,2] [] [] t57607 = true := by
  dsimp only [t57607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94508_ok,t94509_ok,t94510_ok,t94511_ok,t94512_ok]
  decide +kernel
def t57606 : CertTree := (.branch false t94503 [(2,t94504),(4,t94505),(6,t94506),(8,t94507)])
theorem t57606_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,8,0,7,2] [] [] t57606 = true := by
  dsimp only [t57606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94503_ok,t94504_ok,t94505_ok,t94506_ok,t94507_ok]
  decide +kernel
def t57605 : CertTree := (.branch false t94498 [(2,t94499),(4,t94500),(7,t94501),(8,t94502)])
theorem t57605_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,0,0,7,2] [] [] t57605 = true := by
  dsimp only [t57605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94498_ok,t94499_ok,t94500_ok,t94501_ok,t94502_ok]
  decide +kernel
def t57604 : CertTree := (.branch false t94493 [(2,t94494),(6,t94495),(7,t94496),(8,t94497)])
theorem t57604_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,0,0,7,2] [] [] t57604 = true := by
  dsimp only [t57604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94493_ok,t94494_ok,t94495_ok,t94496_ok,t94497_ok]
  decide +kernel
def t57603 : CertTree := (.advance 9 11 t94492)
theorem t57603_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,9,7,8,2] [] [] t57603 = true := by
  dsimp only [t57603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94492_ok]
  decide +kernel
def t57602 : CertTree := (.conflictDup 5 7 8 10)
theorem t57602_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,9,0,7,8,2] [] [] t57602 = true := by
  decide +kernel
def t57601 : CertTree := (.conflictDup 4 6 8 10)
theorem t57601_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,0,0,7,8,2] [] [] t57601 = true := by
  decide +kernel
def t57600 : CertTree := (.conflictDup 1 4 8 11)
theorem t57600_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,0,0,7,8,2] [] [] t57600 = true := by
  decide +kernel
def t57599 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t57599_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,0,7,8,2] [9] [] t57599 = true := by
  decide +kernel
def t57598 : CertTree := (.branch false t94488 [(2,t94489),(4,t94490),(6,t94491)])
theorem t57598_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,8,7,9,2] [] [] t57598 = true := by
  dsimp only [t57598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94488_ok,t94489_ok,t94490_ok,t94491_ok]
  decide +kernel
def t57597 : CertTree := (.conflictDup 5 7 7 9)
theorem t57597_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,9,8,7,0,2] [] [] t57597 = true := by
  decide +kernel
def t57596 : CertTree := (.conflictDup 4 6 7 9)
theorem t57596_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,0,8,7,0,2] [] [] t57596 = true := by
  decide +kernel
def t57595 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t57595_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,0,8,7,0,2] [] [] t57595 = true := by
  decide +kernel
def t57594 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t57594_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,8,7,0,2] [9] [] t57594 = true := by
  decide +kernel
def t57593 : CertTree := (.branch false t94484 [(2,t94485),(4,t94486),(7,t94487)])
theorem t57593_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,0,7,9,2] [] [] t57593 = true := by
  dsimp only [t57593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94484_ok,t94485_ok,t94486_ok,t94487_ok]
  decide +kernel
def t57592 : CertTree := (.branch false t94480 [(2,t94481),(4,t94482),(9,t94483)])
theorem t57592_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,9,7,0,2] [] [] t57592 = true := by
  dsimp only [t57592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94480_ok,t94481_ok,t94482_ok,t94483_ok]
  decide +kernel
def t57591 : CertTree := (.conflictDup 3 5 5 7)
theorem t57591_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,8,0,7,0,2] [] [] t57591 = true := by
  decide +kernel
def t57590 : CertTree := (.conflictDup 2 4 5 7)
theorem t57590_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,8,0,7,0,2] [] [] t57590 = true := by
  decide +kernel
def t57589 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t57589_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,0,7,0,2] [9] [] t57589 = true := by
  decide +kernel
def t57588 : CertTree := (.branch false t94476 [(2,t94477),(6,t94478),(7,t94479)])
theorem t57588_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,0,7,9,2] [] [] t57588 = true := by
  dsimp only [t57588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94476_ok,t94477_ok,t94478_ok,t94479_ok]
  decide +kernel
def t57587 : CertTree := (.branch false t94472 [(2,t94473),(6,t94474),(9,t94475)])
theorem t57587_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,9,7,0,2] [] [] t57587 = true := by
  dsimp only [t57587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94472_ok,t94473_ok,t94474_ok,t94475_ok]
  decide +kernel
def t57586 : CertTree := (.branch false t94468 [(2,t94469),(7,t94470),(9,t94471)])
theorem t57586_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,9,0,7,0,2] [] [] t57586 = true := by
  dsimp only [t57586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94468_ok,t94469_ok,t94470_ok,t94471_ok]
  decide +kernel
def t57585 : CertTree := (.conflictDup 2 4 4 6)
theorem t57585_ok : checkTreeNode 12 85 10 [1,3,9,5,8,6,0,0,7,0,2] [] [] t57585 = true := by
  decide +kernel
def t57584 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57584_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,0,7,0,2] [9] [] t57584 = true := by
  decide +kernel
def t57583 : CertTree := (.advance 9 11 t94467)
theorem t57583_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,7,9,8,2] [] [] t57583 = true := by
  dsimp only [t57583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94467_ok]
  decide +kernel
def t57582 : CertTree := (.advance 9 11 t94466)
theorem t57582_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,9,7,0,8,2] [] [] t57582 = true := by
  dsimp only [t57582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94466_ok]
  decide +kernel
def t57581 : CertTree := (.advance 9 11 t94465)
theorem t57581_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,0,7,0,8,2] [] [] t57581 = true := by
  dsimp only [t57581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94465_ok]
  decide +kernel
def t57580 : CertTree := (.dual 10002 [(435,p 0x5cb4a0890730d18a40c51852882942),(869,p 0xb92941120e61a2948),(870,p 0xa92941120e61a2948),(435,p 0xa9294111ce61a2948)] [])
theorem t57580_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,0,7,0,8,2] [] [] t57580 = true := by
  decide +kernel
def t57579 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57579_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,7,0,8,2] [9] [] t57579 = true := by
  decide +kernel
def t57578 : CertTree := (.branch false t94461 [(2,t94462),(4,t94463),(6,t94464)])
theorem t57578_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,7,8,9,2] [] [] t57578 = true := by
  dsimp only [t57578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94461_ok,t94462_ok,t94463_ok,t94464_ok]
  decide +kernel
def t57577 : CertTree := (.conflictDup 5 7 7 9)
theorem t57577_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,9,7,8,0,2] [] [] t57577 = true := by
  decide +kernel
def t57576 : CertTree := (.conflictDup 4 6 7 9)
theorem t57576_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,0,7,8,0,2] [] [] t57576 = true := by
  decide +kernel
def t57575 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t57575_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,0,7,8,0,2] [] [] t57575 = true := by
  decide +kernel
def t57574 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t57574_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,0,7,8,0,2] [9] [] t57574 = true := by
  decide +kernel
def t57573 : CertTree := (.branch false t94457 [(2,t94458),(4,t94459),(8,t94460)])
theorem t57573_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,7,0,9,2] [] [] t57573 = true := by
  dsimp only [t57573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94457_ok,t94458_ok,t94459_ok,t94460_ok]
  decide +kernel
def t57572 : CertTree := (.branch false t94453 [(2,t94454),(4,t94455),(9,t94456)])
theorem t57572_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,7,9,0,2] [] [] t57572 = true := by
  dsimp only [t57572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94453_ok,t94454_ok,t94455_ok,t94456_ok]
  decide +kernel
def t57571 : CertTree := (.conflictDup 4 6 6 8)
theorem t57571_ok : checkTreeNode 12 85 10 [1,3,0,5,9,6,8,7,0,0,2] [] [] t57571 = true := by
  decide +kernel
def t57570 : CertTree := (.conflictDup 2 4 5 7)
theorem t57570_ok : checkTreeNode 12 85 10 [1,3,9,5,0,6,8,7,0,0,2] [] [] t57570 = true := by
  decide +kernel
def t57569 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t57569_ok : checkTreeNode 12 85 10 [1,3,0,5,0,6,8,7,0,0,2] [9] [] t57569 = true := by
  decide +kernel
def t57568 : CertTree := (.branch false t94449 [(2,t94450),(6,t94451),(8,t94452)])
theorem t57568_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,7,0,9,2] [] [] t57568 = true := by
  dsimp only [t57568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94449_ok,t94450_ok,t94451_ok,t94452_ok]
  decide +kernel
def t57567 : CertTree := (.branch false t94445 [(2,t94446),(6,t94447),(9,t94448)])
theorem t57567_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,7,9,0,2] [] [] t57567 = true := by
  dsimp only [t57567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94445_ok,t94446_ok,t94447_ok,t94448_ok]
  decide +kernel
def t57566 : CertTree := (.branch false t94441 [(2,t94442),(8,t94443),(9,t94444)])
theorem t57566_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,9,7,0,0,2] [] [] t57566 = true := by
  dsimp only [t57566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94441_ok,t94442_ok,t94443_ok,t94444_ok]
  decide +kernel
def t57565 : CertTree := (.conflictDup 2 4 4 6)
theorem t57565_ok : checkTreeNode 12 85 10 [1,3,9,5,8,6,0,7,0,0,2] [] [] t57565 = true := by
  decide +kernel
def t57564 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57564_ok : checkTreeNode 12 85 10 [1,3,0,5,8,6,0,7,0,0,2] [9] [] t57564 = true := by
  decide +kernel
def t30712 : CertTree := (.branch false t57623 [(2,t57624),(5,t57625),(7,t57626),(8,t57627)])
theorem t30712_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,6,0,0,8,2] [] [] t30712 = true := by
  dsimp only [t30712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57623_ok,t57624_ok,t57625_ok,t57626_ok,t57627_ok]
  decide +kernel
def t30711 : CertTree := (.branch false t57618 [(2,t57619),(5,t57620),(7,t57621),(9,t57622)])
theorem t30711_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,6,0,8,0,2] [] [] t30711 = true := by
  dsimp only [t30711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57618_ok,t57619_ok,t57620_ok,t57621_ok,t57622_ok]
  decide +kernel
def t30710 : CertTree := (.branch false t57613 [(2,t57614),(5,t57615),(8,t57616),(9,t57617)])
theorem t30710_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,6,8,0,0,2] [] [] t30710 = true := by
  dsimp only [t30710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57613_ok,t57614_ok,t57615_ok,t57616_ok,t57617_ok]
  decide +kernel
def t30709 : CertTree := (.branch false t57608 [(2,t57609),(7,t57610),(8,t57611),(9,t57612)])
theorem t30709_ok : checkTreeNode 12 85 9 [1,3,0,5,7,8,6,0,0,0,2] [] [] t30709 = true := by
  dsimp only [t30709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57608_ok,t57609_ok,t57610_ok,t57611_ok,t57612_ok]
  decide +kernel
def t30708 : CertTree := (.conflictDup 0 3 3 5)
theorem t30708_ok : checkTreeNode 12 85 9 [1,3,8,5,7,0,6,0,0,0,2] [] [] t30708 = true := by
  decide +kernel
def t30707 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t30707_ok : checkTreeNode 12 85 9 [1,3,0,5,7,0,6,0,0,0,2] [8] [] t30707 = true := by
  decide +kernel
def t30706 : CertTree := (.advance 9 11 t57607)
theorem t30706_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,0,8,7,2] [] [] t30706 = true := by
  dsimp only [t30706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57607_ok]
  decide +kernel
def t30705 : CertTree := (.advance 9 11 t57606)
theorem t30705_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,8,0,7,2] [] [] t30705 = true := by
  dsimp only [t30705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57606_ok]
  decide +kernel
def t30704 : CertTree := (.advance 9 11 t57605)
theorem t30704_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,8,0,0,7,2] [] [] t30704 = true := by
  dsimp only [t30704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57605_ok]
  decide +kernel
def t30703 : CertTree := (.advance 9 11 t57604)
theorem t30703_ok : checkTreeNode 12 85 9 [1,3,0,5,8,6,0,0,0,7,2] [] [] t30703 = true := by
  dsimp only [t30703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57604_ok]
  decide +kernel
def t30702 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t30702_ok : checkTreeNode 12 85 9 [1,3,8,5,0,6,0,0,0,7,2] [] [] t30702 = true := by
  decide +kernel
def t30701 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t30701_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,0,0,7,2] [8] [] t30701 = true := by
  decide +kernel
def t30700 : CertTree := (.branch false t57599 [(2,t57600),(4,t57601),(6,t57602),(7,t57603)])
theorem t30700_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,0,7,8,2] [] [] t30700 = true := by
  dsimp only [t30700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57599_ok,t57600_ok,t57601_ok,t57602_ok,t57603_ok]
  decide +kernel
def t30699 : CertTree := (.branch false t57594 [(2,t57595),(4,t57596),(6,t57597),(9,t57598)])
theorem t30699_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,8,7,0,2] [] [] t30699 = true := by
  dsimp only [t30699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57594_ok,t57595_ok,t57596_ok,t57597_ok,t57598_ok]
  decide +kernel
def t30698 : CertTree := (.branch false t57589 [(2,t57590),(4,t57591),(7,t57592),(9,t57593)])
theorem t30698_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,8,0,7,0,2] [] [] t30698 = true := by
  dsimp only [t30698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57589_ok,t57590_ok,t57591_ok,t57592_ok,t57593_ok]
  decide +kernel
def t30697 : CertTree := (.branch false t57584 [(2,t57585),(6,t57586),(7,t57587),(9,t57588)])
theorem t30697_ok : checkTreeNode 12 85 9 [1,3,0,5,8,6,0,0,7,0,2] [] [] t30697 = true := by
  dsimp only [t30697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57584_ok,t57585_ok,t57586_ok,t57587_ok,t57588_ok]
  decide +kernel
def t30696 : CertTree := (.dual 9999 [(417,p 0x172d492e992730f18a40c51852882942),(416,p 0x5cb524ba641cc3c62902946),(1250,p 0x2e5a924d11ce61a2948)] [])
theorem t30696_ok : checkTreeNode 12 85 9 [1,3,8,5,0,6,0,0,7,0,2] [] [] t30696 = true := by
  decide +kernel
def t30695 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t30695_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,0,7,0,2] [8] [] t30695 = true := by
  decide +kernel
def t30694 : CertTree := (.branch false t57579 [(2,t57580),(4,t57581),(6,t57582),(8,t57583)])
theorem t30694_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,7,0,8,2] [] [] t30694 = true := by
  dsimp only [t30694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57579_ok,t57580_ok,t57581_ok,t57582_ok,t57583_ok]
  decide +kernel
def t30693 : CertTree := (.branch false t57574 [(2,t57575),(4,t57576),(6,t57577),(9,t57578)])
theorem t30693_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,7,8,0,2] [] [] t30693 = true := by
  dsimp only [t30693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57574_ok,t57575_ok,t57576_ok,t57577_ok,t57578_ok]
  decide +kernel
def t30692 : CertTree := (.branch false t57569 [(2,t57570),(4,t57571),(8,t57572),(9,t57573)])
theorem t30692_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,8,7,0,0,2] [] [] t30692 = true := by
  dsimp only [t30692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57569_ok,t57570_ok,t57571_ok,t57572_ok,t57573_ok]
  decide +kernel
def t30691 : CertTree := (.branch false t57564 [(2,t57565),(6,t57566),(8,t57567),(9,t57568)])
theorem t30691_ok : checkTreeNode 12 85 9 [1,3,0,5,8,6,0,7,0,0,2] [] [] t30691 = true := by
  dsimp only [t30691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57564_ok,t57565_ok,t57566_ok,t57567_ok,t57568_ok]
  decide +kernel
def t30690 : CertTree := (.dual 10 [(1,p 0x2eb92941120e61a3148),(1,p 0x2eb9294111ce61a2948),(1,p 0xb9294911ce61a2948)] [])
theorem t30690_ok : checkTreeNode 12 85 9 [1,3,8,5,0,6,0,7,0,0,2] [] [] t30690 = true := by
  decide +kernel
def t30689 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t30689_ok : checkTreeNode 12 85 9 [1,3,0,5,0,6,0,7,0,0,2] [8] [] t30689 = true := by
  decide +kernel
def t15451 : CertTree := (.branch false t30707 [(2,t30708),(5,t30709),(7,t30710),(8,t30711),(9,t30712)])
theorem t15451_ok : checkTreeNode 12 85 8 [1,3,0,5,7,0,6,0,0,0,2] [] [] t15451 = true := by
  dsimp only [t15451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30707_ok,t30708_ok,t30709_ok,t30710_ok,t30711_ok,t30712_ok]
  decide +kernel
def t15450 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t15450_ok : checkTreeNode 12 85 8 [1,3,7,5,0,0,6,0,0,0,2] [] [] t15450 = true := by
  decide +kernel
def t15449 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t15449_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,6,0,0,0,2] [7] [] t15449 = true := by
  decide +kernel
def t15448 : CertTree := (.branch false t30701 [(2,t30702),(4,t30703),(6,t30704),(7,t30705),(8,t30706)])
theorem t15448_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,0,0,7,2] [] [] t15448 = true := by
  dsimp only [t15448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30701_ok,t30702_ok,t30703_ok,t30704_ok,t30705_ok,t30706_ok]
  decide +kernel
def t15447 : CertTree := (.branch false t30695 [(2,t30696),(4,t30697),(6,t30698),(7,t30699),(9,t30700)])
theorem t15447_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,0,7,0,2] [] [] t15447 = true := by
  dsimp only [t15447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30695_ok,t30696_ok,t30697_ok,t30698_ok,t30699_ok,t30700_ok]
  decide +kernel
def t15446 : CertTree := (.branch false t30689 [(2,t30690),(4,t30691),(6,t30692),(8,t30693),(9,t30694)])
theorem t15446_ok : checkTreeNode 12 85 8 [1,3,0,5,0,6,0,7,0,0,2] [] [] t15446 = true := by
  dsimp only [t15446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30689_ok,t30690_ok,t30691_ok,t30692_ok,t30693_ok,t30694_ok]
  decide +kernel
end Pure12L85
