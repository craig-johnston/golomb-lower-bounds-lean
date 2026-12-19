import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210287 : CertTree := (.conflictDup 3 7 7 10)
theorem t210287_ok : checkTreeNode 12 85 17 [1,7,0,3,10,12,2,16,6,5,4] [] [] t210287 = true := by
  decide +kernel
def t210286 : CertTree := (.conflictDup 0 3 4 7)
theorem t210286_ok : checkTreeNode 12 85 17 [1,7,16,3,10,12,2,0,6,5,4] [] [] t210286 = true := by
  decide +kernel
def t210285 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210285_ok : checkTreeNode 12 85 17 [1,7,0,3,10,12,2,0,6,5,4] [16] [] t210285 = true := by
  decide +kernel
def t208538 : CertTree := (.branch false t210285 [(2,t210286),(7,t210287)])
theorem t208538_ok : checkTreeNode 12 85 16 [1,7,0,3,10,12,2,0,6,5,4] [] [] t208538 = true := by
  dsimp only [t208538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210285_ok,t210286_ok,t210287_ok]
  decide +kernel
def t208537 : CertTree := (.conflictDup 6 8 8 11)
theorem t208537_ok : checkTreeNode 12 85 16 [1,6,0,3,11,10,2,15,8,5,4] [] [] t208537 = true := by
  decide +kernel
def t208536 : CertTree := (.conflictDup 1 3 4 6)
theorem t208536_ok : checkTreeNode 12 85 16 [1,6,15,3,11,10,2,0,8,5,4] [] [] t208536 = true := by
  decide +kernel
def t208535 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208535_ok : checkTreeNode 12 85 16 [1,6,0,3,11,10,2,0,8,5,4] [15] [] t208535 = true := by
  decide +kernel
def t202555 : CertTree := (.conflictDup 4 7 7 10)
theorem t202555_ok : checkTreeNode 12 85 15 [1,7,0,3,13,10,2,14,6,5,4] [] [] t202555 = true := by
  decide +kernel
def t202554 : CertTree := (.conflictDup 0 4 4 7)
theorem t202554_ok : checkTreeNode 12 85 15 [1,7,14,3,13,10,2,0,6,5,4] [] [] t202554 = true := by
  decide +kernel
def t202553 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202553_ok : checkTreeNode 12 85 15 [1,7,0,3,13,10,2,0,6,5,4] [14] [] t202553 = true := by
  decide +kernel
def t202552 : CertTree := (.conflictDup 1 3 7 9)
theorem t202552_ok : checkTreeNode 12 85 15 [1,7,13,3,0,10,2,14,6,5,4] [] [] t202552 = true := by
  decide +kernel
def t202551 : CertTree := (.conflictDup 0 4 4 6)
theorem t202551_ok : checkTreeNode 12 85 15 [1,7,13,3,14,10,2,0,6,5,4] [] [] t202551 = true := by
  decide +kernel
def t202550 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202550_ok : checkTreeNode 12 85 15 [1,7,13,3,0,10,2,0,6,5,4] [14] [] t202550 = true := by
  decide +kernel
def t202549 : CertTree := (.advance 8 11 t208538)
theorem t202549_ok : checkTreeNode 12 85 15 [1,7,0,3,10,12,2,0,6,5,4] [] [] t202549 = true := by
  dsimp only [t202549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208538_ok]
  decide +kernel
def t202548 : CertTree := (.branch false t208535 [(2,t208536),(7,t208537)])
theorem t202548_ok : checkTreeNode 12 85 15 [1,6,0,3,11,10,2,0,8,5,4] [] [] t202548 = true := by
  dsimp only [t202548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208535_ok,t208536_ok,t208537_ok]
  decide +kernel
def t189004 : CertTree := (.conflictDup 6 8 8 11)
theorem t189004_ok : checkTreeNode 12 85 14 [1,7,0,3,0,10,2,13,6,5,4] [] [] t189004 = true := by
  decide +kernel
def t189003 : CertTree := (.branch false t202553 [(2,t202554),(7,t202555)])
theorem t189003_ok : checkTreeNode 12 85 14 [1,7,0,3,13,10,2,0,6,5,4] [] [] t189003 = true := by
  dsimp only [t189003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202553_ok,t202554_ok,t202555_ok]
  decide +kernel
def t189002 : CertTree := (.branch false t202550 [(4,t202551),(7,t202552)])
theorem t189002_ok : checkTreeNode 12 85 14 [1,7,13,3,0,10,2,0,6,5,4] [] [] t189002 = true := by
  dsimp only [t189002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202550_ok,t202551_ok,t202552_ok]
  decide +kernel
def t189001 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t189001_ok : checkTreeNode 12 85 14 [1,7,0,3,0,10,2,0,6,5,4] [13] [] t189001 = true := by
  decide +kernel
def t189000 : CertTree := (.advance 5 7 t202549)
theorem t189000_ok : checkTreeNode 12 85 14 [1,7,0,3,10,12,2,0,6,5,4] [] [] t189000 = true := by
  dsimp only [t189000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202549_ok]
  decide +kernel
def t188999 : CertTree := (.advance 3 5 t202548)
theorem t188999_ok : checkTreeNode 12 85 14 [1,6,0,3,11,10,2,0,8,5,4] [] [] t188999 = true := by
  dsimp only [t188999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202548_ok]
  decide +kernel
def t188998 : CertTree := (.conflictDup 2 4 6 8)
theorem t188998_ok : checkTreeNode 12 85 14 [1,6,12,3,0,8,2,13,11,5,4] [] [] t188998 = true := by
  decide +kernel
def t188997 : CertTree := (.conflictDup 3 5 8 10)
theorem t188997_ok : checkTreeNode 12 85 14 [1,6,12,3,13,8,2,0,11,5,4] [] [] t188997 = true := by
  decide +kernel
def t188996 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188996_ok : checkTreeNode 12 85 14 [1,6,12,3,0,8,2,0,11,5,4] [13] [] t188996 = true := by
  decide +kernel
def t188995 : CertTree := (.conflictDup 6 8 8 10)
theorem t188995_ok : checkTreeNode 12 85 14 [1,6,0,3,8,12,2,13,10,5,4] [] [] t188995 = true := by
  decide +kernel
def t188994 : CertTree := (.conflictDup 1 3 8 11)
theorem t188994_ok : checkTreeNode 12 85 14 [1,6,13,3,8,12,2,0,10,5,4] [] [] t188994 = true := by
  decide +kernel
def t188993 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188993_ok : checkTreeNode 12 85 14 [1,6,0,3,8,12,2,0,10,5,4] [13] [] t188993 = true := by
  decide +kernel
def t162397 : CertTree := (.branch false t189001 [(2,t189002),(4,t189003),(7,t189004)])
theorem t162397_ok : checkTreeNode 12 85 13 [1,7,0,3,0,10,2,0,6,5,4] [] [] t162397 = true := by
  dsimp only [t162397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189001_ok,t189002_ok,t189003_ok,t189004_ok]
  decide +kernel
def t162396 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t162396_ok : checkTreeNode 12 85 13 [1,7,0,3,10,0,2,12,6,5,4] [] [] t162396 = true := by
  decide +kernel
def t162395 : CertTree := (.advance 3 5 t189000)
theorem t162395_ok : checkTreeNode 12 85 13 [1,7,0,3,10,12,2,0,6,5,4] [] [] t162395 = true := by
  dsimp only [t162395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189000_ok]
  decide +kernel
def t162394 : CertTree := (.conflictDup 2 4 8 11)
theorem t162394_ok : checkTreeNode 12 85 13 [1,7,12,3,10,0,2,0,6,5,4] [] [] t162394 = true := by
  decide +kernel
def t162393 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162393_ok : checkTreeNode 12 85 13 [1,7,0,3,10,0,2,0,6,5,4] [12] [] t162393 = true := by
  decide +kernel
def t162392 : CertTree := (.advance 8 10 t188999)
theorem t162392_ok : checkTreeNode 12 85 13 [1,6,0,3,11,10,2,0,8,5,4] [] [] t162392 = true := by
  dsimp only [t162392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188999_ok]
  decide +kernel
def t162391 : CertTree := (.conflictDup 5 8 8 11)
theorem t162391_ok : checkTreeNode 12 85 13 [1,6,0,3,0,11,2,8,12,5,4] [] [] t162391 = true := by
  decide +kernel
def t162390 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t162390_ok : checkTreeNode 12 85 13 [1,6,0,3,12,11,2,8,0,5,4] [] [] t162390 = true := by
  decide +kernel
def t162389 : CertTree := (.conflictDup 1 4 5 8)
theorem t162389_ok : checkTreeNode 12 85 13 [1,6,12,3,0,11,2,8,0,5,4] [] [] t162389 = true := by
  decide +kernel
def t162388 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162388_ok : checkTreeNode 12 85 13 [1,6,0,3,0,11,2,8,0,5,4] [12] [] t162388 = true := by
  decide +kernel
def t162387 : CertTree := (.conflictDup 0 4 8 11)
theorem t162387_ok : checkTreeNode 12 85 13 [1,6,11,3,0,0,2,8,12,5,4] [] [] t162387 = true := by
  decide +kernel
def t162386 : CertTree := (.conflictDup 2 4 5 7)
theorem t162386_ok : checkTreeNode 12 85 13 [1,6,11,3,0,12,2,8,0,5,4] [] [] t162386 = true := by
  decide +kernel
def t162385 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t162385_ok : checkTreeNode 12 85 13 [1,6,11,3,12,0,2,8,0,5,4] [] [] t162385 = true := by
  decide +kernel
def t162384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162384_ok : checkTreeNode 12 85 13 [1,6,11,3,0,0,2,8,0,5,4] [12] [] t162384 = true := by
  decide +kernel
def t162383 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t162383_ok : checkTreeNode 12 85 13 [1,6,0,3,0,8,2,12,11,5,4] [] [] t162383 = true := by
  decide +kernel
def t162382 : CertTree := (.conflictDup 4 6 8 11)
theorem t162382_ok : checkTreeNode 12 85 13 [1,6,0,3,12,8,2,0,11,5,4] [] [] t162382 = true := by
  decide +kernel
def t162381 : CertTree := (.branch false t188996 [(4,t188997),(7,t188998)])
theorem t162381_ok : checkTreeNode 12 85 13 [1,6,12,3,0,8,2,0,11,5,4] [] [] t162381 = true := by
  dsimp only [t162381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188996_ok,t188997_ok,t188998_ok]
  decide +kernel
def t162380 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162380_ok : checkTreeNode 12 85 13 [1,6,0,3,0,8,2,0,11,5,4] [12] [] t162380 = true := by
  decide +kernel
def t162379 : CertTree := (.conflictDup 5 8 8 11)
theorem t162379_ok : checkTreeNode 12 85 13 [1,6,0,3,0,8,2,11,12,5,4] [] [] t162379 = true := by
  decide +kernel
def t162378 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t162378_ok : checkTreeNode 12 85 13 [1,6,0,3,12,8,2,11,0,5,4] [] [] t162378 = true := by
  decide +kernel
def t162377 : CertTree := (.conflictDup 1 4 5 8)
theorem t162377_ok : checkTreeNode 12 85 13 [1,6,12,3,0,8,2,11,0,5,4] [] [] t162377 = true := by
  decide +kernel
def t162376 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162376_ok : checkTreeNode 12 85 13 [1,6,0,3,0,8,2,11,0,5,4] [12] [] t162376 = true := by
  decide +kernel
def t162375 : CertTree := (.conflictDup 4 7 8 11)
theorem t162375_ok : checkTreeNode 12 85 13 [1,6,0,3,11,8,2,0,12,5,4] [] [] t162375 = true := by
  decide +kernel
def t162374 : CertTree := (.conflictDup 3 5 6 8)
theorem t162374_ok : checkTreeNode 12 85 13 [1,6,0,3,11,8,2,12,0,5,4] [] [] t162374 = true := by
  decide +kernel
def t162373 : CertTree := (.conflictDup 1 4 4 7)
theorem t162373_ok : checkTreeNode 12 85 13 [1,6,12,3,11,8,2,0,0,5,4] [] [] t162373 = true := by
  decide +kernel
def t162372 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162372_ok : checkTreeNode 12 85 13 [1,6,0,3,11,8,2,0,0,5,4] [12] [] t162372 = true := by
  decide +kernel
def t162371 : CertTree := (.conflictDup 0 4 8 11)
theorem t162371_ok : checkTreeNode 12 85 13 [1,6,11,3,0,8,2,0,12,5,4] [] [] t162371 = true := by
  decide +kernel
def t162370 : CertTree := (.conflictDup 2 4 6 8)
theorem t162370_ok : checkTreeNode 12 85 13 [1,6,11,3,0,8,2,12,0,5,4] [] [] t162370 = true := by
  decide +kernel
def t162369 : CertTree := (.conflictDup 1 4 4 6)
theorem t162369_ok : checkTreeNode 12 85 13 [1,6,11,3,12,8,2,0,0,5,4] [] [] t162369 = true := by
  decide +kernel
def t162368 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162368_ok : checkTreeNode 12 85 13 [1,6,11,3,0,8,2,0,0,5,4] [12] [] t162368 = true := by
  decide +kernel
def t162367 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t162367_ok : checkTreeNode 12 85 13 [1,6,0,3,8,0,2,12,10,5,4] [] [] t162367 = true := by
  decide +kernel
def t162366 : CertTree := (.branch false t188993 [(2,t188994),(7,t188995)])
theorem t162366_ok : checkTreeNode 12 85 13 [1,6,0,3,8,12,2,0,10,5,4] [] [] t162366 = true := by
  dsimp only [t162366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188993_ok,t188994_ok,t188995_ok]
  decide +kernel
def t162365 : CertTree := (.conflictDup 0 3 8 11)
theorem t162365_ok : checkTreeNode 12 85 13 [1,6,12,3,8,0,2,0,10,5,4] [] [] t162365 = true := by
  decide +kernel
def t162364 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162364_ok : checkTreeNode 12 85 13 [1,6,0,3,8,0,2,0,10,5,4] [12] [] t162364 = true := by
  decide +kernel
def t162363 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t162363_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,2,12,9,7,4] [] [] t162363 = true := by
  decide +kernel
def t162362 : CertTree := (.conflictDup 4 6 8 11)
theorem t162362_ok : checkTreeNode 12 85 13 [1,5,0,3,12,8,2,0,9,7,4] [] [] t162362 = true := by
  decide +kernel
def t162361 : CertTree := (.conflictDup 1 4 8 11)
theorem t162361_ok : checkTreeNode 12 85 13 [1,5,12,3,0,8,2,0,9,7,4] [] [] t162361 = true := by
  decide +kernel
def t162360 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162360_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,2,0,9,7,4] [12] [] t162360 = true := by
  decide +kernel
def t124421 : CertTree := (.advance 5 7 t162397)
theorem t124421_ok : checkTreeNode 12 85 12 [1,7,0,3,0,10,2,0,6,5,4] [] [] t124421 = true := by
  dsimp only [t124421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162397_ok]
  decide +kernel
def t124420 : CertTree := (.branch false t162393 [(2,t162394),(5,t162395),(7,t162396)])
theorem t124420_ok : checkTreeNode 12 85 12 [1,7,0,3,10,0,2,0,6,5,4] [] [] t124420 = true := by
  dsimp only [t124420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162393_ok,t162394_ok,t162395_ok,t162396_ok]
  decide +kernel
def t124419 : CertTree := (.conflictDup 6 8 8 10)
theorem t124419_ok : checkTreeNode 12 85 12 [1,6,0,3,0,10,2,11,8,5,4] [] [] t124419 = true := by
  decide +kernel
def t124418 : CertTree := (.advance 5 7 t162392)
theorem t124418_ok : checkTreeNode 12 85 12 [1,6,0,3,11,10,2,0,8,5,4] [] [] t124418 = true := by
  dsimp only [t124418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162392_ok]
  decide +kernel
def t124417 : CertTree := (.conflictDup 1 3 8 11)
theorem t124417_ok : checkTreeNode 12 85 12 [1,6,11,3,0,10,2,0,8,5,4] [] [] t124417 = true := by
  decide +kernel
def t124416 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124416_ok : checkTreeNode 12 85 12 [1,6,0,3,0,10,2,0,8,5,4] [11] [] t124416 = true := by
  decide +kernel
def t124415 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t124415_ok : checkTreeNode 12 85 12 [1,6,0,3,0,0,2,8,11,5,4] [] [] t124415 = true := by
  decide +kernel
def t124414 : CertTree := (.branch false t162388 [(2,t162389),(4,t162390),(8,t162391)])
theorem t124414_ok : checkTreeNode 12 85 12 [1,6,0,3,0,11,2,8,0,5,4] [] [] t124414 = true := by
  dsimp only [t124414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162388_ok,t162389_ok,t162390_ok,t162391_ok]
  decide +kernel
def t124413 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t124413_ok : checkTreeNode 12 85 12 [1,6,0,3,11,0,2,8,0,5,4] [] [] t124413 = true := by
  decide +kernel
def t124412 : CertTree := (.branch false t162384 [(4,t162385),(5,t162386),(8,t162387)])
theorem t124412_ok : checkTreeNode 12 85 12 [1,6,11,3,0,0,2,8,0,5,4] [] [] t124412 = true := by
  dsimp only [t124412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162384_ok,t162385_ok,t162386_ok,t162387_ok]
  decide +kernel
def t124411 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124411_ok : checkTreeNode 12 85 12 [1,6,0,3,0,0,2,8,0,5,4] [11] [] t124411 = true := by
  decide +kernel
def t124410 : CertTree := (.branch false t162380 [(2,t162381),(4,t162382),(7,t162383)])
theorem t124410_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,2,0,11,5,4] [] [] t124410 = true := by
  dsimp only [t124410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162380_ok,t162381_ok,t162382_ok,t162383_ok]
  decide +kernel
def t124409 : CertTree := (.branch false t162376 [(2,t162377),(4,t162378),(8,t162379)])
theorem t124409_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,2,11,0,5,4] [] [] t124409 = true := by
  dsimp only [t124409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162376_ok,t162377_ok,t162378_ok,t162379_ok]
  decide +kernel
def t124408 : CertTree := (.branch false t162372 [(2,t162373),(7,t162374),(8,t162375)])
theorem t124408_ok : checkTreeNode 12 85 12 [1,6,0,3,11,8,2,0,0,5,4] [] [] t124408 = true := by
  dsimp only [t124408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162372_ok,t162373_ok,t162374_ok,t162375_ok]
  decide +kernel
def t124407 : CertTree := (.branch false t162368 [(4,t162369),(7,t162370),(8,t162371)])
theorem t124407_ok : checkTreeNode 12 85 12 [1,6,11,3,0,8,2,0,0,5,4] [] [] t124407 = true := by
  dsimp only [t124407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162368_ok,t162369_ok,t162370_ok,t162371_ok]
  decide +kernel
def t124406 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124406_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,2,0,0,5,4] [11] [] t124406 = true := by
  decide +kernel
def t124405 : CertTree := (.branch false t162364 [(2,t162365),(5,t162366),(7,t162367)])
theorem t124405_ok : checkTreeNode 12 85 12 [1,6,0,3,8,0,2,0,10,5,4] [] [] t124405 = true := by
  dsimp only [t124405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162364_ok,t162365_ok,t162366_ok,t162367_ok]
  decide +kernel
def t124404 : CertTree := (.branch false t162360 [(2,t162361),(4,t162362),(7,t162363)])
theorem t124404_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,2,0,9,7,4] [] [] t124404 = true := by
  dsimp only [t124404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162360_ok,t162361_ok,t162362_ok,t162363_ok]
  decide +kernel
def t87431 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87431_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,2,10,6,5,4] [] [] t87431 = true := by
  decide +kernel
def t87430 : CertTree := (.advance 8 10 t124421)
theorem t87430_ok : checkTreeNode 12 85 11 [1,7,0,3,0,10,2,0,6,5,4] [] [] t87430 = true := by
  dsimp only [t87430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124421_ok]
  decide +kernel
def t87429 : CertTree := (.advance 8 10 t124420)
theorem t87429_ok : checkTreeNode 12 85 11 [1,7,0,3,10,0,2,0,6,5,4] [] [] t87429 = true := by
  dsimp only [t87429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124420_ok]
  decide +kernel
def t87428 : CertTree := (.dual 9 [(1,p 0xa92838f3452902946),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t87428_ok : checkTreeNode 12 85 11 [1,7,10,3,0,0,2,0,6,5,4] [] [] t87428 = true := by
  decide +kernel
def t87427 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87427_ok : checkTreeNode 12 85 11 [1,7,0,3,0,0,2,0,6,5,4] [10] [] t87427 = true := by
  decide +kernel
def t87426 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87426_ok : checkTreeNode 12 85 11 [1,6,0,3,0,0,2,10,8,5,4] [] [] t87426 = true := by
  decide +kernel
def t87425 : CertTree := (.branch false t124416 [(2,t124417),(4,t124418),(7,t124419)])
theorem t87425_ok : checkTreeNode 12 85 11 [1,6,0,3,0,10,2,0,8,5,4] [] [] t87425 = true := by
  dsimp only [t87425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124416_ok,t124417_ok,t124418_ok,t124419_ok]
  decide +kernel
def t87424 : CertTree := (.conflictDup 3 5 8 10)
theorem t87424_ok : checkTreeNode 12 85 11 [1,6,0,3,10,0,2,0,8,5,4] [] [] t87424 = true := by
  decide +kernel
def t87423 : CertTree := (.conflictDup 0 3 8 11)
theorem t87423_ok : checkTreeNode 12 85 11 [1,6,10,3,0,0,2,0,8,5,4] [] [] t87423 = true := by
  decide +kernel
def t87422 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87422_ok : checkTreeNode 12 85 11 [1,6,0,3,0,0,2,0,8,5,4] [10] [] t87422 = true := by
  decide +kernel
def t87421 : CertTree := (.branch false t124411 [(2,t124412),(4,t124413),(5,t124414),(8,t124415)])
theorem t87421_ok : checkTreeNode 12 85 11 [1,6,0,3,0,0,2,8,0,5,4] [] [] t87421 = true := by
  dsimp only [t87421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124411_ok,t124412_ok,t124413_ok,t124414_ok,t124415_ok]
  decide +kernel
def t87420 : CertTree := (.branch false t124406 [(2,t124407),(4,t124408),(7,t124409),(8,t124410)])
theorem t87420_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,2,0,0,5,4] [] [] t87420 = true := by
  dsimp only [t87420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124406_ok,t124407_ok,t124408_ok,t124409_ok,t124410_ok]
  decide +kernel
def t87419 : CertTree := (.advance 3 5 t124405)
theorem t87419_ok : checkTreeNode 12 85 11 [1,6,0,3,8,0,2,0,10,5,4] [] [] t87419 = true := by
  dsimp only [t87419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124405_ok]
  decide +kernel
def t87418 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87418_ok : checkTreeNode 12 85 11 [1,6,0,3,8,0,2,10,0,5,4] [] [] t87418 = true := by
  decide +kernel
def t87417 : CertTree := (.dual 9998 [(769,p 0x5d72d0714830841442083c618830c2),(1539,p 0x4a52)] [])
theorem t87417_ok : checkTreeNode 12 85 11 [1,6,0,3,8,10,2,0,0,5,4] [] [] t87417 = true := by
  decide +kernel
def t87416 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t87416_ok : checkTreeNode 12 85 11 [1,6,10,3,8,0,2,0,0,5,4] [] [] t87416 = true := by
  decide +kernel
def t87415 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87415_ok : checkTreeNode 12 85 11 [1,6,0,3,8,0,2,0,0,5,4] [10] [] t87415 = true := by
  decide +kernel
def t87414 : CertTree := (.conflictDup 3 5 6 8)
theorem t87414_ok : checkTreeNode 12 85 11 [1,5,0,3,9,0,2,10,8,7,4] [] [] t87414 = true := by
  decide +kernel
def t87413 : CertTree := (.conflictDup 4 6 8 11)
theorem t87413_ok : checkTreeNode 12 85 11 [1,5,0,3,9,10,2,0,8,7,4] [] [] t87413 = true := by
  decide +kernel
def t87412 : CertTree := (.conflictDup 0 4 8 11)
theorem t87412_ok : checkTreeNode 12 85 11 [1,5,10,3,9,0,2,0,8,7,4] [] [] t87412 = true := by
  decide +kernel
def t87411 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87411_ok : checkTreeNode 12 85 11 [1,5,0,3,9,0,2,0,8,7,4] [10] [] t87411 = true := by
  decide +kernel
def t87410 : CertTree := (.advance 9 11 t124404)
theorem t87410_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,2,0,9,7,4] [] [] t87410 = true := by
  dsimp only [t87410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124404_ok]
  decide +kernel
def t87409 : CertTree := (.conflictDup 6 8 9 11)
theorem t87409_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,2,10,7,8,4] [] [] t87409 = true := by
  decide +kernel
def t87408 : CertTree := (.conflictDup 4 6 8 11)
theorem t87408_ok : checkTreeNode 12 85 11 [1,5,0,3,10,9,2,0,7,8,4] [] [] t87408 = true := by
  decide +kernel
def t87407 : CertTree := (.conflictDup 0 4 8 11)
theorem t87407_ok : checkTreeNode 12 85 11 [1,5,10,3,0,9,2,0,7,8,4] [] [] t87407 = true := by
  decide +kernel
def t87406 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87406_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,2,0,7,8,4] [10] [] t87406 = true := by
  decide +kernel
def t51526 : CertTree := (.branch false t87427 [(2,t87428),(4,t87429),(5,t87430),(7,t87431)])
theorem t51526_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,2,0,6,5,4] [] [] t51526 = true := by
  dsimp only [t51526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87427_ok,t87428_ok,t87429_ok,t87430_ok,t87431_ok]
  decide +kernel
def t51525 : CertTree := (.branch false t87422 [(2,t87423),(4,t87424),(5,t87425),(7,t87426)])
theorem t51525_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,2,0,8,5,4] [] [] t51525 = true := by
  dsimp only [t51525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87422_ok,t87423_ok,t87424_ok,t87425_ok,t87426_ok]
  decide +kernel
def t51524 : CertTree := (.advance 6 8 t87421)
theorem t51524_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,2,8,0,5,4] [] [] t51524 = true := by
  dsimp only [t51524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87421_ok]
  decide +kernel
def t51523 : CertTree := (.advance 5 7 t87420)
theorem t51523_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,2,0,0,5,4] [] [] t51523 = true := by
  dsimp only [t51523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87420_ok]
  decide +kernel
def t51522 : CertTree := (.branch false t87415 [(2,t87416),(5,t87417),(7,t87418),(8,t87419)])
theorem t51522_ok : checkTreeNode 12 85 10 [1,6,0,3,8,0,2,0,0,5,4] [] [] t51522 = true := by
  dsimp only [t51522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87415_ok,t87416_ok,t87417_ok,t87418_ok,t87419_ok]
  decide +kernel
def t51521 : CertTree := (.conflictDup 6 8 8 10)
theorem t51521_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,2,9,5,6,4] [] [] t51521 = true := by
  decide +kernel
def t51520 : CertTree := (.conflictDup 5 7 8 10)
theorem t51520_ok : checkTreeNode 12 85 10 [1,7,0,3,0,9,2,0,5,6,4] [] [] t51520 = true := by
  decide +kernel
def t51519 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t51519_ok : checkTreeNode 12 85 10 [1,7,0,3,9,0,2,0,5,6,4] [] [] t51519 = true := by
  decide +kernel
def t51518 : CertTree := (.dual 8 [(1,p 0x1729072278e520528c2944),(1,p 0x318c)] [])
theorem t51518_ok : checkTreeNode 12 85 10 [1,7,9,3,0,0,2,0,5,6,4] [] [] t51518 = true := by
  decide +kernel
def t51517 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51517_ok : checkTreeNode 12 85 10 [1,7,0,3,0,0,2,0,5,6,4] [9] [] t51517 = true := by
  decide +kernel
def t51516 : CertTree := (.conflictDup 6 8 9 11)
theorem t51516_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,2,9,8,7,4] [] [] t51516 = true := by
  decide +kernel
def t51515 : CertTree := (.conflictDup 5 7 9 11)
theorem t51515_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,2,0,8,7,4] [] [] t51515 = true := by
  decide +kernel
def t51514 : CertTree := (.branch false t87411 [(2,t87412),(5,t87413),(7,t87414)])
theorem t51514_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,2,0,8,7,4] [] [] t51514 = true := by
  dsimp only [t51514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87411_ok,t87412_ok,t87413_ok,t87414_ok]
  decide +kernel
def t51513 : CertTree := (.conflictDup 0 3 8 10)
theorem t51513_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,2,0,8,7,4] [] [] t51513 = true := by
  decide +kernel
def t51512 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51512_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,2,0,8,7,4] [9] [] t51512 = true := by
  decide +kernel
def t51511 : CertTree := (.advance 5 7 t87410)
theorem t51511_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,2,0,9,7,4] [] [] t51511 = true := by
  dsimp only [t51511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87410_ok]
  decide +kernel
def t51510 : CertTree := (.conflictDup 6 8 9 11)
theorem t51510_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,2,9,0,7,4] [] [] t51510 = true := by
  decide +kernel
def t51509 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t51509_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,2,0,0,7,4] [] [] t51509 = true := by
  decide +kernel
def t51508 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t51508_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,2,0,0,7,4] [] [] t51508 = true := by
  decide +kernel
def t51507 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t51507_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,2,0,0,7,4] [9] [] t51507 = true := by
  decide +kernel
def t51506 : CertTree := (.dual 10002 [(909,p 0x8a231482c518820c2),(455,p 0x8a2314824418820c2),(454,p 0x318c)] [])
theorem t51506_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,2,9,7,8,4] [] [] t51506 = true := by
  decide +kernel
def t51505 : CertTree := (.branch false t87406 [(2,t87407),(4,t87408),(7,t87409)])
theorem t51505_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,2,0,7,8,4] [] [] t51505 = true := by
  dsimp only [t51505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87406_ok,t87407_ok,t87408_ok,t87409_ok]
  decide +kernel
def t51504 : CertTree := (.conflictDup 3 5 9 11)
theorem t51504_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,2,0,7,8,4] [] [] t51504 = true := by
  decide +kernel
def t51503 : CertTree := (.conflictDup 2 4 9 11)
theorem t51503_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,2,0,7,8,4] [] [] t51503 = true := by
  decide +kernel
def t51502 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51502_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,2,0,7,8,4] [9] [] t51502 = true := by
  decide +kernel
def t27024 : CertTree := (.advance 9 11 t51526)
theorem t27024_ok : checkTreeNode 12 85 9 [1,7,0,3,0,0,2,0,6,5,4] [] [] t27024 = true := by
  dsimp only [t27024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51526_ok]
  decide +kernel
def t27023 : CertTree := (.advance 9 11 t51525)
theorem t27023_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,2,0,8,5,4] [] [] t27023 = true := by
  dsimp only [t27023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51525_ok]
  decide +kernel
def t27022 : CertTree := (.advance 9 11 t51524)
theorem t27022_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,2,8,0,5,4] [] [] t27022 = true := by
  dsimp only [t27022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51524_ok]
  decide +kernel
def t27021 : CertTree := (.advance 9 11 t51523)
theorem t27021_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,2,0,0,5,4] [] [] t27021 = true := by
  dsimp only [t27021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51523_ok]
  decide +kernel
def t27020 : CertTree := (.advance 9 11 t51522)
theorem t27020_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,2,0,0,5,4] [] [] t27020 = true := by
  dsimp only [t27020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51522_ok]
  decide +kernel
def t27019 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t27019_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,2,0,0,5,4] [] [] t27019 = true := by
  decide +kernel
def t27018 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t27018_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,2,0,0,5,4] [8] [] t27018 = true := by
  decide +kernel
def t27017 : CertTree := (.branch false t51517 [(2,t51518),(4,t51519),(5,t51520),(7,t51521)])
theorem t27017_ok : checkTreeNode 12 85 9 [1,7,0,3,0,0,2,0,5,6,4] [] [] t27017 = true := by
  dsimp only [t27017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51517_ok,t51518_ok,t51519_ok,t51520_ok,t51521_ok]
  decide +kernel
def t27016 : CertTree := (.branch false t51512 [(2,t51513),(4,t51514),(5,t51515),(7,t51516)])
theorem t27016_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,2,0,8,7,4] [] [] t27016 = true := by
  dsimp only [t27016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51512_ok,t51513_ok,t51514_ok,t51515_ok,t51516_ok]
  decide +kernel
def t27015 : CertTree := (.dual 9998 [(980,p 0xb96940b49c9a239482c518828c2),(196,p 0x25291e294a24318818c2),(393,p 0x731818c6)] [])
theorem t27015_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,2,8,0,7,4] [] [] t27015 = true := by
  decide +kernel
def t27014 : CertTree := (.branch false t51507 [(2,t51508),(4,t51509),(7,t51510),(8,t51511)])
theorem t27014_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,2,0,0,7,4] [] [] t27014 = true := by
  dsimp only [t27014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51507_ok,t51508_ok,t51509_ok,t51510_ok,t51511_ok]
  decide +kernel
def t27013 : CertTree := (.conflictDup 3 5 9 11)
theorem t27013_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,2,0,0,7,4] [] [] t27013 = true := by
  decide +kernel
def t27012 : CertTree := (.conflictDup 2 4 9 11)
theorem t27012_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,2,0,0,7,4] [] [] t27012 = true := by
  decide +kernel
def t27011 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t27011_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,2,0,0,7,4] [8] [] t27011 = true := by
  decide +kernel
def t27010 : CertTree := (.branch false t51502 [(2,t51503),(4,t51504),(5,t51505),(7,t51506)])
theorem t27010_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,2,0,7,8,4] [] [] t27010 = true := by
  dsimp only [t27010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51502_ok,t51503_ok,t51504_ok,t51505_ok,t51506_ok]
  decide +kernel
def t27009 : CertTree := (.dual 9999 [(109,p 0x172d4916a40b51caa2394834518828c2),(656,p 0x172d4916a40b51c9a2394834518828c2),(109,p 0x172d4916a40b51c9a231482c418820c2),(55,p 0xb96a48b52089e31482c418820c2),(109,p 0x2e5a922d4822394a24418820c2),(164,p 0x2d4a22294a1c318818c2)] [])
theorem t27009_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,2,8,7,0,4] [] [] t27009 = true := by
  decide +kernel
def t27008 : CertTree := (.dual 10003 [(556,p 0x172d492a520e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t27008_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,2,0,7,0,4] [] [] t27008 = true := by
  decide +kernel
def t27007 : CertTree := (.dual 25 [(2,p 0x172d492e520e4c831439882c518828c2),(1,p 0x172d49264a0e44731439882c418820c2)] [])
theorem t27007_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,2,0,7,0,4] [] [] t27007 = true := by
  decide +kernel
def t27006 : CertTree := (.dual 10003 [(105,p 0x172d492e5a0e5d31ca40e51872883942),(93,p 0x172d492e5a0e54f1ca40a51852882942),(513,p 0x172d492e5a0e4cf1ca40a51852882942),(93,p 0x2e5a925cb41c99e3948),(24,p 0x2e5a924c941c99e3948),(652,p 0x2e5a9244841c79a2948),(105,p 0x172d491e294a),(35,p 0x5cb524398c)] [])
theorem t27006_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,2,0,7,0,4] [] [] t27006 = true := by
  decide +kernel
def t27005 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27005_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,2,0,7,0,4] [8] [] t27005 = true := by
  decide +kernel
def t13488 : CertTree := (.conflictDup 6 8 9 11)
theorem t13488_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,2,7,6,5,4] [] [] t13488 = true := by
  decide +kernel
def t13487 : CertTree := (.conflictDup 5 7 9 11)
theorem t13487_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,2,0,6,5,4] [] [] t13487 = true := by
  decide +kernel
def t13486 : CertTree := (.dual 10002 [(968,p 0x5cb41c89062873106962882),(322,p 0x42103c731438a1082),(807,p 0xa1082)] [])
theorem t13486_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,2,0,6,5,4] [] [] t13486 = true := by
  decide +kernel
def t13485 : CertTree := (.dual 10000 [(667,p 0x5cb41c99e39481ca3162882),(266,p 0x5ca41c89e394814a3122082),(400,p 0x26420e3cb14a4122082),(334,p 0x1cc60a1082)] [])
theorem t13485_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,2,0,6,5,4] [] [] t13485 = true := by
  decide +kernel
def t13484 : CertTree := (.advance 0 2 t27024)
theorem t13484_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,2,0,6,5,4] [] [] t13484 = true := by
  dsimp only [t13484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27024_ok]
  decide +kernel
def t13483 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13483_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,2,0,6,5,4] [7] [] t13483 = true := by
  decide +kernel
def t13482 : CertTree := (.dual 80 [(4,p 0x5cb41c5a0c44829079a3082),(2,p 0x5cb41c520c4472907922082),(10,p 0x38a1082),(4,p 0xa1082)] [])
theorem t13482_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,2,0,7,5,4] [] [] t13482 = true := by
  decide +kernel
def t13481 : CertTree := (.conflictDup 6 8 9 11)
theorem t13481_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,2,7,0,5,4] [] [] t13481 = true := by
  decide +kernel
def t13480 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t13480_ok : checkTreeNode 12 85 8 [1,0,0,3,7,6,2,0,0,5,4] [] [] t13480 = true := by
  decide +kernel
def t13479 : CertTree := (.dual 80 [(4,p 0xbae5a0e2d062241481ca31a3082),(2,p 0xbae5a0e29062239481ca3122082),(5,p 0x29290a1082),(9,p 0xa1082)] [])
theorem t13479_ok : checkTreeNode 12 85 8 [1,0,7,3,0,6,2,0,0,5,4] [] [] t13479 = true := by
  decide +kernel
def t13478 : CertTree := (.conflictDup 0 2 5 7)
theorem t13478_ok : checkTreeNode 12 85 8 [1,7,0,3,0,6,2,0,0,5,4] [] [] t13478 = true := by
  decide +kernel
def t13477 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t13477_ok : checkTreeNode 12 85 8 [1,0,0,3,0,6,2,0,0,5,4] [7] [] t13477 = true := by
  decide +kernel
def t13476 : CertTree := (.branch false t27018 [(2,t27019),(4,t27020),(5,t27021),(7,t27022),(8,t27023)])
theorem t13476_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,2,0,0,5,4] [] [] t13476 = true := by
  dsimp only [t13476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27018_ok,t27019_ok,t27020_ok,t27021_ok,t27022_ok,t27023_ok]
  decide +kernel
def t13475 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t13475_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,2,7,5,6,4] [] [] t13475 = true := by
  decide +kernel
def t13474 : CertTree := (.dual 10000 [(909,p 0x5ca41c4a0c3c72905922082),(1818,p 0x42102c529048a1082),(455,p 0xa1082)] [])
theorem t13474_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,2,0,5,6,4] [] [] t13474 = true := by
  decide +kernel
def t13473 : CertTree := (.conflictDup 3 5 9 11)
theorem t13473_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,2,0,5,6,4] [] [] t13473 = true := by
  decide +kernel
def t13472 : CertTree := (.conflictDup 2 4 9 11)
theorem t13472_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,2,0,5,6,4] [] [] t13472 = true := by
  decide +kernel
def t13471 : CertTree := (.advance 0 2 t27017)
theorem t13471_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,2,0,5,6,4] [] [] t13471 = true := by
  dsimp only [t13471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27017_ok]
  decide +kernel
def t13470 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13470_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,2,0,5,6,4] [7] [] t13470 = true := by
  decide +kernel
def t13469 : CertTree := (.branch false t27011 [(2,t27012),(4,t27013),(5,t27014),(7,t27015),(8,t27016)])
theorem t13469_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,2,0,0,7,4] [] [] t13469 = true := by
  dsimp only [t13469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27011_ok,t27012_ok,t27013_ok,t27014_ok,t27015_ok,t27016_ok]
  decide +kernel
def t13468 : CertTree := (.branch false t27005 [(2,t27006),(4,t27007),(5,t27008),(7,t27009),(9,t27010)])
theorem t13468_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,2,0,7,0,4] [] [] t13468 = true := by
  dsimp only [t13468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27005_ok,t27006_ok,t27007_ok,t27008_ok,t27009_ok,t27010_ok]
  decide +kernel
def t13467 : CertTree := (.dual 51 [(5,p 0x2eb96940b49c9a239482c518828c2),(1,p 0x17252922294a24418820c2)] [])
theorem t13467_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,2,7,0,0,4] [] [] t13467 = true := by
  decide +kernel
def t13466 : CertTree := (.dual 6 [(1,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t13466_ok : checkTreeNode 12 85 8 [1,5,0,3,0,7,2,0,0,0,4] [] [] t13466 = true := by
  decide +kernel
def t13465 : CertTree := (.dual 10005 [(323,p 0x2ebae5a0e4c931441883c618830c2),(645,p 0x2ebae520e44831439882c518828c2),(1290,p 0x2a4a52)] [])
theorem t13465_ok : checkTreeNode 12 85 8 [1,5,0,3,7,0,2,0,0,0,4] [] [] t13465 = true := by
  decide +kernel
def t13464 : CertTree := (.dual 10000 [(117,p 0x2ebae5a0e4d11ca40e51852882942),(430,p 0x2ebae5a0e4d11ca40c51852882942),(117,p 0x2ebae5a0e4511ca40c51852882942),(78,p 0xbaeb9683913c52902946),(860,p 0x175d121071e314a),(195,p 0x174d121071e294a),(234,p 0x5294)] [])
theorem t13464_ok : checkTreeNode 12 85 8 [1,5,7,3,0,0,2,0,0,0,4] [] [] t13464 = true := by
  decide +kernel
def t13463 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t13463_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,2,0,0,0,4] [7] [] t13463 = true := by
  decide +kernel
def t6020 : CertTree := (.branch false t13483 [(1,t13484),(2,t13485),(4,t13486),(5,t13487),(7,t13488)])
theorem t6020_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,2,0,6,5,4] [] [] t6020 = true := by
  dsimp only [t6020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13483_ok,t13484_ok,t13485_ok,t13486_ok,t13487_ok,t13488_ok]
  decide +kernel
def t6019 : CertTree := (.dual 10001 [(109,p 0x172d281693954472906962882),(543,p 0x172d281693934472906962882),(109,p 0x172d281693934472905922082),(326,p 0x172d281293913c62905922082),(217,p 0x731848a1082)] [])
theorem t6019_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,2,6,0,5,4] [] [] t6019 = true := by
  decide +kernel
def t6018 : CertTree := (.branch false t13477 [(1,t13478),(2,t13479),(4,t13480),(7,t13481),(8,t13482)])
theorem t6018_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,2,0,0,5,4] [] [] t6018 = true := by
  dsimp only [t6018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13477_ok,t13478_ok,t13479_ok,t13480_ok,t13481_ok,t13482_ok]
  decide +kernel
def t6017 : CertTree := (.conflictDup 3 5 9 11)
theorem t6017_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,2,0,0,5,4] [] [] t6017 = true := by
  decide +kernel
def t6016 : CertTree := (.conflictDup 2 4 9 11)
theorem t6016_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,2,0,0,5,4] [] [] t6016 = true := by
  decide +kernel
def t6015 : CertTree := (.advance 0 2 t13476)
theorem t6015_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,2,0,0,5,4] [] [] t6015 = true := by
  dsimp only [t6015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13476_ok]
  decide +kernel
def t6014 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t6014_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,2,0,0,5,4] [6] [] t6014 = true := by
  decide +kernel
def t6013 : CertTree := (.branch false t13470 [(1,t13471),(2,t13472),(4,t13473),(5,t13474),(7,t13475)])
theorem t6013_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,2,0,5,6,4] [] [] t6013 = true := by
  dsimp only [t6013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13470_ok,t13471_ok,t13472_ok,t13473_ok,t13474_ok,t13475_ok]
  decide +kernel
def t6012 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6012_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,2,6,5,0,4] [] [] t6012 = true := by
  decide +kernel
def t6011 : CertTree := (.dual 8 [(1,p 0x2e5a925c941c4a0c3c72906922082),(1,p 0x2d4a0a1082)] [])
theorem t6011_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,2,0,5,0,4] [] [] t6011 = true := by
  decide +kernel
def t6010 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t6010_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,2,0,5,0,4] [] [] t6010 = true := by
  decide +kernel
def t6009 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t6009_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,2,0,5,0,4] [] [] t6009 = true := by
  decide +kernel
def t6008 : CertTree := (.dual 10003 [(714,p 0x2e5a925ca41c89e39482c418820c2),(715,p 0x2e5a9254941c89e39482c418820c2),(1428,p 0x5294)] [])
theorem t6008_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,2,0,5,0,4] [] [] t6008 = true := by
  decide +kernel
def t6007 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6007_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,2,0,5,0,4] [6] [] t6007 = true := by
  decide +kernel
def t6006 : CertTree := (.branch false t13463 [(2,t13464),(4,t13465),(5,t13466),(7,t13467),(8,t13468),(9,t13469)])
theorem t6006_ok : checkTreeNode 12 85 7 [1,5,0,3,0,0,2,0,0,0,4] [] [] t6006 = true := by
  dsimp only [t6006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13463_ok,t13464_ok,t13465_ok,t13466_ok,t13467_ok,t13468_ok,t13469_ok]
  decide +kernel
def t2225 : CertTree := (.branch false t6014 [(1,t6015),(2,t6016),(4,t6017),(5,t6018),(7,t6019),(8,t6020)])
theorem t2225_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,2,0,0,5,4] [] [] t2225 = true := by
  dsimp only [t2225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6014_ok,t6015_ok,t6016_ok,t6017_ok,t6018_ok,t6019_ok,t6020_ok]
  decide +kernel
def t2224 : CertTree := (.branch false t6007 [(1,t6008),(2,t6009),(4,t6010),(5,t6011),(7,t6012),(9,t6013)])
theorem t2224_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,2,0,5,0,4] [] [] t2224 = true := by
  dsimp only [t2224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6007_ok,t6008_ok,t6009_ok,t6010_ok,t6011_ok,t6012_ok,t6013_ok]
  decide +kernel
def t2223 : CertTree := (.dual 10002 [(800,p 0x5d72d281693934482905962882),(133,p 0x5d72d281693933c72905922082),(134,p 0x5d725281293912c52904922082),(533,p 0x16a50631848a1082),(467,p 0x2d4a0a1082)] [])
theorem t2223_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,2,5,0,0,4] [] [] t2223 = true := by
  decide +kernel
def t2222 : CertTree := (.dual 9998 [(476,p 0x5d75cb41c5a0c44829079a3082),(476,p 0x5d754941c4a0c3c72904922082),(953,p 0x5c94a438a1082),(238,p 0x294a0a1082),(714,p 0x5294)] [])
theorem t2222_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,2,0,0,0,4] [] [] t2222 = true := by
  decide +kernel
def t2221 : CertTree := (.dual 10000 [(75,p 0x5d75cb41c990628831079a3082),(634,p 0x5d75cb41c89062883106962882),(261,p 0x5d75ca41c88e62873106962882),(37,p 0x175c842078e628631048a1082),(336,p 0x2e525218c60a1082),(672,p 0x1725290a1082)] [])
theorem t2221_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,2,0,0,0,4] [] [] t2221 = true := by
  decide +kernel
def t2220 : CertTree := (.dual 10002 [(833,p 0x5d75c941c89e314814a3122082),(834,p 0x5d74c941c89e314814a3122082)] [])
theorem t2220_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,2,0,0,0,4] [] [] t2220 = true := by
  decide +kernel
def t2219 : CertTree := (.advance 0 2 t6006)
theorem t2219_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,2,0,0,0,4] [] [] t2219 = true := by
  dsimp only [t2219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6006_ok]
  decide +kernel
def t2218 : CertTree := (.dual 48 [(2,p 0xbaeb9683934472906962882),(1,p 0xbaeb9283913c62905922082),(2,p 0xbaeb9083913c62904922082),(3,p 0xbae890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t2218_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,2,0,0,0,4] [5] [] t2218 = true := by
  decide +kernel
def t636 : CertTree := (.branch false t2218 [(1,t2219),(2,t2220),(4,t2221),(5,t2222),(7,t2223),(8,t2224),(9,t2225)])
theorem t636_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,2,0,0,0,4] [] [] t636 = true := by
  dsimp only [t636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2218_ok,t2219_ok,t2220_ok,t2221_ok,t2222_ok,t2223_ok,t2224_ok,t2225_ok]
  decide +kernel
def t635 : CertTree := (.dual 10003 [(1429,p 0x172d6a2ea9483913c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t635_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,2,0,0,4,0] [] [] t635 = true := by
  decide +kernel
def t634 : CertTree := (.dual 10003 [(952,p 0x175cb524b9483913c72905922082),(477,p 0x175cb52499283913c72905922082),(1428,p 0x5ca5281084)] [])
theorem t634_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,2,0,4,0,0] [] [] t634 = true := by
  decide +kernel
def t633 : CertTree := (.dual 25 [(1,p 0x175d72d2816939544829069a2882),(2,p 0x175d72d281293913c62905922082),(2,p 0x17294a0a1082)] [])
theorem t633_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,2,4,0,0,0] [] [] t633 = true := by
  decide +kernel
def t632 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c420c3c72905922082),(477,p 0x175d74c941c420c3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t632_ok : checkTreeNode 12 85 5 [1,0,0,3,0,4,2,0,0,0,0] [] [] t632 = true := by
  decide +kernel
def t631 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c88e62873105922082),(477,p 0x175d74c941c88e62873105922082),(1428,p 0x5ca5281084)] [])
theorem t631_ok : checkTreeNode 12 85 5 [1,0,0,3,4,0,2,0,0,0,0] [] [] t631 = true := by
  decide +kernel
def t630 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c89e394814a3122082),(477,p 0x175d74c941c89e394814a3122082),(1428,p 0x5ca5281084)] [])
theorem t630_ok : checkTreeNode 12 85 5 [1,0,4,3,0,0,2,0,0,0,0] [] [] t630 = true := by
  decide +kernel
def t629 : CertTree := (.dual 10003 [(952,p 0x175d75ca41c89e39482c418820c2),(477,p 0x175d74c941c89e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t629_ok : checkTreeNode 12 85 5 [1,4,0,3,0,0,2,0,0,0,0] [] [] t629 = true := by
  decide +kernel
def t628 : CertTree := (.dual 48 [(2,p 0x2ebaeb9683934472906962882),(1,p 0x2ebaeb9283913c62905922082),(2,p 0x2ebaeb9083913c62904922082),(3,p 0x2ebae890838f34529038e1882),(1,p 0x172d4a10840d14a50a1082),(15,p 0x5ad6)] [])
theorem t628_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,2,0,0,0,0] [4] [] t628 = true := by
  decide +kernel
def t113 : CertTree := (.branch false t628 [(1,t629),(2,t630),(4,t631),(5,t632),(7,t633),(8,t634),(9,t635),(10,t636)])
theorem t113_ok : checkTreeNode 12 85 4 [1,0,0,3,0,0,2,0,0,0,0] [] [] t113 = true := by
  dsimp only [t113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t628_ok,t629_ok,t630_ok,t631_ok,t632_ok,t633_ok,t634_ok,t635_ok,t636_ok]
  decide +kernel
end Pure12L85
