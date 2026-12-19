import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211137 : CertTree := (.conflictDup 0 5 7 11)
theorem t211137_ok : checkTreeNode 12 85 19 [1,7,13,9,3,14,2,18,5,6,4] [] [] t211137 = true := by
  decide +kernel
def t211136 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211136_ok : checkTreeNode 12 85 19 [1,7,13,9,3,14,2,0,5,6,4] [18] [] t211136 = true := by
  decide +kernel
def t210947 : CertTree := (.branch false t211136 [(7,t211137)])
theorem t210947_ok : checkTreeNode 12 85 18 [1,7,13,9,3,14,2,0,5,6,4] [] [] t210947 = true := by
  dsimp only [t210947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211136_ok,t211137_ok]
  decide +kernel
def t210288 : CertTree := (.advance 4 6 t210947)
theorem t210288_ok : checkTreeNode 12 85 17 [1,7,13,9,3,14,2,0,5,6,4] [] [] t210288 = true := by
  dsimp only [t210288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210947_ok]
  decide +kernel
def t208542 : CertTree := (.advance 5 7 t210288)
theorem t208542_ok : checkTreeNode 12 85 16 [1,7,13,9,3,14,2,0,5,6,4] [] [] t208542 = true := by
  dsimp only [t208542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210288_ok]
  decide +kernel
def t208541 : CertTree := (.conflictDup 5 8 8 11)
theorem t208541_ok : checkTreeNode 12 85 16 [1,7,5,0,3,14,2,9,15,6,4] [] [] t208541 = true := by
  decide +kernel
def t208540 : CertTree := (.conflictDup 0 4 4 8)
theorem t208540_ok : checkTreeNode 12 85 16 [1,7,5,15,3,14,2,9,0,6,4] [] [] t208540 = true := by
  decide +kernel
def t208539 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208539_ok : checkTreeNode 12 85 16 [1,7,5,0,3,14,2,9,0,6,4] [15] [] t208539 = true := by
  decide +kernel
def t202565 : CertTree := (.conflictDup 1 4 7 11)
theorem t202565_ok : checkTreeNode 12 85 15 [1,7,12,10,3,0,2,14,6,5,4] [] [] t202565 = true := by
  decide +kernel
def t202564 : CertTree := (.conflictDup 1 3 4 7)
theorem t202564_ok : checkTreeNode 12 85 15 [1,7,12,10,3,14,2,0,6,5,4] [] [] t202564 = true := by
  decide +kernel
def t202563 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202563_ok : checkTreeNode 12 85 15 [1,7,12,10,3,0,2,0,6,5,4] [14] [] t202563 = true := by
  decide +kernel
def t202562 : CertTree := (.conflictDup 1 4 7 11)
theorem t202562_ok : checkTreeNode 12 85 15 [1,7,13,9,3,0,2,14,5,6,4] [] [] t202562 = true := by
  decide +kernel
def t202561 : CertTree := (.advance 8 11 t208542)
theorem t202561_ok : checkTreeNode 12 85 15 [1,7,13,9,3,14,2,0,5,6,4] [] [] t202561 = true := by
  dsimp only [t202561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208542_ok]
  decide +kernel
def t202560 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t202560_ok : checkTreeNode 12 85 15 [1,7,13,9,3,0,2,0,5,6,4] [14] [] t202560 = true := by
  decide +kernel
def t202559 : CertTree := (.dual 10 [(1,p 0x44831478a41852082902)] [])
theorem t202559_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,2,9,14,6,4] [] [] t202559 = true := by
  decide +kernel
def t202558 : CertTree := (.branch false t208539 [(3,t208540),(8,t208541)])
theorem t202558_ok : checkTreeNode 12 85 15 [1,7,5,0,3,14,2,9,0,6,4] [] [] t202558 = true := by
  dsimp only [t202558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208539_ok,t208540_ok,t208541_ok]
  decide +kernel
def t202557 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t202557_ok : checkTreeNode 12 85 15 [1,7,5,14,3,0,2,9,0,6,4] [] [] t202557 = true := by
  decide +kernel
def t202556 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t202556_ok : checkTreeNode 12 85 15 [1,7,5,0,3,0,2,9,0,6,4] [14] [] t202556 = true := by
  decide +kernel
def t189016 : CertTree := (.branch false t202563 [(5,t202564),(7,t202565)])
theorem t189016_ok : checkTreeNode 12 85 14 [1,7,12,10,3,0,2,0,6,5,4] [] [] t189016 = true := by
  dsimp only [t189016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202563_ok,t202564_ok,t202565_ok]
  decide +kernel
def t189015 : CertTree := (.conflictDup 4 6 8 10)
theorem t189015_ok : checkTreeNode 12 85 14 [1,6,8,0,3,13,2,10,11,5,4] [] [] t189015 = true := by
  decide +kernel
def t189014 : CertTree := (.conflictDup 3 5 8 10)
theorem t189014_ok : checkTreeNode 12 85 14 [1,6,8,13,3,0,2,10,11,5,4] [] [] t189014 = true := by
  decide +kernel
def t189013 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189013_ok : checkTreeNode 12 85 14 [1,6,8,0,3,0,2,10,11,5,4] [13] [] t189013 = true := by
  decide +kernel
def t189012 : CertTree := (.conflictDup 6 8 8 11)
theorem t189012_ok : checkTreeNode 12 85 14 [1,7,0,9,3,0,2,13,5,6,4] [] [] t189012 = true := by
  decide +kernel
def t189011 : CertTree := (.conflictDup 5 7 8 11)
theorem t189011_ok : checkTreeNode 12 85 14 [1,7,0,9,3,13,2,0,5,6,4] [] [] t189011 = true := by
  decide +kernel
def t189010 : CertTree := (.branch false t202560 [(5,t202561),(7,t202562)])
theorem t189010_ok : checkTreeNode 12 85 14 [1,7,13,9,3,0,2,0,5,6,4] [] [] t189010 = true := by
  dsimp only [t189010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202560_ok,t202561_ok,t202562_ok]
  decide +kernel
def t189009 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t189009_ok : checkTreeNode 12 85 14 [1,7,0,9,3,0,2,0,5,6,4] [13] [] t189009 = true := by
  decide +kernel
def t189008 : CertTree := (.branch false t202556 [(3,t202557),(5,t202558),(8,t202559)])
theorem t189008_ok : checkTreeNode 12 85 14 [1,7,5,0,3,0,2,9,0,6,4] [] [] t189008 = true := by
  dsimp only [t189008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202556_ok,t202557_ok,t202558_ok,t202559_ok]
  decide +kernel
def t162424 : CertTree := (.dual 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] [])
theorem t162424_ok : checkTreeNode 12 85 13 [1,7,0,10,3,0,2,12,6,5,4] [] [] t162424 = true := by
  decide +kernel
def t162423 : CertTree := (.conflictDup 4 6 8 11)
theorem t162423_ok : checkTreeNode 12 85 13 [1,7,0,10,3,12,2,0,6,5,4] [] [] t162423 = true := by
  decide +kernel
def t162422 : CertTree := (.advance 3 5 t189016)
theorem t162422_ok : checkTreeNode 12 85 13 [1,7,12,10,3,0,2,0,6,5,4] [] [] t162422 = true := by
  dsimp only [t162422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189016_ok]
  decide +kernel
def t162421 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162421_ok : checkTreeNode 12 85 13 [1,7,0,10,3,0,2,0,6,5,4] [12] [] t162421 = true := by
  decide +kernel
def t162420 : CertTree := (.conflictDup 0 3 7 9)
theorem t162420_ok : checkTreeNode 12 85 13 [1,7,10,0,3,0,2,12,6,5,4] [] [] t162420 = true := by
  decide +kernel
def t162419 : CertTree := (.conflictDup 4 6 8 11)
theorem t162419_ok : checkTreeNode 12 85 13 [1,7,10,0,3,12,2,0,6,5,4] [] [] t162419 = true := by
  decide +kernel
def t162418 : CertTree := (.conflictDup 3 5 8 11)
theorem t162418_ok : checkTreeNode 12 85 13 [1,7,10,12,3,0,2,0,6,5,4] [] [] t162418 = true := by
  decide +kernel
def t162417 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162417_ok : checkTreeNode 12 85 13 [1,7,10,0,3,0,2,0,6,5,4] [12] [] t162417 = true := by
  decide +kernel
def t162416 : CertTree := (.conflictDup 1 3 8 10)
theorem t162416_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,2,8,12,5,4] [] [] t162416 = true := by
  decide +kernel
def t162415 : CertTree := (.conflictDup 1 3 4 7)
theorem t162415_ok : checkTreeNode 12 85 13 [1,6,11,0,3,12,2,8,0,5,4] [] [] t162415 = true := by
  decide +kernel
def t162414 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t162414_ok : checkTreeNode 12 85 13 [1,6,11,12,3,0,2,8,0,5,4] [] [] t162414 = true := by
  decide +kernel
def t162413 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162413_ok : checkTreeNode 12 85 13 [1,6,11,0,3,0,2,8,0,5,4] [12] [] t162413 = true := by
  decide +kernel
def t162412 : CertTree := (.dual 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] [])
theorem t162412_ok : checkTreeNode 12 85 13 [1,6,0,8,3,0,2,12,10,5,4] [] [] t162412 = true := by
  decide +kernel
def t162411 : CertTree := (.conflictDup 4 6 8 10)
theorem t162411_ok : checkTreeNode 12 85 13 [1,6,0,8,3,12,2,0,10,5,4] [] [] t162411 = true := by
  decide +kernel
def t162410 : CertTree := (.conflictDup 0 3 8 11)
theorem t162410_ok : checkTreeNode 12 85 13 [1,6,12,8,3,0,2,0,10,5,4] [] [] t162410 = true := by
  decide +kernel
def t162409 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162409_ok : checkTreeNode 12 85 13 [1,6,0,8,3,0,2,0,10,5,4] [12] [] t162409 = true := by
  decide +kernel
def t162408 : CertTree := (.branch false t189013 [(3,t189014),(5,t189015)])
theorem t162408_ok : checkTreeNode 12 85 13 [1,6,8,0,3,0,2,10,11,5,4] [] [] t162408 = true := by
  dsimp only [t162408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189013_ok,t189014_ok,t189015_ok]
  decide +kernel
def t162407 : CertTree := (.branch false t189009 [(2,t189010),(5,t189011),(7,t189012)])
theorem t162407_ok : checkTreeNode 12 85 13 [1,7,0,9,3,0,2,0,5,6,4] [] [] t162407 = true := by
  dsimp only [t162407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189009_ok,t189010_ok,t189011_ok,t189012_ok]
  decide +kernel
def t162406 : CertTree := (.advance 0 3 t189008)
theorem t162406_ok : checkTreeNode 12 85 13 [1,7,5,0,3,0,2,9,0,6,4] [] [] t162406 = true := by
  dsimp only [t162406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189008_ok]
  decide +kernel
def t124456 : CertTree := (.branch false t162421 [(2,t162422),(5,t162423),(7,t162424)])
theorem t124456_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,2,0,6,5,4] [] [] t124456 = true := by
  dsimp only [t124456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162421_ok,t162422_ok,t162423_ok,t162424_ok]
  decide +kernel
def t124455 : CertTree := (.branch false t162417 [(3,t162418),(5,t162419),(7,t162420)])
theorem t124455_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,2,0,6,5,4] [] [] t124455 = true := by
  dsimp only [t124455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162417_ok,t162418_ok,t162419_ok,t162420_ok]
  decide +kernel
def t124454 : CertTree := (.conflictDup 1 3 6 8)
theorem t124454_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,2,11,10,5,4] [] [] t124454 = true := by
  decide +kernel
def t124453 : CertTree := (.conflictDup 1 3 5 7)
theorem t124453_ok : checkTreeNode 12 85 12 [1,7,6,0,3,11,2,0,10,5,4] [] [] t124453 = true := by
  decide +kernel
def t124452 : CertTree := (.conflictDup 0 3 3 5)
theorem t124452_ok : checkTreeNode 12 85 12 [1,7,6,11,3,0,2,0,10,5,4] [] [] t124452 = true := by
  decide +kernel
def t124451 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124451_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,2,0,10,5,4] [11] [] t124451 = true := by
  decide +kernel
def t124450 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t124450_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,2,10,11,5,4] [] [] t124450 = true := by
  decide +kernel
def t124449 : CertTree := (.conflictDup 1 3 5 7)
theorem t124449_ok : checkTreeNode 12 85 12 [1,7,6,0,3,11,2,10,0,5,4] [] [] t124449 = true := by
  decide +kernel
def t124448 : CertTree := (.conflictDup 0 3 3 5)
theorem t124448_ok : checkTreeNode 12 85 12 [1,7,6,11,3,0,2,10,0,5,4] [] [] t124448 = true := by
  decide +kernel
def t124447 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124447_ok : checkTreeNode 12 85 12 [1,7,6,0,3,0,2,10,0,5,4] [11] [] t124447 = true := by
  decide +kernel
def t124446 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t124446_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,2,8,11,5,4] [] [] t124446 = true := by
  decide +kernel
def t124445 : CertTree := (.dual 73 [(1,p 0x5cb4a05a4e2d2616929144718838c2),(3,p 0x5cb4a05a4e2d261492913c518828c2),(8,p 0x14948b1c318818c2)] [])
theorem t124445_ok : checkTreeNode 12 85 12 [1,6,0,0,3,11,2,8,0,5,4] [] [] t124445 = true := by
  decide +kernel
def t124444 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t124444_ok : checkTreeNode 12 85 12 [1,6,0,11,3,0,2,8,0,5,4] [] [] t124444 = true := by
  decide +kernel
def t124443 : CertTree := (.branch false t162413 [(3,t162414),(5,t162415),(8,t162416)])
theorem t124443_ok : checkTreeNode 12 85 12 [1,6,11,0,3,0,2,8,0,5,4] [] [] t124443 = true := by
  dsimp only [t124443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162413_ok,t162414_ok,t162415_ok,t162416_ok]
  decide +kernel
def t124442 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124442_ok : checkTreeNode 12 85 12 [1,6,0,0,3,0,2,8,0,5,4] [11] [] t124442 = true := by
  decide +kernel
def t124441 : CertTree := (.branch false t162409 [(2,t162410),(5,t162411),(7,t162412)])
theorem t124441_ok : checkTreeNode 12 85 12 [1,6,0,8,3,0,2,0,10,5,4] [] [] t124441 = true := by
  dsimp only [t124441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162409_ok,t162410_ok,t162411_ok,t162412_ok]
  decide +kernel
def t124440 : CertTree := (.advance 6 8 t162408)
theorem t124440_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,2,10,11,5,4] [] [] t124440 = true := by
  dsimp only [t124440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162408_ok]
  decide +kernel
def t124439 : CertTree := (.conflictDup 1 3 4 6)
theorem t124439_ok : checkTreeNode 12 85 12 [1,6,8,0,3,11,2,10,0,5,4] [] [] t124439 = true := by
  decide +kernel
def t124438 : CertTree := (.conflictDup 1 3 3 5)
theorem t124438_ok : checkTreeNode 12 85 12 [1,6,8,11,3,0,2,10,0,5,4] [] [] t124438 = true := by
  decide +kernel
def t124437 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124437_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,2,10,0,5,4] [11] [] t124437 = true := by
  decide +kernel
def t124436 : CertTree := (.advance 3 5 t162407)
theorem t124436_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,2,0,5,6,4] [] [] t124436 = true := by
  dsimp only [t124436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162407_ok]
  decide +kernel
def t124435 : CertTree := (.advance 1 3 t162406)
theorem t124435_ok : checkTreeNode 12 85 12 [1,7,5,0,3,0,2,9,0,6,4] [] [] t124435 = true := by
  dsimp only [t124435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162406_ok]
  decide +kernel
def t87483 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87483_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,2,10,6,5,4] [] [] t87483 = true := by
  decide +kernel
def t87482 : CertTree := (.conflictDup 4 7 8 11)
theorem t87482_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,2,0,6,5,4] [] [] t87482 = true := by
  decide +kernel
def t87481 : CertTree := (.advance 8 10 t124456)
theorem t87481_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,2,0,6,5,4] [] [] t87481 = true := by
  dsimp only [t87481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124456_ok]
  decide +kernel
def t87480 : CertTree := (.advance 8 10 t124455)
theorem t87480_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,2,0,6,5,4] [] [] t87480 = true := by
  dsimp only [t87480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124455_ok]
  decide +kernel
def t87479 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87479_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,2,0,6,5,4] [10] [] t87479 = true := by
  decide +kernel
def t87478 : CertTree := (.branch false t124451 [(3,t124452),(5,t124453),(7,t124454)])
theorem t87478_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,2,0,10,5,4] [] [] t87478 = true := by
  dsimp only [t87478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124451_ok,t124452_ok,t124453_ok,t124454_ok]
  decide +kernel
def t87477 : CertTree := (.branch false t124447 [(3,t124448),(5,t124449),(8,t124450)])
theorem t87477_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,2,10,0,5,4] [] [] t87477 = true := by
  dsimp only [t87477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124447_ok,t124448_ok,t124449_ok,t124450_ok]
  decide +kernel
def t87476 : CertTree := (.conflictDup 1 3 4 6)
theorem t87476_ok : checkTreeNode 12 85 11 [1,7,6,0,3,10,2,0,0,5,4] [] [] t87476 = true := by
  decide +kernel
def t87475 : CertTree := (.conflictDup 1 3 3 5)
theorem t87475_ok : checkTreeNode 12 85 11 [1,7,6,10,3,0,2,0,0,5,4] [] [] t87475 = true := by
  decide +kernel
def t87474 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87474_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,2,0,0,5,4] [10] [] t87474 = true := by
  decide +kernel
def t87473 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t87473_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,2,10,8,5,4] [] [] t87473 = true := by
  decide +kernel
def t87472 : CertTree := (.conflictDup 4 6 8 10)
theorem t87472_ok : checkTreeNode 12 85 11 [1,6,0,0,3,10,2,0,8,5,4] [] [] t87472 = true := by
  decide +kernel
def t87471 : CertTree := (.conflictDup 3 5 8 10)
theorem t87471_ok : checkTreeNode 12 85 11 [1,6,0,10,3,0,2,0,8,5,4] [] [] t87471 = true := by
  decide +kernel
def t87470 : CertTree := (.conflictDup 0 3 8 11)
theorem t87470_ok : checkTreeNode 12 85 11 [1,6,10,0,3,0,2,0,8,5,4] [] [] t87470 = true := by
  decide +kernel
def t87469 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87469_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,2,0,8,5,4] [10] [] t87469 = true := by
  decide +kernel
def t87468 : CertTree := (.branch false t124442 [(2,t124443),(3,t124444),(5,t124445),(8,t124446)])
theorem t87468_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,2,8,0,5,4] [] [] t87468 = true := by
  dsimp only [t87468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124442_ok,t124443_ok,t124444_ok,t124445_ok,t124446_ok]
  decide +kernel
def t87467 : CertTree := (.advance 3 5 t124441)
theorem t87467_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,2,0,10,5,4] [] [] t87467 = true := by
  dsimp only [t87467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124441_ok]
  decide +kernel
def t87466 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87466_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,2,10,0,5,4] [] [] t87466 = true := by
  decide +kernel
def t87465 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t87465_ok : checkTreeNode 12 85 11 [1,6,0,8,3,10,2,0,0,5,4] [] [] t87465 = true := by
  decide +kernel
def t87464 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87464_ok : checkTreeNode 12 85 11 [1,6,10,8,3,0,2,0,0,5,4] [] [] t87464 = true := by
  decide +kernel
def t87463 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87463_ok : checkTreeNode 12 85 11 [1,6,0,8,3,0,2,0,0,5,4] [10] [] t87463 = true := by
  decide +kernel
def t87462 : CertTree := (.conflictDup 0 3 8 10)
theorem t87462_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,2,0,10,5,4] [] [] t87462 = true := by
  decide +kernel
def t87461 : CertTree := (.branch false t124437 [(3,t124438),(5,t124439),(8,t124440)])
theorem t87461_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,2,10,0,5,4] [] [] t87461 = true := by
  dsimp only [t87461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124437_ok,t124438_ok,t124439_ok,t124440_ok]
  decide +kernel
def t87460 : CertTree := (.conflictDup 0 3 4 7)
theorem t87460_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,2,0,0,5,4] [] [] t87460 = true := by
  decide +kernel
def t87459 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87459_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,2,0,0,5,4] [] [] t87459 = true := by
  decide +kernel
def t87458 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87458_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,2,0,0,5,4] [10] [] t87458 = true := by
  decide +kernel
def t87457 : CertTree := (.advance 8 10 t124436)
theorem t87457_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,2,0,5,6,4] [] [] t87457 = true := by
  dsimp only [t87457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124436_ok]
  decide +kernel
def t87456 : CertTree := (.advance 6 8 t124435)
theorem t87456_ok : checkTreeNode 12 85 11 [1,7,5,0,3,0,2,9,0,6,4] [] [] t87456 = true := by
  dsimp only [t87456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124435_ok]
  decide +kernel
def t51576 : CertTree := (.branch false t87479 [(2,t87480),(3,t87481),(5,t87482),(7,t87483)])
theorem t51576_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,2,0,6,5,4] [] [] t51576 = true := by
  dsimp only [t51576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87479_ok,t87480_ok,t87481_ok,t87482_ok,t87483_ok]
  decide +kernel
def t51575 : CertTree := (.branch false t87474 [(3,t87475),(5,t87476),(7,t87477),(8,t87478)])
theorem t51575_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,2,0,0,5,4] [] [] t51575 = true := by
  dsimp only [t51575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87474_ok,t87475_ok,t87476_ok,t87477_ok,t87478_ok]
  decide +kernel
def t51574 : CertTree := (.branch false t87469 [(2,t87470),(3,t87471),(5,t87472),(7,t87473)])
theorem t51574_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,2,0,8,5,4] [] [] t51574 = true := by
  dsimp only [t51574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87469_ok,t87470_ok,t87471_ok,t87472_ok,t87473_ok]
  decide +kernel
def t51573 : CertTree := (.advance 6 8 t87468)
theorem t51573_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,2,8,0,5,4] [] [] t51573 = true := by
  dsimp only [t51573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87468_ok]
  decide +kernel
def t51572 : CertTree := (.branch false t87463 [(2,t87464),(5,t87465),(7,t87466),(8,t87467)])
theorem t51572_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,2,0,0,5,4] [] [] t51572 = true := by
  dsimp only [t51572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87463_ok,t87464_ok,t87465_ok,t87466_ok,t87467_ok]
  decide +kernel
def t51571 : CertTree := (.branch false t87458 [(3,t87459),(5,t87460),(7,t87461),(8,t87462)])
theorem t51571_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,2,0,0,5,4] [] [] t51571 = true := by
  dsimp only [t51571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87458_ok,t87459_ok,t87460_ok,t87461_ok,t87462_ok]
  decide +kernel
def t51570 : CertTree := (.conflictDup 6 8 8 10)
theorem t51570_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,2,9,5,6,4] [] [] t51570 = true := by
  decide +kernel
def t51569 : CertTree := (.conflictDup 5 7 8 10)
theorem t51569_ok : checkTreeNode 12 85 10 [1,7,0,0,3,9,2,0,5,6,4] [] [] t51569 = true := by
  decide +kernel
def t51568 : CertTree := (.advance 9 11 t87457)
theorem t51568_ok : checkTreeNode 12 85 10 [1,7,0,9,3,0,2,0,5,6,4] [] [] t51568 = true := by
  dsimp only [t51568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87457_ok]
  decide +kernel
def t51567 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t51567_ok : checkTreeNode 12 85 10 [1,7,9,0,3,0,2,0,5,6,4] [] [] t51567 = true := by
  decide +kernel
def t51566 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51566_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,2,0,5,6,4] [9] [] t51566 = true := by
  decide +kernel
def t51565 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51565_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,2,9,5,8,4] [] [] t51565 = true := by
  decide +kernel
def t51564 : CertTree := (.conflictDup 4 6 9 11)
theorem t51564_ok : checkTreeNode 12 85 10 [1,6,0,0,3,9,2,0,5,8,4] [] [] t51564 = true := by
  decide +kernel
def t51563 : CertTree := (.conflictDup 3 5 9 11)
theorem t51563_ok : checkTreeNode 12 85 10 [1,6,0,9,3,0,2,0,5,8,4] [] [] t51563 = true := by
  decide +kernel
def t51562 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t51562_ok : checkTreeNode 12 85 10 [1,6,9,0,3,0,2,0,5,8,4] [] [] t51562 = true := by
  decide +kernel
def t51561 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51561_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,2,0,5,8,4] [9] [] t51561 = true := by
  decide +kernel
def t51560 : CertTree := (.dual 4 [(1,p 0x992838f1cc5162906)] [])
theorem t51560_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,2,0,9,6,4] [] [] t51560 = true := by
  decide +kernel
def t51559 : CertTree := (.advance 9 11 t87456)
theorem t51559_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,2,9,0,6,4] [] [] t51559 = true := by
  dsimp only [t51559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87456_ok]
  decide +kernel
def t51558 : CertTree := (.conflictDup 1 3 4 6)
theorem t51558_ok : checkTreeNode 12 85 10 [1,7,5,0,3,9,2,0,0,6,4] [] [] t51558 = true := by
  decide +kernel
def t51557 : CertTree := (.conflictDup 1 3 3 5)
theorem t51557_ok : checkTreeNode 12 85 10 [1,7,5,9,3,0,2,0,0,6,4] [] [] t51557 = true := by
  decide +kernel
def t51556 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t51556_ok : checkTreeNode 12 85 10 [1,7,5,0,3,0,2,0,0,6,4] [9] [] t51556 = true := by
  decide +kernel
def t27072 : CertTree := (.advance 9 11 t51576)
theorem t27072_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,2,0,6,5,4] [] [] t27072 = true := by
  dsimp only [t27072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51576_ok]
  decide +kernel
def t27071 : CertTree := (.advance 9 11 t51575)
theorem t27071_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,2,0,0,5,4] [] [] t27071 = true := by
  dsimp only [t27071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51575_ok]
  decide +kernel
def t27070 : CertTree := (.advance 9 11 t51574)
theorem t27070_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,0,8,5,4] [] [] t27070 = true := by
  dsimp only [t27070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51574_ok]
  decide +kernel
def t27069 : CertTree := (.advance 9 11 t51573)
theorem t27069_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,8,0,5,4] [] [] t27069 = true := by
  dsimp only [t27069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51573_ok]
  decide +kernel
def t27068 : CertTree := (.dual 10007 [(455,p 0xbae5a0e2d061482913c718838c2),(303,p 0x5d3210710830b1c318818c2),(757,p 0x2e890838b1c318818c2),(152,p 0x94a42108)] [])
theorem t27068_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,2,0,0,5,4] [] [] t27068 = true := by
  decide +kernel
def t27067 : CertTree := (.advance 9 11 t51572)
theorem t27067_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,2,0,0,5,4] [] [] t27067 = true := by
  dsimp only [t27067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51572_ok]
  decide +kernel
def t27066 : CertTree := (.advance 9 11 t51571)
theorem t27066_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,2,0,0,5,4] [] [] t27066 = true := by
  dsimp only [t27066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51571_ok]
  decide +kernel
def t27065 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27065_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,0,0,5,4] [8] [] t27065 = true := by
  decide +kernel
def t27064 : CertTree := (.branch false t51566 [(2,t51567),(3,t51568),(5,t51569),(7,t51570)])
theorem t27064_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,2,0,5,6,4] [] [] t27064 = true := by
  dsimp only [t27064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51566_ok,t51567_ok,t51568_ok,t51569_ok,t51570_ok]
  decide +kernel
def t27063 : CertTree := (.branch false t51561 [(2,t51562),(3,t51563),(5,t51564),(7,t51565)])
theorem t27063_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,0,5,8,4] [] [] t27063 = true := by
  dsimp only [t27063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51561_ok,t51562_ok,t51563_ok,t51564_ok,t51565_ok]
  decide +kernel
def t27062 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t27062_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,8,5,0,4] [] [] t27062 = true := by
  decide +kernel
def t27061 : CertTree := (.dual 10004 [(392,p 0x172d492e5a0e2d061482933c718838c2),(66,p 0x172d492e5a0e290612828f24418820c2),(1241,p 0x5cb524890838b1c318818c2)] [])
theorem t27061_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,2,0,5,0,4] [] [] t27061 = true := by
  decide +kernel
def t27060 : CertTree := (.dual 25 [(2,p 0x172d492e520e4c831439882c518828c2),(1,p 0x172d49264a0e44731439882c418820c2)] [])
theorem t27060_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,2,0,5,0,4] [] [] t27060 = true := by
  decide +kernel
def t27059 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t27059_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,2,0,5,0,4] [] [] t27059 = true := by
  decide +kernel
def t27058 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27058_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,0,5,0,4] [8] [] t27058 = true := by
  decide +kernel
def t27057 : CertTree := (.branch false t51556 [(3,t51557),(5,t51558),(7,t51559),(8,t51560)])
theorem t27057_ok : checkTreeNode 12 85 9 [1,7,5,0,3,0,2,0,0,6,4] [] [] t27057 = true := by
  dsimp only [t27057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51556_ok,t51557_ok,t51558_ok,t51559_ok,t51560_ok]
  decide +kernel
def t27056 : CertTree := (.conflictDup 0 3 9 11)
theorem t27056_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,2,0,0,8,4] [] [] t27056 = true := by
  decide +kernel
def t27055 : CertTree := (.dual 4 [(1,p 0x5cb524992838f1cc5162906)] [])
theorem t27055_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,2,0,8,0,4] [] [] t27055 = true := by
  decide +kernel
def t27054 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4c931478c41852082902)] [])
theorem t27054_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,2,8,0,0,4] [] [] t27054 = true := by
  decide +kernel
def t27053 : CertTree := (.conflictDup 1 3 4 6)
theorem t27053_ok : checkTreeNode 12 85 9 [1,6,5,0,3,8,2,0,0,0,4] [] [] t27053 = true := by
  decide +kernel
def t27052 : CertTree := (.conflictDup 1 3 3 5)
theorem t27052_ok : checkTreeNode 12 85 9 [1,6,5,8,3,0,2,0,0,0,4] [] [] t27052 = true := by
  decide +kernel
def t27051 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27051_ok : checkTreeNode 12 85 9 [1,6,5,0,3,0,2,0,0,0,4] [8] [] t27051 = true := by
  decide +kernel
def t13535 : CertTree := (.conflictDup 6 8 9 11)
theorem t13535_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,2,7,6,5,4] [] [] t13535 = true := by
  decide +kernel
def t13534 : CertTree := (.conflictDup 5 7 9 11)
theorem t13534_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,2,0,6,5,4] [] [] t13534 = true := by
  decide +kernel
def t13533 : CertTree := (.dual 10002 [(968,p 0x5cb41c89062873106962882),(322,p 0x42103c731438a1082),(807,p 0xa1082)] [])
theorem t13533_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,2,0,6,5,4] [] [] t13533 = true := by
  decide +kernel
def t13532 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13532_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,2,0,6,5,4] [] [] t13532 = true := by
  decide +kernel
def t13531 : CertTree := (.advance 0 2 t27072)
theorem t13531_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,2,0,6,5,4] [] [] t13531 = true := by
  dsimp only [t13531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27072_ok]
  decide +kernel
def t13530 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13530_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,2,0,6,5,4] [7] [] t13530 = true := by
  decide +kernel
def t13529 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13529_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,2,0,7,5,4] [] [] t13529 = true := by
  decide +kernel
def t13528 : CertTree := (.conflictDup 6 8 9 11)
theorem t13528_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,2,7,0,5,4] [] [] t13528 = true := by
  decide +kernel
def t13527 : CertTree := (.conflictDup 5 7 9 11)
theorem t13527_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,2,0,0,5,4] [] [] t13527 = true := by
  decide +kernel
def t13526 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13526_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,2,0,0,5,4] [] [] t13526 = true := by
  decide +kernel
def t13525 : CertTree := (.advance 0 2 t27071)
theorem t13525_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,2,0,0,5,4] [] [] t13525 = true := by
  dsimp only [t13525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27071_ok]
  decide +kernel
def t13524 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13524_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,2,0,0,5,4] [7] [] t13524 = true := by
  decide +kernel
def t13523 : CertTree := (.branch false t27065 [(2,t27066),(3,t27067),(5,t27068),(7,t27069),(8,t27070)])
theorem t13523_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,2,0,0,5,4] [] [] t13523 = true := by
  dsimp only [t13523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27065_ok,t27066_ok,t27067_ok,t27068_ok,t27069_ok,t27070_ok]
  decide +kernel
def t13522 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t13522_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,2,7,5,6,4] [] [] t13522 = true := by
  decide +kernel
def t13521 : CertTree := (.conflictDup 4 6 9 11)
theorem t13521_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,2,0,5,6,4] [] [] t13521 = true := by
  decide +kernel
def t13520 : CertTree := (.conflictDup 3 5 9 11)
theorem t13520_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,2,0,5,6,4] [] [] t13520 = true := by
  decide +kernel
def t13519 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13519_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,2,0,5,6,4] [] [] t13519 = true := by
  decide +kernel
def t13518 : CertTree := (.advance 0 2 t27064)
theorem t13518_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,2,0,5,6,4] [] [] t13518 = true := by
  dsimp only [t13518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27064_ok]
  decide +kernel
def t13517 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13517_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,2,0,5,6,4] [7] [] t13517 = true := by
  decide +kernel
def t13516 : CertTree := (.branch false t27058 [(2,t27059),(3,t27060),(5,t27061),(7,t27062),(9,t27063)])
theorem t13516_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,2,0,5,0,4] [] [] t13516 = true := by
  dsimp only [t13516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27058_ok,t27059_ok,t27060_ok,t27061_ok,t27062_ok,t27063_ok]
  decide +kernel
def t13515 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13515_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,2,0,7,6,4] [] [] t13515 = true := by
  decide +kernel
def t13514 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t13514_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,2,7,0,6,4] [] [] t13514 = true := by
  decide +kernel
def t13513 : CertTree := (.conflictDup 4 6 9 11)
theorem t13513_ok : checkTreeNode 12 85 8 [1,0,5,0,3,7,2,0,0,6,4] [] [] t13513 = true := by
  decide +kernel
def t13512 : CertTree := (.conflictDup 3 5 9 11)
theorem t13512_ok : checkTreeNode 12 85 8 [1,0,5,7,3,0,2,0,0,6,4] [] [] t13512 = true := by
  decide +kernel
def t13511 : CertTree := (.advance 0 2 t27057)
theorem t13511_ok : checkTreeNode 12 85 8 [1,7,5,0,3,0,2,0,0,6,4] [] [] t13511 = true := by
  dsimp only [t13511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27057_ok]
  decide +kernel
def t13510 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13510_ok : checkTreeNode 12 85 8 [1,0,5,0,3,0,2,0,0,6,4] [7] [] t13510 = true := by
  decide +kernel
def t13509 : CertTree := (.branch false t27051 [(3,t27052),(5,t27053),(7,t27054),(8,t27055),(9,t27056)])
theorem t13509_ok : checkTreeNode 12 85 8 [1,6,5,0,3,0,2,0,0,0,4] [] [] t13509 = true := by
  dsimp only [t13509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27051_ok,t27052_ok,t27053_ok,t27054_ok,t27055_ok,t27056_ok]
  decide +kernel
def t6049 : CertTree := (.branch false t13530 [(1,t13531),(2,t13532),(3,t13533),(5,t13534),(7,t13535)])
theorem t6049_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,0,6,5,4] [] [] t6049 = true := by
  dsimp only [t6049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13530_ok,t13531_ok,t13532_ok,t13533_ok,t13534_ok,t13535_ok]
  decide +kernel
def t6048 : CertTree := (.dual 10002 [(152,p 0x172d2816939728c5227962882),(303,p 0x172d2816939324c51e6962882),(151,p 0x172d2816939320c51e6962882),(303,p 0x172d2816939320c51e5962882),(1061,p 0x38a1082)] [])
theorem t6048_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,6,0,5,4] [] [] t6048 = true := by
  decide +kernel
def t6047 : CertTree := (.conflictDup 4 6 9 11)
theorem t6047_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,2,0,0,5,4] [] [] t6047 = true := by
  decide +kernel
def t6046 : CertTree := (.conflictDup 3 5 9 11)
theorem t6046_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,2,0,0,5,4] [] [] t6046 = true := by
  decide +kernel
def t6045 : CertTree := (.branch false t13524 [(1,t13525),(3,t13526),(5,t13527),(7,t13528),(8,t13529)])
theorem t6045_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,2,0,0,5,4] [] [] t6045 = true := by
  dsimp only [t6045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13524_ok,t13525_ok,t13526_ok,t13527_ok,t13528_ok,t13529_ok]
  decide +kernel
def t6044 : CertTree := (.advance 0 2 t13523)
theorem t6044_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,2,0,0,5,4] [] [] t6044 = true := by
  dsimp only [t6044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13523_ok]
  decide +kernel
def t6043 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6043_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,0,0,5,4] [6] [] t6043 = true := by
  decide +kernel
def t6042 : CertTree := (.branch false t13517 [(1,t13518),(2,t13519),(3,t13520),(5,t13521),(7,t13522)])
theorem t6042_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,0,5,6,4] [] [] t6042 = true := by
  dsimp only [t6042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13517_ok,t13518_ok,t13519_ok,t13520_ok,t13521_ok,t13522_ok]
  decide +kernel
def t6041 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6041_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,6,5,0,4] [] [] t6041 = true := by
  decide +kernel
def t6040 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t6040_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,2,0,5,0,4] [] [] t6040 = true := by
  decide +kernel
def t6039 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t6039_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,2,0,5,0,4] [] [] t6039 = true := by
  decide +kernel
def t6038 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6038_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,2,0,5,0,4] [] [] t6038 = true := by
  decide +kernel
def t6037 : CertTree := (.advance 0 2 t13516)
theorem t6037_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,2,0,5,0,4] [] [] t6037 = true := by
  dsimp only [t6037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13516_ok]
  decide +kernel
def t6036 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6036_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,0,5,0,4] [6] [] t6036 = true := by
  decide +kernel
def t6035 : CertTree := (.branch false t13510 [(1,t13511),(3,t13512),(5,t13513),(7,t13514),(8,t13515)])
theorem t6035_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,2,0,0,6,4] [] [] t6035 = true := by
  dsimp only [t6035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13510_ok,t13511_ok,t13512_ok,t13513_ok,t13514_ok,t13515_ok]
  decide +kernel
def t6034 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6034_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,2,0,6,0,4] [] [] t6034 = true := by
  decide +kernel
def t6033 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t6033_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,2,6,0,0,4] [] [] t6033 = true := by
  decide +kernel
def t6032 : CertTree := (.dual 10000 [(511,p 0x2ebae5a0e2d0610828f1c831a3082),(57,p 0x2ebae5a0e2d0610828f1483122082),(227,p 0x175d321071083091083121882),(569,p 0x175d1210710830910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t6032_ok : checkTreeNode 12 85 7 [1,0,5,0,3,6,2,0,0,0,4] [] [] t6032 = true := by
  decide +kernel
def t6031 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t6031_ok : checkTreeNode 12 85 7 [1,0,5,6,3,0,2,0,0,0,4] [] [] t6031 = true := by
  decide +kernel
def t6030 : CertTree := (.advance 0 2 t13509)
theorem t6030_ok : checkTreeNode 12 85 7 [1,6,5,0,3,0,2,0,0,0,4] [] [] t6030 = true := by
  dsimp only [t6030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13509_ok]
  decide +kernel
def t6029 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6029_ok : checkTreeNode 12 85 7 [1,0,5,0,3,0,2,0,0,0,4] [6] [] t6029 = true := by
  decide +kernel
def t2243 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e6962882),(1,p 0xb96a49725072279a5922082),(2,p 0xb96a49721072279a4922082),(3,p 0xb96a49121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2243_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,3,0,4] [5] [] t2243 = true := by
  decide +kernel
def t2241 : CertTree := (.branch false t6043 [(1,t6044),(2,t6045),(3,t6046),(5,t6047),(7,t6048),(8,t6049)])
theorem t2241_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,0,0,5,4] [] [] t2241 = true := by
  dsimp only [t2241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6043_ok,t6044_ok,t6045_ok,t6046_ok,t6047_ok,t6048_ok,t6049_ok]
  decide +kernel
def t2240 : CertTree := (.branch false t6036 [(1,t6037),(2,t6038),(3,t6039),(5,t6040),(7,t6041),(9,t6042)])
theorem t2240_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,0,5,0,4] [] [] t2240 = true := by
  dsimp only [t2240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6036_ok,t6037_ok,t6038_ok,t6039_ok,t6040_ok,t6041_ok,t6042_ok]
  decide +kernel
def t2239 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t2239_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,5,0,0,4] [] [] t2239 = true := by
  decide +kernel
def t2238 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2238_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,2,0,0,0,4] [] [] t2238 = true := by
  decide +kernel
def t2237 : CertTree := (.dual 10000 [(75,p 0x5d75cb41c990628831079a3082),(634,p 0x5d75cb41c89062883106962882),(261,p 0x5d75ca41c88e62873106962882),(37,p 0x175c842078e628631048a1082),(336,p 0x2e525218c60a1082),(672,p 0x1725290a1082)] [])
theorem t2237_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,2,0,0,0,4] [] [] t2237 = true := by
  decide +kernel
def t2236 : CertTree := (.branch false t6029 [(1,t6030),(3,t6031),(5,t6032),(7,t6033),(8,t6034),(9,t6035)])
theorem t2236_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,2,0,0,0,4] [] [] t2236 = true := by
  dsimp only [t2236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6029_ok,t6030_ok,t6031_ok,t6032_ok,t6033_ok,t6034_ok,t6035_ok]
  decide +kernel
end Pure12L85
