import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210946 : CertTree := (.conflictDup 6 8 8 11)
theorem t210946_ok : checkTreeNode 12 85 18 [1,3,12,10,11,7,2,17,6,8,5] [] [] t210946 = true := by
  decide +kernel
def t210945 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210945_ok : checkTreeNode 12 85 18 [1,3,12,10,11,7,2,0,6,8,5] [17] [] t210945 = true := by
  decide +kernel
def t210282 : CertTree := (.branch false t210945 [(7,t210946)])
theorem t210282_ok : checkTreeNode 12 85 17 [1,3,12,10,11,7,2,0,6,8,5] [] [] t210282 = true := by
  dsimp only [t210282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210945_ok,t210946_ok]
  decide +kernel
def t208531 : CertTree := (.advance 0 3 t210282)
theorem t208531_ok : checkTreeNode 12 85 16 [1,3,12,10,11,7,2,0,6,8,5] [] [] t208531 = true := by
  dsimp only [t208531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210282_ok]
  decide +kernel
def t202528 : CertTree := (.conflictDup 3 5 7 9)
theorem t202528_ok : checkTreeNode 12 85 15 [1,3,0,11,9,8,2,14,6,7,5] [] [] t202528 = true := by
  decide +kernel
def t202527 : CertTree := (.conflictDup 0 3 8 11)
theorem t202527_ok : checkTreeNode 12 85 15 [1,3,14,11,9,8,2,0,6,7,5] [] [] t202527 = true := by
  decide +kernel
def t202526 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202526_ok : checkTreeNode 12 85 15 [1,3,0,11,9,8,2,0,6,7,5] [14] [] t202526 = true := by
  decide +kernel
def t202525 : CertTree := (.conflictDup 3 5 7 9)
theorem t202525_ok : checkTreeNode 12 85 15 [1,3,0,9,11,8,2,14,6,7,5] [] [] t202525 = true := by
  decide +kernel
def t202524 : CertTree := (.conflictDup 0 3 8 11)
theorem t202524_ok : checkTreeNode 12 85 15 [1,3,14,9,11,8,2,0,6,7,5] [] [] t202524 = true := by
  decide +kernel
def t202523 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202523_ok : checkTreeNode 12 85 15 [1,3,0,9,11,8,2,0,6,7,5] [14] [] t202523 = true := by
  decide +kernel
def t202522 : CertTree := (.advance 1 3 t208531)
theorem t202522_ok : checkTreeNode 12 85 15 [1,3,12,10,11,7,2,0,6,8,5] [] [] t202522 = true := by
  dsimp only [t202522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208531_ok]
  decide +kernel
def t188974 : CertTree := (.branch false t202526 [(2,t202527),(7,t202528)])
theorem t188974_ok : checkTreeNode 12 85 14 [1,3,0,11,9,8,2,0,6,7,5] [] [] t188974 = true := by
  dsimp only [t188974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202526_ok,t202527_ok,t202528_ok]
  decide +kernel
def t188973 : CertTree := (.branch false t202523 [(2,t202524),(7,t202525)])
theorem t188973_ok : checkTreeNode 12 85 14 [1,3,0,9,11,8,2,0,6,7,5] [] [] t188973 = true := by
  dsimp only [t188973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202523_ok,t202524_ok,t202525_ok]
  decide +kernel
def t188972 : CertTree := (.advance 8 10 t202522)
theorem t188972_ok : checkTreeNode 12 85 14 [1,3,12,10,11,7,2,0,6,8,5] [] [] t188972 = true := by
  dsimp only [t188972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202522_ok]
  decide +kernel
def t162336 : CertTree := (.advance 8 10 t188974)
theorem t162336_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,2,0,6,7,5] [] [] t162336 = true := by
  dsimp only [t162336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188974_ok]
  decide +kernel
def t162335 : CertTree := (.advance 8 10 t188973)
theorem t162335_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,2,0,6,7,5] [] [] t162335 = true := by
  dsimp only [t162335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188973_ok]
  decide +kernel
def t162334 : CertTree := (.conflictDup 6 8 8 10)
theorem t162334_ok : checkTreeNode 12 85 13 [1,3,0,10,11,7,2,12,6,8,5] [] [] t162334 = true := by
  decide +kernel
def t162333 : CertTree := (.advance 9 11 t188972)
theorem t162333_ok : checkTreeNode 12 85 13 [1,3,12,10,11,7,2,0,6,8,5] [] [] t162333 = true := by
  dsimp only [t162333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188972_ok]
  decide +kernel
def t162332 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162332_ok : checkTreeNode 12 85 13 [1,3,0,10,11,7,2,0,6,8,5] [12] [] t162332 = true := by
  decide +kernel
def t162331 : CertTree := (.conflictDup 6 8 8 10)
theorem t162331_ok : checkTreeNode 12 85 13 [1,3,0,10,7,9,2,12,6,8,5] [] [] t162331 = true := by
  decide +kernel
def t162330 : CertTree := (.conflictDup 0 3 4 6)
theorem t162330_ok : checkTreeNode 12 85 13 [1,3,12,10,7,9,2,0,6,8,5] [] [] t162330 = true := by
  decide +kernel
def t162329 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162329_ok : checkTreeNode 12 85 13 [1,3,0,10,7,9,2,0,6,8,5] [12] [] t162329 = true := by
  decide +kernel
def t124396 : CertTree := (.conflictDup 6 8 8 10)
theorem t124396_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,2,11,6,7,5] [] [] t124396 = true := by
  decide +kernel
def t124395 : CertTree := (.advance 9 11 t162336)
theorem t124395_ok : checkTreeNode 12 85 12 [1,3,0,11,9,8,2,0,6,7,5] [] [] t124395 = true := by
  dsimp only [t124395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162336_ok]
  decide +kernel
def t124394 : CertTree := (.dual 2 [(2,p 0x84202108)] [])
theorem t124394_ok : checkTreeNode 12 85 12 [1,3,11,0,9,8,2,0,6,7,5] [] [] t124394 = true := by
  decide +kernel
def t124393 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t124393_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,2,0,6,7,5] [11] [] t124393 = true := by
  decide +kernel
def t124392 : CertTree := (.conflictDup 6 8 8 10)
theorem t124392_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,2,11,6,7,5] [] [] t124392 = true := by
  decide +kernel
def t124391 : CertTree := (.advance 9 11 t162335)
theorem t124391_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,2,0,6,7,5] [] [] t124391 = true := by
  dsimp only [t124391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162335_ok]
  decide +kernel
def t124390 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t124390_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,2,0,6,7,5] [] [] t124390 = true := by
  decide +kernel
def t124389 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124389_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,2,0,6,7,5] [11] [] t124389 = true := by
  decide +kernel
def t124388 : CertTree := (.conflictDup 6 8 9 11)
theorem t124388_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,2,11,6,8,5] [] [] t124388 = true := by
  decide +kernel
def t124387 : CertTree := (.branch false t162332 [(2,t162333),(7,t162334)])
theorem t124387_ok : checkTreeNode 12 85 12 [1,3,0,10,11,7,2,0,6,8,5] [] [] t124387 = true := by
  dsimp only [t124387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162332_ok,t162333_ok,t162334_ok]
  decide +kernel
def t124386 : CertTree := (.conflictDup 1 3 8 10)
theorem t124386_ok : checkTreeNode 12 85 12 [1,3,11,10,0,7,2,0,6,8,5] [] [] t124386 = true := by
  decide +kernel
def t124385 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124385_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,2,0,6,8,5] [11] [] t124385 = true := by
  decide +kernel
def t124384 : CertTree := (.branch false t162329 [(2,t162330),(7,t162331)])
theorem t124384_ok : checkTreeNode 12 85 12 [1,3,0,10,7,9,2,0,6,8,5] [] [] t124384 = true := by
  dsimp only [t124384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162329_ok,t162330_ok,t162331_ok]
  decide +kernel
def t87372 : CertTree := (.branch false t124393 [(2,t124394),(3,t124395),(7,t124396)])
theorem t87372_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,2,0,6,7,5] [] [] t87372 = true := by
  dsimp only [t87372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124393_ok,t124394_ok,t124395_ok,t124396_ok]
  decide +kernel
def t87371 : CertTree := (.branch false t124389 [(2,t124390),(4,t124391),(7,t124392)])
theorem t87371_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,2,0,6,7,5] [] [] t87371 = true := by
  dsimp only [t87371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124389_ok,t124390_ok,t124391_ok,t124392_ok]
  decide +kernel
def t87370 : CertTree := (.conflictDup 6 8 9 11)
theorem t87370_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,2,10,6,7,5] [] [] t87370 = true := by
  decide +kernel
def t87369 : CertTree := (.conflictDup 3 5 8 11)
theorem t87369_ok : checkTreeNode 12 85 11 [1,3,0,10,8,9,2,0,6,7,5] [] [] t87369 = true := by
  decide +kernel
def t87368 : CertTree := (.conflictDup 1 3 8 10)
theorem t87368_ok : checkTreeNode 12 85 11 [1,3,10,0,8,9,2,0,6,7,5] [] [] t87368 = true := by
  decide +kernel
def t87367 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t87367_ok : checkTreeNode 12 85 11 [1,3,0,0,8,9,2,0,6,7,5] [10] [] t87367 = true := by
  decide +kernel
def t87366 : CertTree := (.conflictDup 6 8 9 11)
theorem t87366_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,10,6,7,5] [] [] t87366 = true := by
  decide +kernel
def t87365 : CertTree := (.conflictDup 5 7 9 11)
theorem t87365_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,2,0,6,7,5] [] [] t87365 = true := by
  decide +kernel
def t87364 : CertTree := (.conflictDup 1 3 8 10)
theorem t87364_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,2,0,6,7,5] [] [] t87364 = true := by
  decide +kernel
def t87363 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87363_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,0,6,7,5] [10] [] t87363 = true := by
  decide +kernel
def t87362 : CertTree := (.conflictDup 6 8 9 11)
theorem t87362_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,2,10,6,7,5] [] [] t87362 = true := by
  decide +kernel
def t87361 : CertTree := (.conflictDup 3 5 8 11)
theorem t87361_ok : checkTreeNode 12 85 11 [1,3,0,8,10,9,2,0,6,7,5] [] [] t87361 = true := by
  decide +kernel
def t87360 : CertTree := (.conflictDup 2 4 8 11)
theorem t87360_ok : checkTreeNode 12 85 11 [1,3,10,8,0,9,2,0,6,7,5] [] [] t87360 = true := by
  decide +kernel
def t87359 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87359_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,2,0,6,7,5] [10] [] t87359 = true := by
  decide +kernel
def t87358 : CertTree := (.conflictDup 6 8 9 11)
theorem t87358_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,10,6,7,5] [] [] t87358 = true := by
  decide +kernel
def t87357 : CertTree := (.conflictDup 5 7 9 11)
theorem t87357_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,2,0,6,7,5] [] [] t87357 = true := by
  decide +kernel
def t87356 : CertTree := (.conflictDup 2 4 8 11)
theorem t87356_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,2,0,6,7,5] [] [] t87356 = true := by
  decide +kernel
def t87355 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87355_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,0,6,7,5] [10] [] t87355 = true := by
  decide +kernel
def t87354 : CertTree := (.conflictDup 5 8 8 11)
theorem t87354_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,10,6,8,5] [] [] t87354 = true := by
  decide +kernel
def t87353 : CertTree := (.conflictDup 4 7 8 11)
theorem t87353_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,2,0,6,8,5] [] [] t87353 = true := by
  decide +kernel
def t87352 : CertTree := (.branch false t124385 [(2,t124386),(4,t124387),(7,t124388)])
theorem t87352_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,2,0,6,8,5] [] [] t87352 = true := by
  dsimp only [t87352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124385_ok,t124386_ok,t124387_ok,t124388_ok]
  decide +kernel
def t87351 : CertTree := (.conflictDup 1 3 9 11)
theorem t87351_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,2,0,6,8,5] [] [] t87351 = true := by
  decide +kernel
def t87350 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87350_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,0,6,8,5] [10] [] t87350 = true := by
  decide +kernel
def t87349 : CertTree := (.conflictDup 4 6 7 9)
theorem t87349_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,2,10,6,8,5] [] [] t87349 = true := by
  decide +kernel
def t87348 : CertTree := (.advance 5 7 t124384)
theorem t87348_ok : checkTreeNode 12 85 11 [1,3,0,10,7,9,2,0,6,8,5] [] [] t87348 = true := by
  dsimp only [t87348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124384_ok]
  decide +kernel
def t87347 : CertTree := (.conflictDup 1 3 9 11)
theorem t87347_ok : checkTreeNode 12 85 11 [1,3,10,0,7,9,2,0,6,8,5] [] [] t87347 = true := by
  decide +kernel
def t87346 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t87346_ok : checkTreeNode 12 85 11 [1,3,0,0,7,9,2,0,6,8,5] [10] [] t87346 = true := by
  decide +kernel
def t87345 : CertTree := (.conflictDup 3 5 7 9)
theorem t87345_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,2,10,6,8,5] [] [] t87345 = true := by
  decide +kernel
def t87344 : CertTree := (.conflictDup 4 7 8 11)
theorem t87344_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,2,0,6,8,5] [] [] t87344 = true := by
  decide +kernel
def t87343 : CertTree := (.conflictDup 1 3 9 11)
theorem t87343_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,2,0,6,8,5] [] [] t87343 = true := by
  decide +kernel
def t87342 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87342_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,2,0,6,8,5] [10] [] t87342 = true := by
  decide +kernel
def t87341 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t87341_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,2,10,6,8,5] [] [] t87341 = true := by
  decide +kernel
def t87340 : CertTree := (.conflictDup 4 6 8 11)
theorem t87340_ok : checkTreeNode 12 85 11 [1,3,0,7,10,9,2,0,6,8,5] [] [] t87340 = true := by
  decide +kernel
def t87339 : CertTree := (.conflictDup 1 3 9 11)
theorem t87339_ok : checkTreeNode 12 85 11 [1,3,10,7,0,9,2,0,6,8,5] [] [] t87339 = true := by
  decide +kernel
def t87338 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87338_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,2,0,6,8,5] [10] [] t87338 = true := by
  decide +kernel
def t87337 : CertTree := (.conflictDup 3 5 7 9)
theorem t87337_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,2,10,6,8,5] [] [] t87337 = true := by
  decide +kernel
def t87336 : CertTree := (.conflictDup 4 6 8 11)
theorem t87336_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,2,0,6,8,5] [] [] t87336 = true := by
  decide +kernel
def t87335 : CertTree := (.conflictDup 1 3 9 11)
theorem t87335_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,2,0,6,8,5] [] [] t87335 = true := by
  decide +kernel
def t87334 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87334_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,2,0,6,8,5] [10] [] t87334 = true := by
  decide +kernel
def t51453 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t51453_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,9,6,7,5] [] [] t51453 = true := by
  decide +kernel
def t51452 : CertTree := (.advance 5 7 t87372)
theorem t51452_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,2,0,6,7,5] [] [] t51452 = true := by
  dsimp only [t51452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87372_ok]
  decide +kernel
def t51451 : CertTree := (.advance 5 7 t87371)
theorem t51451_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,2,0,6,7,5] [] [] t51451 = true := by
  dsimp only [t51451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87371_ok]
  decide +kernel
def t51450 : CertTree := (.conflictDup 1 3 9 11)
theorem t51450_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,2,0,6,7,5] [] [] t51450 = true := by
  decide +kernel
def t51449 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51449_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,0,6,7,5] [9] [] t51449 = true := by
  decide +kernel
def t51448 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51448_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,9,6,7,5] [] [] t51448 = true := by
  decide +kernel
def t51447 : CertTree := (.branch false t87367 [(2,t87368),(3,t87369),(7,t87370)])
theorem t51447_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,2,0,6,7,5] [] [] t51447 = true := by
  dsimp only [t51447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87367_ok,t87368_ok,t87369_ok,t87370_ok]
  decide +kernel
def t51446 : CertTree := (.branch false t87363 [(2,t87364),(5,t87365),(7,t87366)])
theorem t51446_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,2,0,6,7,5] [] [] t51446 = true := by
  dsimp only [t51446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87363_ok,t87364_ok,t87365_ok,t87366_ok]
  decide +kernel
def t51445 : CertTree := (.conflictDup 1 3 9 11)
theorem t51445_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,2,0,6,7,5] [] [] t51445 = true := by
  decide +kernel
def t51444 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51444_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,0,6,7,5] [9] [] t51444 = true := by
  decide +kernel
def t51443 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51443_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,9,6,7,5] [] [] t51443 = true := by
  decide +kernel
def t51442 : CertTree := (.branch false t87359 [(2,t87360),(4,t87361),(7,t87362)])
theorem t51442_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,2,0,6,7,5] [] [] t51442 = true := by
  dsimp only [t51442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87359_ok,t87360_ok,t87361_ok,t87362_ok]
  decide +kernel
def t51441 : CertTree := (.branch false t87355 [(2,t87356),(5,t87357),(7,t87358)])
theorem t51441_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,2,0,6,7,5] [] [] t51441 = true := by
  dsimp only [t51441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87355_ok,t87356_ok,t87357_ok,t87358_ok]
  decide +kernel
def t51440 : CertTree := (.conflictDup 1 3 9 11)
theorem t51440_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,2,0,6,7,5] [] [] t51440 = true := by
  decide +kernel
def t51439 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51439_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,0,6,7,5] [9] [] t51439 = true := by
  decide +kernel
def t51438 : CertTree := (.branch false t87350 [(2,t87351),(3,t87352),(4,t87353),(7,t87354)])
theorem t51438_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,2,0,6,8,5] [] [] t51438 = true := by
  dsimp only [t51438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87350_ok,t87351_ok,t87352_ok,t87353_ok,t87354_ok]
  decide +kernel
def t51437 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51437_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,9,6,8,5] [] [] t51437 = true := by
  decide +kernel
def t51436 : CertTree := (.branch false t87346 [(2,t87347),(3,t87348),(7,t87349)])
theorem t51436_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,2,0,6,8,5] [] [] t51436 = true := by
  dsimp only [t51436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87346_ok,t87347_ok,t87348_ok,t87349_ok]
  decide +kernel
def t51435 : CertTree := (.branch false t87342 [(2,t87343),(5,t87344),(7,t87345)])
theorem t51435_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,2,0,6,8,5] [] [] t51435 = true := by
  dsimp only [t51435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87342_ok,t87343_ok,t87344_ok,t87345_ok]
  decide +kernel
def t51434 : CertTree := (.conflictDup 0 3 9 11)
theorem t51434_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,2,0,6,8,5] [] [] t51434 = true := by
  decide +kernel
def t51433 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51433_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,0,6,8,5] [9] [] t51433 = true := by
  decide +kernel
def t51432 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51432_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,2,9,6,8,5] [] [] t51432 = true := by
  decide +kernel
def t51431 : CertTree := (.branch false t87338 [(2,t87339),(4,t87340),(7,t87341)])
theorem t51431_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,2,0,6,8,5] [] [] t51431 = true := by
  dsimp only [t51431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87338_ok,t87339_ok,t87340_ok,t87341_ok]
  decide +kernel
def t51430 : CertTree := (.branch false t87334 [(2,t87335),(5,t87336),(7,t87337)])
theorem t51430_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,2,0,6,8,5] [] [] t51430 = true := by
  dsimp only [t51430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87334_ok,t87335_ok,t87336_ok,t87337_ok]
  decide +kernel
def t51429 : CertTree := (.conflictDup 0 3 9 11)
theorem t51429_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,2,0,6,8,5] [] [] t51429 = true := by
  decide +kernel
def t51428 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51428_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,2,0,6,8,5] [9] [] t51428 = true := by
  decide +kernel
def t26979 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t26979_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,8,6,7,5] [] [] t26979 = true := by
  decide +kernel
def t26978 : CertTree := (.branch false t51449 [(2,t51450),(3,t51451),(4,t51452),(7,t51453)])
theorem t26978_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,2,0,6,7,5] [] [] t26978 = true := by
  dsimp only [t26978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51449_ok,t51450_ok,t51451_ok,t51452_ok,t51453_ok]
  decide +kernel
def t26977 : CertTree := (.branch false t51444 [(2,t51445),(3,t51446),(5,t51447),(7,t51448)])
theorem t26977_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,2,0,6,7,5] [] [] t26977 = true := by
  dsimp only [t26977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51444_ok,t51445_ok,t51446_ok,t51447_ok,t51448_ok]
  decide +kernel
def t26976 : CertTree := (.branch false t51439 [(2,t51440),(4,t51441),(5,t51442),(7,t51443)])
theorem t26976_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,2,0,6,7,5] [] [] t26976 = true := by
  dsimp only [t26976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51439_ok,t51440_ok,t51441_ok,t51442_ok,t51443_ok]
  decide +kernel
def t26975 : CertTree := (.conflictDup 0 3 9 11)
theorem t26975_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,2,0,6,7,5] [] [] t26975 = true := by
  decide +kernel
def t26974 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t26974_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,0,6,7,5] [8] [] t26974 = true := by
  decide +kernel
def t26973 : CertTree := (.advance 5 7 t51438)
theorem t26973_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,6,8,5] [] [] t26973 = true := by
  dsimp only [t26973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51438_ok]
  decide +kernel
def t26972 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26972_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,8,6,0,5] [] [] t26972 = true := by
  decide +kernel
def t26971 : CertTree := (.dual 10004 [(392,p 0x172d492e5a0e2d061482933c718838c2),(66,p 0x172d492e5a0e290612828f24418820c2),(1241,p 0x5cb524890838b1c318818c2)] [])
theorem t26971_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,2,0,6,0,5] [] [] t26971 = true := by
  decide +kernel
def t26970 : CertTree := (.dual 10003 [(556,p 0x172d492a520e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t26970_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,2,0,6,0,5] [] [] t26970 = true := by
  decide +kernel
def t26969 : CertTree := (.dual 10002 [(1429,p 0x172d49264a0e25061e68841842082102),(1428,p 0x2e529221081a2108)] [])
theorem t26969_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,2,0,6,0,5] [] [] t26969 = true := by
  decide +kernel
def t26968 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t26968_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,6,0,5] [8] [] t26968 = true := by
  decide +kernel
def t26967 : CertTree := (.branch false t51433 [(2,t51434),(3,t51435),(5,t51436),(7,t51437)])
theorem t26967_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,6,8,5] [] [] t26967 = true := by
  dsimp only [t26967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51433_ok,t51434_ok,t51435_ok,t51436_ok,t51437_ok]
  decide +kernel
def t26966 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t26966_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,8,6,0,5] [] [] t26966 = true := by
  decide +kernel
def t26965 : CertTree := (.dual 10004 [(392,p 0x172d492e5a0e2d061482933c718838c2),(66,p 0x172d492e5a0e290612828f24418820c2),(1241,p 0x5cb524890838b1c318818c2)] [])
theorem t26965_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,2,0,6,0,5] [] [] t26965 = true := by
  decide +kernel
def t26964 : CertTree := (.dual 25 [(2,p 0x172d492e520e4c831439882c518828c2),(1,p 0x172d49264a0e44731439882c418820c2)] [])
theorem t26964_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,2,0,6,0,5] [] [] t26964 = true := by
  decide +kernel
def t26963 : CertTree := (.dual 16 [(3,p 0x172d49264a0e3c731458841842082102),(1,p 0x172d49264a0e3c73142108)] [])
theorem t26963_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,2,0,6,0,5] [] [] t26963 = true := by
  decide +kernel
def t26962 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t26962_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,6,0,5] [8] [] t26962 = true := by
  decide +kernel
def t26961 : CertTree := (.branch false t51428 [(2,t51429),(4,t51430),(5,t51431),(7,t51432)])
theorem t26961_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,0,6,8,5] [] [] t26961 = true := by
  dsimp only [t26961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51428_ok,t51429_ok,t51430_ok,t51431_ok,t51432_ok]
  decide +kernel
def t26960 : CertTree := (.dual 10003 [(105,p 0x172d4916a40b51cba639483c718838c2),(93,p 0x172d4916a40b51ca9e39482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(93,p 0x172d4916a40b51c99e394824418820c2),(24,p 0x5cb52499e394824418820c2),(652,p 0x5cb52479a29481c318818c2),(105,p 0x172d491e294a1c318818c2),(35,p 0x5cb524398c)] [])
theorem t26960_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,8,6,0,5] [] [] t26960 = true := by
  decide +kernel
def t26959 : CertTree := (.dual 10003 [(556,p 0x172d492a520e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t26959_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,2,0,6,0,5] [] [] t26959 = true := by
  decide +kernel
def t26958 : CertTree := (.dual 25 [(2,p 0x172d492e520e4c831439882c518828c2),(1,p 0x172d49264a0e44731439882c418820c2)] [])
theorem t26958_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,2,0,6,0,5] [] [] t26958 = true := by
  decide +kernel
def t26957 : CertTree := (.dual 10003 [(105,p 0x172d492e5a0e5d31ca40e51872883942),(93,p 0x172d492e5a0e54f1ca40a51852882942),(513,p 0x172d492e5a0e4cf1ca40a51852882942),(93,p 0x2e5a925cb41c99e3948),(24,p 0x2e5a924c941c99e3948),(652,p 0x2e5a9244841c79a2948),(105,p 0x172d491e294a),(35,p 0x5cb524398c)] [])
theorem t26957_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,2,0,6,0,5] [] [] t26957 = true := by
  decide +kernel
def t26956 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t26956_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,0,6,0,5] [8] [] t26956 = true := by
  decide +kernel
def t13419 : CertTree := (.branch false t26974 [(2,t26975),(3,t26976),(4,t26977),(5,t26978),(7,t26979)])
theorem t13419_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,6,7,5] [] [] t13419 = true := by
  dsimp only [t13419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26974_ok,t26975_ok,t26976_ok,t26977_ok,t26978_ok,t26979_ok]
  decide +kernel
def t13418 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t13418_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,7,6,0,5] [] [] t13418 = true := by
  decide +kernel
def t13417 : CertTree := (.branch false t26968 [(2,t26969),(3,t26970),(4,t26971),(7,t26972),(9,t26973)])
theorem t13417_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,2,0,6,0,5] [] [] t13417 = true := by
  dsimp only [t13417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26968_ok,t26969_ok,t26970_ok,t26971_ok,t26972_ok,t26973_ok]
  decide +kernel
def t13416 : CertTree := (.branch false t26962 [(2,t26963),(3,t26964),(5,t26965),(7,t26966),(9,t26967)])
theorem t13416_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,2,0,6,0,5] [] [] t13416 = true := by
  dsimp only [t13416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26962_ok,t26963_ok,t26964_ok,t26965_ok,t26966_ok,t26967_ok]
  decide +kernel
def t13415 : CertTree := (.branch false t26956 [(2,t26957),(4,t26958),(5,t26959),(7,t26960),(9,t26961)])
theorem t13415_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,2,0,6,0,5] [] [] t13415 = true := by
  dsimp only [t13415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26956_ok,t26957_ok,t26958_ok,t26959_ok,t26960_ok,t26961_ok]
  decide +kernel
def t13414 : CertTree := (.dual 5 [(1,p 0x2e5a924c941c89e58841842082102)] [])
theorem t13414_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,2,0,6,0,5] [] [] t13414 = true := by
  decide +kernel
def t13413 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t13413_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,6,0,5] [7] [] t13413 = true := by
  decide +kernel
def t5969 : CertTree := (.branch false t13413 [(2,t13414),(3,t13415),(4,t13416),(5,t13417),(7,t13418),(9,t13419)])
theorem t5969_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,6,0,5] [] [] t5969 = true := by
  dsimp only [t5969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13413_ok,t13414_ok,t13415_ok,t13416_ok,t13417_ok,t13418_ok,t13419_ok]
  decide +kernel
end Pure12L85
