import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208847 : CertTree := (.conflictDup 2 4 8 11)
theorem t208847_ok : checkTreeNode 12 85 16 [1,9,15,4,7,6,12,8,14,2,3] [] [] t208847 = true := by
  decide +kernel
def t208846 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208846_ok : checkTreeNode 12 85 16 [1,9,0,4,7,6,12,8,14,2,3] [15] [] t208846 = true := by
  decide +kernel
def t208845 : CertTree := (.conflictDup 6 8 8 11)
theorem t208845_ok : checkTreeNode 12 85 16 [1,9,0,4,7,6,8,12,15,2,3] [] [] t208845 = true := by
  decide +kernel
def t208844 : CertTree := (.conflictDup 2 5 5 8)
theorem t208844_ok : checkTreeNode 12 85 16 [1,9,15,4,7,6,8,12,0,2,3] [] [] t208844 = true := by
  decide +kernel
def t208843 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208843_ok : checkTreeNode 12 85 16 [1,9,0,4,7,6,8,12,0,2,3] [15] [] t208843 = true := by
  decide +kernel
def t203614 : CertTree := (.conflictDup 4 6 7 10)
theorem t203614_ok : checkTreeNode 12 85 15 [1,7,0,4,9,14,6,11,10,2,3] [] [] t203614 = true := by
  decide +kernel
def t203613 : CertTree := (.conflictDup 0 4 7 11)
theorem t203613_ok : checkTreeNode 12 85 15 [1,7,14,4,9,0,6,11,10,2,3] [] [] t203613 = true := by
  decide +kernel
def t203612 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203612_ok : checkTreeNode 12 85 15 [1,7,0,4,9,0,6,11,10,2,3] [14] [] t203612 = true := by
  decide +kernel
def t203611 : CertTree := (.conflictDup 4 7 7 10)
theorem t203611_ok : checkTreeNode 12 85 15 [1,7,0,4,9,11,6,14,10,2,3] [] [] t203611 = true := by
  decide +kernel
def t203610 : CertTree := (.conflictDup 0 4 4 7)
theorem t203610_ok : checkTreeNode 12 85 15 [1,7,14,4,9,11,6,0,10,2,3] [] [] t203610 = true := by
  decide +kernel
def t203609 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203609_ok : checkTreeNode 12 85 15 [1,7,0,4,9,11,6,0,10,2,3] [14] [] t203609 = true := by
  decide +kernel
def t203608 : CertTree := (.conflictDup 3 5 6 8)
theorem t203608_ok : checkTreeNode 12 85 15 [1,8,0,4,14,6,7,11,10,2,3] [] [] t203608 = true := by
  decide +kernel
def t203607 : CertTree := (.conflictDup 1 4 7 11)
theorem t203607_ok : checkTreeNode 12 85 15 [1,8,14,4,0,6,7,11,10,2,3] [] [] t203607 = true := by
  decide +kernel
def t203606 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203606_ok : checkTreeNode 12 85 15 [1,8,0,4,0,6,7,11,10,2,3] [14] [] t203606 = true := by
  decide +kernel
def t203605 : CertTree := (.branch false t208846 [(2,t208847)])
theorem t203605_ok : checkTreeNode 12 85 15 [1,9,0,4,7,6,12,8,14,2,3] [] [] t203605 = true := by
  dsimp only [t203605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208846_ok,t208847_ok]
  decide +kernel
def t203604 : CertTree := (.conflictDup 2 4 5 7)
theorem t203604_ok : checkTreeNode 12 85 15 [1,9,14,4,7,6,12,8,0,2,3] [] [] t203604 = true := by
  decide +kernel
def t203603 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203603_ok : checkTreeNode 12 85 15 [1,9,0,4,7,6,12,8,0,2,3] [14] [] t203603 = true := by
  decide +kernel
def t203602 : CertTree := (.branch false t208843 [(2,t208844),(8,t208845)])
theorem t203602_ok : checkTreeNode 12 85 15 [1,9,0,4,7,6,8,12,0,2,3] [] [] t203602 = true := by
  dsimp only [t203602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208843_ok,t208844_ok,t208845_ok]
  decide +kernel
def t203601 : CertTree := (.conflictDup 3 7 7 11)
theorem t203601_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,12,10,14,2,3] [] [] t203601 = true := by
  decide +kernel
def t203600 : CertTree := (.conflictDup 1 3 6 8)
theorem t203600_ok : checkTreeNode 12 85 15 [1,8,14,4,7,6,12,10,0,2,3] [] [] t203600 = true := by
  decide +kernel
def t203599 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203599_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,12,10,0,2,3] [14] [] t203599 = true := by
  decide +kernel
def t203598 : CertTree := (.conflictDup 5 7 8 10)
theorem t203598_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,10,12,14,2,3] [] [] t203598 = true := by
  decide +kernel
def t203597 : CertTree := (.conflictDup 1 3 6 8)
theorem t203597_ok : checkTreeNode 12 85 15 [1,8,14,4,7,6,10,12,0,2,3] [] [] t203597 = true := by
  decide +kernel
def t203596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203596_ok : checkTreeNode 12 85 15 [1,8,0,4,7,6,10,12,0,2,3] [14] [] t203596 = true := by
  decide +kernel
def t191166 : CertTree := (.conflictDup 4 6 7 10)
theorem t191166_ok : checkTreeNode 12 85 14 [1,7,0,4,13,10,6,12,9,2,3] [] [] t191166 = true := by
  decide +kernel
def t191165 : CertTree := (.conflictDup 0 3 7 9)
theorem t191165_ok : checkTreeNode 12 85 14 [1,7,13,4,0,10,6,12,9,2,3] [] [] t191165 = true := by
  decide +kernel
def t191164 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191164_ok : checkTreeNode 12 85 14 [1,7,0,4,0,10,6,12,9,2,3] [13] [] t191164 = true := by
  decide +kernel
def t191163 : CertTree := (.branch false t203612 [(2,t203613),(5,t203614)])
theorem t191163_ok : checkTreeNode 12 85 14 [1,7,0,4,9,0,6,11,10,2,3] [] [] t191163 = true := by
  dsimp only [t191163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203612_ok,t203613_ok,t203614_ok]
  decide +kernel
def t191162 : CertTree := (.branch false t203609 [(2,t203610),(7,t203611)])
theorem t191162_ok : checkTreeNode 12 85 14 [1,7,0,4,9,11,6,0,10,2,3] [] [] t191162 = true := by
  dsimp only [t191162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203609_ok,t203610_ok,t203611_ok]
  decide +kernel
def t191161 : CertTree := (.branch false t203606 [(2,t203607),(4,t203608)])
theorem t191161_ok : checkTreeNode 12 85 14 [1,8,0,4,0,6,7,11,10,2,3] [] [] t191161 = true := by
  dsimp only [t191161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203606_ok,t203607_ok,t203608_ok]
  decide +kernel
def t191160 : CertTree := (.branch false t203603 [(2,t203604),(8,t203605)])
theorem t191160_ok : checkTreeNode 12 85 14 [1,9,0,4,7,6,12,8,0,2,3] [] [] t191160 = true := by
  dsimp only [t191160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203603_ok,t203604_ok,t203605_ok]
  decide +kernel
def t191159 : CertTree := (.advance 5 7 t203602)
theorem t191159_ok : checkTreeNode 12 85 14 [1,9,0,4,7,6,8,12,0,2,3] [] [] t191159 = true := by
  dsimp only [t191159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203602_ok]
  decide +kernel
def t191158 : CertTree := (.branch false t203599 [(2,t203600),(8,t203601)])
theorem t191158_ok : checkTreeNode 12 85 14 [1,8,0,4,7,6,12,10,0,2,3] [] [] t191158 = true := by
  dsimp only [t191158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203599_ok,t203600_ok,t203601_ok]
  decide +kernel
def t191157 : CertTree := (.branch false t203596 [(2,t203597),(8,t203598)])
theorem t191157_ok : checkTreeNode 12 85 14 [1,8,0,4,7,6,10,12,0,2,3] [] [] t191157 = true := by
  dsimp only [t191157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203596_ok,t203597_ok,t203598_ok]
  decide +kernel
def t166388 : CertTree := (.branch false t191164 [(2,t191165),(4,t191166)])
theorem t166388_ok : checkTreeNode 12 85 13 [1,7,0,4,0,10,6,12,9,2,3] [] [] t166388 = true := by
  dsimp only [t166388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191164_ok,t191165_ok,t191166_ok]
  decide +kernel
def t166387 : CertTree := (.conflictDup 3 5 5 7)
theorem t166387_ok : checkTreeNode 12 85 13 [1,7,0,4,12,10,6,0,9,2,3] [] [] t166387 = true := by
  decide +kernel
def t166386 : CertTree := (.conflictDup 2 4 5 7)
theorem t166386_ok : checkTreeNode 12 85 13 [1,7,12,4,0,10,6,0,9,2,3] [] [] t166386 = true := by
  decide +kernel
def t166385 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t166385_ok : checkTreeNode 12 85 13 [1,7,0,4,0,10,6,0,9,2,3] [12] [] t166385 = true := by
  decide +kernel
def t166384 : CertTree := (.conflictDup 4 6 7 10)
theorem t166384_ok : checkTreeNode 12 85 13 [1,7,0,4,10,12,6,9,11,2,3] [] [] t166384 = true := by
  decide +kernel
def t166383 : CertTree := (.conflictDup 2 4 8 11)
theorem t166383_ok : checkTreeNode 12 85 13 [1,7,12,4,10,0,6,9,11,2,3] [] [] t166383 = true := by
  decide +kernel
def t166382 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166382_ok : checkTreeNode 12 85 13 [1,7,0,4,10,0,6,9,11,2,3] [12] [] t166382 = true := by
  decide +kernel
def t166381 : CertTree := (.conflictDup 5 7 8 11)
theorem t166381_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,6,9,12,2,3] [] [] t166381 = true := by
  decide +kernel
def t166380 : CertTree := (.conflictDup 2 5 5 8)
theorem t166380_ok : checkTreeNode 12 85 13 [1,7,12,4,10,11,6,9,0,2,3] [] [] t166380 = true := by
  decide +kernel
def t166379 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166379_ok : checkTreeNode 12 85 13 [1,7,0,4,10,11,6,9,0,2,3] [12] [] t166379 = true := by
  decide +kernel
def t166378 : CertTree := (.conflictDup 4 7 7 10)
theorem t166378_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,6,12,11,2,3] [] [] t166378 = true := by
  decide +kernel
def t166377 : CertTree := (.conflictDup 2 4 8 11)
theorem t166377_ok : checkTreeNode 12 85 13 [1,7,12,4,10,9,6,0,11,2,3] [] [] t166377 = true := by
  decide +kernel
def t166376 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t166376_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,6,0,11,2,3] [12] [] t166376 = true := by
  decide +kernel
def t166375 : CertTree := (.conflictDup 6 8 8 11)
theorem t166375_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,6,11,12,2,3] [] [] t166375 = true := by
  decide +kernel
def t166374 : CertTree := (.conflictDup 2 5 5 8)
theorem t166374_ok : checkTreeNode 12 85 13 [1,7,12,4,10,9,6,11,0,2,3] [] [] t166374 = true := by
  decide +kernel
def t166373 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166373_ok : checkTreeNode 12 85 13 [1,7,0,4,10,9,6,11,0,2,3] [12] [] t166373 = true := by
  decide +kernel
def t166372 : CertTree := (.advance 3 5 t191163)
theorem t166372_ok : checkTreeNode 12 85 13 [1,7,0,4,9,0,6,11,10,2,3] [] [] t166372 = true := by
  dsimp only [t166372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191163_ok]
  decide +kernel
def t166371 : CertTree := (.advance 3 5 t191162)
theorem t166371_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,6,0,10,2,3] [] [] t166371 = true := by
  dsimp only [t166371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191162_ok]
  decide +kernel
def t166370 : CertTree := (.conflictDup 5 7 8 11)
theorem t166370_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,6,10,12,2,3] [] [] t166370 = true := by
  decide +kernel
def t166369 : CertTree := (.conflictDup 2 4 6 8)
theorem t166369_ok : checkTreeNode 12 85 13 [1,7,12,4,9,11,6,10,0,2,3] [] [] t166369 = true := by
  decide +kernel
def t166368 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166368_ok : checkTreeNode 12 85 13 [1,7,0,4,9,11,6,10,0,2,3] [12] [] t166368 = true := by
  decide +kernel
def t166367 : CertTree := (.conflictDup 2 5 7 10)
theorem t166367_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,6,10,12,2,3] [] [] t166367 = true := by
  decide +kernel
def t166366 : CertTree := (.conflictDup 1 3 5 7)
theorem t166366_ok : checkTreeNode 12 85 13 [1,7,11,4,9,12,6,10,0,2,3] [] [] t166366 = true := by
  decide +kernel
def t166365 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166365_ok : checkTreeNode 12 85 13 [1,7,11,4,9,0,6,10,0,2,3] [12] [] t166365 = true := by
  decide +kernel
def t166364 : CertTree := (.conflictDup 6 8 8 11)
theorem t166364_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,6,11,12,2,3] [] [] t166364 = true := by
  decide +kernel
def t166363 : CertTree := (.conflictDup 2 4 5 7)
theorem t166363_ok : checkTreeNode 12 85 13 [1,7,12,4,9,10,6,11,0,2,3] [] [] t166363 = true := by
  decide +kernel
def t166362 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166362_ok : checkTreeNode 12 85 13 [1,7,0,4,9,10,6,11,0,2,3] [12] [] t166362 = true := by
  decide +kernel
def t166361 : CertTree := (.conflictDup 5 7 8 10)
theorem t166361_ok : checkTreeNode 12 85 13 [1,10,9,4,0,6,8,7,12,2,3] [] [] t166361 = true := by
  decide +kernel
def t166360 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t166360_ok : checkTreeNode 12 85 13 [1,10,9,4,12,6,8,7,0,2,3] [] [] t166360 = true := by
  decide +kernel
def t166359 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t166359_ok : checkTreeNode 12 85 13 [1,10,9,4,0,6,8,7,0,2,3] [12] [] t166359 = true := by
  decide +kernel
def t166358 : CertTree := (.conflictDup 5 7 8 11)
theorem t166358_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,11,7,12,2,3] [] [] t166358 = true := by
  decide +kernel
def t166357 : CertTree := (.conflictDup 1 4 5 8)
theorem t166357_ok : checkTreeNode 12 85 13 [1,8,12,4,10,6,11,7,0,2,3] [] [] t166357 = true := by
  decide +kernel
def t166356 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166356_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,11,7,0,2,3] [12] [] t166356 = true := by
  decide +kernel
def t166355 : CertTree := (.advance 5 7 t191161)
theorem t166355_ok : checkTreeNode 12 85 13 [1,8,0,4,0,6,7,11,10,2,3] [] [] t166355 = true := by
  dsimp only [t166355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191161_ok]
  decide +kernel
def t166354 : CertTree := (.conflictDup 3 5 8 10)
theorem t166354_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,7,11,12,2,3] [] [] t166354 = true := by
  decide +kernel
def t166353 : CertTree := (.conflictDup 1 4 5 8)
theorem t166353_ok : checkTreeNode 12 85 13 [1,8,12,4,10,6,7,11,0,2,3] [] [] t166353 = true := by
  decide +kernel
def t166352 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166352_ok : checkTreeNode 12 85 13 [1,8,0,4,10,6,7,11,0,2,3] [12] [] t166352 = true := by
  decide +kernel
def t166351 : CertTree := (.conflictDup 3 6 8 11)
theorem t166351_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,0,8,12,2,3] [] [] t166351 = true := by
  decide +kernel
def t166350 : CertTree := (.advance 4 6 t191160)
theorem t166350_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,12,8,0,2,3] [] [] t166350 = true := by
  dsimp only [t166350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191160_ok]
  decide +kernel
def t166349 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t166349_ok : checkTreeNode 12 85 13 [1,9,12,4,7,6,0,8,0,2,3] [] [] t166349 = true := by
  decide +kernel
def t166348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166348_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,0,8,0,2,3] [12] [] t166348 = true := by
  decide +kernel
def t166347 : CertTree := (.conflictDup 3 6 8 11)
theorem t166347_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,8,0,12,2,3] [] [] t166347 = true := by
  decide +kernel
def t166346 : CertTree := (.advance 4 6 t191159)
theorem t166346_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,8,12,0,2,3] [] [] t166346 = true := by
  dsimp only [t166346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191159_ok]
  decide +kernel
def t166345 : CertTree := (.conflictDup 1 3 4 7)
theorem t166345_ok : checkTreeNode 12 85 13 [1,9,12,4,7,6,8,0,0,2,3] [] [] t166345 = true := by
  decide +kernel
def t166344 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166344_ok : checkTreeNode 12 85 13 [1,9,0,4,7,6,8,0,0,2,3] [12] [] t166344 = true := by
  decide +kernel
def t166343 : CertTree := (.conflictDup 3 6 8 11)
theorem t166343_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,0,10,12,2,3] [] [] t166343 = true := by
  decide +kernel
def t166342 : CertTree := (.advance 4 6 t191158)
theorem t166342_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,12,10,0,2,3] [] [] t166342 = true := by
  dsimp only [t166342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191158_ok]
  decide +kernel
def t166341 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t166341_ok : checkTreeNode 12 85 13 [1,8,12,4,7,6,0,10,0,2,3] [] [] t166341 = true := by
  decide +kernel
def t166340 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166340_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,0,10,0,2,3] [12] [] t166340 = true := by
  decide +kernel
def t166339 : CertTree := (.conflictDup 3 6 8 11)
theorem t166339_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,10,0,12,2,3] [] [] t166339 = true := by
  decide +kernel
def t166338 : CertTree := (.advance 4 6 t191157)
theorem t166338_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,10,12,0,2,3] [] [] t166338 = true := by
  dsimp only [t166338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191157_ok]
  decide +kernel
def t166337 : CertTree := (.conflictDup 2 4 5 7)
theorem t166337_ok : checkTreeNode 12 85 13 [1,8,12,4,7,6,10,0,0,2,3] [] [] t166337 = true := by
  decide +kernel
def t166336 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166336_ok : checkTreeNode 12 85 13 [1,8,0,4,7,6,10,0,0,2,3] [12] [] t166336 = true := by
  decide +kernel
def t130408 : CertTree := (.branch false t166385 [(2,t166386),(4,t166387),(7,t166388)])
theorem t130408_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,0,9,2,3] [] [] t130408 = true := by
  dsimp only [t130408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166385_ok,t166386_ok,t166387_ok,t166388_ok]
  decide +kernel
def t130407 : CertTree := (.conflictDup 5 7 8 11)
theorem t130407_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,9,11,2,3] [] [] t130407 = true := by
  decide +kernel
def t130406 : CertTree := (.conflictDup 3 5 6 8)
theorem t130406_ok : checkTreeNode 12 85 12 [1,7,0,4,11,10,6,9,0,2,3] [] [] t130406 = true := by
  decide +kernel
def t130405 : CertTree := (.conflictDup 2 4 6 8)
theorem t130405_ok : checkTreeNode 12 85 12 [1,7,11,4,0,10,6,9,0,2,3] [] [] t130405 = true := by
  decide +kernel
def t130404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130404_ok : checkTreeNode 12 85 12 [1,7,0,4,0,10,6,9,0,2,3] [11] [] t130404 = true := by
  decide +kernel
def t130403 : CertTree := (.branch false t166382 [(2,t166383),(5,t166384)])
theorem t130403_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,6,9,11,2,3] [] [] t130403 = true := by
  dsimp only [t130403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166382_ok,t166383_ok,t166384_ok]
  decide +kernel
def t130402 : CertTree := (.branch false t166379 [(2,t166380),(8,t166381)])
theorem t130402_ok : checkTreeNode 12 85 12 [1,7,0,4,10,11,6,9,0,2,3] [] [] t130402 = true := by
  dsimp only [t130402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166379_ok,t166380_ok,t166381_ok]
  decide +kernel
def t130401 : CertTree := (.conflictDup 2 4 6 8)
theorem t130401_ok : checkTreeNode 12 85 12 [1,7,11,4,10,0,6,9,0,2,3] [] [] t130401 = true := by
  decide +kernel
def t130400 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130400_ok : checkTreeNode 12 85 12 [1,7,0,4,10,0,6,9,0,2,3] [11] [] t130400 = true := by
  decide +kernel
def t130399 : CertTree := (.conflictDup 0 4 7 10)
theorem t130399_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,6,9,11,2,3] [] [] t130399 = true := by
  decide +kernel
def t130398 : CertTree := (.conflictDup 1 3 5 7)
theorem t130398_ok : checkTreeNode 12 85 12 [1,7,10,4,0,11,6,9,0,2,3] [] [] t130398 = true := by
  decide +kernel
def t130397 : CertTree := (.conflictDup 3 5 6 8)
theorem t130397_ok : checkTreeNode 12 85 12 [1,7,10,4,11,0,6,9,0,2,3] [] [] t130397 = true := by
  decide +kernel
def t130396 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130396_ok : checkTreeNode 12 85 12 [1,7,10,4,0,0,6,9,0,2,3] [11] [] t130396 = true := by
  decide +kernel
def t130395 : CertTree := (.conflictDup 6 8 8 11)
theorem t130395_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,6,10,11,2,3] [] [] t130395 = true := by
  decide +kernel
def t130394 : CertTree := (.conflictDup 3 5 5 7)
theorem t130394_ok : checkTreeNode 12 85 12 [1,7,0,4,11,9,6,10,0,2,3] [] [] t130394 = true := by
  decide +kernel
def t130393 : CertTree := (.conflictDup 2 4 5 7)
theorem t130393_ok : checkTreeNode 12 85 12 [1,7,11,4,0,9,6,10,0,2,3] [] [] t130393 = true := by
  decide +kernel
def t130392 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130392_ok : checkTreeNode 12 85 12 [1,7,0,4,0,9,6,10,0,2,3] [11] [] t130392 = true := by
  decide +kernel
def t130391 : CertTree := (.branch false t166376 [(2,t166377),(7,t166378)])
theorem t130391_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,6,0,11,2,3] [] [] t130391 = true := by
  dsimp only [t130391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166376_ok,t166377_ok,t166378_ok]
  decide +kernel
def t130390 : CertTree := (.branch false t166373 [(2,t166374),(8,t166375)])
theorem t130390_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,6,11,0,2,3] [] [] t130390 = true := by
  dsimp only [t130390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166373_ok,t166374_ok,t166375_ok]
  decide +kernel
def t130389 : CertTree := (.conflictDup 2 4 5 7)
theorem t130389_ok : checkTreeNode 12 85 12 [1,7,11,4,10,9,6,0,0,2,3] [] [] t130389 = true := by
  decide +kernel
def t130388 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130388_ok : checkTreeNode 12 85 12 [1,7,0,4,10,9,6,0,0,2,3] [11] [] t130388 = true := by
  decide +kernel
def t130387 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t130387_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,6,0,11,2,3] [] [] t130387 = true := by
  decide +kernel
def t130386 : CertTree := (.conflictDup 1 3 6 8)
theorem t130386_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,6,11,0,2,3] [] [] t130386 = true := by
  decide +kernel
def t130385 : CertTree := (.conflictDup 3 5 5 7)
theorem t130385_ok : checkTreeNode 12 85 12 [1,7,10,4,11,9,6,0,0,2,3] [] [] t130385 = true := by
  decide +kernel
def t130384 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t130384_ok : checkTreeNode 12 85 12 [1,7,10,4,0,9,6,0,0,2,3] [11] [] t130384 = true := by
  decide +kernel
def t130383 : CertTree := (.advance 8 10 t166372)
theorem t130383_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,6,11,10,2,3] [] [] t130383 = true := by
  dsimp only [t130383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166372_ok]
  decide +kernel
def t130382 : CertTree := (.advance 8 10 t166371)
theorem t130382_ok : checkTreeNode 12 85 12 [1,7,0,4,9,11,6,0,10,2,3] [] [] t130382 = true := by
  dsimp only [t130382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166371_ok]
  decide +kernel
def t130381 : CertTree := (.conflictDup 2 4 8 11)
theorem t130381_ok : checkTreeNode 12 85 12 [1,7,11,4,9,0,6,0,10,2,3] [] [] t130381 = true := by
  decide +kernel
def t130380 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130380_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,6,0,10,2,3] [11] [] t130380 = true := by
  decide +kernel
def t130379 : CertTree := (.conflictDup 6 8 8 11)
theorem t130379_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,6,10,11,2,3] [] [] t130379 = true := by
  decide +kernel
def t130378 : CertTree := (.branch false t166368 [(2,t166369),(8,t166370)])
theorem t130378_ok : checkTreeNode 12 85 12 [1,7,0,4,9,11,6,10,0,2,3] [] [] t130378 = true := by
  dsimp only [t130378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166368_ok,t166369_ok,t166370_ok]
  decide +kernel
def t130377 : CertTree := (.branch false t166365 [(5,t166366),(8,t166367)])
theorem t130377_ok : checkTreeNode 12 85 12 [1,7,11,4,9,0,6,10,0,2,3] [] [] t130377 = true := by
  dsimp only [t130377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166365_ok,t166366_ok,t166367_ok]
  decide +kernel
def t130376 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130376_ok : checkTreeNode 12 85 12 [1,7,0,4,9,0,6,10,0,2,3] [11] [] t130376 = true := by
  decide +kernel
def t130375 : CertTree := (.conflictDup 5 7 8 11)
theorem t130375_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,6,0,11,2,3] [] [] t130375 = true := by
  decide +kernel
def t130374 : CertTree := (.branch false t166362 [(2,t166363),(8,t166364)])
theorem t130374_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,6,11,0,2,3] [] [] t130374 = true := by
  dsimp only [t130374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166362_ok,t166363_ok,t166364_ok]
  decide +kernel
def t130373 : CertTree := (.conflictDup 0 3 4 6)
theorem t130373_ok : checkTreeNode 12 85 12 [1,7,11,4,9,10,6,0,0,2,3] [] [] t130373 = true := by
  decide +kernel
def t130372 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130372_ok : checkTreeNode 12 85 12 [1,7,0,4,9,10,6,0,0,2,3] [11] [] t130372 = true := by
  decide +kernel
def t130371 : CertTree := (.conflictDup 3 5 8 10)
theorem t130371_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,6,0,11,2,3] [] [] t130371 = true := by
  decide +kernel
def t130370 : CertTree := (.conflictDup 1 3 6 8)
theorem t130370_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,6,11,0,2,3] [] [] t130370 = true := by
  decide +kernel
def t130369 : CertTree := (.conflictDup 1 3 5 7)
theorem t130369_ok : checkTreeNode 12 85 12 [1,7,10,4,9,11,6,0,0,2,3] [] [] t130369 = true := by
  decide +kernel
def t130368 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130368_ok : checkTreeNode 12 85 12 [1,7,10,4,9,0,6,0,0,2,3] [11] [] t130368 = true := by
  decide +kernel
def t130367 : CertTree := (.branch false t166359 [(4,t166360),(8,t166361)])
theorem t130367_ok : checkTreeNode 12 85 12 [1,10,9,4,0,6,8,7,0,2,3] [] [] t130367 = true := by
  dsimp only [t130367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166359_ok,t166360_ok,t166361_ok]
  decide +kernel
def t130366 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x629418c6)] [])
theorem t130366_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,8,7,11,2,3] [] [] t130366 = true := by
  decide +kernel
def t130365 : CertTree := (.conflictDup 3 5 6 8)
theorem t130365_ok : checkTreeNode 12 85 12 [1,9,0,4,11,6,8,7,0,2,3] [] [] t130365 = true := by
  decide +kernel
def t130364 : CertTree := (.conflictDup 2 4 6 8)
theorem t130364_ok : checkTreeNode 12 85 12 [1,9,11,4,0,6,8,7,0,2,3] [] [] t130364 = true := by
  decide +kernel
def t130363 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130363_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,8,7,0,2,3] [11] [] t130363 = true := by
  decide +kernel
def t130362 : CertTree := (.conflictDup 3 6 7 9)
theorem t130362_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,0,7,11,2,3] [] [] t130362 = true := by
  decide +kernel
def t130361 : CertTree := (.conflictDup 3 6 6 8)
theorem t130361_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,11,7,0,2,3] [] [] t130361 = true := by
  decide +kernel
def t130360 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t130360_ok : checkTreeNode 12 85 12 [1,9,11,4,8,6,0,7,0,2,3] [] [] t130360 = true := by
  decide +kernel
def t130359 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130359_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,0,7,0,2,3] [11] [] t130359 = true := by
  decide +kernel
def t130358 : CertTree := (.conflictDup 0 3 7 9)
theorem t130358_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,0,7,11,2,3] [] [] t130358 = true := by
  decide +kernel
def t130357 : CertTree := (.conflictDup 0 3 6 8)
theorem t130357_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,11,7,0,2,3] [] [] t130357 = true := by
  decide +kernel
def t130356 : CertTree := (.conflictDup 1 3 4 6)
theorem t130356_ok : checkTreeNode 12 85 12 [1,9,8,4,11,6,0,7,0,2,3] [] [] t130356 = true := by
  decide +kernel
def t130355 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130355_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,0,7,0,2,3] [11] [] t130355 = true := by
  decide +kernel
def t130354 : CertTree := (.conflictDup 5 7 7 9)
theorem t130354_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,11,7,10,2,3] [] [] t130354 = true := by
  decide +kernel
def t130353 : CertTree := (.conflictDup 3 5 8 11)
theorem t130353_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,0,7,10,2,3] [] [] t130353 = true := by
  decide +kernel
def t130352 : CertTree := (.conflictDup 2 4 8 11)
theorem t130352_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,0,7,10,2,3] [] [] t130352 = true := by
  decide +kernel
def t130351 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130351_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,0,7,10,2,3] [11] [] t130351 = true := by
  decide +kernel
def t130350 : CertTree := (.conflictDup 5 7 8 11)
theorem t130350_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,10,7,11,2,3] [] [] t130350 = true := by
  decide +kernel
def t130349 : CertTree := (.conflictDup 4 6 6 8)
theorem t130349_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,10,7,0,2,3] [] [] t130349 = true := by
  decide +kernel
def t130348 : CertTree := (.conflictDup 1 4 5 8)
theorem t130348_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,10,7,0,2,3] [] [] t130348 = true := by
  decide +kernel
def t130347 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130347_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,10,7,0,2,3] [11] [] t130347 = true := by
  decide +kernel
def t130346 : CertTree := (.conflictDup 4 6 8 11)
theorem t130346_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,0,7,11,2,3] [] [] t130346 = true := by
  decide +kernel
def t130345 : CertTree := (.branch false t166356 [(2,t166357),(8,t166358)])
theorem t130345_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,11,7,0,2,3] [] [] t130345 = true := by
  dsimp only [t130345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166356_ok,t166357_ok,t166358_ok]
  decide +kernel
def t130344 : CertTree := (.conflictDup 0 3 3 6)
theorem t130344_ok : checkTreeNode 12 85 12 [1,8,11,4,10,6,0,7,0,2,3] [] [] t130344 = true := by
  decide +kernel
def t130343 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130343_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,0,7,0,2,3] [11] [] t130343 = true := by
  decide +kernel
def t130342 : CertTree := (.conflictDup 0 4 7 11)
theorem t130342_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,0,7,11,2,3] [] [] t130342 = true := by
  decide +kernel
def t130341 : CertTree := (.conflictDup 1 3 6 8)
theorem t130341_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,11,7,0,2,3] [] [] t130341 = true := by
  decide +kernel
def t130340 : CertTree := (.dual 6 [(1,p 0x5cb4a0890730739439c8)] [])
theorem t130340_ok : checkTreeNode 12 85 12 [1,8,10,4,11,6,0,7,0,2,3] [] [] t130340 = true := by
  decide +kernel
def t130339 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t130339_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,0,7,0,2,3] [11] [] t130339 = true := by
  decide +kernel
def t130338 : CertTree := (.conflictDup 5 7 8 10)
theorem t130338_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,7,8,11,2,3] [] [] t130338 = true := by
  decide +kernel
def t130337 : CertTree := (.conflictDup 3 5 6 8)
theorem t130337_ok : checkTreeNode 12 85 12 [1,9,0,4,11,6,7,8,0,2,3] [] [] t130337 = true := by
  decide +kernel
def t130336 : CertTree := (.conflictDup 2 4 6 8)
theorem t130336_ok : checkTreeNode 12 85 12 [1,9,11,4,0,6,7,8,0,2,3] [] [] t130336 = true := by
  decide +kernel
def t130335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130335_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,7,8,0,2,3] [11] [] t130335 = true := by
  decide +kernel
def t130334 : CertTree := (.conflictDup 5 7 8 10)
theorem t130334_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,7,0,11,2,3] [] [] t130334 = true := by
  decide +kernel
def t130333 : CertTree := (.conflictDup 3 6 6 8)
theorem t130333_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,7,11,0,2,3] [] [] t130333 = true := by
  decide +kernel
def t130332 : CertTree := (.conflictDup 0 3 4 7)
theorem t130332_ok : checkTreeNode 12 85 12 [1,9,11,4,8,6,7,0,0,2,3] [] [] t130332 = true := by
  decide +kernel
def t130331 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130331_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,7,0,0,2,3] [11] [] t130331 = true := by
  decide +kernel
def t130330 : CertTree := (.conflictDup 5 7 8 10)
theorem t130330_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,7,0,11,2,3] [] [] t130330 = true := by
  decide +kernel
def t130329 : CertTree := (.conflictDup 0 3 6 8)
theorem t130329_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,7,11,0,2,3] [] [] t130329 = true := by
  decide +kernel
def t130328 : CertTree := (.conflictDup 1 3 4 6)
theorem t130328_ok : checkTreeNode 12 85 12 [1,9,8,4,11,6,7,0,0,2,3] [] [] t130328 = true := by
  decide +kernel
def t130327 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t130327_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,7,0,0,2,3] [11] [] t130327 = true := by
  decide +kernel
def t130326 : CertTree := (.advance 8 10 t166355)
theorem t130326_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,7,11,10,2,3] [] [] t130326 = true := by
  dsimp only [t130326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166355_ok]
  decide +kernel
def t130325 : CertTree := (.conflictDup 3 5 8 11)
theorem t130325_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,7,0,10,2,3] [] [] t130325 = true := by
  decide +kernel
def t130324 : CertTree := (.conflictDup 2 4 8 11)
theorem t130324_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,7,0,10,2,3] [] [] t130324 = true := by
  decide +kernel
def t130323 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t130323_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,7,0,10,2,3] [11] [] t130323 = true := by
  decide +kernel
def t130322 : CertTree := (.conflictDup 5 7 8 10)
theorem t130322_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,7,10,11,2,3] [] [] t130322 = true := by
  decide +kernel
def t130321 : CertTree := (.conflictDup 4 6 6 8)
theorem t130321_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,7,10,0,2,3] [] [] t130321 = true := by
  decide +kernel
def t130320 : CertTree := (.conflictDup 1 4 5 8)
theorem t130320_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,7,10,0,2,3] [] [] t130320 = true := by
  decide +kernel
def t130319 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130319_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,7,10,0,2,3] [11] [] t130319 = true := by
  decide +kernel
def t130318 : CertTree := (.conflictDup 4 6 8 11)
theorem t130318_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,7,0,11,2,3] [] [] t130318 = true := by
  decide +kernel
def t130317 : CertTree := (.branch false t166352 [(2,t166353),(8,t166354)])
theorem t130317_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,7,11,0,2,3] [] [] t130317 = true := by
  dsimp only [t130317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166352_ok,t166353_ok,t166354_ok]
  decide +kernel
def t130316 : CertTree := (.conflictDup 1 4 4 7)
theorem t130316_ok : checkTreeNode 12 85 12 [1,8,11,4,10,6,7,0,0,2,3] [] [] t130316 = true := by
  decide +kernel
def t130315 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130315_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,7,0,0,2,3] [11] [] t130315 = true := by
  decide +kernel
def t130314 : CertTree := (.conflictDup 5 7 8 10)
theorem t130314_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,7,0,11,2,3] [] [] t130314 = true := by
  decide +kernel
def t130313 : CertTree := (.conflictDup 1 3 6 8)
theorem t130313_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,7,11,0,2,3] [] [] t130313 = true := by
  decide +kernel
def t130312 : CertTree := (.dual 3 [(1,p 0xba2420e)] [])
theorem t130312_ok : checkTreeNode 12 85 12 [1,8,10,4,11,6,7,0,0,2,3] [] [] t130312 = true := by
  decide +kernel
def t130311 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t130311_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,7,0,0,2,3] [11] [] t130311 = true := by
  decide +kernel
def t130310 : CertTree := (.branch false t166348 [(2,t166349),(6,t166350),(8,t166351)])
theorem t130310_ok : checkTreeNode 12 85 12 [1,9,0,4,7,6,0,8,0,2,3] [] [] t130310 = true := by
  dsimp only [t130310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166348_ok,t166349_ok,t166350_ok,t166351_ok]
  decide +kernel
def t130309 : CertTree := (.branch false t166344 [(2,t166345),(7,t166346),(8,t166347)])
theorem t130309_ok : checkTreeNode 12 85 12 [1,9,0,4,7,6,8,0,0,2,3] [] [] t130309 = true := by
  dsimp only [t130309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166344_ok,t166345_ok,t166346_ok,t166347_ok]
  decide +kernel
def t130308 : CertTree := (.branch false t166340 [(2,t166341),(6,t166342),(8,t166343)])
theorem t130308_ok : checkTreeNode 12 85 12 [1,8,0,4,7,6,0,10,0,2,3] [] [] t130308 = true := by
  dsimp only [t130308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166340_ok,t166341_ok,t166342_ok,t166343_ok]
  decide +kernel
def t130307 : CertTree := (.branch false t166336 [(2,t166337),(7,t166338),(8,t166339)])
theorem t130307_ok : checkTreeNode 12 85 12 [1,8,0,4,7,6,10,0,0,2,3] [] [] t130307 = true := by
  dsimp only [t130307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166336_ok,t166337_ok,t166338_ok,t166339_ok]
  decide +kernel
def t92665 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t92665_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,10,9,2,3] [] [] t92665 = true := by
  decide +kernel
def t92664 : CertTree := (.advance 8 10 t130408)
theorem t92664_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,6,0,9,2,3] [] [] t92664 = true := by
  dsimp only [t92664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130408_ok]
  decide +kernel
def t92663 : CertTree := (.conflictDup 3 5 8 11)
theorem t92663_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,6,0,9,2,3] [] [] t92663 = true := by
  decide +kernel
def t92662 : CertTree := (.conflictDup 2 4 8 11)
theorem t92662_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,6,0,9,2,3] [] [] t92662 = true := by
  decide +kernel
def t92661 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t92661_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,0,9,2,3] [10] [] t92661 = true := by
  decide +kernel
def t92660 : CertTree := (.conflictDup 6 8 8 11)
theorem t92660_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,9,10,2,3] [] [] t92660 = true := by
  decide +kernel
def t92659 : CertTree := (.branch false t130404 [(2,t130405),(4,t130406),(8,t130407)])
theorem t92659_ok : checkTreeNode 12 85 11 [1,7,0,4,0,10,6,9,0,2,3] [] [] t92659 = true := by
  dsimp only [t92659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130404_ok,t130405_ok,t130406_ok,t130407_ok]
  decide +kernel
def t92658 : CertTree := (.branch false t130400 [(2,t130401),(5,t130402),(8,t130403)])
theorem t92658_ok : checkTreeNode 12 85 11 [1,7,0,4,10,0,6,9,0,2,3] [] [] t92658 = true := by
  dsimp only [t92658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130400_ok,t130401_ok,t130402_ok,t130403_ok]
  decide +kernel
def t92657 : CertTree := (.branch false t130396 [(4,t130397),(5,t130398),(8,t130399)])
theorem t92657_ok : checkTreeNode 12 85 11 [1,7,10,4,0,0,6,9,0,2,3] [] [] t92657 = true := by
  dsimp only [t92657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130396_ok,t130397_ok,t130398_ok,t130399_ok]
  decide +kernel
def t92656 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92656_ok : checkTreeNode 12 85 11 [1,7,0,4,0,0,6,9,0,2,3] [10] [] t92656 = true := by
  decide +kernel
def t92655 : CertTree := (.conflictDup 5 7 8 11)
theorem t92655_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,6,0,10,2,3] [] [] t92655 = true := by
  decide +kernel
def t92654 : CertTree := (.branch false t130392 [(2,t130393),(4,t130394),(8,t130395)])
theorem t92654_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,6,10,0,2,3] [] [] t92654 = true := by
  dsimp only [t92654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130392_ok,t130393_ok,t130394_ok,t130395_ok]
  decide +kernel
def t92653 : CertTree := (.branch false t130388 [(2,t130389),(7,t130390),(8,t130391)])
theorem t92653_ok : checkTreeNode 12 85 11 [1,7,0,4,10,9,6,0,0,2,3] [] [] t92653 = true := by
  dsimp only [t92653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130388_ok,t130389_ok,t130390_ok,t130391_ok]
  decide +kernel
def t92652 : CertTree := (.branch false t130384 [(4,t130385),(7,t130386),(8,t130387)])
theorem t92652_ok : checkTreeNode 12 85 11 [1,7,10,4,0,9,6,0,0,2,3] [] [] t92652 = true := by
  dsimp only [t92652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130384_ok,t130385_ok,t130386_ok,t130387_ok]
  decide +kernel
def t92651 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t92651_ok : checkTreeNode 12 85 11 [1,7,0,4,0,9,6,0,0,2,3] [10] [] t92651 = true := by
  decide +kernel
def t92650 : CertTree := (.branch false t130380 [(2,t130381),(5,t130382),(7,t130383)])
theorem t92650_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,6,0,10,2,3] [] [] t92650 = true := by
  dsimp only [t92650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130380_ok,t130381_ok,t130382_ok,t130383_ok]
  decide +kernel
def t92649 : CertTree := (.branch false t130376 [(2,t130377),(5,t130378),(8,t130379)])
theorem t92649_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,6,10,0,2,3] [] [] t92649 = true := by
  dsimp only [t92649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130376_ok,t130377_ok,t130378_ok,t130379_ok]
  decide +kernel
def t92648 : CertTree := (.branch false t130372 [(2,t130373),(7,t130374),(8,t130375)])
theorem t92648_ok : checkTreeNode 12 85 11 [1,7,0,4,9,10,6,0,0,2,3] [] [] t92648 = true := by
  dsimp only [t92648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130372_ok,t130373_ok,t130374_ok,t130375_ok]
  decide +kernel
def t92647 : CertTree := (.branch false t130368 [(5,t130369),(7,t130370),(8,t130371)])
theorem t92647_ok : checkTreeNode 12 85 11 [1,7,10,4,9,0,6,0,0,2,3] [] [] t92647 = true := by
  dsimp only [t92647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130368_ok,t130369_ok,t130370_ok,t130371_ok]
  decide +kernel
def t92646 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92646_ok : checkTreeNode 12 85 11 [1,7,0,4,9,0,6,0,0,2,3] [10] [] t92646 = true := by
  decide +kernel
def t92645 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t92645_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,6,0,10,2,3] [] [] t92645 = true := by
  decide +kernel
def t92644 : CertTree := (.conflictDup 1 3 6 8)
theorem t92644_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,6,10,0,2,3] [] [] t92644 = true := by
  decide +kernel
def t92643 : CertTree := (.conflictDup 1 3 5 7)
theorem t92643_ok : checkTreeNode 12 85 11 [1,7,9,4,0,10,6,0,0,2,3] [] [] t92643 = true := by
  decide +kernel
def t92642 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t92642_ok : checkTreeNode 12 85 11 [1,7,9,4,10,0,6,0,0,2,3] [] [] t92642 = true := by
  decide +kernel
def t92641 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t92641_ok : checkTreeNode 12 85 11 [1,7,9,4,0,0,6,0,0,2,3] [10] [] t92641 = true := by
  decide +kernel
def t92640 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t92640_ok : checkTreeNode 12 85 11 [1,0,0,4,0,6,8,10,7,2,3] [] [] t92640 = true := by
  decide +kernel
def t92639 : CertTree := (.conflictDup 3 5 5 7)
theorem t92639_ok : checkTreeNode 12 85 11 [1,0,0,4,10,6,8,0,7,2,3] [] [] t92639 = true := by
  decide +kernel
def t92638 : CertTree := (.conflictDup 2 4 5 7)
theorem t92638_ok : checkTreeNode 12 85 11 [1,0,10,4,0,6,8,0,7,2,3] [] [] t92638 = true := by
  decide +kernel
def t92637 : CertTree := (.dual 1 [(1,p 0x10840529418c6)] [])
theorem t92637_ok : checkTreeNode 12 85 11 [1,10,0,4,0,6,8,0,7,2,3] [] [] t92637 = true := by
  decide +kernel
def t92636 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t92636_ok : checkTreeNode 12 85 11 [1,0,0,4,0,6,8,0,7,2,3] [10] [] t92636 = true := by
  decide +kernel
def t92635 : CertTree := (.conflictDup 6 8 8 11)
theorem t92635_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,7,10,2,3] [] [] t92635 = true := by
  decide +kernel
def t92634 : CertTree := (.conflictDup 3 5 5 7)
theorem t92634_ok : checkTreeNode 12 85 11 [1,0,9,4,10,6,8,7,0,2,3] [] [] t92634 = true := by
  decide +kernel
def t92633 : CertTree := (.advance 0 2 t130367)
theorem t92633_ok : checkTreeNode 12 85 11 [1,10,9,4,0,6,8,7,0,2,3] [] [] t92633 = true := by
  dsimp only [t92633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130367_ok]
  decide +kernel
def t92632 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92632_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,7,0,2,3] [10] [] t92632 = true := by
  decide +kernel
def t92631 : CertTree := (.branch false t130363 [(2,t130364),(4,t130365),(8,t130366)])
theorem t92631_ok : checkTreeNode 12 85 11 [1,9,0,4,0,6,8,7,0,2,3] [] [] t92631 = true := by
  dsimp only [t92631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130363_ok,t130364_ok,t130365_ok,t130366_ok]
  decide +kernel
def t92630 : CertTree := (.branch false t130359 [(2,t130360),(6,t130361),(8,t130362)])
theorem t92630_ok : checkTreeNode 12 85 11 [1,9,0,4,8,6,0,7,0,2,3] [] [] t92630 = true := by
  dsimp only [t92630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130359_ok,t130360_ok,t130361_ok,t130362_ok]
  decide +kernel
def t92629 : CertTree := (.conflictDup 5 7 8 11)
theorem t92629_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,9,7,10,2,3] [] [] t92629 = true := by
  decide +kernel
def t92628 : CertTree := (.conflictDup 4 6 6 8)
theorem t92628_ok : checkTreeNode 12 85 11 [1,0,8,4,10,6,9,7,0,2,3] [] [] t92628 = true := by
  decide +kernel
def t92627 : CertTree := (.conflictDup 1 4 5 8)
theorem t92627_ok : checkTreeNode 12 85 11 [1,10,8,4,0,6,9,7,0,2,3] [] [] t92627 = true := by
  decide +kernel
def t92626 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92626_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,9,7,0,2,3] [10] [] t92626 = true := by
  decide +kernel
def t92625 : CertTree := (.branch false t130355 [(4,t130356),(6,t130357),(8,t130358)])
theorem t92625_ok : checkTreeNode 12 85 11 [1,9,8,4,0,6,0,7,0,2,3] [] [] t92625 = true := by
  dsimp only [t92625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130355_ok,t130356_ok,t130357_ok,t130358_ok]
  decide +kernel
def t92624 : CertTree := (.branch false t130351 [(2,t130352),(4,t130353),(6,t130354)])
theorem t92624_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,7,10,2,3] [] [] t92624 = true := by
  dsimp only [t92624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130351_ok,t130352_ok,t130353_ok,t130354_ok]
  decide +kernel
def t92623 : CertTree := (.branch false t130347 [(2,t130348),(4,t130349),(8,t130350)])
theorem t92623_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,10,7,0,2,3] [] [] t92623 = true := by
  dsimp only [t92623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130347_ok,t130348_ok,t130349_ok,t130350_ok]
  decide +kernel
def t92622 : CertTree := (.branch false t130343 [(2,t130344),(6,t130345),(8,t130346)])
theorem t92622_ok : checkTreeNode 12 85 11 [1,8,0,4,10,6,0,7,0,2,3] [] [] t92622 = true := by
  dsimp only [t92622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130343_ok,t130344_ok,t130345_ok,t130346_ok]
  decide +kernel
def t92621 : CertTree := (.branch false t130339 [(4,t130340),(6,t130341),(8,t130342)])
theorem t92621_ok : checkTreeNode 12 85 11 [1,8,10,4,0,6,0,7,0,2,3] [] [] t92621 = true := by
  dsimp only [t92621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130339_ok,t130340_ok,t130341_ok,t130342_ok]
  decide +kernel
def t92620 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t92620_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,7,0,2,3] [10] [] t92620 = true := by
  decide +kernel
def t92619 : CertTree := (.branch false t130335 [(2,t130336),(4,t130337),(8,t130338)])
theorem t92619_ok : checkTreeNode 12 85 11 [1,9,0,4,0,6,7,8,0,2,3] [] [] t92619 = true := by
  dsimp only [t92619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130335_ok,t130336_ok,t130337_ok,t130338_ok]
  decide +kernel
def t92618 : CertTree := (.branch false t130331 [(2,t130332),(7,t130333),(8,t130334)])
theorem t92618_ok : checkTreeNode 12 85 11 [1,9,0,4,8,6,7,0,0,2,3] [] [] t92618 = true := by
  dsimp only [t92618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130331_ok,t130332_ok,t130333_ok,t130334_ok]
  decide +kernel
def t92617 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92617_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,7,10,9,2,3] [] [] t92617 = true := by
  decide +kernel
def t92616 : CertTree := (.conflictDup 3 5 8 11)
theorem t92616_ok : checkTreeNode 12 85 11 [1,0,8,4,10,6,7,0,9,2,3] [] [] t92616 = true := by
  decide +kernel
def t92615 : CertTree := (.conflictDup 0 2 8 10)
theorem t92615_ok : checkTreeNode 12 85 11 [1,10,8,4,0,6,7,0,9,2,3] [] [] t92615 = true := by
  decide +kernel
def t92614 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t92614_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,7,0,9,2,3] [10] [] t92614 = true := by
  decide +kernel
def t92613 : CertTree := (.conflictDup 2 4 8 10)
theorem t92613_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,7,9,10,2,3] [] [] t92613 = true := by
  decide +kernel
def t92612 : CertTree := (.conflictDup 4 6 6 8)
theorem t92612_ok : checkTreeNode 12 85 11 [1,0,8,4,10,6,7,9,0,2,3] [] [] t92612 = true := by
  decide +kernel
def t92611 : CertTree := (.conflictDup 1 4 5 8)
theorem t92611_ok : checkTreeNode 12 85 11 [1,10,8,4,0,6,7,9,0,2,3] [] [] t92611 = true := by
  decide +kernel
def t92610 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92610_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,7,9,0,2,3] [10] [] t92610 = true := by
  decide +kernel
def t92609 : CertTree := (.branch false t130327 [(4,t130328),(7,t130329),(8,t130330)])
theorem t92609_ok : checkTreeNode 12 85 11 [1,9,8,4,0,6,7,0,0,2,3] [] [] t92609 = true := by
  dsimp only [t92609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130327_ok,t130328_ok,t130329_ok,t130330_ok]
  decide +kernel
def t92608 : CertTree := (.branch false t130323 [(2,t130324),(4,t130325),(7,t130326)])
theorem t92608_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,7,0,10,2,3] [] [] t92608 = true := by
  dsimp only [t92608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130323_ok,t130324_ok,t130325_ok,t130326_ok]
  decide +kernel
def t92607 : CertTree := (.branch false t130319 [(2,t130320),(4,t130321),(8,t130322)])
theorem t92607_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,7,10,0,2,3] [] [] t92607 = true := by
  dsimp only [t92607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130319_ok,t130320_ok,t130321_ok,t130322_ok]
  decide +kernel
def t92606 : CertTree := (.branch false t130315 [(2,t130316),(7,t130317),(8,t130318)])
theorem t92606_ok : checkTreeNode 12 85 11 [1,8,0,4,10,6,7,0,0,2,3] [] [] t92606 = true := by
  dsimp only [t92606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130315_ok,t130316_ok,t130317_ok,t130318_ok]
  decide +kernel
def t92605 : CertTree := (.branch false t130311 [(4,t130312),(7,t130313),(8,t130314)])
theorem t92605_ok : checkTreeNode 12 85 11 [1,8,10,4,0,6,7,0,0,2,3] [] [] t92605 = true := by
  dsimp only [t92605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130311_ok,t130312_ok,t130313_ok,t130314_ok]
  decide +kernel
def t92604 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t92604_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,7,0,0,2,3] [10] [] t92604 = true := by
  decide +kernel
def t92603 : CertTree := (.advance 3 5 t130310)
theorem t92603_ok : checkTreeNode 12 85 11 [1,9,0,4,7,6,0,8,0,2,3] [] [] t92603 = true := by
  dsimp only [t92603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130310_ok]
  decide +kernel
def t92602 : CertTree := (.advance 3 5 t130309)
theorem t92602_ok : checkTreeNode 12 85 11 [1,9,0,4,7,6,8,0,0,2,3] [] [] t92602 = true := by
  dsimp only [t92602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130309_ok]
  decide +kernel
def t92601 : CertTree := (.dual 10 [(1,p 0x2e88e730739439c834518828c2),(5,p 0x2239ce)] [])
theorem t92601_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,0,0,10,2,3] [] [] t92601 = true := by
  decide +kernel
def t92600 : CertTree := (.advance 3 5 t130308)
theorem t92600_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,0,10,0,2,3] [] [] t92600 = true := by
  dsimp only [t92600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130308_ok]
  decide +kernel
def t92599 : CertTree := (.advance 3 5 t130307)
theorem t92599_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,10,0,0,2,3] [] [] t92599 = true := by
  dsimp only [t92599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130307_ok]
  decide +kernel
def t92598 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t92598_ok : checkTreeNode 12 85 11 [1,8,10,4,7,6,0,0,0,2,3] [] [] t92598 = true := by
  decide +kernel
def t92597 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t92597_ok : checkTreeNode 12 85 11 [1,8,0,4,7,6,0,0,0,2,3] [10] [] t92597 = true := by
  decide +kernel
def t56136 : CertTree := (.branch false t92661 [(2,t92662),(4,t92663),(5,t92664),(7,t92665)])
theorem t56136_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,6,0,9,2,3] [] [] t56136 = true := by
  dsimp only [t56136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92661_ok,t92662_ok,t92663_ok,t92664_ok,t92665_ok]
  decide +kernel
def t56135 : CertTree := (.branch false t92656 [(2,t92657),(4,t92658),(5,t92659),(8,t92660)])
theorem t56135_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,6,9,0,2,3] [] [] t56135 = true := by
  dsimp only [t56135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92656_ok,t92657_ok,t92658_ok,t92659_ok,t92660_ok]
  decide +kernel
def t56134 : CertTree := (.branch false t92651 [(2,t92652),(4,t92653),(7,t92654),(8,t92655)])
theorem t56134_ok : checkTreeNode 12 85 10 [1,7,0,4,0,9,6,0,0,2,3] [] [] t56134 = true := by
  dsimp only [t56134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92651_ok,t92652_ok,t92653_ok,t92654_ok,t92655_ok]
  decide +kernel
def t56133 : CertTree := (.branch false t92646 [(2,t92647),(5,t92648),(7,t92649),(8,t92650)])
theorem t56133_ok : checkTreeNode 12 85 10 [1,7,0,4,9,0,6,0,0,2,3] [] [] t56133 = true := by
  dsimp only [t56133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92646_ok,t92647_ok,t92648_ok,t92649_ok,t92650_ok]
  decide +kernel
def t56132 : CertTree := (.branch false t92641 [(4,t92642),(5,t92643),(7,t92644),(8,t92645)])
theorem t56132_ok : checkTreeNode 12 85 10 [1,7,9,4,0,0,6,0,0,2,3] [] [] t56132 = true := by
  dsimp only [t56132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92641_ok,t92642_ok,t92643_ok,t92644_ok,t92645_ok]
  decide +kernel
def t56131 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t56131_ok : checkTreeNode 12 85 10 [1,7,0,4,0,0,6,0,0,2,3] [9] [] t56131 = true := by
  decide +kernel
def t56130 : CertTree := (.branch false t92636 [(1,t92637),(2,t92638),(4,t92639),(7,t92640)])
theorem t56130_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,0,7,2,3] [] [] t56130 = true := by
  dsimp only [t56130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92636_ok,t92637_ok,t92638_ok,t92639_ok,t92640_ok]
  decide +kernel
def t56129 : CertTree := (.conflictDup 5 7 8 11)
theorem t56129_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,7,9,2,3] [] [] t56129 = true := by
  decide +kernel
def t56128 : CertTree := (.conflictDup 4 6 6 8)
theorem t56128_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,8,7,0,2,3] [] [] t56128 = true := by
  decide +kernel
def t56127 : CertTree := (.branch false t92632 [(1,t92633),(4,t92634),(8,t92635)])
theorem t56127_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,8,7,0,2,3] [] [] t56127 = true := by
  dsimp only [t56127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92632_ok,t92633_ok,t92634_ok,t92635_ok]
  decide +kernel
def t56126 : CertTree := (.advance 0 2 t92631)
theorem t56126_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,8,7,0,2,3] [] [] t56126 = true := by
  dsimp only [t56126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92631_ok]
  decide +kernel
def t56125 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56125_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,7,0,2,3] [9] [] t56125 = true := by
  decide +kernel
def t56124 : CertTree := (.conflictDup 4 6 8 11)
theorem t56124_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,0,7,9,2,3] [] [] t56124 = true := by
  decide +kernel
def t56123 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56123_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,9,7,0,2,3] [] [] t56123 = true := by
  decide +kernel
def t56122 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56122_ok : checkTreeNode 12 85 10 [1,0,9,4,8,6,0,7,0,2,3] [] [] t56122 = true := by
  decide +kernel
def t56121 : CertTree := (.advance 0 2 t92630)
theorem t56121_ok : checkTreeNode 12 85 10 [1,9,0,4,8,6,0,7,0,2,3] [] [] t56121 = true := by
  dsimp only [t56121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92630_ok]
  decide +kernel
def t56120 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56120_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,0,7,0,2,3] [9] [] t56120 = true := by
  decide +kernel
def t56119 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t56119_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,0,7,9,2,3] [] [] t56119 = true := by
  decide +kernel
def t56118 : CertTree := (.branch false t92626 [(1,t92627),(4,t92628),(8,t92629)])
theorem t56118_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,9,7,0,2,3] [] [] t56118 = true := by
  dsimp only [t56118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92626_ok,t92627_ok,t92628_ok,t92629_ok]
  decide +kernel
def t56117 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56117_ok : checkTreeNode 12 85 10 [1,0,8,4,9,6,0,7,0,2,3] [] [] t56117 = true := by
  decide +kernel
def t56116 : CertTree := (.advance 0 2 t92625)
theorem t56116_ok : checkTreeNode 12 85 10 [1,9,8,4,0,6,0,7,0,2,3] [] [] t56116 = true := by
  dsimp only [t56116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92625_ok]
  decide +kernel
def t56115 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t56115_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,0,7,0,2,3] [9] [] t56115 = true := by
  decide +kernel
def t56114 : CertTree := (.branch false t92620 [(2,t92621),(4,t92622),(6,t92623),(8,t92624)])
theorem t56114_ok : checkTreeNode 12 85 10 [1,8,0,4,0,6,0,7,0,2,3] [] [] t56114 = true := by
  dsimp only [t56114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92620_ok,t92621_ok,t92622_ok,t92623_ok,t92624_ok]
  decide +kernel
def t56113 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t56113_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,7,8,9,2,3] [] [] t56113 = true := by
  decide +kernel
def t56112 : CertTree := (.conflictDup 4 6 6 8)
theorem t56112_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,7,8,0,2,3] [] [] t56112 = true := by
  decide +kernel
def t56111 : CertTree := (.conflictDup 2 4 5 7)
theorem t56111_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,7,8,0,2,3] [] [] t56111 = true := by
  decide +kernel
def t56110 : CertTree := (.advance 0 2 t92619)
theorem t56110_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,7,8,0,2,3] [] [] t56110 = true := by
  dsimp only [t56110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92619_ok]
  decide +kernel
def t56109 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56109_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,7,8,0,2,3] [9] [] t56109 = true := by
  decide +kernel
def t56108 : CertTree := (.conflictDup 4 6 8 11)
theorem t56108_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,7,0,9,2,3] [] [] t56108 = true := by
  decide +kernel
def t56107 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56107_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,7,9,0,2,3] [] [] t56107 = true := by
  decide +kernel
def t56106 : CertTree := (.conflictDup 2 4 5 7)
theorem t56106_ok : checkTreeNode 12 85 10 [1,0,9,4,8,6,7,0,0,2,3] [] [] t56106 = true := by
  decide +kernel
def t56105 : CertTree := (.advance 0 2 t92618)
theorem t56105_ok : checkTreeNode 12 85 10 [1,9,0,4,8,6,7,0,0,2,3] [] [] t56105 = true := by
  dsimp only [t56105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92618_ok]
  decide +kernel
def t56104 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56104_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,7,0,0,2,3] [9] [] t56104 = true := by
  decide +kernel
def t56103 : CertTree := (.branch false t92614 [(1,t92615),(4,t92616),(7,t92617)])
theorem t56103_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,7,0,9,2,3] [] [] t56103 = true := by
  dsimp only [t56103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92614_ok,t92615_ok,t92616_ok,t92617_ok]
  decide +kernel
def t56102 : CertTree := (.branch false t92610 [(1,t92611),(4,t92612),(8,t92613)])
theorem t56102_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,7,9,0,2,3] [] [] t56102 = true := by
  dsimp only [t56102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92610_ok,t92611_ok,t92612_ok,t92613_ok]
  decide +kernel
def t56101 : CertTree := (.conflictDup 3 5 5 7)
theorem t56101_ok : checkTreeNode 12 85 10 [1,0,8,4,9,6,7,0,0,2,3] [] [] t56101 = true := by
  decide +kernel
def t56100 : CertTree := (.advance 0 2 t92609)
theorem t56100_ok : checkTreeNode 12 85 10 [1,9,8,4,0,6,7,0,0,2,3] [] [] t56100 = true := by
  dsimp only [t56100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92609_ok]
  decide +kernel
def t56099 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56099_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,7,0,0,2,3] [9] [] t56099 = true := by
  decide +kernel
def t56098 : CertTree := (.branch false t92604 [(2,t92605),(4,t92606),(7,t92607),(8,t92608)])
theorem t56098_ok : checkTreeNode 12 85 10 [1,8,0,4,0,6,7,0,0,2,3] [] [] t56098 = true := by
  dsimp only [t56098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92604_ok,t92605_ok,t92606_ok,t92607_ok,t92608_ok]
  decide +kernel
def t56097 : CertTree := (.conflictDup 3 5 8 10)
theorem t56097_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,0,8,9,2,3] [] [] t56097 = true := by
  decide +kernel
def t56096 : CertTree := (.conflictDup 3 6 6 8)
theorem t56096_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,9,8,0,2,3] [] [] t56096 = true := by
  decide +kernel
def t56095 : CertTree := (.conflictDup 2 4 4 6)
theorem t56095_ok : checkTreeNode 12 85 10 [1,0,9,4,7,6,0,8,0,2,3] [] [] t56095 = true := by
  decide +kernel
def t56094 : CertTree := (.advance 0 2 t92603)
theorem t56094_ok : checkTreeNode 12 85 10 [1,9,0,4,7,6,0,8,0,2,3] [] [] t56094 = true := by
  dsimp only [t56094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92603_ok]
  decide +kernel
def t56093 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56093_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,0,8,0,2,3] [9] [] t56093 = true := by
  decide +kernel
def t56092 : CertTree := (.conflictDup 5 7 8 11)
theorem t56092_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,8,0,9,2,3] [] [] t56092 = true := by
  decide +kernel
def t56091 : CertTree := (.conflictDup 3 6 6 8)
theorem t56091_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,8,9,0,2,3] [] [] t56091 = true := by
  decide +kernel
def t56090 : CertTree := (.conflictDup 2 4 4 6)
theorem t56090_ok : checkTreeNode 12 85 10 [1,0,9,4,7,6,8,0,0,2,3] [] [] t56090 = true := by
  decide +kernel
def t56089 : CertTree := (.advance 0 2 t92602)
theorem t56089_ok : checkTreeNode 12 85 10 [1,9,0,4,7,6,8,0,0,2,3] [] [] t56089 = true := by
  dsimp only [t56089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92602_ok]
  decide +kernel
def t56088 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56088_ok : checkTreeNode 12 85 10 [1,0,0,4,7,6,8,0,0,2,3] [9] [] t56088 = true := by
  decide +kernel
def t56087 : CertTree := (.branch false t92597 [(2,t92598),(6,t92599),(7,t92600),(8,t92601)])
theorem t56087_ok : checkTreeNode 12 85 10 [1,8,0,4,7,6,0,0,0,2,3] [] [] t56087 = true := by
  dsimp only [t56087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92597_ok,t92598_ok,t92599_ok,t92600_ok,t92601_ok]
  decide +kernel
def t30035 : CertTree := (.branch false t56131 [(2,t56132),(4,t56133),(5,t56134),(7,t56135),(8,t56136)])
theorem t30035_ok : checkTreeNode 12 85 9 [1,7,0,4,0,0,6,0,0,2,3] [] [] t30035 = true := by
  dsimp only [t30035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56131_ok,t56132_ok,t56133_ok,t56134_ok,t56135_ok,t56136_ok]
  decide +kernel
def t30034 : CertTree := (.dual 10000 [(417,p 0x2a41cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t30034_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,8,7,2,3] [] [] t30034 = true := by
  decide +kernel
def t30033 : CertTree := (.advance 8 10 t56130)
theorem t30033_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,8,0,7,2,3] [] [] t30033 = true := by
  dsimp only [t30033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56130_ok]
  decide +kernel
def t30032 : CertTree := (.conflictDup 3 5 8 11)
theorem t30032_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,0,0,7,2,3] [] [] t30032 = true := by
  decide +kernel
def t30031 : CertTree := (.conflictDup 2 4 8 11)
theorem t30031_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,0,0,7,2,3] [] [] t30031 = true := by
  decide +kernel
def t30030 : CertTree := (.conflictDup 0 2 8 10)
theorem t30030_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,0,0,7,2,3] [] [] t30030 = true := by
  decide +kernel
def t30029 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t30029_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,0,7,2,3] [8] [] t30029 = true := by
  decide +kernel
def t30028 : CertTree := (.dual 10000 [(417,p 0x2a41cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t30028_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,7,8,2,3] [] [] t30028 = true := by
  decide +kernel
def t30027 : CertTree := (.branch false t56125 [(1,t56126),(2,t56127),(4,t56128),(8,t56129)])
theorem t30027_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,8,7,0,2,3] [] [] t30027 = true := by
  dsimp only [t30027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56125_ok,t56126_ok,t56127_ok,t56128_ok,t56129_ok]
  decide +kernel
def t30026 : CertTree := (.branch false t56120 [(1,t56121),(2,t56122),(6,t56123),(8,t56124)])
theorem t30026_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,0,7,0,2,3] [] [] t30026 = true := by
  dsimp only [t30026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56120_ok,t56121_ok,t56122_ok,t56123_ok,t56124_ok]
  decide +kernel
def t30025 : CertTree := (.branch false t56115 [(1,t56116),(4,t56117),(6,t56118),(8,t56119)])
theorem t30025_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,0,7,0,2,3] [] [] t30025 = true := by
  dsimp only [t30025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56115_ok,t56116_ok,t56117_ok,t56118_ok,t56119_ok]
  decide +kernel
def t30024 : CertTree := (.advance 0 2 t56114)
theorem t30024_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,0,7,0,2,3] [] [] t30024 = true := by
  dsimp only [t30024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56114_ok]
  decide +kernel
def t30023 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t30023_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,7,0,2,3] [8] [] t30023 = true := by
  decide +kernel
def t30022 : CertTree := (.conflictDup 5 7 8 11)
theorem t30022_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,7,0,8,2,3] [] [] t30022 = true := by
  decide +kernel
def t30021 : CertTree := (.branch false t56109 [(1,t56110),(2,t56111),(4,t56112),(8,t56113)])
theorem t30021_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,7,8,0,2,3] [] [] t30021 = true := by
  dsimp only [t30021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56109_ok,t56110_ok,t56111_ok,t56112_ok,t56113_ok]
  decide +kernel
def t30020 : CertTree := (.branch false t56104 [(1,t56105),(2,t56106),(7,t56107),(8,t56108)])
theorem t30020_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,7,0,0,2,3] [] [] t30020 = true := by
  dsimp only [t30020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56104_ok,t56105_ok,t56106_ok,t56107_ok,t56108_ok]
  decide +kernel
def t30019 : CertTree := (.branch false t56099 [(1,t56100),(4,t56101),(7,t56102),(8,t56103)])
theorem t30019_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,7,0,0,2,3] [] [] t30019 = true := by
  dsimp only [t30019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56099_ok,t56100_ok,t56101_ok,t56102_ok,t56103_ok]
  decide +kernel
def t30018 : CertTree := (.advance 0 2 t56098)
theorem t30018_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,7,0,0,2,3] [] [] t30018 = true := by
  dsimp only [t30018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56098_ok]
  decide +kernel
def t30017 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t30017_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,7,0,0,2,3] [8] [] t30017 = true := by
  decide +kernel
def t30016 : CertTree := (.conflictDup 4 6 8 11)
theorem t30016_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,0,8,2,3] [] [] t30016 = true := by
  decide +kernel
def t30015 : CertTree := (.branch false t56093 [(1,t56094),(2,t56095),(6,t56096),(8,t56097)])
theorem t30015_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,8,0,2,3] [] [] t30015 = true := by
  dsimp only [t30015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56093_ok,t56094_ok,t56095_ok,t56096_ok,t56097_ok]
  decide +kernel
def t30014 : CertTree := (.branch false t56088 [(1,t56089),(2,t56090),(7,t56091),(8,t56092)])
theorem t30014_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,8,0,0,2,3] [] [] t30014 = true := by
  dsimp only [t30014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56088_ok,t56089_ok,t56090_ok,t56091_ok,t56092_ok]
  decide +kernel
def t30013 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t30013_ok : checkTreeNode 12 85 9 [1,0,8,4,7,6,0,0,0,2,3] [] [] t30013 = true := by
  decide +kernel
def t30012 : CertTree := (.advance 0 2 t56087)
theorem t30012_ok : checkTreeNode 12 85 9 [1,8,0,4,7,6,0,0,0,2,3] [] [] t30012 = true := by
  dsimp only [t30012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56087_ok]
  decide +kernel
def t30011 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t30011_ok : checkTreeNode 12 85 9 [1,0,0,4,7,6,0,0,0,2,3] [8] [] t30011 = true := by
  decide +kernel
def t15229 : CertTree := (.advance 0 2 t30035)
theorem t15229_ok : checkTreeNode 12 85 8 [1,7,0,4,0,0,6,0,0,2,3] [] [] t15229 = true := by
  dsimp only [t15229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30035_ok]
  decide +kernel
def t15228 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t15228_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,0,0,2,3] [7] [] t15228 = true := by
  decide +kernel
def t15227 : CertTree := (.branch false t30029 [(1,t30030),(2,t30031),(4,t30032),(6,t30033),(7,t30034)])
theorem t15227_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,0,7,2,3] [] [] t15227 = true := by
  dsimp only [t15227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30029_ok,t30030_ok,t30031_ok,t30032_ok,t30033_ok,t30034_ok]
  decide +kernel
def t15226 : CertTree := (.branch false t30023 [(1,t30024),(2,t30025),(4,t30026),(6,t30027),(8,t30028)])
theorem t15226_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,7,0,2,3] [] [] t15226 = true := by
  dsimp only [t15226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30023_ok,t30024_ok,t30025_ok,t30026_ok,t30027_ok,t30028_ok]
  decide +kernel
def t15225 : CertTree := (.branch false t30017 [(1,t30018),(2,t30019),(4,t30020),(7,t30021),(8,t30022)])
theorem t15225_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,7,0,0,2,3] [] [] t15225 = true := by
  dsimp only [t15225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30017_ok,t30018_ok,t30019_ok,t30020_ok,t30021_ok,t30022_ok]
  decide +kernel
def t15224 : CertTree := (.branch false t30011 [(1,t30012),(2,t30013),(6,t30014),(7,t30015),(8,t30016)])
theorem t15224_ok : checkTreeNode 12 85 8 [1,0,0,4,7,6,0,0,0,2,3] [] [] t15224 = true := by
  dsimp only [t15224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30011_ok,t30012_ok,t30013_ok,t30014_ok,t30015_ok,t30016_ok]
  decide +kernel
end Pure12L85
