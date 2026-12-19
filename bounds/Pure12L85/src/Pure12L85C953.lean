import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210767 : CertTree := (.conflictDup 1 3 7 10)
theorem t210767_ok : checkTreeNode 12 85 17 [1,6,16,11,4,13,8,10,9,3,2] [] [] t210767 = true := by
  decide +kernel
def t210766 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210766_ok : checkTreeNode 12 85 17 [1,6,0,11,4,13,8,10,9,3,2] [16] [] t210766 = true := by
  decide +kernel
def t210765 : CertTree := (.conflictDup 2 4 7 11)
theorem t210765_ok : checkTreeNode 12 85 17 [1,6,16,8,4,14,11,9,10,3,2] [] [] t210765 = true := by
  decide +kernel
def t210764 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210764_ok : checkTreeNode 12 85 17 [1,6,0,8,4,14,11,9,10,3,2] [16] [] t210764 = true := by
  decide +kernel
def t209839 : CertTree := (.branch false t210766 [(2,t210767)])
theorem t209839_ok : checkTreeNode 12 85 16 [1,6,0,11,4,13,8,10,9,3,2] [] [] t209839 = true := by
  dsimp only [t209839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210766_ok,t210767_ok]
  decide +kernel
def t209838 : CertTree := (.conflictDup 2 5 7 11)
theorem t209838_ok : checkTreeNode 12 85 16 [1,6,15,10,4,8,9,11,13,3,2] [] [] t209838 = true := by
  decide +kernel
def t209837 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209837_ok : checkTreeNode 12 85 16 [1,6,0,10,4,8,9,11,13,3,2] [15] [] t209837 = true := by
  decide +kernel
def t209836 : CertTree := (.branch false t210764 [(2,t210765)])
theorem t209836_ok : checkTreeNode 12 85 16 [1,6,0,8,4,14,11,9,10,3,2] [] [] t209836 = true := by
  dsimp only [t209836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210764_ok,t210765_ok]
  decide +kernel
def t209835 : CertTree := (.conflictDup 1 4 7 11)
theorem t209835_ok : checkTreeNode 12 85 16 [1,6,15,8,4,10,9,11,13,3,2] [] [] t209835 = true := by
  decide +kernel
def t209834 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209834_ok : checkTreeNode 12 85 16 [1,6,0,8,4,10,9,11,13,3,2] [15] [] t209834 = true := by
  decide +kernel
def t206607 : CertTree := (.advance 3 5 t209839)
theorem t206607_ok : checkTreeNode 12 85 15 [1,6,0,11,4,13,8,10,9,3,2] [] [] t206607 = true := by
  dsimp only [t206607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209839_ok]
  decide +kernel
def t206606 : CertTree := (.conflictDup 5 7 7 10)
theorem t206606_ok : checkTreeNode 12 85 15 [1,6,11,0,4,8,14,9,10,3,2] [] [] t206606 = true := by
  decide +kernel
def t206605 : CertTree := (.conflictDup 0 3 3 5)
theorem t206605_ok : checkTreeNode 12 85 15 [1,6,11,14,4,8,0,9,10,3,2] [] [] t206605 = true := by
  decide +kernel
def t206604 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t206604_ok : checkTreeNode 12 85 15 [1,6,11,0,4,8,0,9,10,3,2] [14] [] t206604 = true := by
  decide +kernel
def t206603 : CertTree := (.branch false t209837 [(2,t209838)])
theorem t206603_ok : checkTreeNode 12 85 15 [1,6,0,10,4,8,9,11,13,3,2] [] [] t206603 = true := by
  dsimp only [t206603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209837_ok,t209838_ok]
  decide +kernel
def t206602 : CertTree := (.conflictDup 1 3 8 10)
theorem t206602_ok : checkTreeNode 12 85 15 [1,6,11,9,4,8,0,10,14,3,2] [] [] t206602 = true := by
  decide +kernel
def t206601 : CertTree := (.conflictDup 2 5 6 8)
theorem t206601_ok : checkTreeNode 12 85 15 [1,6,11,9,4,8,14,10,0,3,2] [] [] t206601 = true := by
  decide +kernel
def t206600 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206600_ok : checkTreeNode 12 85 15 [1,6,11,9,4,8,0,10,0,3,2] [14] [] t206600 = true := by
  decide +kernel
def t206599 : CertTree := (.advance 8 11 t209836)
theorem t206599_ok : checkTreeNode 12 85 15 [1,6,0,8,4,14,11,9,10,3,2] [] [] t206599 = true := by
  dsimp only [t206599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209836_ok]
  decide +kernel
def t206598 : CertTree := (.conflictDup 2 4 7 10)
theorem t206598_ok : checkTreeNode 12 85 15 [1,6,14,8,4,0,11,9,10,3,2] [] [] t206598 = true := by
  decide +kernel
def t206597 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206597_ok : checkTreeNode 12 85 15 [1,6,0,8,4,0,11,9,10,3,2] [14] [] t206597 = true := by
  decide +kernel
def t206596 : CertTree := (.conflictDup 3 6 7 11)
theorem t206596_ok : checkTreeNode 12 85 15 [1,6,0,8,4,14,9,11,10,3,2] [] [] t206596 = true := by
  decide +kernel
def t206595 : CertTree := (.conflictDup 2 5 7 11)
theorem t206595_ok : checkTreeNode 12 85 15 [1,6,14,8,4,0,9,11,10,3,2] [] [] t206595 = true := by
  decide +kernel
def t206594 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206594_ok : checkTreeNode 12 85 15 [1,6,0,8,4,0,9,11,10,3,2] [14] [] t206594 = true := by
  decide +kernel
def t206593 : CertTree := (.conflictDup 1 5 7 11)
theorem t206593_ok : checkTreeNode 12 85 15 [1,6,11,8,4,0,9,14,10,3,2] [] [] t206593 = true := by
  decide +kernel
def t206592 : CertTree := (.conflictDup 2 5 5 7)
theorem t206592_ok : checkTreeNode 12 85 15 [1,6,11,8,4,14,9,0,10,3,2] [] [] t206592 = true := by
  decide +kernel
def t206591 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206591_ok : checkTreeNode 12 85 15 [1,6,11,8,4,0,9,0,10,3,2] [14] [] t206591 = true := by
  decide +kernel
def t206590 : CertTree := (.branch false t209834 [(2,t209835)])
theorem t206590_ok : checkTreeNode 12 85 15 [1,6,0,8,4,10,9,11,13,3,2] [] [] t206590 = true := by
  dsimp only [t206590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209834_ok,t209835_ok]
  decide +kernel
def t197398 : CertTree := (.advance 8 11 t206607)
theorem t197398_ok : checkTreeNode 12 85 14 [1,6,0,11,4,13,8,10,9,3,2] [] [] t197398 = true := by
  dsimp only [t197398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206607_ok]
  decide +kernel
def t197397 : CertTree := (.conflictDup 2 4 7 11)
theorem t197397_ok : checkTreeNode 12 85 14 [1,6,13,11,4,0,8,10,9,3,2] [] [] t197397 = true := by
  decide +kernel
def t197396 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197396_ok : checkTreeNode 12 85 14 [1,6,0,11,4,0,8,10,9,3,2] [13] [] t197396 = true := by
  decide +kernel
def t197395 : CertTree := (.conflictDup 4 7 7 11)
theorem t197395_ok : checkTreeNode 12 85 14 [1,6,10,0,4,13,8,11,9,3,2] [] [] t197395 = true := by
  decide +kernel
def t197394 : CertTree := (.conflictDup 2 4 7 10)
theorem t197394_ok : checkTreeNode 12 85 14 [1,6,10,13,4,0,8,11,9,3,2] [] [] t197394 = true := by
  decide +kernel
def t197393 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197393_ok : checkTreeNode 12 85 14 [1,6,10,0,4,0,8,11,9,3,2] [13] [] t197393 = true := by
  decide +kernel
def t197392 : CertTree := (.branch false t206604 [(3,t206605),(6,t206606)])
theorem t197392_ok : checkTreeNode 12 85 14 [1,6,11,0,4,8,0,9,10,3,2] [] [] t197392 = true := by
  dsimp only [t197392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206604_ok,t206605_ok,t206606_ok]
  decide +kernel
def t197391 : CertTree := (.conflictDup 3 6 7 11)
theorem t197391_ok : checkTreeNode 12 85 14 [1,6,0,13,4,8,10,9,11,3,2] [] [] t197391 = true := by
  decide +kernel
def t197390 : CertTree := (.conflictDup 0 3 7 9)
theorem t197390_ok : checkTreeNode 12 85 14 [1,6,13,0,4,8,10,9,11,3,2] [] [] t197390 = true := by
  decide +kernel
def t197389 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t197389_ok : checkTreeNode 12 85 14 [1,6,0,0,4,8,10,9,11,3,2] [13] [] t197389 = true := by
  decide +kernel
def t197388 : CertTree := (.conflictDup 5 7 8 11)
theorem t197388_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,10,9,13,3,2] [] [] t197388 = true := by
  decide +kernel
def t197387 : CertTree := (.conflictDup 1 3 6 8)
theorem t197387_ok : checkTreeNode 12 85 14 [1,6,13,11,4,8,10,9,0,3,2] [] [] t197387 = true := by
  decide +kernel
def t197386 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197386_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,10,9,0,3,2] [13] [] t197386 = true := by
  decide +kernel
def t197385 : CertTree := (.conflictDup 3 6 7 9)
theorem t197385_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,11,9,13,3,2] [] [] t197385 = true := by
  decide +kernel
def t197384 : CertTree := (.conflictDup 0 3 6 8)
theorem t197384_ok : checkTreeNode 12 85 14 [1,6,13,10,4,8,11,9,0,3,2] [] [] t197384 = true := by
  decide +kernel
def t197383 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197383_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,11,9,0,3,2] [13] [] t197383 = true := by
  decide +kernel
def t197382 : CertTree := (.conflictDup 0 3 8 11)
theorem t197382_ok : checkTreeNode 12 85 14 [1,6,11,10,4,8,0,9,13,3,2] [] [] t197382 = true := by
  decide +kernel
def t197381 : CertTree := (.conflictDup 3 6 6 8)
theorem t197381_ok : checkTreeNode 12 85 14 [1,6,11,10,4,8,13,9,0,3,2] [] [] t197381 = true := by
  decide +kernel
def t197380 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197380_ok : checkTreeNode 12 85 14 [1,6,11,10,4,8,0,9,0,3,2] [13] [] t197380 = true := by
  decide +kernel
def t197379 : CertTree := (.conflictDup 1 3 8 10)
theorem t197379_ok : checkTreeNode 12 85 14 [1,6,10,0,4,8,11,9,13,3,2] [] [] t197379 = true := by
  decide +kernel
def t197378 : CertTree := (.conflictDup 2 4 4 7)
theorem t197378_ok : checkTreeNode 12 85 14 [1,6,10,13,4,8,11,9,0,3,2] [] [] t197378 = true := by
  decide +kernel
def t197377 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197377_ok : checkTreeNode 12 85 14 [1,6,10,0,4,8,11,9,0,3,2] [13] [] t197377 = true := by
  decide +kernel
def t197376 : CertTree := (.conflictDup 1 3 8 10)
theorem t197376_ok : checkTreeNode 12 85 14 [1,6,10,11,4,8,0,9,13,3,2] [] [] t197376 = true := by
  decide +kernel
def t197375 : CertTree := (.conflictDup 2 4 5 7)
theorem t197375_ok : checkTreeNode 12 85 14 [1,6,10,11,4,8,13,9,0,3,2] [] [] t197375 = true := by
  decide +kernel
def t197374 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197374_ok : checkTreeNode 12 85 14 [1,6,10,11,4,8,0,9,0,3,2] [13] [] t197374 = true := by
  decide +kernel
def t197373 : CertTree := (.conflictDup 3 6 7 9)
theorem t197373_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,9,10,13,3,2] [] [] t197373 = true := by
  decide +kernel
def t197372 : CertTree := (.conflictDup 1 3 6 8)
theorem t197372_ok : checkTreeNode 12 85 14 [1,6,13,11,4,8,9,10,0,3,2] [] [] t197372 = true := by
  decide +kernel
def t197371 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197371_ok : checkTreeNode 12 85 14 [1,6,0,11,4,8,9,10,0,3,2] [13] [] t197371 = true := by
  decide +kernel
def t197370 : CertTree := (.advance 3 5 t206603)
theorem t197370_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,9,11,13,3,2] [] [] t197370 = true := by
  dsimp only [t197370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206603_ok]
  decide +kernel
def t197369 : CertTree := (.conflictDup 0 3 6 8)
theorem t197369_ok : checkTreeNode 12 85 14 [1,6,13,10,4,8,9,11,0,3,2] [] [] t197369 = true := by
  decide +kernel
def t197368 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197368_ok : checkTreeNode 12 85 14 [1,6,0,10,4,8,9,11,0,3,2] [13] [] t197368 = true := by
  decide +kernel
def t197367 : CertTree := (.branch false t206600 [(6,t206601),(8,t206602)])
theorem t197367_ok : checkTreeNode 12 85 14 [1,6,11,9,4,8,0,10,0,3,2] [] [] t197367 = true := by
  dsimp only [t197367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206600_ok,t206601_ok,t206602_ok]
  decide +kernel
def t197366 : CertTree := (.conflictDup 0 3 8 10)
theorem t197366_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,11,10,13,3,2] [] [] t197366 = true := by
  decide +kernel
def t197365 : CertTree := (.conflictDup 0 4 5 8)
theorem t197365_ok : checkTreeNode 12 85 14 [1,6,9,13,4,8,11,10,0,3,2] [] [] t197365 = true := by
  decide +kernel
def t197364 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197364_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,11,10,0,3,2] [13] [] t197364 = true := by
  decide +kernel
def t197363 : CertTree := (.conflictDup 5 7 8 11)
theorem t197363_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,10,11,13,3,2] [] [] t197363 = true := by
  decide +kernel
def t197362 : CertTree := (.conflictDup 0 4 5 8)
theorem t197362_ok : checkTreeNode 12 85 14 [1,6,9,13,4,8,10,11,0,3,2] [] [] t197362 = true := by
  decide +kernel
def t197361 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197361_ok : checkTreeNode 12 85 14 [1,6,9,0,4,8,10,11,0,3,2] [13] [] t197361 = true := by
  decide +kernel
def t197360 : CertTree := (.branch false t206597 [(2,t206598),(5,t206599)])
theorem t197360_ok : checkTreeNode 12 85 14 [1,6,0,8,4,0,11,9,10,3,2] [] [] t197360 = true := by
  dsimp only [t197360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206597_ok,t206598_ok,t206599_ok]
  decide +kernel
def t197359 : CertTree := (.conflictDup 3 6 7 11)
theorem t197359_ok : checkTreeNode 12 85 14 [1,6,0,8,4,13,10,9,11,3,2] [] [] t197359 = true := by
  decide +kernel
def t197358 : CertTree := (.conflictDup 2 5 7 11)
theorem t197358_ok : checkTreeNode 12 85 14 [1,6,13,8,4,0,10,9,11,3,2] [] [] t197358 = true := by
  decide +kernel
def t197357 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197357_ok : checkTreeNode 12 85 14 [1,6,0,8,4,0,10,9,11,3,2] [13] [] t197357 = true := by
  decide +kernel
def t197356 : CertTree := (.conflictDup 4 7 7 10)
theorem t197356_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,10,9,13,3,2] [] [] t197356 = true := by
  decide +kernel
def t197355 : CertTree := (.conflictDup 1 3 6 8)
theorem t197355_ok : checkTreeNode 12 85 14 [1,6,13,8,4,11,10,9,0,3,2] [] [] t197355 = true := by
  decide +kernel
def t197354 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197354_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,10,9,0,3,2] [13] [] t197354 = true := by
  decide +kernel
def t197353 : CertTree := (.conflictDup 4 7 7 10)
theorem t197353_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,11,9,13,3,2] [] [] t197353 = true := by
  decide +kernel
def t197352 : CertTree := (.conflictDup 0 3 6 8)
theorem t197352_ok : checkTreeNode 12 85 14 [1,6,13,8,4,10,11,9,0,3,2] [] [] t197352 = true := by
  decide +kernel
def t197351 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197351_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,11,9,0,3,2] [13] [] t197351 = true := by
  decide +kernel
def t197350 : CertTree := (.conflictDup 0 3 8 11)
theorem t197350_ok : checkTreeNode 12 85 14 [1,6,11,8,4,10,0,9,13,3,2] [] [] t197350 = true := by
  decide +kernel
def t197349 : CertTree := (.conflictDup 3 6 6 8)
theorem t197349_ok : checkTreeNode 12 85 14 [1,6,11,8,4,10,13,9,0,3,2] [] [] t197349 = true := by
  decide +kernel
def t197348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197348_ok : checkTreeNode 12 85 14 [1,6,11,8,4,10,0,9,0,3,2] [13] [] t197348 = true := by
  decide +kernel
def t197347 : CertTree := (.conflictDup 2 4 8 11)
theorem t197347_ok : checkTreeNode 12 85 14 [1,6,10,8,4,0,11,9,13,3,2] [] [] t197347 = true := by
  decide +kernel
def t197346 : CertTree := (.conflictDup 1 4 5 7)
theorem t197346_ok : checkTreeNode 12 85 14 [1,6,10,8,4,13,11,9,0,3,2] [] [] t197346 = true := by
  decide +kernel
def t197345 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197345_ok : checkTreeNode 12 85 14 [1,6,10,8,4,0,11,9,0,3,2] [13] [] t197345 = true := by
  decide +kernel
def t197344 : CertTree := (.branch false t206594 [(2,t206595),(5,t206596)])
theorem t197344_ok : checkTreeNode 12 85 14 [1,6,0,8,4,0,9,11,10,3,2] [] [] t197344 = true := by
  dsimp only [t197344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206594_ok,t206595_ok,t206596_ok]
  decide +kernel
def t197343 : CertTree := (.branch false t206591 [(5,t206592),(7,t206593)])
theorem t197343_ok : checkTreeNode 12 85 14 [1,6,11,8,4,0,9,0,10,3,2] [] [] t197343 = true := by
  dsimp only [t197343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206591_ok,t206592_ok,t206593_ok]
  decide +kernel
def t197342 : CertTree := (.conflictDup 4 7 7 11)
theorem t197342_ok : checkTreeNode 12 85 14 [1,6,0,8,4,13,9,10,11,3,2] [] [] t197342 = true := by
  decide +kernel
def t197341 : CertTree := (.conflictDup 2 4 7 9)
theorem t197341_ok : checkTreeNode 12 85 14 [1,6,13,8,4,0,9,10,11,3,2] [] [] t197341 = true := by
  decide +kernel
def t197340 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197340_ok : checkTreeNode 12 85 14 [1,6,0,8,4,0,9,10,11,3,2] [13] [] t197340 = true := by
  decide +kernel
def t197339 : CertTree := (.conflictDup 3 6 7 9)
theorem t197339_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,9,10,13,3,2] [] [] t197339 = true := by
  decide +kernel
def t197338 : CertTree := (.conflictDup 1 3 6 8)
theorem t197338_ok : checkTreeNode 12 85 14 [1,6,13,8,4,11,9,10,0,3,2] [] [] t197338 = true := by
  decide +kernel
def t197337 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197337_ok : checkTreeNode 12 85 14 [1,6,0,8,4,11,9,10,0,3,2] [13] [] t197337 = true := by
  decide +kernel
def t197336 : CertTree := (.advance 4 6 t206590)
theorem t197336_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,9,11,13,3,2] [] [] t197336 = true := by
  dsimp only [t197336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206590_ok]
  decide +kernel
def t197335 : CertTree := (.conflictDup 0 3 6 8)
theorem t197335_ok : checkTreeNode 12 85 14 [1,6,13,8,4,10,9,11,0,3,2] [] [] t197335 = true := by
  decide +kernel
def t197334 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197334_ok : checkTreeNode 12 85 14 [1,6,0,8,4,10,9,11,0,3,2] [13] [] t197334 = true := by
  decide +kernel
def t197333 : CertTree := (.conflictDup 2 4 8 11)
theorem t197333_ok : checkTreeNode 12 85 14 [1,6,10,8,4,0,9,11,13,3,2] [] [] t197333 = true := by
  decide +kernel
def t197332 : CertTree := (.conflictDup 2 5 5 7)
theorem t197332_ok : checkTreeNode 12 85 14 [1,6,10,8,4,13,9,11,0,3,2] [] [] t197332 = true := by
  decide +kernel
def t197331 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197331_ok : checkTreeNode 12 85 14 [1,6,10,8,4,0,9,11,0,3,2] [13] [] t197331 = true := by
  decide +kernel
def t177603 : CertTree := (.branch false t197396 [(2,t197397),(5,t197398)])
theorem t177603_ok : checkTreeNode 12 85 13 [1,6,0,11,4,0,8,10,9,3,2] [] [] t177603 = true := by
  dsimp only [t177603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197396_ok,t197397_ok,t197398_ok]
  decide +kernel
def t177602 : CertTree := (.branch false t197393 [(3,t197394),(5,t197395)])
theorem t177602_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,8,11,9,3,2] [] [] t177602 = true := by
  dsimp only [t177602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197393_ok,t197394_ok,t197395_ok]
  decide +kernel
def t177601 : CertTree := (.conflictDup 6 8 8 11)
theorem t177601_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,8,9,12,3,2] [] [] t177601 = true := by
  decide +kernel
def t177600 : CertTree := (.conflictDup 2 5 5 8)
theorem t177600_ok : checkTreeNode 12 85 13 [1,6,12,11,4,10,8,9,0,3,2] [] [] t177600 = true := by
  decide +kernel
def t177599 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177599_ok : checkTreeNode 12 85 13 [1,6,0,11,4,10,8,9,0,3,2] [12] [] t177599 = true := by
  decide +kernel
def t177598 : CertTree := (.conflictDup 6 8 8 11)
theorem t177598_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,8,9,12,3,2] [] [] t177598 = true := by
  decide +kernel
def t177597 : CertTree := (.conflictDup 1 4 5 8)
theorem t177597_ok : checkTreeNode 12 85 13 [1,6,12,10,4,11,8,9,0,3,2] [] [] t177597 = true := by
  decide +kernel
def t177596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177596_ok : checkTreeNode 12 85 13 [1,6,0,10,4,11,8,9,0,3,2] [12] [] t177596 = true := by
  decide +kernel
def t177595 : CertTree := (.conflictDup 5 7 8 11)
theorem t177595_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,8,10,12,3,2] [] [] t177595 = true := by
  decide +kernel
def t177594 : CertTree := (.conflictDup 1 3 6 8)
theorem t177594_ok : checkTreeNode 12 85 13 [1,6,12,11,4,9,8,10,0,3,2] [] [] t177594 = true := by
  decide +kernel
def t177593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177593_ok : checkTreeNode 12 85 13 [1,6,0,11,4,9,8,10,0,3,2] [12] [] t177593 = true := by
  decide +kernel
def t177592 : CertTree := (.conflictDup 5 7 8 11)
theorem t177592_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,8,11,12,3,2] [] [] t177592 = true := by
  decide +kernel
def t177591 : CertTree := (.conflictDup 0 3 6 8)
theorem t177591_ok : checkTreeNode 12 85 13 [1,6,12,10,4,9,8,11,0,3,2] [] [] t177591 = true := by
  decide +kernel
def t177590 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177590_ok : checkTreeNode 12 85 13 [1,6,0,10,4,9,8,11,0,3,2] [12] [] t177590 = true := by
  decide +kernel
def t177589 : CertTree := (.conflictDup 4 6 8 11)
theorem t177589_ok : checkTreeNode 12 85 13 [1,6,0,9,4,12,8,10,11,3,2] [] [] t177589 = true := by
  decide +kernel
def t177588 : CertTree := (.conflictDup 2 4 7 9)
theorem t177588_ok : checkTreeNode 12 85 13 [1,6,12,9,4,0,8,10,11,3,2] [] [] t177588 = true := by
  decide +kernel
def t177587 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t177587_ok : checkTreeNode 12 85 13 [1,6,0,9,4,0,8,10,11,3,2] [12] [] t177587 = true := by
  decide +kernel
def t177586 : CertTree := (.conflictDup 4 6 8 10)
theorem t177586_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,8,10,12,3,2] [] [] t177586 = true := by
  decide +kernel
def t177585 : CertTree := (.conflictDup 1 3 6 8)
theorem t177585_ok : checkTreeNode 12 85 13 [1,6,12,9,4,11,8,10,0,3,2] [] [] t177585 = true := by
  decide +kernel
def t177584 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177584_ok : checkTreeNode 12 85 13 [1,6,0,9,4,11,8,10,0,3,2] [12] [] t177584 = true := by
  decide +kernel
def t177583 : CertTree := (.conflictDup 3 6 7 9)
theorem t177583_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,8,11,12,3,2] [] [] t177583 = true := by
  decide +kernel
def t177582 : CertTree := (.conflictDup 0 3 6 8)
theorem t177582_ok : checkTreeNode 12 85 13 [1,6,12,9,4,10,8,11,0,3,2] [] [] t177582 = true := by
  decide +kernel
def t177581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177581_ok : checkTreeNode 12 85 13 [1,6,0,9,4,10,8,11,0,3,2] [12] [] t177581 = true := by
  decide +kernel
def t177580 : CertTree := (.conflictDup 1 3 8 10)
theorem t177580_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,8,11,12,3,2] [] [] t177580 = true := by
  decide +kernel
def t177579 : CertTree := (.conflictDup 0 3 3 5)
theorem t177579_ok : checkTreeNode 12 85 13 [1,6,9,12,4,10,8,11,0,3,2] [] [] t177579 = true := by
  decide +kernel
def t177578 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177578_ok : checkTreeNode 12 85 13 [1,6,9,0,4,10,8,11,0,3,2] [12] [] t177578 = true := by
  decide +kernel
def t177577 : CertTree := (.advance 8 10 t197392)
theorem t177577_ok : checkTreeNode 12 85 13 [1,6,11,0,4,8,0,9,10,3,2] [] [] t177577 = true := by
  dsimp only [t177577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197392_ok]
  decide +kernel
def t177576 : CertTree := (.branch false t197389 [(2,t197390),(3,t197391)])
theorem t177576_ok : checkTreeNode 12 85 13 [1,6,0,0,4,8,10,9,11,3,2] [] [] t177576 = true := by
  dsimp only [t177576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197389_ok,t197390_ok,t197391_ok]
  decide +kernel
def t177575 : CertTree := (.branch false t197386 [(2,t197387),(8,t197388)])
theorem t177575_ok : checkTreeNode 12 85 13 [1,6,0,11,4,8,10,9,0,3,2] [] [] t177575 = true := by
  dsimp only [t177575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197386_ok,t197387_ok,t197388_ok]
  decide +kernel
def t177574 : CertTree := (.branch false t197383 [(2,t197384),(8,t197385)])
theorem t177574_ok : checkTreeNode 12 85 13 [1,6,0,10,4,8,11,9,0,3,2] [] [] t177574 = true := by
  dsimp only [t177574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197383_ok,t197384_ok,t197385_ok]
  decide +kernel
def t177573 : CertTree := (.branch false t197380 [(6,t197381),(8,t197382)])
theorem t177573_ok : checkTreeNode 12 85 13 [1,6,11,10,4,8,0,9,0,3,2] [] [] t177573 = true := by
  dsimp only [t177573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197380_ok,t197381_ok,t197382_ok]
  decide +kernel
def t177572 : CertTree := (.branch false t197377 [(3,t197378),(8,t197379)])
theorem t177572_ok : checkTreeNode 12 85 13 [1,6,10,0,4,8,11,9,0,3,2] [] [] t177572 = true := by
  dsimp only [t177572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197377_ok,t197378_ok,t197379_ok]
  decide +kernel
def t177571 : CertTree := (.branch false t197374 [(6,t197375),(8,t197376)])
theorem t177571_ok : checkTreeNode 12 85 13 [1,6,10,11,4,8,0,9,0,3,2] [] [] t177571 = true := by
  dsimp only [t177571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197374_ok,t197375_ok,t197376_ok]
  decide +kernel
def t177570 : CertTree := (.branch false t197371 [(2,t197372),(8,t197373)])
theorem t177570_ok : checkTreeNode 12 85 13 [1,6,0,11,4,8,9,10,0,3,2] [] [] t177570 = true := by
  dsimp only [t177570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197371_ok,t197372_ok,t197373_ok]
  decide +kernel
def t177569 : CertTree := (.branch false t197368 [(2,t197369),(8,t197370)])
theorem t177569_ok : checkTreeNode 12 85 13 [1,6,0,10,4,8,9,11,0,3,2] [] [] t177569 = true := by
  dsimp only [t177569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197368_ok,t197369_ok,t197370_ok]
  decide +kernel
def t177568 : CertTree := (.advance 3 5 t197367)
theorem t177568_ok : checkTreeNode 12 85 13 [1,6,11,9,4,8,0,10,0,3,2] [] [] t177568 = true := by
  dsimp only [t177568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197367_ok]
  decide +kernel
def t177567 : CertTree := (.branch false t197364 [(3,t197365),(8,t197366)])
theorem t177567_ok : checkTreeNode 12 85 13 [1,6,9,0,4,8,11,10,0,3,2] [] [] t177567 = true := by
  dsimp only [t177567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197364_ok,t197365_ok,t197366_ok]
  decide +kernel
def t177566 : CertTree := (.branch false t197361 [(3,t197362),(8,t197363)])
theorem t177566_ok : checkTreeNode 12 85 13 [1,6,9,0,4,8,10,11,0,3,2] [] [] t177566 = true := by
  dsimp only [t177566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197361_ok,t197362_ok,t197363_ok]
  decide +kernel
def t177565 : CertTree := (.advance 8 10 t197360)
theorem t177565_ok : checkTreeNode 12 85 13 [1,6,0,8,4,0,11,9,10,3,2] [] [] t177565 = true := by
  dsimp only [t177565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197360_ok]
  decide +kernel
def t177564 : CertTree := (.branch false t197357 [(2,t197358),(5,t197359)])
theorem t177564_ok : checkTreeNode 12 85 13 [1,6,0,8,4,0,10,9,11,3,2] [] [] t177564 = true := by
  dsimp only [t177564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197357_ok,t197358_ok,t197359_ok]
  decide +kernel
def t177563 : CertTree := (.branch false t197354 [(2,t197355),(8,t197356)])
theorem t177563_ok : checkTreeNode 12 85 13 [1,6,0,8,4,11,10,9,0,3,2] [] [] t177563 = true := by
  dsimp only [t177563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197354_ok,t197355_ok,t197356_ok]
  decide +kernel
def t177562 : CertTree := (.branch false t197351 [(2,t197352),(8,t197353)])
theorem t177562_ok : checkTreeNode 12 85 13 [1,6,0,8,4,10,11,9,0,3,2] [] [] t177562 = true := by
  dsimp only [t177562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197351_ok,t197352_ok,t197353_ok]
  decide +kernel
def t177561 : CertTree := (.branch false t197348 [(6,t197349),(8,t197350)])
theorem t177561_ok : checkTreeNode 12 85 13 [1,6,11,8,4,10,0,9,0,3,2] [] [] t177561 = true := by
  dsimp only [t177561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197348_ok,t197349_ok,t197350_ok]
  decide +kernel
def t177560 : CertTree := (.branch false t197345 [(5,t197346),(8,t197347)])
theorem t177560_ok : checkTreeNode 12 85 13 [1,6,10,8,4,0,11,9,0,3,2] [] [] t177560 = true := by
  dsimp only [t177560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197345_ok,t197346_ok,t197347_ok]
  decide +kernel
def t177559 : CertTree := (.advance 8 10 t197344)
theorem t177559_ok : checkTreeNode 12 85 13 [1,6,0,8,4,0,9,11,10,3,2] [] [] t177559 = true := by
  dsimp only [t177559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197344_ok]
  decide +kernel
def t177558 : CertTree := (.advance 8 10 t197343)
theorem t177558_ok : checkTreeNode 12 85 13 [1,6,11,8,4,0,9,0,10,3,2] [] [] t177558 = true := by
  dsimp only [t177558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197343_ok]
  decide +kernel
def t177557 : CertTree := (.branch false t197340 [(2,t197341),(5,t197342)])
theorem t177557_ok : checkTreeNode 12 85 13 [1,6,0,8,4,0,9,10,11,3,2] [] [] t177557 = true := by
  dsimp only [t177557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197340_ok,t197341_ok,t197342_ok]
  decide +kernel
def t177556 : CertTree := (.branch false t197337 [(2,t197338),(8,t197339)])
theorem t177556_ok : checkTreeNode 12 85 13 [1,6,0,8,4,11,9,10,0,3,2] [] [] t177556 = true := by
  dsimp only [t177556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197337_ok,t197338_ok,t197339_ok]
  decide +kernel
def t177555 : CertTree := (.branch false t197334 [(2,t197335),(8,t197336)])
theorem t177555_ok : checkTreeNode 12 85 13 [1,6,0,8,4,10,9,11,0,3,2] [] [] t177555 = true := by
  dsimp only [t177555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197334_ok,t197335_ok,t197336_ok]
  decide +kernel
def t177554 : CertTree := (.branch false t197331 [(5,t197332),(8,t197333)])
theorem t177554_ok : checkTreeNode 12 85 13 [1,6,10,8,4,0,9,11,0,3,2] [] [] t177554 = true := by
  dsimp only [t177554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197331_ok,t197332_ok,t197333_ok]
  decide +kernel
def t144772 : CertTree := (.conflictDup 5 7 7 9)
theorem t144772_ok : checkTreeNode 12 85 12 [1,6,0,0,4,11,8,10,9,3,2] [] [] t144772 = true := by
  decide +kernel
def t144771 : CertTree := (.advance 8 10 t177603)
theorem t144771_ok : checkTreeNode 12 85 12 [1,6,0,11,4,0,8,10,9,3,2] [] [] t144771 = true := by
  dsimp only [t144771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177603_ok]
  decide +kernel
def t144770 : CertTree := (.conflictDup 0 3 6 8)
theorem t144770_ok : checkTreeNode 12 85 12 [1,6,11,0,4,0,8,10,9,3,2] [] [] t144770 = true := by
  decide +kernel
def t144769 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t144769_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,8,10,9,3,2] [11] [] t144769 = true := by
  decide +kernel
def t144768 : CertTree := (.advance 8 10 t177602)
theorem t144768_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,8,11,9,3,2] [] [] t144768 = true := by
  dsimp only [t144768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177602_ok]
  decide +kernel
def t144767 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t144767_ok : checkTreeNode 12 85 12 [1,6,10,0,4,11,8,0,9,3,2] [] [] t144767 = true := by
  decide +kernel
def t144766 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t144766_ok : checkTreeNode 12 85 12 [1,6,10,11,4,0,8,0,9,3,2] [] [] t144766 = true := by
  decide +kernel
def t144765 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t144765_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,8,0,9,3,2] [11] [] t144765 = true := by
  decide +kernel
def t144764 : CertTree := (.conflictDup 4 6 8 11)
theorem t144764_ok : checkTreeNode 12 85 12 [1,6,0,0,4,11,8,9,10,3,2] [] [] t144764 = true := by
  decide +kernel
def t144763 : CertTree := (.conflictDup 3 5 8 11)
theorem t144763_ok : checkTreeNode 12 85 12 [1,6,0,11,4,0,8,9,10,3,2] [] [] t144763 = true := by
  decide +kernel
def t144762 : CertTree := (.conflictDup 1 3 6 8)
theorem t144762_ok : checkTreeNode 12 85 12 [1,6,11,0,4,0,8,9,10,3,2] [] [] t144762 = true := by
  decide +kernel
def t144761 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t144761_ok : checkTreeNode 12 85 12 [1,6,0,0,4,0,8,9,10,3,2] [11] [] t144761 = true := by
  decide +kernel
def t144760 : CertTree := (.conflictDup 4 6 8 10)
theorem t144760_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,8,9,11,3,2] [] [] t144760 = true := by
  decide +kernel
def t144759 : CertTree := (.branch false t177599 [(2,t177600),(8,t177601)])
theorem t144759_ok : checkTreeNode 12 85 12 [1,6,0,11,4,10,8,9,0,3,2] [] [] t144759 = true := by
  dsimp only [t144759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177599_ok,t177600_ok,t177601_ok]
  decide +kernel
def t144758 : CertTree := (.conflictDup 1 3 6 8)
theorem t144758_ok : checkTreeNode 12 85 12 [1,6,11,0,4,10,8,9,0,3,2] [] [] t144758 = true := by
  decide +kernel
def t144757 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144757_ok : checkTreeNode 12 85 12 [1,6,0,0,4,10,8,9,0,3,2] [11] [] t144757 = true := by
  decide +kernel
def t144756 : CertTree := (.conflictDup 3 5 8 10)
theorem t144756_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,8,9,11,3,2] [] [] t144756 = true := by
  decide +kernel
def t144755 : CertTree := (.branch false t177596 [(2,t177597),(8,t177598)])
theorem t144755_ok : checkTreeNode 12 85 12 [1,6,0,10,4,11,8,9,0,3,2] [] [] t144755 = true := by
  dsimp only [t144755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177596_ok,t177597_ok,t177598_ok]
  decide +kernel
def t144754 : CertTree := (.conflictDup 1 3 6 8)
theorem t144754_ok : checkTreeNode 12 85 12 [1,6,11,10,4,0,8,9,0,3,2] [] [] t144754 = true := by
  decide +kernel
def t144753 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144753_ok : checkTreeNode 12 85 12 [1,6,0,10,4,0,8,9,0,3,2] [11] [] t144753 = true := by
  decide +kernel
def t144752 : CertTree := (.conflictDup 4 7 7 9)
theorem t144752_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,8,10,11,3,2] [] [] t144752 = true := by
  decide +kernel
def t144751 : CertTree := (.branch false t177593 [(2,t177594),(8,t177595)])
theorem t144751_ok : checkTreeNode 12 85 12 [1,6,0,11,4,9,8,10,0,3,2] [] [] t144751 = true := by
  dsimp only [t144751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177593_ok,t177594_ok,t177595_ok]
  decide +kernel
def t144750 : CertTree := (.conflictDup 0 3 6 8)
theorem t144750_ok : checkTreeNode 12 85 12 [1,6,11,0,4,9,8,10,0,3,2] [] [] t144750 = true := by
  decide +kernel
def t144749 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144749_ok : checkTreeNode 12 85 12 [1,6,0,0,4,9,8,10,0,3,2] [11] [] t144749 = true := by
  decide +kernel
def t144748 : CertTree := (.conflictDup 3 5 8 10)
theorem t144748_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,8,0,11,3,2] [] [] t144748 = true := by
  decide +kernel
def t144747 : CertTree := (.branch false t177590 [(2,t177591),(8,t177592)])
theorem t144747_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,8,11,0,3,2] [] [] t144747 = true := by
  dsimp only [t144747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177590_ok,t177591_ok,t177592_ok]
  decide +kernel
def t144746 : CertTree := (.conflictDup 1 3 5 7)
theorem t144746_ok : checkTreeNode 12 85 12 [1,6,11,10,4,9,8,0,0,3,2] [] [] t144746 = true := by
  decide +kernel
def t144745 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144745_ok : checkTreeNode 12 85 12 [1,6,0,10,4,9,8,0,0,3,2] [11] [] t144745 = true := by
  decide +kernel
def t144744 : CertTree := (.branch false t177587 [(2,t177588),(5,t177589)])
theorem t144744_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,8,10,11,3,2] [] [] t144744 = true := by
  dsimp only [t144744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177587_ok,t177588_ok,t177589_ok]
  decide +kernel
def t144743 : CertTree := (.branch false t177584 [(2,t177585),(8,t177586)])
theorem t144743_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,8,10,0,3,2] [] [] t144743 = true := by
  dsimp only [t144743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177584_ok,t177585_ok,t177586_ok]
  decide +kernel
def t144742 : CertTree := (.conflictDup 0 3 6 8)
theorem t144742_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,8,10,0,3,2] [] [] t144742 = true := by
  decide +kernel
def t144741 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144741_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,8,10,0,3,2] [11] [] t144741 = true := by
  decide +kernel
def t144740 : CertTree := (.conflictDup 4 6 8 10)
theorem t144740_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,8,0,11,3,2] [] [] t144740 = true := by
  decide +kernel
def t144739 : CertTree := (.branch false t177581 [(2,t177582),(8,t177583)])
theorem t144739_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,8,11,0,3,2] [] [] t144739 = true := by
  dsimp only [t144739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177581_ok,t177582_ok,t177583_ok]
  decide +kernel
def t144738 : CertTree := (.conflictDup 0 3 5 7)
theorem t144738_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,8,0,0,3,2] [] [] t144738 = true := by
  decide +kernel
def t144737 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144737_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,8,0,0,3,2] [11] [] t144737 = true := by
  decide +kernel
def t144736 : CertTree := (.conflictDup 1 3 8 11)
theorem t144736_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,8,0,11,3,2] [] [] t144736 = true := by
  decide +kernel
def t144735 : CertTree := (.conflictDup 2 4 6 8)
theorem t144735_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,8,11,0,3,2] [] [] t144735 = true := by
  decide +kernel
def t144734 : CertTree := (.conflictDup 2 4 5 7)
theorem t144734_ok : checkTreeNode 12 85 12 [1,6,10,9,4,11,8,0,0,3,2] [] [] t144734 = true := by
  decide +kernel
def t144733 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144733_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,8,0,0,3,2] [11] [] t144733 = true := by
  decide +kernel
def t144732 : CertTree := (.conflictDup 0 3 8 11)
theorem t144732_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,8,10,11,3,2] [] [] t144732 = true := by
  decide +kernel
def t144731 : CertTree := (.conflictDup 1 3 4 6)
theorem t144731_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,8,10,0,3,2] [] [] t144731 = true := by
  decide +kernel
def t144730 : CertTree := (.conflictDup 1 3 3 5)
theorem t144730_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,8,10,0,3,2] [] [] t144730 = true := by
  decide +kernel
def t144729 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144729_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,8,10,0,3,2] [11] [] t144729 = true := by
  decide +kernel
def t144728 : CertTree := (.conflictDup 0 3 8 11)
theorem t144728_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,8,0,11,3,2] [] [] t144728 = true := by
  decide +kernel
def t144727 : CertTree := (.branch false t177578 [(3,t177579),(8,t177580)])
theorem t144727_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,8,11,0,3,2] [] [] t144727 = true := by
  dsimp only [t144727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177578_ok,t177579_ok,t177580_ok]
  decide +kernel
def t144726 : CertTree := (.conflictDup 1 3 3 5)
theorem t144726_ok : checkTreeNode 12 85 12 [1,6,9,11,4,10,8,0,0,3,2] [] [] t144726 = true := by
  decide +kernel
def t144725 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t144725_ok : checkTreeNode 12 85 12 [1,6,9,0,4,10,8,0,0,3,2] [11] [] t144725 = true := by
  decide +kernel
def t144724 : CertTree := (.conflictDup 0 3 8 11)
theorem t144724_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,8,0,11,3,2] [] [] t144724 = true := by
  decide +kernel
def t144723 : CertTree := (.conflictDup 2 4 6 8)
theorem t144723_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,8,11,0,3,2] [] [] t144723 = true := by
  decide +kernel
def t144722 : CertTree := (.conflictDup 2 4 5 7)
theorem t144722_ok : checkTreeNode 12 85 12 [1,6,9,10,4,11,8,0,0,3,2] [] [] t144722 = true := by
  decide +kernel
def t144721 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144721_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,8,0,0,3,2] [11] [] t144721 = true := by
  decide +kernel
def t144720 : CertTree := (.conflictDup 5 7 7 9)
theorem t144720_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,11,9,10,3,2] [] [] t144720 = true := by
  decide +kernel
def t144719 : CertTree := (.conflictDup 3 5 8 11)
theorem t144719_ok : checkTreeNode 12 85 12 [1,6,0,11,4,8,0,9,10,3,2] [] [] t144719 = true := by
  decide +kernel
def t144718 : CertTree := (.advance 4 6 t177577)
theorem t144718_ok : checkTreeNode 12 85 12 [1,6,11,0,4,8,0,9,10,3,2] [] [] t144718 = true := by
  dsimp only [t144718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177577_ok]
  decide +kernel
def t144717 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t144717_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,0,9,10,3,2] [11] [] t144717 = true := by
  decide +kernel
def t144716 : CertTree := (.advance 4 6 t177576)
theorem t144716_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,10,9,11,3,2] [] [] t144716 = true := by
  dsimp only [t144716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177576_ok]
  decide +kernel
def t144715 : CertTree := (.advance 4 6 t177575)
theorem t144715_ok : checkTreeNode 12 85 12 [1,6,0,11,4,8,10,9,0,3,2] [] [] t144715 = true := by
  dsimp only [t144715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177575_ok]
  decide +kernel
def t144714 : CertTree := (.conflictDup 0 3 5 7)
theorem t144714_ok : checkTreeNode 12 85 12 [1,6,11,0,4,8,10,9,0,3,2] [] [] t144714 = true := by
  decide +kernel
def t144713 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144713_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,10,9,0,3,2] [11] [] t144713 = true := by
  decide +kernel
def t144712 : CertTree := (.conflictDup 3 5 8 10)
theorem t144712_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,0,9,11,3,2] [] [] t144712 = true := by
  decide +kernel
def t144711 : CertTree := (.advance 4 6 t177574)
theorem t144711_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,11,9,0,3,2] [] [] t144711 = true := by
  dsimp only [t144711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177574_ok]
  decide +kernel
def t144710 : CertTree := (.advance 4 6 t177573)
theorem t144710_ok : checkTreeNode 12 85 12 [1,6,11,10,4,8,0,9,0,3,2] [] [] t144710 = true := by
  dsimp only [t144710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177573_ok]
  decide +kernel
def t144709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144709_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,0,9,0,3,2] [11] [] t144709 = true := by
  decide +kernel
def t144708 : CertTree := (.conflictDup 1 3 8 11)
theorem t144708_ok : checkTreeNode 12 85 12 [1,6,10,0,4,8,0,9,11,3,2] [] [] t144708 = true := by
  decide +kernel
def t144707 : CertTree := (.advance 4 6 t177572)
theorem t144707_ok : checkTreeNode 12 85 12 [1,6,10,0,4,8,11,9,0,3,2] [] [] t144707 = true := by
  dsimp only [t144707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177572_ok]
  decide +kernel
def t144706 : CertTree := (.advance 4 6 t177571)
theorem t144706_ok : checkTreeNode 12 85 12 [1,6,10,11,4,8,0,9,0,3,2] [] [] t144706 = true := by
  dsimp only [t144706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177571_ok]
  decide +kernel
def t144705 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144705_ok : checkTreeNode 12 85 12 [1,6,10,0,4,8,0,9,0,3,2] [11] [] t144705 = true := by
  decide +kernel
def t144704 : CertTree := (.conflictDup 4 7 7 9)
theorem t144704_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,9,11,10,3,2] [] [] t144704 = true := by
  decide +kernel
def t144703 : CertTree := (.conflictDup 3 5 8 11)
theorem t144703_ok : checkTreeNode 12 85 12 [1,6,0,11,4,8,9,0,10,3,2] [] [] t144703 = true := by
  decide +kernel
def t144702 : CertTree := (.conflictDup 1 3 5 7)
theorem t144702_ok : checkTreeNode 12 85 12 [1,6,11,0,4,8,9,0,10,3,2] [] [] t144702 = true := by
  decide +kernel
def t144701 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t144701_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,9,0,10,3,2] [11] [] t144701 = true := by
  decide +kernel
def t144700 : CertTree := (.conflictDup 4 7 7 9)
theorem t144700_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,9,10,11,3,2] [] [] t144700 = true := by
  decide +kernel
def t144699 : CertTree := (.advance 4 6 t177570)
theorem t144699_ok : checkTreeNode 12 85 12 [1,6,0,11,4,8,9,10,0,3,2] [] [] t144699 = true := by
  dsimp only [t144699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177570_ok]
  decide +kernel
def t144698 : CertTree := (.conflictDup 1 3 5 7)
theorem t144698_ok : checkTreeNode 12 85 12 [1,6,11,0,4,8,9,10,0,3,2] [] [] t144698 = true := by
  decide +kernel
def t144697 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144697_ok : checkTreeNode 12 85 12 [1,6,0,0,4,8,9,10,0,3,2] [11] [] t144697 = true := by
  decide +kernel
def t144696 : CertTree := (.conflictDup 3 5 8 10)
theorem t144696_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,9,0,11,3,2] [] [] t144696 = true := by
  decide +kernel
def t144695 : CertTree := (.advance 4 6 t177569)
theorem t144695_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,9,11,0,3,2] [] [] t144695 = true := by
  dsimp only [t144695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177569_ok]
  decide +kernel
def t144694 : CertTree := (.conflictDup 1 3 5 7)
theorem t144694_ok : checkTreeNode 12 85 12 [1,6,11,10,4,8,9,0,0,3,2] [] [] t144694 = true := by
  decide +kernel
def t144693 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144693_ok : checkTreeNode 12 85 12 [1,6,0,10,4,8,9,0,0,3,2] [11] [] t144693 = true := by
  decide +kernel
def t144692 : CertTree := (.conflictDup 3 6 7 9)
theorem t144692_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,0,10,11,3,2] [] [] t144692 = true := by
  decide +kernel
def t144691 : CertTree := (.conflictDup 3 6 6 8)
theorem t144691_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,11,10,0,3,2] [] [] t144691 = true := by
  decide +kernel
def t144690 : CertTree := (.advance 4 6 t177568)
theorem t144690_ok : checkTreeNode 12 85 12 [1,6,11,9,4,8,0,10,0,3,2] [] [] t144690 = true := by
  dsimp only [t144690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177568_ok]
  decide +kernel
def t144689 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144689_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,0,10,0,3,2] [11] [] t144689 = true := by
  decide +kernel
def t144688 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t144688_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,10,0,11,3,2] [] [] t144688 = true := by
  decide +kernel
def t144687 : CertTree := (.conflictDup 3 6 6 8)
theorem t144687_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,10,11,0,3,2] [] [] t144687 = true := by
  decide +kernel
def t144686 : CertTree := (.conflictDup 0 3 5 7)
theorem t144686_ok : checkTreeNode 12 85 12 [1,6,11,9,4,8,10,0,0,3,2] [] [] t144686 = true := by
  decide +kernel
def t144685 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144685_ok : checkTreeNode 12 85 12 [1,6,0,9,4,8,10,0,0,3,2] [11] [] t144685 = true := by
  decide +kernel
def t144684 : CertTree := (.conflictDup 0 3 8 11)
theorem t144684_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,0,10,11,3,2] [] [] t144684 = true := by
  decide +kernel
def t144683 : CertTree := (.advance 4 6 t177567)
theorem t144683_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,11,10,0,3,2] [] [] t144683 = true := by
  dsimp only [t144683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177567_ok]
  decide +kernel
def t144682 : CertTree := (.conflictDup 1 3 3 5)
theorem t144682_ok : checkTreeNode 12 85 12 [1,6,9,11,4,8,0,10,0,3,2] [] [] t144682 = true := by
  decide +kernel
def t144681 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144681_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,0,10,0,3,2] [11] [] t144681 = true := by
  decide +kernel
def t144680 : CertTree := (.conflictDup 0 3 8 11)
theorem t144680_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,10,0,11,3,2] [] [] t144680 = true := by
  decide +kernel
def t144679 : CertTree := (.advance 4 6 t177566)
theorem t144679_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,10,11,0,3,2] [] [] t144679 = true := by
  dsimp only [t144679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177566_ok]
  decide +kernel
def t144678 : CertTree := (.conflictDup 1 3 3 5)
theorem t144678_ok : checkTreeNode 12 85 12 [1,6,9,11,4,8,10,0,0,3,2] [] [] t144678 = true := by
  decide +kernel
def t144677 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t144677_ok : checkTreeNode 12 85 12 [1,6,9,0,4,8,10,0,0,3,2] [11] [] t144677 = true := by
  decide +kernel
def t144676 : CertTree := (.advance 3 5 t177565)
theorem t144676_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,11,9,10,3,2] [] [] t144676 = true := by
  dsimp only [t144676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177565_ok]
  decide +kernel
def t144675 : CertTree := (.conflictDup 4 6 8 11)
theorem t144675_ok : checkTreeNode 12 85 12 [1,6,0,8,4,11,0,9,10,3,2] [] [] t144675 = true := by
  decide +kernel
def t144674 : CertTree := (.conflictDup 2 4 7 9)
theorem t144674_ok : checkTreeNode 12 85 12 [1,6,11,8,4,0,0,9,10,3,2] [] [] t144674 = true := by
  decide +kernel
def t144673 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144673_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,0,9,10,3,2] [11] [] t144673 = true := by
  decide +kernel
def t144672 : CertTree := (.advance 3 5 t177564)
theorem t144672_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,10,9,11,3,2] [] [] t144672 = true := by
  dsimp only [t144672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177564_ok]
  decide +kernel
def t144671 : CertTree := (.advance 3 5 t177563)
theorem t144671_ok : checkTreeNode 12 85 12 [1,6,0,8,4,11,10,9,0,3,2] [] [] t144671 = true := by
  dsimp only [t144671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177563_ok]
  decide +kernel
def t144670 : CertTree := (.conflictDup 2 4 6 8)
theorem t144670_ok : checkTreeNode 12 85 12 [1,6,11,8,4,0,10,9,0,3,2] [] [] t144670 = true := by
  decide +kernel
def t144669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144669_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,10,9,0,3,2] [11] [] t144669 = true := by
  decide +kernel
def t144668 : CertTree := (.conflictDup 4 6 8 10)
theorem t144668_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,0,9,11,3,2] [] [] t144668 = true := by
  decide +kernel
def t144667 : CertTree := (.advance 3 5 t177562)
theorem t144667_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,11,9,0,3,2] [] [] t144667 = true := by
  dsimp only [t144667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177562_ok]
  decide +kernel
def t144666 : CertTree := (.advance 3 5 t177561)
theorem t144666_ok : checkTreeNode 12 85 12 [1,6,11,8,4,10,0,9,0,3,2] [] [] t144666 = true := by
  dsimp only [t144666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177561_ok]
  decide +kernel
def t144665 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144665_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,0,9,0,3,2] [11] [] t144665 = true := by
  decide +kernel
def t144664 : CertTree := (.conflictDup 1 3 8 11)
theorem t144664_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,0,9,11,3,2] [] [] t144664 = true := by
  decide +kernel
def t144663 : CertTree := (.advance 3 5 t177560)
theorem t144663_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,11,9,0,3,2] [] [] t144663 = true := by
  dsimp only [t144663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177560_ok]
  decide +kernel
def t144662 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t144662_ok : checkTreeNode 12 85 12 [1,6,10,8,4,11,0,9,0,3,2] [] [] t144662 = true := by
  decide +kernel
def t144661 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t144661_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,0,9,0,3,2] [11] [] t144661 = true := by
  decide +kernel
def t144660 : CertTree := (.advance 3 5 t177559)
theorem t144660_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,9,11,10,3,2] [] [] t144660 = true := by
  dsimp only [t144660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177559_ok]
  decide +kernel
def t144659 : CertTree := (.conflictDup 4 6 8 11)
theorem t144659_ok : checkTreeNode 12 85 12 [1,6,0,8,4,11,9,0,10,3,2] [] [] t144659 = true := by
  decide +kernel
def t144658 : CertTree := (.advance 3 5 t177558)
theorem t144658_ok : checkTreeNode 12 85 12 [1,6,11,8,4,0,9,0,10,3,2] [] [] t144658 = true := by
  dsimp only [t144658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177558_ok]
  decide +kernel
def t144657 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t144657_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,9,0,10,3,2] [11] [] t144657 = true := by
  decide +kernel
def t144656 : CertTree := (.advance 3 5 t177557)
theorem t144656_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,9,10,11,3,2] [] [] t144656 = true := by
  dsimp only [t144656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177557_ok]
  decide +kernel
def t144655 : CertTree := (.advance 3 5 t177556)
theorem t144655_ok : checkTreeNode 12 85 12 [1,6,0,8,4,11,9,10,0,3,2] [] [] t144655 = true := by
  dsimp only [t144655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177556_ok]
  decide +kernel
def t144654 : CertTree := (.conflictDup 2 4 6 8)
theorem t144654_ok : checkTreeNode 12 85 12 [1,6,11,8,4,0,9,10,0,3,2] [] [] t144654 = true := by
  decide +kernel
def t144653 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144653_ok : checkTreeNode 12 85 12 [1,6,0,8,4,0,9,10,0,3,2] [11] [] t144653 = true := by
  decide +kernel
def t144652 : CertTree := (.conflictDup 4 6 8 10)
theorem t144652_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,9,0,11,3,2] [] [] t144652 = true := by
  decide +kernel
def t144651 : CertTree := (.advance 3 5 t177555)
theorem t144651_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,9,11,0,3,2] [] [] t144651 = true := by
  dsimp only [t144651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177555_ok]
  decide +kernel
def t144650 : CertTree := (.conflictDup 2 4 5 7)
theorem t144650_ok : checkTreeNode 12 85 12 [1,6,11,8,4,10,9,0,0,3,2] [] [] t144650 = true := by
  decide +kernel
def t144649 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144649_ok : checkTreeNode 12 85 12 [1,6,0,8,4,10,9,0,0,3,2] [11] [] t144649 = true := by
  decide +kernel
def t144648 : CertTree := (.conflictDup 1 3 8 11)
theorem t144648_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,9,0,11,3,2] [] [] t144648 = true := by
  decide +kernel
def t144647 : CertTree := (.advance 3 5 t177554)
theorem t144647_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,9,11,0,3,2] [] [] t144647 = true := by
  dsimp only [t144647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177554_ok]
  decide +kernel
def t144646 : CertTree := (.conflictDup 1 4 4 7)
theorem t144646_ok : checkTreeNode 12 85 12 [1,6,10,8,4,11,9,0,0,3,2] [] [] t144646 = true := by
  decide +kernel
def t144645 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144645_ok : checkTreeNode 12 85 12 [1,6,10,8,4,0,9,0,0,3,2] [11] [] t144645 = true := by
  decide +kernel
def t144644 : CertTree := (.conflictDup 3 6 7 9)
theorem t144644_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,0,10,11,3,2] [] [] t144644 = true := by
  decide +kernel
def t144643 : CertTree := (.conflictDup 3 6 6 8)
theorem t144643_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,11,10,0,3,2] [] [] t144643 = true := by
  decide +kernel
def t144642 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t144642_ok : checkTreeNode 12 85 12 [1,6,11,8,4,9,0,10,0,3,2] [] [] t144642 = true := by
  decide +kernel
def t144641 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144641_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,0,10,0,3,2] [11] [] t144641 = true := by
  decide +kernel
def t144640 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t144640_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,10,0,11,3,2] [] [] t144640 = true := by
  decide +kernel
def t144639 : CertTree := (.conflictDup 3 6 6 8)
theorem t144639_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,10,11,0,3,2] [] [] t144639 = true := by
  decide +kernel
def t144638 : CertTree := (.conflictDup 2 4 5 7)
theorem t144638_ok : checkTreeNode 12 85 12 [1,6,11,8,4,9,10,0,0,3,2] [] [] t144638 = true := by
  decide +kernel
def t144637 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144637_ok : checkTreeNode 12 85 12 [1,6,0,8,4,9,10,0,0,3,2] [11] [] t144637 = true := by
  decide +kernel
def t105561 : CertTree := (.branch false t144769 [(2,t144770),(3,t144771),(5,t144772)])
theorem t105561_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,10,9,3,2] [] [] t105561 = true := by
  dsimp only [t105561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144769_ok,t144770_ok,t144771_ok,t144772_ok]
  decide +kernel
def t105560 : CertTree := (.conflictDup 4 6 8 11)
theorem t105560_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,8,0,9,3,2] [] [] t105560 = true := by
  decide +kernel
def t105559 : CertTree := (.conflictDup 3 5 8 11)
theorem t105559_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,8,0,9,3,2] [] [] t105559 = true := by
  decide +kernel
def t105558 : CertTree := (.branch false t144765 [(3,t144766),(5,t144767),(7,t144768)])
theorem t105558_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,8,0,9,3,2] [] [] t105558 = true := by
  dsimp only [t105558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144765_ok,t144766_ok,t144767_ok,t144768_ok]
  decide +kernel
def t105557 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t105557_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,0,9,3,2] [10] [] t105557 = true := by
  decide +kernel
def t105556 : CertTree := (.branch false t144761 [(2,t144762),(3,t144763),(5,t144764)])
theorem t105556_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,9,10,3,2] [] [] t105556 = true := by
  dsimp only [t105556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144761_ok,t144762_ok,t144763_ok,t144764_ok]
  decide +kernel
def t105555 : CertTree := (.branch false t144757 [(2,t144758),(3,t144759),(8,t144760)])
theorem t105555_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,8,9,0,3,2] [] [] t105555 = true := by
  dsimp only [t105555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144757_ok,t144758_ok,t144759_ok,t144760_ok]
  decide +kernel
def t105554 : CertTree := (.branch false t144753 [(2,t144754),(5,t144755),(8,t144756)])
theorem t105554_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,8,9,0,3,2] [] [] t105554 = true := by
  dsimp only [t105554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144753_ok,t144754_ok,t144755_ok,t144756_ok]
  decide +kernel
def t105553 : CertTree := (.conflictDup 0 3 6 8)
theorem t105553_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,8,9,0,3,2] [] [] t105553 = true := by
  decide +kernel
def t105552 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t105552_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,8,9,0,3,2] [10] [] t105552 = true := by
  decide +kernel
def t105551 : CertTree := (.conflictDup 4 6 8 10)
theorem t105551_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,8,0,10,3,2] [] [] t105551 = true := by
  decide +kernel
def t105550 : CertTree := (.branch false t144749 [(2,t144750),(3,t144751),(8,t144752)])
theorem t105550_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,8,10,0,3,2] [] [] t105550 = true := by
  dsimp only [t105550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144749_ok,t144750_ok,t144751_ok,t144752_ok]
  decide +kernel
def t105549 : CertTree := (.branch false t144745 [(2,t144746),(7,t144747),(8,t144748)])
theorem t105549_ok : checkTreeNode 12 85 11 [1,6,0,10,4,9,8,0,0,3,2] [] [] t105549 = true := by
  dsimp only [t105549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144745_ok,t144746_ok,t144747_ok,t144748_ok]
  decide +kernel
def t105548 : CertTree := (.conflictDup 0 3 5 7)
theorem t105548_ok : checkTreeNode 12 85 11 [1,6,10,0,4,9,8,0,0,3,2] [] [] t105548 = true := by
  decide +kernel
def t105547 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t105547_ok : checkTreeNode 12 85 11 [1,6,0,0,4,9,8,0,0,3,2] [10] [] t105547 = true := by
  decide +kernel
def t105546 : CertTree := (.conflictDup 3 5 8 10)
theorem t105546_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,8,0,10,3,2] [] [] t105546 = true := by
  decide +kernel
def t105545 : CertTree := (.branch false t144741 [(2,t144742),(5,t144743),(8,t144744)])
theorem t105545_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,8,10,0,3,2] [] [] t105545 = true := by
  dsimp only [t105545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144741_ok,t144742_ok,t144743_ok,t144744_ok]
  decide +kernel
def t105544 : CertTree := (.branch false t144737 [(2,t144738),(7,t144739),(8,t144740)])
theorem t105544_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,8,0,0,3,2] [] [] t105544 = true := by
  dsimp only [t105544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144737_ok,t144738_ok,t144739_ok,t144740_ok]
  decide +kernel
def t105543 : CertTree := (.branch false t144733 [(5,t144734),(7,t144735),(8,t144736)])
theorem t105543_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,8,0,0,3,2] [] [] t105543 = true := by
  dsimp only [t105543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144733_ok,t144734_ok,t144735_ok,t144736_ok]
  decide +kernel
def t105542 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105542_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,8,0,0,3,2] [10] [] t105542 = true := by
  decide +kernel
def t105541 : CertTree := (.conflictDup 1 3 8 11)
theorem t105541_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,8,0,10,3,2] [] [] t105541 = true := by
  decide +kernel
def t105540 : CertTree := (.branch false t144729 [(3,t144730),(5,t144731),(8,t144732)])
theorem t105540_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,8,10,0,3,2] [] [] t105540 = true := by
  dsimp only [t105540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144729_ok,t144730_ok,t144731_ok,t144732_ok]
  decide +kernel
def t105539 : CertTree := (.branch false t144725 [(3,t144726),(7,t144727),(8,t144728)])
theorem t105539_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,8,0,0,3,2] [] [] t105539 = true := by
  dsimp only [t105539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144725_ok,t144726_ok,t144727_ok,t144728_ok]
  decide +kernel
def t105538 : CertTree := (.branch false t144721 [(5,t144722),(7,t144723),(8,t144724)])
theorem t105538_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,8,0,0,3,2] [] [] t105538 = true := by
  dsimp only [t105538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144721_ok,t144722_ok,t144723_ok,t144724_ok]
  decide +kernel
def t105537 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t105537_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,8,0,0,3,2] [10] [] t105537 = true := by
  decide +kernel
def t105536 : CertTree := (.branch false t144717 [(2,t144718),(3,t144719),(6,t144720)])
theorem t105536_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,0,9,10,3,2] [] [] t105536 = true := by
  dsimp only [t105536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144717_ok,t144718_ok,t144719_ok,t144720_ok]
  decide +kernel
def t105535 : CertTree := (.branch false t144713 [(2,t144714),(3,t144715),(8,t144716)])
theorem t105535_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,10,9,0,3,2] [] [] t105535 = true := by
  dsimp only [t105535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144713_ok,t144714_ok,t144715_ok,t144716_ok]
  decide +kernel
def t105534 : CertTree := (.branch false t144709 [(2,t144710),(6,t144711),(8,t144712)])
theorem t105534_ok : checkTreeNode 12 85 11 [1,6,0,10,4,8,0,9,0,3,2] [] [] t105534 = true := by
  dsimp only [t105534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144709_ok,t144710_ok,t144711_ok,t144712_ok]
  decide +kernel
def t105533 : CertTree := (.branch false t144705 [(3,t144706),(6,t144707),(8,t144708)])
theorem t105533_ok : checkTreeNode 12 85 11 [1,6,10,0,4,8,0,9,0,3,2] [] [] t105533 = true := by
  dsimp only [t105533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144705_ok,t144706_ok,t144707_ok,t144708_ok]
  decide +kernel
def t105532 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t105532_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,0,9,0,3,2] [10] [] t105532 = true := by
  decide +kernel
def t105531 : CertTree := (.branch false t144701 [(2,t144702),(3,t144703),(7,t144704)])
theorem t105531_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,9,0,10,3,2] [] [] t105531 = true := by
  dsimp only [t105531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144701_ok,t144702_ok,t144703_ok,t144704_ok]
  decide +kernel
def t105530 : CertTree := (.branch false t144697 [(2,t144698),(3,t144699),(8,t144700)])
theorem t105530_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,9,10,0,3,2] [] [] t105530 = true := by
  dsimp only [t105530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144697_ok,t144698_ok,t144699_ok,t144700_ok]
  decide +kernel
def t105529 : CertTree := (.branch false t144693 [(2,t144694),(7,t144695),(8,t144696)])
theorem t105529_ok : checkTreeNode 12 85 11 [1,6,0,10,4,8,9,0,0,3,2] [] [] t105529 = true := by
  dsimp only [t105529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144693_ok,t144694_ok,t144695_ok,t144696_ok]
  decide +kernel
def t105528 : CertTree := (.conflictDup 0 3 5 7)
theorem t105528_ok : checkTreeNode 12 85 11 [1,6,10,0,4,8,9,0,0,3,2] [] [] t105528 = true := by
  decide +kernel
def t105527 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t105527_ok : checkTreeNode 12 85 11 [1,6,0,0,4,8,9,0,0,3,2] [10] [] t105527 = true := by
  decide +kernel
def t105526 : CertTree := (.conflictDup 3 5 8 10)
theorem t105526_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,0,0,10,3,2] [] [] t105526 = true := by
  decide +kernel
def t105525 : CertTree := (.branch false t144689 [(2,t144690),(6,t144691),(8,t144692)])
theorem t105525_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,0,10,0,3,2] [] [] t105525 = true := by
  dsimp only [t105525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144689_ok,t144690_ok,t144691_ok,t144692_ok]
  decide +kernel
def t105524 : CertTree := (.branch false t144685 [(2,t144686),(7,t144687),(8,t144688)])
theorem t105524_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,10,0,0,3,2] [] [] t105524 = true := by
  dsimp only [t105524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144685_ok,t144686_ok,t144687_ok,t144688_ok]
  decide +kernel
def t105523 : CertTree := (.dual 6 [(1,p 0xbae890730739439c8)] [])
theorem t105523_ok : checkTreeNode 12 85 11 [1,6,10,9,4,8,0,0,0,3,2] [] [] t105523 = true := by
  decide +kernel
def t105522 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105522_ok : checkTreeNode 12 85 11 [1,6,0,9,4,8,0,0,0,3,2] [10] [] t105522 = true := by
  decide +kernel
def t105521 : CertTree := (.conflictDup 1 3 8 11)
theorem t105521_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,0,0,10,3,2] [] [] t105521 = true := by
  decide +kernel
def t105520 : CertTree := (.branch false t144681 [(3,t144682),(6,t144683),(8,t144684)])
theorem t105520_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,0,10,0,3,2] [] [] t105520 = true := by
  dsimp only [t105520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144681_ok,t144682_ok,t144683_ok,t144684_ok]
  decide +kernel
def t105519 : CertTree := (.branch false t144677 [(3,t144678),(7,t144679),(8,t144680)])
theorem t105519_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,10,0,0,3,2] [] [] t105519 = true := by
  dsimp only [t105519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144677_ok,t144678_ok,t144679_ok,t144680_ok]
  decide +kernel
def t105518 : CertTree := (.dual 6 [(1,p 0xbae890730739439c8)] [])
theorem t105518_ok : checkTreeNode 12 85 11 [1,6,9,10,4,8,0,0,0,3,2] [] [] t105518 = true := by
  decide +kernel
def t105517 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t105517_ok : checkTreeNode 12 85 11 [1,6,9,0,4,8,0,0,0,3,2] [10] [] t105517 = true := by
  decide +kernel
def t105516 : CertTree := (.branch false t144673 [(2,t144674),(5,t144675),(6,t144676)])
theorem t105516_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,0,9,10,3,2] [] [] t105516 = true := by
  dsimp only [t105516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144673_ok,t144674_ok,t144675_ok,t144676_ok]
  decide +kernel
def t105515 : CertTree := (.branch false t144669 [(2,t144670),(5,t144671),(8,t144672)])
theorem t105515_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,10,9,0,3,2] [] [] t105515 = true := by
  dsimp only [t105515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144669_ok,t144670_ok,t144671_ok,t144672_ok]
  decide +kernel
def t105514 : CertTree := (.branch false t144665 [(2,t144666),(6,t144667),(8,t144668)])
theorem t105514_ok : checkTreeNode 12 85 11 [1,6,0,8,4,10,0,9,0,3,2] [] [] t105514 = true := by
  dsimp only [t105514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144665_ok,t144666_ok,t144667_ok,t144668_ok]
  decide +kernel
def t105513 : CertTree := (.branch false t144661 [(5,t144662),(6,t144663),(8,t144664)])
theorem t105513_ok : checkTreeNode 12 85 11 [1,6,10,8,4,0,0,9,0,3,2] [] [] t105513 = true := by
  dsimp only [t105513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144661_ok,t144662_ok,t144663_ok,t144664_ok]
  decide +kernel
def t105512 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105512_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,0,9,0,3,2] [10] [] t105512 = true := by
  decide +kernel
def t105511 : CertTree := (.branch false t144657 [(2,t144658),(5,t144659),(7,t144660)])
theorem t105511_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,9,0,10,3,2] [] [] t105511 = true := by
  dsimp only [t105511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144657_ok,t144658_ok,t144659_ok,t144660_ok]
  decide +kernel
def t105510 : CertTree := (.branch false t144653 [(2,t144654),(5,t144655),(8,t144656)])
theorem t105510_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,9,10,0,3,2] [] [] t105510 = true := by
  dsimp only [t105510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144653_ok,t144654_ok,t144655_ok,t144656_ok]
  decide +kernel
def t105509 : CertTree := (.branch false t144649 [(2,t144650),(7,t144651),(8,t144652)])
theorem t105509_ok : checkTreeNode 12 85 11 [1,6,0,8,4,10,9,0,0,3,2] [] [] t105509 = true := by
  dsimp only [t105509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144649_ok,t144650_ok,t144651_ok,t144652_ok]
  decide +kernel
def t105508 : CertTree := (.branch false t144645 [(5,t144646),(7,t144647),(8,t144648)])
theorem t105508_ok : checkTreeNode 12 85 11 [1,6,10,8,4,0,9,0,0,3,2] [] [] t105508 = true := by
  dsimp only [t105508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144645_ok,t144646_ok,t144647_ok,t144648_ok]
  decide +kernel
def t105507 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105507_ok : checkTreeNode 12 85 11 [1,6,0,8,4,0,9,0,0,3,2] [10] [] t105507 = true := by
  decide +kernel
def t105506 : CertTree := (.conflictDup 4 6 8 10)
theorem t105506_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,0,0,10,3,2] [] [] t105506 = true := by
  decide +kernel
def t105505 : CertTree := (.branch false t144641 [(2,t144642),(6,t144643),(8,t144644)])
theorem t105505_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,0,10,0,3,2] [] [] t105505 = true := by
  dsimp only [t105505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144641_ok,t144642_ok,t144643_ok,t144644_ok]
  decide +kernel
def t105504 : CertTree := (.branch false t144637 [(2,t144638),(7,t144639),(8,t144640)])
theorem t105504_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,10,0,0,3,2] [] [] t105504 = true := by
  dsimp only [t105504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144637_ok,t144638_ok,t144639_ok,t144640_ok]
  decide +kernel
def t105503 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t105503_ok : checkTreeNode 12 85 11 [1,6,10,8,4,9,0,0,0,3,2] [] [] t105503 = true := by
  decide +kernel
def t105502 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t105502_ok : checkTreeNode 12 85 11 [1,6,0,8,4,9,0,0,0,3,2] [10] [] t105502 = true := by
  decide +kernel
def t67677 : CertTree := (.branch false t105557 [(2,t105558),(3,t105559),(5,t105560),(7,t105561)])
theorem t67677_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,8,0,9,3,2] [] [] t67677 = true := by
  dsimp only [t67677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105557_ok,t105558_ok,t105559_ok,t105560_ok,t105561_ok]
  decide +kernel
def t67676 : CertTree := (.branch false t105552 [(2,t105553),(3,t105554),(5,t105555),(8,t105556)])
theorem t67676_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,8,9,0,3,2] [] [] t67676 = true := by
  dsimp only [t67676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105552_ok,t105553_ok,t105554_ok,t105555_ok,t105556_ok]
  decide +kernel
def t67675 : CertTree := (.branch false t105547 [(2,t105548),(3,t105549),(7,t105550),(8,t105551)])
theorem t67675_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,8,0,0,3,2] [] [] t67675 = true := by
  dsimp only [t67675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105547_ok,t105548_ok,t105549_ok,t105550_ok,t105551_ok]
  decide +kernel
def t67674 : CertTree := (.branch false t105542 [(2,t105543),(5,t105544),(7,t105545),(8,t105546)])
theorem t67674_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,8,0,0,3,2] [] [] t67674 = true := by
  dsimp only [t67674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105542_ok,t105543_ok,t105544_ok,t105545_ok,t105546_ok]
  decide +kernel
def t67673 : CertTree := (.branch false t105537 [(3,t105538),(5,t105539),(7,t105540),(8,t105541)])
theorem t67673_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,8,0,0,3,2] [] [] t67673 = true := by
  dsimp only [t67673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105537_ok,t105538_ok,t105539_ok,t105540_ok,t105541_ok]
  decide +kernel
def t67672 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t67672_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,8,0,0,3,2] [9] [] t67672 = true := by
  decide +kernel
def t67671 : CertTree := (.conflictDup 4 6 8 10)
theorem t67671_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,0,0,9,3,2] [] [] t67671 = true := by
  decide +kernel
def t67670 : CertTree := (.branch false t105532 [(2,t105533),(3,t105534),(6,t105535),(8,t105536)])
theorem t67670_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,0,9,0,3,2] [] [] t67670 = true := by
  dsimp only [t67670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105532_ok,t105533_ok,t105534_ok,t105535_ok,t105536_ok]
  decide +kernel
def t67669 : CertTree := (.branch false t105527 [(2,t105528),(3,t105529),(7,t105530),(8,t105531)])
theorem t67669_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,9,0,0,3,2] [] [] t67669 = true := by
  dsimp only [t67669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105527_ok,t105528_ok,t105529_ok,t105530_ok,t105531_ok]
  decide +kernel
def t67668 : CertTree := (.branch false t105522 [(2,t105523),(6,t105524),(7,t105525),(8,t105526)])
theorem t67668_ok : checkTreeNode 12 85 10 [1,6,0,9,4,8,0,0,0,3,2] [] [] t67668 = true := by
  dsimp only [t67668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105522_ok,t105523_ok,t105524_ok,t105525_ok,t105526_ok]
  decide +kernel
def t67667 : CertTree := (.branch false t105517 [(3,t105518),(6,t105519),(7,t105520),(8,t105521)])
theorem t67667_ok : checkTreeNode 12 85 10 [1,6,9,0,4,8,0,0,0,3,2] [] [] t67667 = true := by
  dsimp only [t67667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105517_ok,t105518_ok,t105519_ok,t105520_ok,t105521_ok]
  decide +kernel
def t67666 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t67666_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,0,0,0,3,2] [9] [] t67666 = true := by
  decide +kernel
def t67665 : CertTree := (.conflictDup 3 5 8 10)
theorem t67665_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,0,0,9,3,2] [] [] t67665 = true := by
  decide +kernel
def t67664 : CertTree := (.branch false t105512 [(2,t105513),(5,t105514),(6,t105515),(8,t105516)])
theorem t67664_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,0,9,0,3,2] [] [] t67664 = true := by
  dsimp only [t67664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105512_ok,t105513_ok,t105514_ok,t105515_ok,t105516_ok]
  decide +kernel
def t67663 : CertTree := (.branch false t105507 [(2,t105508),(5,t105509),(7,t105510),(8,t105511)])
theorem t67663_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,9,0,0,3,2] [] [] t67663 = true := by
  dsimp only [t67663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105507_ok,t105508_ok,t105509_ok,t105510_ok,t105511_ok]
  decide +kernel
def t67662 : CertTree := (.branch false t105502 [(2,t105503),(6,t105504),(7,t105505),(8,t105506)])
theorem t67662_ok : checkTreeNode 12 85 10 [1,6,0,8,4,9,0,0,0,3,2] [] [] t67662 = true := by
  dsimp only [t67662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105502_ok,t105503_ok,t105504_ok,t105505_ok,t105506_ok]
  decide +kernel
def t67661 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t67661_ok : checkTreeNode 12 85 10 [1,6,9,8,4,0,0,0,0,3,2] [] [] t67661 = true := by
  decide +kernel
def t67660 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t67660_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,0,0,0,3,2] [9] [] t67660 = true := by
  decide +kernel
def t36392 : CertTree := (.branch false t67672 [(2,t67673),(3,t67674),(5,t67675),(7,t67676),(8,t67677)])
theorem t36392_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,8,0,0,3,2] [] [] t36392 = true := by
  dsimp only [t36392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67672_ok,t67673_ok,t67674_ok,t67675_ok,t67676_ok,t67677_ok]
  decide +kernel
def t36391 : CertTree := (.branch false t67666 [(2,t67667),(3,t67668),(6,t67669),(7,t67670),(8,t67671)])
theorem t36391_ok : checkTreeNode 12 85 9 [1,6,0,0,4,8,0,0,0,3,2] [] [] t36391 = true := by
  dsimp only [t36391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67666_ok,t67667_ok,t67668_ok,t67669_ok,t67670_ok,t67671_ok]
  decide +kernel
def t36390 : CertTree := (.branch false t67660 [(2,t67661),(5,t67662),(6,t67663),(7,t67664),(8,t67665)])
theorem t36390_ok : checkTreeNode 12 85 9 [1,6,0,8,4,0,0,0,0,3,2] [] [] t36390 = true := by
  dsimp only [t36390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67660_ok,t67661_ok,t67662_ok,t67663_ok,t67664_ok,t67665_ok]
  decide +kernel
end Pure12L85
